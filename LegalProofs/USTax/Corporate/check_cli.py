"""Check the public corp351 executable against statutory formulas and the father-and-son example."""

from copy import deepcopy
from fractions import Fraction
import json
from random import Random
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import subprocess
import sys

from check_v1_compound import check_v1_compound
from check_v1_gain import check_exchange_gain
from check_v1_controlled_contingent import check_controlled_contingent
from check_v1_transfers import check_v1_transfers


# Only formation legs can witness a FormationResult constructor. Filing reviews
# and numeric subfields are evidence about separate outputs.
observed_result_forms = set()
observed_reviews = set()
observed_referrals = set()
observed_input_pairs = {}


def observe_result(result, nested=False):
    if not isinstance(result,dict) or "status" not in result:
        return
    status = result["status"]
    if status == "review" and nested:
        observed_result_forms.add("nested.review")
    elif status != "review":
        observed_result_forms.add(status)
    if status == "otherTreatment":
        observed_referrals.add(result["authority"])
    if "attributeReductions" in result:
        observed_result_forms.add("attributeReductions")
    if "paymentsWithUnknownSourceBasis" in result:
        observed_result_forms.add("paymentsWithUnknownSourceBasis")
    for case in result.get("controlCases", []):
        observe_result(case["companions"],nested=True)
    for leg in ("formationBeforeBranchAdjustments","stockPurchase","formation","remainingExchange","issuance","companion",
                "companions","distributorPosting","ifOrdinaryFails","ifOrdinaryPasses","ifNoneQualify","ifAllEligibleQualify",
                "ifNoDomesticPropertyExchange","ifDomesticPropertyExchange","withoutTarget","withTarget","ifDebtIncluded","ifDebtExcluded","ifHolderDoesNotCount","ifHolderCounts",
                "separateFormation","atLower","atUpper","ifNoPartialLookThrough","ifInterimLookThrough","originalFormation","propertyExchange","ifControlFails","ifControlPasses",
                "determinedCompanion","ifSeparateCashSaleAssetsExcluded","ifSeparateCashSaleAssetsIncluded"):
        if leg in result:
            observe_result(result[leg],nested=True)


def observe_reviews(value):
    """A review may be the whole result or qualify a single tax or filing amount."""
    if isinstance(value, dict):
        if all(isinstance(value.get(field), str) for field in ("code", "kind", "authority")):
            observed_reviews.add((value["code"], value["kind"], value["authority"]))
        for field in value.values():
            observe_reviews(field)
    elif isinstance(value, list):
        for field in value:
            observe_reviews(field)


def is_assessment(command):
    return not any(arg in ("--example", "--help") for arg in command[1:])


def cli_json(command, **kwargs):
    result = json.loads(subprocess.check_output(command, **kwargs))
    if is_assessment(command):
        observe_result(result)
        observe_reviews(result)
    return result


def main(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    # Inputs produced by older versions predate the optional founderTransfers field.
    template.pop("founderTransfers", None)
    template.pop("cashUnderwritings", None)
    founder = template["parties"][0]
    founder.pop("preferredIssues", None)
    lot = founder["lots"][0]
    # A legacy row still rejects unknown fields inside its nested arrays and objects.
    invalid = deepcopy(template)
    operating = invalid["parties"][0]["lots"][0]["exposure"]["operating"]
    operating.update(zUnknown=1, aUnknown=2)
    rejected = subprocess.run([executable], input=json.dumps(invalid), text=True, capture_output=True)
    assert rejected.returncode == 2 and not rejected.stdout, rejected
    assert rejected.stderr.strip() == "unknown input field $.parties.lots.exposure.operating.aUnknown", rejected
    count = 0
    for basis, cash, owned in product((0, 20, 40, 60, 100, 120), (0, 10, 20, 50), (79, 80, 99, 100)):
        lot["basis"] = basis
        founder["cash"] = cash
        founder["stockValue"] = 100 - cash
        founder["allowableLossLots"] = [lot["id"]]
        table = [{"owner": 0, "stockClass": 0, "shares": owned, "votesPerShare": 1}]
        if owned < 100:
            table.append(dict(table[0], owner=1, shares=100 - owned))
        template["holdings"] = table
        output = cli_json([executable], input=json.dumps(template), text=True)
        posting, = output["postings"]
        if owned < 80:
            observed = (output["status"], posting["assetResults"], posting["stockCost"])
            expected = ("taxable", [{"lot": 0, "recognized": 100 - basis, "corporateBasis": 100}], 100 - cash)
        else:
            gain = max(0, min(100 - basis, cash))
            entry, = posting["lots"]
            observed = (output["status"], entry["recognized"], posting["aggregateStockBasis"], entry["corporateBasis"])
            expected = ("qualified", gain, basis - cash + gain, min(100, basis + gain))
        if observed != expected:
            raise AssertionError((basis, cash, owned, observed, expected))
        count += 1
    baseline = cli_json([executable, "--example"])
    holder, = baseline["holdings"]
    owner, = baseline["parties"]
    parcel, = owner["lots"]
    distribution = dict(corporateTransferor=0, shareholder=1, stockClass=0, shares=1)
    for changes, kind, code in [
        (dict(agreementDate=20250701), "invalid", "badAgreementDate"),
        (dict(integration="bindingSale"), "missing", "agreementDate"),
        (dict(parties=[owner, owner]), "invalid", "transferorIdentity"),
        (dict(parties=[dict(owner,stockValue=79)]), "invalid", "propertyValue"),
        (dict(parties=[dict(owner,lots=[dict(parcel,exposure="money")])]), "invalid", "moneyBasis"),
        (dict(holdings=[holder,holder]), "invalid", "duplicateHolding"),
        (dict(qualified355ControlTable=[holder,holder]), "invalid", "duplicateAdjustedHolding"),
        (dict(distributions=[dict(distribution,corporateTransferor=1)]), "invalid", "badDistribution"),
        (dict(distributions=[distribution]), "invalid", "missingDistributedClass"),
        (dict(distributions=[distribution],qualified355ControlTable=[holder]), "invalid", "conflictingControlTables"),
    ]:
        result = cli_json([executable],input=json.dumps(dict(baseline,**changes)),text=True)
        assert (result["status"],result["kind"],result["code"]) == ("review",kind,code), result
    # Two corporate control views can coexist only with an identified
    # distributor and the ordinary, §351(c)(1)-only cap table.
    other = dict(owner,id=1,lots=[dict(parcel,id=1)])
    held = [holder,dict(holder,owner=1)]
    both = dict(baseline,parties=[owner,other],holdings=held,qualified355ControlTable=held)
    for facts, code in [({}, "distributorIdentity"), (dict(distributor355=0),"ordinaryControlView"),
                        (dict(distributor355=8),"unknownDistributor")]:
        result = cli_json([executable],input=json.dumps(dict(both,**facts)),text=True)
        assert result["code"] == code, result
    print(f"{count} single-asset CLI cases passed")


def check_distributed_assets(executable: Path) -> None:
    x = cli_json([executable, "--example"])
    p, = x["parties"]
    p.update(cash=0, otherBoot=20, stockValue=80)

    def run():
        return cli_json([executable], input=json.dumps(x), text=True)

    for held, (rights, warrants), basis in product((79, 80), ((20, 0), (0, 20), (3, 17)), (40, 90, 120)):
        p.update(stockValue=70, cash=0, otherBoot=10, issuerPurchaseRights=dict(stockRights=rights, warrants=warrants),
                 distributedAssets=[dict(lot=99, value=10, basis=6)], allowableLossLots=[0])
        p["lots"][0]["basis"] = basis
        x["holdings"] = [dict(owner=i, stockClass=0, shares=n, votesPerShare=1) for i, n in [(0,held),(1,100-held)]]
        out = run()
        q, = out["postings"]
        assert q["bootPropertyBasis"] == 30
        if held == 80:
            gain = min(30, max(0, 100-basis))
            assert q["lots"][0]["recognized"] == gain and q["corporateBootGain"] == 4
            assert q["aggregateStockBasis"] == basis + gain - 30
        else:
            assert q["assetResults"] == [dict(lot=0, recognized=100-basis, corporateBasis=100)]
            assert q["corporateBootRealized"] == 4
    p.update(stockValue=80, cash=0, otherBoot=20, issuerPurchaseRights=None, allowableLossLots=[])
    p["lots"][0]["basis"] = 40
    for owned, first_basis, second_basis, reverse in product((79, 80), (4, 12, 15), (1, 8, 18), (False, True)):
        assets = [dict(lot=91, value=12, basis=first_basis), dict(lot=92, value=8, basis=second_basis)]
        p["distributedAssets"] = assets[::-1] if reverse else assets
        x["holdings"] = [dict(owner=i, stockClass=0, shares=n, votesPerShare=1)
                         for i, n in ((0, owned), (1, 100-owned))]
        result = run()
        qualified = owned == 80
        assert result["status"] == ("qualified" if qualified else "taxable")
        q, = result["postings"]
        rows = sorted(q["distributedAssetPostings"], key=lambda row: row["lot"])
        signed = [12-first_basis, 8-second_basis]
        gains = [max(0, v) for v in signed]
        assert [r["lot"] for r in rows] == [91, 92]
        assert [r["recipientBasis"] for r in rows] == [12, 8] and q["bootPropertyBasis"] == 20
        assert [r["corporateRealized"] for r in rows] == signed
        assert [r["recognized311"] for r in rows] == (gains if qualified else [None, None])
        if qualified:
            assert q["corporateBootGain"] == sum(gains) and q["lots"][0]["recognized"] == 20
        else:
            assert q["corporateBootRealized"] == sum(signed) and q["assetResults"][0]["recognized"] == 60
    p["bootBasisToCorporation"] = first_basis+second_basis
    assert run()["status"] == "qualified"
    p["bootBasisToCorporation"] += 1
    assert run()["code"] == "distributedAssetTotals"
    p.pop("bootBasisToCorporation")
    p["distributedAssets"][0]["value"] += 1
    assert run()["code"] == "distributedAssetTotals"
    p["distributedAssets"][0]["lot"] = p["distributedAssets"][1]["lot"]
    assert run()["code"] == "distributedLotIdentity"
    # Two contributions. Each owner must receive its own boot amounts, including
    # on the exact entry point when other allocations require thirds of a unit.
    p["lots"] = [dict(p["lots"][0], id=0, value=1, basis=0),
                 dict(p["lots"][0], id=1, value=2, basis=1)]
    p.update(stockValue=2, otherBoot=1, distributedAssets=[dict(lot=30, value=1, basis=0)])
    second = dict(p, id=1, stockValue=80, otherBoot=20,
                  lots=[dict(p["lots"][0], id=2, value=100, basis=40)],
                  distributedAssets=[dict(lot=31, value=12, basis=4),
                                     dict(lot=32, value=8, basis=18)])
    x["parties"] = [p, second]
    x["holdings"] = [dict(owner=i, stockClass=0, shares=n, votesPerShare=1)
                     for i, n in ((0, 2), (1, 80))]
    r = run()
    den = r["amountDenominator"]
    assert den % 3 == 0
    a, b = r["postings"]
    assert [a["corporateBootGain"], b["corporateBootGain"]] == [den, 8*den]
    assert [(t["lot"], t["corporateRealized"], t["recipientBasis"])
            for t in b["distributedAssetPostings"]] == [(31, 8*den, 12*den), (32, -10*den, 8*den)]
    second["distributedAssets"][0]["lot"] = 30
    assert run()["code"] == "distributedLotIdentity"
    print("36 corporate boot lot, control and ordering cases plus exact multi-owner postings passed")


def check_father_and_son(executable: Path) -> None:
    exchange = cli_json([executable, "--example"])
    founder = exchange["parties"][0]
    exchange["parties"] = [
        dict(founder, id=owner, cash=0, stockValue=stock_value, lots=[
            dict(founder["lots"][0], id=owner, value=value, basis=basis,
                 exposure={"operating": {"identity": owner}})
        ])
        for owner, value, basis, stock_value in [(0, 8000, 4000, 2000), (1, 2000, 1500, 8000)]
    ]
    exchange["holdings"] = [
        dict(owner=owner, stockClass=0, shares=shares, votesPerShare=1)
        for owner, shares in [(0, 20), (1, 80)]
    ]
    transfer = dict(payer=0, recipient=1, shares=60)
    exchange["founderTransfers"] = [transfer]
    original_issuance = deepcopy(exchange)

    def run():
        return cli_json([executable], input=json.dumps(exchange), text=True)

    pending = run()
    assert pending["status"] == "qualifiedPendingCharacterization"
    assert [p["stockClasses"][0]["shares"] for p in pending["formationPostings"]] == [80, 20]
    for purpose, income, father_gain, son_basis in [
        ("gift", 0, 0, 4500), ("compensation", 6000, 3000, 7500)
    ]:
        transfer["purpose"] = purpose
        result = run()
        assert result["status"] == "qualified"
        father, son = result["postings"]
        assert [p["lots"][0]["recognized"] for p in (father, son)] == [0, 0]
        assert [p["lots"][0]["corporateBasis"] for p in (father, son)] == [4000, 1500]
        assert [p["aggregateStockBasis"] for p in (father, son)] == [1000, son_basis]
        assert son["founderCompensationIncome"] == income
        event, = father["outgoingFounderTransfers"]
        assert (event["purpose"], event["shares"], event["value"]) == (purpose, 60, 6000)
        assert (event["payerBasis"], event["payerRealizedGain"]) == (3000, father_gain)

    for overrides, kind, code in [
        (dict(payer=1), "invalid", "founderTransfer"),
        (dict(purpose="compensation",giftTaxBasisIncrease=1), "invalid", "giftAdjustmentPurpose"),
        (dict(purpose="gift",giftTaxBasisIncrease=3001), "invalid", "giftAdjustmentValue"),
        (dict(purpose="gift",principalDischarged=1), "invalid", "unexpectedDebtFacts"),
        (dict(shares=81), "invalid", "excessIncomingShares"),
        (dict(purpose="debtPayment",principalDischarged=6500,creditorBasis=6500,
              debtTerms={"recourse":{"excludedUnder108":501}}), "invalid", "excessDebtExclusion"),
        (dict(purpose="debtPayment",principalDischarged=6500,creditorBasis=6500,
              debtAllocation=dict(gift=100),debtTerms="nonrecourseCollateral"), "missing", "nonrecourseGiftValue"),
    ]:
        case = dict(original_issuance,founderTransfers=[dict(transfer,**overrides)])
        result = cli_json([executable],input=json.dumps(case),text=True)
        assert (result["status"],result["kind"],result["code"]) == ("review",kind,code), result
    for setup, kind, code in [
        ("duplicate", "invalid", "founderHoldingRows"), ("unpriced", "invalid", "actualStockValue"),
        ("absent", "missing", "founderIssueBlocks"), ("tooMany", "invalid", "actualClassBlock"),
        ("unspecifiedClass", "missing", "founderTransferClass"),
    ]:
        case = deepcopy(original_issuance)
        if setup == "duplicate":
            case["holdings"].append(case["holdings"][0])
        elif setup == "unpriced":
            case["parties"][0]["stockValue"] += 1
        else:
            for p, h in zip(case["parties"],case["holdings"]):
                p["issuedClasses"] = [dict(stockClass=h["stockClass"],shares=h["shares"],value=p["stockValue"])]
            if setup == "absent":
                case["parties"][1]["issuedClasses"] = []
            if setup == "tooMany":
                case["parties"][0]["issuedClasses"][0]["shares"] += 1
            if setup == "unspecifiedClass":
                case["holdings"][1]["stockClass"] = 1
                case["parties"][1]["issuedClasses"][0]["stockClass"] = 1
        result = cli_json([executable],input=json.dumps(case),text=True)
        assert (result["status"],result["kind"],result["code"]) == ("review",kind,code), result

    def service_exchange(recipient, expense, *, assignments=(), father_basis=4000,
                         purpose="compensation", later_gift=False, preexisting=0, all_shares=False,
                         restricted_award=None, reverse=False, subscription=None, filing=None):
        case = deepcopy(original_issuance)
        case["awardPropertySubscription"] = subscription
        if filing is not None:
            case["reporting"] = filing
        case["parties"][0]["lots"][0]["basis"] = father_basis
        facts = dict(serviceRecipient=recipient, expense=expense, assignments=list(assignments))
        if restricted_award is not None:
            facts["restrictedIssuerAward"] = restricted_award
        case["founderTransfers"] = [dict(transfer, purpose=purpose, serviceFacts=facts)]
        if later_gift or all_shares:
            extra = 10 if later_gift else 20
            if later_gift:
                case["founderTransfers"].append(dict(transfer, shares=extra, purpose="gift"))
            else:
                case["founderTransfers"][0]["shares"] += extra
            for index, delta in enumerate((-extra, extra)):
                case["holdings"][index]["shares"] += delta
                case["parties"][index]["stockValue"] += 100 * delta
            case["holdings"] = [h for h in case["holdings"] if h["shares"]]
        if preexisting:
            for h, p in zip(case["holdings"], case["parties"]):
                p["issuedClasses"] = [dict(stockClass=0, shares=h["shares"], value=p["stockValue"])]
            case["holdings"][0]["shares"] += preexisting
        if reverse:
            case["parties"].reverse()
        return cli_json([executable], input=json.dumps(case), text=True)

    pair = []
    original = {"original": {"stockClass": 0}}
    outside = {"preexistingClass": {"stockClass": 0}}
    for recipient in ("payingFounder", "issuer"):
        corporate = recipient == "issuer"
        for expense, allowed in [(None, None), ("noCurrentDeduction", 0), ("ordinaryCurrent", 6000),
                                 ({"currentPortion": {"amount": 1250}}, 1250)]:
            result = service_exchange(recipient, expense)
            assert result["status"] == "qualified", result
            father, son = result["postings"]
            row, = father["founderServices"]
            event, = father["outgoingFounderTransfers"]
            assert (row["issuerDeduction"], row["payingFounderDeduction"]) == (
                (allowed, 0) if corporate else (0, allowed))
            assert (row["serviceRecipient"], row["compensationIncome"], row["providerStockBasis"],
                    row["issuerRecognizedOnOwnStock"], row["basisReview"]) == (recipient, 6000, 6000, 0, None)
            assert row["contributedBasis"] == (3000 if corporate else 0)
            assert row["retainedBasisAdditions"] == ([[original, 3000]] if corporate else [])
            assert (event["payerRealizedGain"], father["aggregateStockBasis"]) == (
                (0, 4000) if corporate else (3000, 1000))
            assert (son["founderCompensationIncome"], son["aggregateStockBasis"]) == (6000, 7500)
            assert [p["lots"][0]["corporateBasis"] for p in (father, son)] == [4000, 1500]
            if expense == "ordinaryCurrent":
                pair.append(row["issuerDeduction"])
    observed_input_pairs["founderServiceRecipient"] = pair
    # Father contributes the sixty shares to the issuer before the issuer's
    # zero-price award. The son keeps his twenty property shares in both cases.
    def restricted_case(election, event, *, recipient="issuer", expense="ordinaryCurrent",
                        father_basis=4000, reverse=False, all_shares=False, **facts):
        award = dict(validElection=election, firstEvent=event,
                     providerYearEndMonth=12, issuerYearEndMonth=12) | facts
        return service_exchange(recipient,expense,restricted_award=award,father_basis=father_basis,
                                reverse=reverse,all_shares=all_shares)

    vest = {"vest": dict(date=20260630, marketValue=9000)}
    pair = []
    for election in (True, False):
        closing_income, vest_income = (6000, 0) if election else (0, 9000)
        for reverse, father_basis in product((False, True), (4000, 4001)):
            result = restricted_case(election, vest, reverse=reverse, father_basis=father_basis)
            assert result["status"] == "qualified", result
            unit = result["amountDenominator"]
            rows = {r["owner"]: r for r in result["postings"]}
            father, son = rows[0], rows[1]
            service, = father["founderServices"]
            award = service["restrictedAward"]
            emp = award["employee"]
            assert Fraction(service["contributedBasis"], unit) == Fraction(3*father_basis, 4)
            assert father["aggregateStockBasis"] == father_basis*unit
            assert son["aggregateStockBasis"] == (1500+closing_income)*unit
            assert [r["stockClasses"][0]["shares"] for r in (father,son)] == [20, 80 if election else 20]
            assert (service["issuerDeduction"], award["eventIssuerDeduction"]) == (closing_income*unit, vest_income*unit)
            assert emp["employeeOwnsAtClosing"] == election
            assert (emp["closingIncome"], emp["eventCompensation"]) == (closing_income*unit, vest_income*unit)
            assert emp["remainingBasisAfterEvent"] == (closing_income+vest_income)*unit
            assert (service["issuerRecognizedOnOwnStock"], service["payingFounderDeduction"]) == (0,0)
            event, = father["outgoingFounderTransfers"]
            assert (event["recipientServiceIncome"], event["recipientGainBasis"], event["payerRealizedGain"]) == (
                closing_income*unit, closing_income*unit, 0)
            year_end = 202512 if election else 202612
            assert (award["providerTaxYearEnd"], award["issuerDeductionTaxYearEnd"]) == (year_end, year_end)
            date = 20250630 if election else 20260630
            assert (award["inclusionDate"], emp["holdingPeriodRunsAfter"]) == (date,date)
            if not reverse and father_basis == 4000:
                pair.append(son["founderCompensationIncome"])
        fiscal = restricted_case(election, vest, issuerYearEndMonth=3)
        fiscal_row = fiscal["postings"][0]["founderServices"][0]["restrictedAward"]
        assert fiscal_row["issuerDeductionTaxYearEnd"] == (202603 if election else 202703)
        sale = restricted_case(election, {"sale": dict(date=20261101, proceeds=3500)})
        sold = sale["postings"][0]["founderServices"][0]["restrictedAward"]
        assert (sold["employee"]["dispositionRealization"], sold["eventIssuerDeduction"]) == (
            (-2500,0) if election else (None,3500))
        for destination in (True,False,None):
            result = restricted_case(election, {"forfeiture": dict(date=20261101)},
                                     forfeitedToPayingFounder=destination)
            ret = result["postings"][0]["founderServices"][0]["restrictedAward"]
            assert ret["issuerForfeitureIncome"] == closing_income
            assert ret["payerForfeitureIncome"] == (None if destination is None else 3000 if destination else 0)
        pending = restricted_case(election, None)["postings"][0]["founderServices"][0]
        assert pending["restrictedAward"]["eventIssuerDeduction"] is None
        assert pending["providerStockBasis"] == closing_income
    observed_input_pairs["founderRestrictedElection"] = pair
    # §1.83-6(d)(1). Before and after delivering common stock to his son,
    # father constructively owns 100% of X through the family. The son pays
    # father in cash. The section 302 result is independent of the election.
    def owned(fraction):
        return dict(owned=fraction,outstanding=100)
    unchanged = dict(votesBefore=owned(100),votesAfter=owned(100),commonBefore=owned(100),
                     commonAfter=owned(100),ownsAnyStockAfter=True,disqualifyingSeries=False,otherExchangeGround=False)
    def paid_case(paid, election=True, event=vest, facts=None, **kw):
        return restricted_case(election,event,amountPaidToPayingFounder=paid,payerCashFacts=facts,**kw)
    def paid_rows(out):
        father, son = sorted(out["postings"],key=lambda r:r["owner"])
        service, = father["founderServices"]
        return father, son, service, service["restrictedAward"]
    cash_facts = dict(ownership=unchanged,availableEP=1000)
    incomes = []
    for paid in (0,1000):
        father,son,service,award = paid_rows(paid_case(paid,facts=cash_facts if paid else None))
        incomes.append(son["founderCompensationIncome"])
        assert (father["aggregateStockBasis"],son["aggregateStockBasis"],service["providerStockBasis"])==(4000,7500,6000)
        assert service["issuerDeduction"]==6000-paid and service["contributedBasis"]==3000
        if paid:
            assert award["payerCash"]==dict(distribution=1000,exchangeTreatment=False,dividend=1000,
                                             basisUsed=0,gainAboveBasis=0,exchangeRealization=None)
        else:
            assert award["payerCash"] is None
    observed_input_pairs["paidFounderServiceShares"] = incomes
    def price_asset(value, basis, route=None):
        return dict(asset=17,marketValue=value,employeeBasis=basis,
                    separateTaxableDisposition=route)

    # The son's second contract gives him newly issued common for the bar.
    # The father's prior transfer of restricted shares pays only for services.
    gold = dict(original_issuance["parties"][0]["lots"][0], id=17, value=1000, basis=300,
                exposure={"preciousMetal":dict(identity=79,activeBusinessAfter=False)})
    award_statements = []
    for held, expected in [(79,700),(80,0)]:
        sub = dict(awardIndex=0,closing=20251215,parcel=gold,
                   stock=dict(stockClass=0,shares=1,value=1000),separatelyContracted=True,
                   holdings=[dict(owner=o,stockClass=0,shares=n,votesPerShare=1) for o,n in [(0,100-held),(1,held)]],
                   operatingAssets=[dict(owner=8,exposure={"operating":dict(identity=9)},value=10000)],
                   existingPoolDiversifies=False)
        result = service_exchange("issuer","ordinaryCurrent",restricted_award=dict(validElection=True),subscription=sub)
        assert result["status"]=="awardAndPropertyIssue",result
        formation, property_leg = result["originalFormation"], result["propertyExchange"]
        assert [p["lots"][0]["recognized"] for p in formation["postings"]]==[0,0]
        assert formation["postings"][0]["founderServices"][0]["compensationIncome"]==6000
        posting, = property_leg["postings"]
        assert posting["owner"]==1 and property_leg["status"]==("qualified" if held==80 else "taxable")
        lot, = posting["lots"] if held==80 else posting["assetResults"]
        assert (lot["lot"],lot["recognized"])==(17,expected)
        duplicate = dict(validElection=True,priceProperties=[price_asset(1000,300,True)])
        assert service_exchange("issuer","ordinaryCurrent",restricted_award=duplicate,subscription=sub)["code"]=="awardSubscriptionTrace"
        issuer = dict(name="Issuer", taxId="X", ownReturn=2)
        parents = [dict(owner=i, taxpayer=dict(name=n, taxId=str(i), ownReturn=i))
                   for i,n in enumerate(("Father","Son"))]
        first = dict(acquirer=issuer, transferors=parents,
                     classes=[dict(stockClass=0, valuePerShare=100, venue="neither")],
                     rulings=[], completeAttachmentsOn=[], grandfatheredAgreement=False)
        later = dict(first, acquirer=dict(issuer, ownReturn=12), transferors=[parents[1]],
                     classes=[dict(stockClass=0, valuePerShare=1000, venue="neither")],
                     rulings=[dict(controlNumber="later-only", date=sub["closing"])])
        def statements(records, subscription=sub):
            combined = service_exchange("issuer","ordinaryCurrent", restricted_award=dict(validElection=True),
                                        subscription=subscription, filing=records)
            filed = combined.pop("reporting")
            if subscription is not None:
                assert combined == result
            return filed
        report = statements(dict(first, awardProperty=later))
        before = report["corporationStatement"]
        assert before["property"]["other"] == dict(marketValue=10000, adjustedBasis=5500)
        assert before["transferDates"] == [original_issuance["date"]] and before["rulings"] == []
        after = report["awardProperty"]
        award_statements.append(len(after["transferorStatements"]))
        if held == 79:
            assert after["transferorStatements"] == [] and after["corporationStatement"] is None
            assert statements(first)["awardProperty"] == after
        else:
            son, = after["transferorStatements"]
            assert son["subject"]["name"] == "Son" and son["transferDates"] == [sub["closing"]]
            assert son["property"]["other"] == dict(marketValue=1000, adjustedBasis=300)
            assert after["corporationStatement"]["attachToReturns"] == [12]
            assert son["rulings"] == later["rulings"]
            # The separate subscription can coexist with a different at-cost
            # price parcel on the underlying founder award.
            both = service_exchange("issuer", "ordinaryCurrent",
                restricted_award=dict(validElection=True,
                    priceProperties=[dict(price_asset(1000,1000),asset=18)],
                    payerCashFacts=cash_facts),
                subscription=sub, filing=dict(first,awardProperty=later))
            assert both["status"] == "awardAndPropertyIssue", both
            both_report = both["reporting"]
            assert both_report["awardProperty"] == after, both
            assert both_report["awardPricePropertyReview"]["code"] == "awardPriceExchangeEvidence", both
            assert both_report["corporationStatement"] == before, both
            shared = dict(parents[1], taxpayer=dict(parents[1]["taxpayer"], ownReturn=12))
            on_same_return = statements(dict(first, awardProperty=dict(
                later, transferors=[shared], completeAttachmentsOn=[12])))
            assert on_same_return["corporationStatement"] == before
            separate = on_same_return["awardProperty"]
            assert separate["corporationStatement"] is None and separate["corporationExceptionReturns"] == [12]
            assert "exemptCorporateStatement" not in on_same_return and "exemptCorporateStatement" not in separate
            assert separate["transferorStatements"][0]["attachToReturns"] == [12]
            for records, code in [
                (first, "awardPropertyFiling"),
                (dict(first, awardProperty=dict(later, acquirer=dict(issuer, taxId="other"))), "reportIdentity"),
                (dict(first, awardProperty=dict(later, classes=later["classes"]*2)), "reportClasses"),
            ]:
                partial = statements(records)
                assert partial["corporationStatement"] == before and partial["awardPropertyReview"]["code"] == code
            bad_original = statements(dict(first, classes=first["classes"]*2, awardProperty=later))
            assert bad_original["actualReview"]["code"] == "reportClasses" and bad_original["awardProperty"] == after
            assert statements(dict(first, awardProperty=later), subscription=None)["code"] == "orphanAwardFiling"

    observed_input_pairs["awardPropertyStatement"] = award_statements

    # Reg. §1.83-6(d)(1) deems the entire price paid to the corporation,
    # immediately distributed to the father. Cash has no received property lot.
    basis_pair = []
    for cash, parcel in [(1000,None),(0,price_asset(1000,1000))]:
        father,son,svc,award = paid_rows(paid_case(cash,facts=cash_facts,priceProperties=[] if parcel is None else [parcel]))
        assert (father["aggregateStockBasis"],son["aggregateStockBasis"],svc["compensationIncome"],
                svc["issuerDeduction"],svc["providerStockBasis"]) == (4000,7500,5000,5000,6000)
        assert award["payerDistribution"]["dividend"] == award["payerDistribution"]["distribution"] == 1000
        item=next(iter(award["priceProperties"]),None)
        basis_pair.append(None if item is None else item["founderReceiptBasis"])
        if parcel is None:
            assert award["payerCash"] == award["payerDistribution"]
        else:
            assert award["payerCash"] is None
            assert item == dict(asset=17,marketValue=1000,employeeRealization=0,employeeRecognizedGain=0,
                                employeeLossAfter267=0,issuerReceiptBasis=1000,issuerDistributionGain=0,
                                founderReceiptBasis=1000,founderAcquired=20250630,
                                employeeLongTerm=None,employeeLongTermCollectible=None)
    observed_input_pairs["noncashFounderPrice"] = basis_pair

    for election, basis, barred in product((True,False),(200,750,1200),(None,True,False)):
        result=paid_case(250,election,facts=cash_facts,priceProperties=[price_asset(750,basis,True)],priceLossDisallowed267=barred,
                         father_basis=4001,reverse=True)
        if election and basis > 750 and barred is False:
            assert (result["kind"], result["code"]) == ("invalid", "awardPriceRelatedLoss"), result
            continue
        unit=result["amountDenominator"]
        father,son,service,award=paid_rows(result)
        item,=award["priceProperties"]
        assert item["asset"]==17 and item["employeeRealization"]==(750-basis)*unit
        assert item["employeeRecognizedGain"]==max(0,750-basis)*unit
        loss=max(0,basis-750)*unit
        assert item["employeeLossAfter267"]==(0 if not loss or barred or election else None if barred is None else loss)
        assert (item["issuerReceiptBasis"],item["issuerDistributionGain"],item["founderReceiptBasis"])==(750*unit,0,750*unit)
        assert award["payerDistribution"]["distribution"]==award["payerDistribution"]["dividend"]==1000*unit
        assert award["payerCash"] is None and father["aggregateStockBasis"]==4001*unit
        assert (son["founderCompensationIncome"],award["employee"]["eventCompensation"])==(
            (5000*unit,0) if election else (0,8000*unit))
    # The direct-value test is strict: 49% and 50% do not alone establish
    # relatedness; 51% does. A true attribution finding remains admissible
    # below the direct-ownership threshold.
    for held, barred in product((49, 50, 51), (None, False, True)):
        case = deepcopy(original_issuance)
        for h, p in zip(case["holdings"], case["parties"]):
            h["shares"] = held if h["owner"] == 1 else 100-held
            p["stockValue"] = 100*h["shares"]
        case["founderTransfers"] = [dict(transfer, shares=held-20, purpose="compensation",
            serviceFacts=dict(serviceRecipient="issuer", expense="ordinaryCurrent",
                restrictedIssuerAward=dict(validElection=True, priceLossDisallowed267=barred,
                    priceProperties=[price_asset(750,1200,True)], payerCashFacts=cash_facts)))]
        result = cli_json([executable], input=json.dumps(case), text=True)
        if held > 50 and barred is False:
            assert (result["kind"], result["code"]) == ("invalid", "awardPriceRelatedLoss"), result
        else:
            _, _, _, award = paid_rows(result)
            item, = award["priceProperties"]
            assert item["employeeLossAfter267"] == (
                0 if held > 50 or barred else None if barred is None else 450*result["amountDenominator"]), result

    # At cost, preserve every determined amount but not the award's stock
    # holding period or independent §1.351-3 statement determination.
    for route in (None, False, True):
        parcel = price_asset(1000,1000,route)
        award_facts = dict(validElection=True, firstEvent=vest,
                           priceProperties=[parcel], payerCashFacts=cash_facts)
        result = service_exchange("issuer", "ordinaryCurrent", restricted_award=award_facts,
                                  filing=first)
        report = result.pop("reporting")
        father, son, service, award = paid_rows(result)
        item, = award["priceProperties"]
        assert (item["employeeRealization"], item["employeeRecognizedGain"], item["employeeLossAfter267"],
                item["issuerReceiptBasis"], item["founderReceiptBasis"], service["providerStockBasis"]) == (
                    0, 0, 0, 1000, 1000, 6000)
        assert report["corporationStatement"]["property"]["other"] == dict(marketValue=10000, adjustedBasis=5500)
        if route is True:
            assert award["priceHoldingPeriodReview"] is None and report.get("awardPropertyReview") is None
            assert award["employee"]["holdingPeriodRunsAfter"] == 20250630
        else:
            assert award["priceSection351"] is None and award["propertySharePortions"] == []
            assert award["employee"]["holdingPeriodRunsAfter"] is None
            for review in (award["priceHoldingPeriodReview"], report["awardPropertyReview"]):
                assert (review["kind"], review["code"]) == ("missing", "awardPriceExchangeEvidence"), review

    # A later founder payment must not hide the at-cost award's distinct
    # filing review, even when the payment results wrap the issuance twice.
    for unallocated, unknown_source in [(True, False), (False, True), (True, True)]:
        case = deepcopy(original_issuance)
        case["reporting"] = first
        award = dict(validElection=True, firstEvent=vest,
                     priceProperties=[price_asset(1000, 1000)], payerCashFacts=cash_facts)
        later = (dict(transfer, shares=10, purpose="debtPayment",
                      principalDischarged=500, creditorBasis=500) if unallocated
                 else dict(transfer, shares=10, purpose="unresolved"))
        case["founderTransfers"] = [
            dict(transfer, shares=50, purpose="compensation",
                 serviceFacts=dict(serviceRecipient="issuer", expense="ordinaryCurrent",
                                   restrictedIssuerAward=award)),
            later,
        ]
        if unknown_source:
            case["founderTransfers"].append(dict(payer=1, recipient=0, shares=10, sourceTransfer=1,
                purpose="debtPayment", notePayments=[
                    dict(claimId=1, shareValue=1000, holderBasis=1000, interestPaid=0, priorInterestIncome=0,
                         retirement={"recourse": dict(adjustedIssuePrice=1000, excludedUnder108=None)})]))
            for h, p in zip(case["holdings"], case["parties"]):
                h["shares"] = 30 if h["owner"] == 0 else 70
                p["stockValue"] = 100 * h["shares"]
        result = cli_json([executable], input=json.dumps(case), text=True)
        report = result["reporting"]
        posting = result
        if unallocated:
            assert result["status"] == "pendingDebtAllocation", result
            assert result["unallocatedPayments"][0]["unallocated"] == 500 * result["amountDenominator"], result
            posting = result["formation"]
        assert posting["status"] == "qualifiedPendingCharacterization", result
        if unknown_source:
            assert posting["paymentsWithUnknownSourceBasis"][0]["payerGainBasis"] is None, result
        review = report.get("awardPropertyReview", {})
        assert (review.get("kind"), review.get("code")) == ("missing", "awardPriceExchangeEvidence"), result
        assert report["corporationStatement"]["property"]["other"] == dict(marketValue=10000, adjustedBasis=5500)

    # An unresolved first price parcel does not excuse an independently
    # invalid second award. Validate both orders and the resolved control.
    split = deepcopy(original_issuance)
    split["founderTransfers"] = [
        dict(transfer, shares=30, purpose="compensation",
             serviceFacts=dict(serviceRecipient="issuer", expense="ordinaryCurrent",
                 restrictedIssuerAward=dict(validElection=True, firstEvent=vest,
                     priceProperties=[price_asset(1000,300)], payerCashFacts=cash_facts))),
        dict(transfer, shares=30, purpose="compensation",
             serviceFacts=dict(serviceRecipient="issuer", expense="ordinaryCurrent",
                 restrictedIssuerAward=dict(validElection=True,
                     firstEvent={"vest":dict(date=20250629,marketValue=4000)})))]
    def split_result():
        return cli_json([executable], input=json.dumps(split), text=True)
    for route in (None, False, True):
        split["founderTransfers"][0]["serviceFacts"]["restrictedIssuerAward"]["priceProperties"][0]["separateTaxableDisposition"] = route
        rejected = split_result()
        assert (rejected["kind"], rejected["code"]) == ("invalid", "restrictedFounderTrace"), rejected
    split["founderTransfers"][0]["serviceFacts"]["restrictedIssuerAward"]["priceProperties"][0]["separateTaxableDisposition"] = None
    split["founderTransfers"].reverse()
    rejected = split_result()
    assert (rejected["kind"], rejected["code"]) == ("invalid", "restrictedFounderTrace"), rejected
    split["founderTransfers"].reverse()
    split["founderTransfers"][1]["serviceFacts"]["restrictedIssuerAward"]["firstEvent"] = vest
    reused_price = deepcopy(split)
    reused_price["founderTransfers"][1]["serviceFacts"]["restrictedIssuerAward"].update(
        priceProperties=[price_asset(1000,1000,True)], payerCashFacts=cash_facts)
    for transfers in (reused_price["founderTransfers"], reused_price["founderTransfers"][::-1]):
        duplicate_price = cli_json([executable],
            input=json.dumps(dict(reused_price, founderTransfers=transfers)), text=True)
        assert (duplicate_price["kind"], duplicate_price["code"]) == (
            "invalid", "duplicateAwardPriceParcel"), duplicate_price
    split["reporting"] = first
    for pending_index in (0, 1):
        partial = split_result()
        assert partial["status"] == "pendingIndependentAward" and partial["awardIndex"] == pending_index, partial
        assert partial["awardReview"]["code"] == "awardPriceExchangeEvidence", partial
        pending_issuance = partial["originalFormation"]
        assert pending_issuance["status"] == "qualifiedPendingCharacterization", partial
        payer = next(p for p in pending_issuance["formationPostings"] if p["owner"] == 0)
        service, = payer["founderServices"]
        expected_income = 3000 * partial["amountDenominator"]
        assert (service["transferIndex"], service["compensationIncome"]) == (1 - pending_index, expected_income), partial
        event, = pending_issuance["knownFounderTransfers"]
        assert event["recipientServiceIncome"] == expected_income, partial
        report = partial["reporting"]
        assert (report["awardPropertyReview"]["kind"], report["awardPropertyReview"]["code"]) == (
            partial["awardReview"]["kind"], partial["awardReview"]["code"]), partial
        assert report["corporationStatement"]["property"]["other"] == dict(marketValue=10000, adjustedBasis=5500), partial
        split["founderTransfers"].reverse()

    # The employee receives an identified ten common shares for the bar and
    # fifty for services, on a closing independent of the founders' issue.
    employee_property_gains = []
    for outsider in (False, True):
        candidate = deepcopy(original_issuance)
        for owner, shares in ((0,20),(1,80)):
            candidate["parties"][owner]["issuedClasses"] = [
                dict(stockClass=0,shares=shares,value=100*shares)]
        if outsider:
            candidate["holdings"].append(dict(owner=9, stockClass=0, shares=1, votesPerShare=1))
        documented_award = dict(validElection=True,
            priceProperties=[price_asset(1000,300)],
            priceExchange=dict(propertyShares=10,independentClosingAfterFounderIssuance=True,
                domesticOperatingIssuer=True,noBindingStockDisposition=True,
                postAwardTaxHoldings=list(reversed(candidate["holdings"])),
                portfolioBeforePayment=dict(closing=candidate["date"],
                    operatingAssetsValue=10000,otherAssetsValue=0)),
            payerCashFacts=cash_facts)
        candidate["founderTransfers"] = [dict(transfer,purpose="compensation",
            serviceFacts=dict(serviceRecipient="issuer",expense="ordinaryCurrent",
                restrictedIssuerAward=documented_award))]
        def candidate_result():
            return cli_json([executable], input=json.dumps(candidate), text=True)
        # One independently priced common-stock block for several parcels.
        # Missing closing facts preserve the original result; neither the number
        # of parcels nor offsetting gains and losses creates an implementation gap.
        single_parcel = documented_award["priceProperties"]
        exchange_facts = documented_award["priceExchange"]
        documented_award["priceProperties"] = [
            price_asset(700, 300), dict(price_asset(300, 100), asset=23)]
        documented_award.pop("priceExchange")
        multi_missing = candidate_result()
        assert multi_missing["status"] == "pendingIndependentAward", multi_missing
        assert (multi_missing["awardReview"]["kind"], multi_missing["awardReview"]["code"]) == (
            "missing", "awardPriceExchangeEvidence"), multi_missing
        documented_award["priceExchange"] = exchange_facts
        for basis2 in (100, 101, 700, 800):  # net gain, zero, and net loss
            documented_award["priceProperties"][1]["employeeBasis"] = basis2
            total_basis = 300 + basis2
            for election in (None, False, True):
                exchange_facts["reduceStock"] = election
                result = candidate_result()
                if not outsider and total_basis > 1000 and election is None:
                    assert result["awardReview"]["code"] == "awardPriceBasisElection", result
                    assert result["originalFormation"] == multi_missing["originalFormation"], result
                    continue
                _, _, service, row = paid_rows(result)
                scale = result["amountDenominator"]
                a, b = row["priceProperties"]
                expected_inside = [700, 300] if outsider else [
                    300, basis2 - (max(total_basis - 1000, 0) if not election else 0)]
                assert [p["issuerReceiptBasis"] for p in (a,b)] == [n*scale for n in expected_inside], result
                assert [p["employeeRecognizedGain"] for p in (a,b)] == [
                    (400 if outsider else 0)*scale, (max(300-basis2,0) if outsider else 0)*scale]
                assert [p["issuerDistributionGain"] for p in (a,b)] == [
                    max(700-expected_inside[0],0)*scale, max(300-expected_inside[1],0)*scale]
                assert sum(p["founderReceiptBasis"] for p in (a,b)) == 1000*scale
                stock = 1000 if outsider else min(total_basis,1000) if election else total_basis
                assert service["providerStockBasis"] == (5000+stock)*scale
                assert row["employee"]["closingIncome"] == 5000*scale
                assert row["priceSection351"] is (not outsider)
                assert [p["stockBasis"] for p in row["propertySharePortions"]] == (
                    [] if outsider else [stock*7*scale//10, stock*3*scale//10])
        # Only the net loss is allocated, proportionally to both impaired
        # parcels, and fractional results refine the common monetary unit.
        parts = [dict(price_asset(400,100),tackable=True,holdingPeriodStartsAfter=20230101),
                 dict(price_asset(300,500),asset=23,tackable=False),
                 dict(price_asset(300,800),asset=24,tackable=True,holdingPeriodStartsAfter=20240101)]
        for order in (parts, list(reversed(parts))):
            documented_award["priceProperties"] = order
            for election in (False, True):
                exchange_facts["reduceStock"] = election
                result = candidate_result()
                _, _, service, row = paid_rows(result)
                scale = result["amountDenominator"]
                items = {p["asset"]:p for p in row["priceProperties"]}
                assert scale == (7 if not outsider and not election else 1), result
                expected_inside = [400,300,300] if outsider else [100,500,800] if election else [100*7,2700,3600]
                if outsider or election:
                    expected_inside = [n*scale for n in expected_inside]
                assert [items[k]["issuerReceiptBasis"] for k in (17,23,24)] == expected_inside, result
                assert sum(items[k]["employeeRecognizedGain"] for k in items) == (300 if outsider else 0)*scale
                assert sum(items[k]["employeeLossAfter267"] for k in items) == 0
                assert service["providerStockBasis"] == (6000 if outsider or election else 6400)*scale
                assert row["priceHoldingPeriodReview"] is None
                assert row["propertySharesHoldingPeriodRunsAfter"] is None
                if not outsider:
                    portions = {p["asset"]:p for p in row["propertySharePortions"]}
                    assert [portions[k]["holdingPeriodRunsAfter"] for k in (17,23,24)] == [
                        20230101,candidate["date"],20240101]
                    assert sum(p["stockBasis"] for p in portions.values()) == (1000 if election else 1400)*scale
        exchange_facts.pop("reduceStock")
        documented_award["priceProperties"] = parts
        exchange_facts["reduceStock"] = False
        portfolio = exchange_facts["portfolioBeforePayment"]
        for operating in (249, 250):
            # All three price parcels count: each individually is below the
            # threshold, but their combined value crosses it at 249.
            portfolio["operatingAssetsValue"] = operating
            result = candidate_result()
            if not outsider and operating == 249:
                assert result["awardReview"]["code"] == "awardPriceCompanionScope", result
                assert result["originalFormation"] == multi_missing["originalFormation"], result
            else:
                assert paid_rows(result)[3]["priceSection351"] is (not outsider)
        portfolio["operatingAssetsValue"] = 10000
        for event in (vest, {"sale": dict(date=20260630, proceeds=5900)}):
            documented_award["firstEvent"] = event
            result = candidate_result()
            _, _, service, row = paid_rows(result)
            scale = result["amountDenominator"]
            basis = 6000 if outsider else 6400
            assert service["providerStockBasis"] == basis*scale
            if event == vest:
                assert row["employee"]["remainingBasisAfterEvent"] == basis*scale
            else:
                assert row["employee"]["dispositionRealization"] == (5900-basis)*scale
        documented_award.pop("firstEvent")
        exchange_facts.pop("reduceStock")
        # Reject invalid facts anywhere in the list, not only at its head.
        parts[-1]["separateTaxableDisposition"] = not outsider
        assert candidate_result()["code"] == "awardPriceShareEvidence"
        parts[-1].pop("separateTaxableDisposition")
        for bad, code in (
                (dict(parts[-1], asset=17), "restrictedFounderTrace"),
                (dict(parts[-1], marketValue=0), "awardPriceShareEvidence"),
                (dict(parts[-1], asset=candidate["parties"][0]["lots"][0]["id"]), "awardPriceShareEvidence"),
                (dict(parts[-1], holdingPeriodStartsAfter=20250701), "restrictedFounderTrace")):
            documented_award["priceProperties"] = parts[:-1] + [bad]
            assert candidate_result()["code"] == code
        documented_award["priceProperties"] = []
        documented_award.pop("payerCashFacts")
        assert candidate_result()["code"] == "awardPriceShareEvidence"
        documented_award["payerCashFacts"] = cash_facts
        documented_award["priceProperties"] = single_parcel

        # The separate taxable finding cannot override independently established
        # control, and a negative finding cannot manufacture nonrecognition.
        documented_award["priceProperties"][0]["separateTaxableDisposition"] = not outsider
        contradiction = candidate_result()
        assert (contradiction["kind"], contradiction["code"]) == ("invalid", "awardPriceShareEvidence"), contradiction
        documented_award["priceProperties"][0]["separateTaxableDisposition"] = outsider
        confirmed = candidate_result()
        assert paid_rows(confirmed)[3]["priceSection351"] is (not outsider)
        documented_award["priceProperties"][0].pop("separateTaxableDisposition")
        outcome = candidate_result()
        father, son, payment, award = paid_rows(outcome)
        unit = outcome["amountDenominator"]
        parcel, = award["priceProperties"]
        assert award["priceSection351"] is (not outsider), outcome
        assert parcel["employeeRecognizedGain"]==(700 if outsider else 0)*unit, outcome
        employee_property_gains.append(parcel["employeeRecognizedGain"] // unit)
        assert parcel["issuerReceiptBasis"]==(1000 if outsider else 300)*unit, outcome
        assert parcel["issuerDistributionGain"]==(0 if outsider else 700)*unit, outcome
        assert parcel["founderReceiptBasis"]==1000*unit, outcome
        assert award["payerDistribution"]["dividend"]==1000*unit, outcome
        assert payment["compensationIncome"]==5000*unit, outcome
        assert payment["providerStockBasis"]==(6000 if outsider else 5300)*unit, outcome
        assert all(row["lots"][0]["recognized"]==0 for row in (father,son)), outcome
        assert bool(award["priceHoldingPeriodReview"]) is (not outsider), outcome
        acquirer = dict(name="Issuer",taxId="X",ownReturn=2)
        listed_owners = [dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1)]
        filing = dict(acquirer=acquirer,transferors=listed_owners,
            classes=[dict(stockClass=0,valuePerShare=100,venue="neither")],
            rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
        separate = dict(filing,transferors=[listed_owners[1]])
        candidate["reporting"] = dict(filing,awardProperty=separate)
        reporting = candidate_result()["reporting"]
        assert reporting["corporationStatement"]["property"]["other"]==dict(
            marketValue=10000,adjustedBasis=5500), reporting
        if outsider:
            assert reporting.get("awardPropertyReview") is None, reporting
        else:
            assert reporting["awardPropertyReview"] is None, reporting
            second = reporting["awardProperty"]
            child, = second["transferorStatements"]
            assert child["subject"]["name"]=="1" and child["transferDates"]==[candidate["date"]], second
            assert child["property"]["other"]==dict(marketValue=1000,adjustedBasis=300),second
            assert second["corporationStatement"]["property"]==child["property"],second
            subscription_parcel = dict(gold, id=25, value=500, basis=250)
            subscription = dict(sub, closing=20251215, parcel=subscription_parcel,
                stock=dict(stockClass=0,shares=1,value=500),
                holdings=[dict(h, shares=h["shares"] + (h["owner"] == 1))
                          for h in candidate["holdings"]])
            candidate["awardPropertySubscription"] = subscription
            subscription_records = dict(separate, acquirer=dict(acquirer,ownReturn=12),
                classes=[dict(stockClass=0,valuePerShare=500,venue="neither")])
            candidate["reporting"] = dict(filing, awardProperty=subscription_records,
                                         awardPriceProperty=separate)
            both = candidate_result()["reporting"]
            assert both["corporationStatement"] == reporting["corporationStatement"], both
            assert both["awardPriceProperty"] == second and both["awardPricePropertyReview"] is None, both
            later_company = both["awardProperty"]["corporationStatement"]
            assert later_company["transferDates"] == [subscription["closing"]], both
            assert later_company["attachToReturns"] == [12], both
            assert later_company["property"]["other"] == dict(marketValue=500,adjustedBasis=250), both
            candidate["reporting"] = dict(filing, awardProperty=subscription_records)
            missing_price = candidate_result()["reporting"]
            assert missing_price["awardProperty"] == both["awardProperty"], missing_price
            assert missing_price["awardPricePropertyReview"]["code"] == "awardPropertyFiling", missing_price
            candidate["reporting"] = dict(filing, awardPriceProperty=separate)
            missing_subscription = candidate_result()["reporting"]
            assert missing_subscription["awardPriceProperty"] == second, missing_subscription
            assert missing_subscription["awardPropertyReview"]["code"] == "awardPropertyFiling", missing_subscription
            candidate.pop("awardPropertySubscription")
            candidate["reporting"] = dict(filing,awardProperty=separate)
            # A net loss categorizes only the impaired parcels; when gains
            # offset the losses, every parcel is in the ordinary category.
            for basis2 in (700, 800):
                documented_award["priceProperties"] = [
                    price_asset(700,300), dict(price_asset(300,basis2), asset=23)]
                documented_award["priceExchange"]["reduceStock"] = False
                multi_return = candidate_result()["reporting"]["awardProperty"]
                multi_child, = multi_return["transferorStatements"]
                categories = multi_child["property"]
                assert categories["other"] == (dict(marketValue=1000,adjustedBasis=1000)
                    if basis2 == 700 else dict(marketValue=700,adjustedBasis=300)), multi_return
                assert categories["lossDuplication"] == (dict(marketValue=0,adjustedBasis=0)
                    if basis2 == 700 else dict(marketValue=300,adjustedBasis=800)), multi_return
                assert multi_return["corporationStatement"]["property"] == categories
            documented_award["priceExchange"].pop("reduceStock")
            unresolved_election = candidate_result()
            assert unresolved_election["awardReview"]["code"] == "awardPriceBasisElection", unresolved_election
            assert unresolved_election["reporting"]["awardProperty"] == multi_return, unresolved_election
            assert unresolved_election["reporting"]["awardPropertyReview"] is None, unresolved_election
            documented_award["priceProperties"] = single_parcel
            for incomplete, code in (
                    (filing,"awardPropertyFiling"),
                    (dict(filing,awardProperty=dict(separate,acquirer=dict(acquirer,taxId="OTHER"))),"reportIdentity"),
                    (dict(filing,awardProperty=dict(separate,classes=separate["classes"]*2)),"reportClasses")):
                candidate["reporting"] = incomplete
                bad = candidate_result()["reporting"]
                assert bad["actualReview"] is None and bad["corporationStatement"]==reporting["corporationStatement"],bad
                assert bad["awardPropertyReview"]["code"]==code,bad
            candidate["reporting"] = dict(filing,classes=filing["classes"]*2,awardProperty=separate)
            bad_first = candidate_result()["reporting"]
            assert bad_first["actualReview"]["code"]=="reportClasses" and bad_first["awardProperty"]==second,bad_first
        candidate.pop("reporting")

        documented_award["priceExchange"]["propertyShares"]=11
        assert candidate_result()["code"]=="awardPriceShareEvidence"
        documented_award["priceExchange"]["propertyShares"]=10
        documented_award["priceProperties"][0]["separateTaxableDisposition"] = not outsider
        assert candidate_result()["code"]=="awardPriceShareEvidence"
        documented_award["priceProperties"][0]["separateTaxableDisposition"] = None
        documented_award["validElection"] = False
        assert candidate_result()["code"]=="awardPriceShareEvidence"
        for malformed in (
            candidate["holdings"] + [candidate["holdings"][0]],
            [dict(candidate["holdings"][0],shares=0)] + candidate["holdings"][1:],
            [dict(candidate["holdings"][0],votesPerShare=0)] + candidate["holdings"][1:],
        ):
            documented_award["priceExchange"]["postAwardTaxHoldings"] = malformed
            assert candidate_result()["code"]=="awardPriceShareEvidence"
        documented_award["priceExchange"]["postAwardTaxHoldings"] = [
            dict(h, shares=h["shares"] - 60) if h["owner"] == 1 else h
            for h in candidate["holdings"]]
        assert candidate_result()["awardReview"]["code"] == "awardPriceCompanionScope"
        documented_award["priceExchange"]["postAwardTaxHoldings"] = None
        no_election = candidate_result()
        assert no_election["status"]=="pendingIndependentAward", no_election
        assert no_election["awardReview"]["code"]=="awardPriceTaxOwnership", no_election
        assert [r["lots"] for r in no_election["originalFormation"]["postings"]]==[
            r["lots"] for r in (father,son)], no_election
        documented_award["validElection"] = True
        documented_award["priceExchange"]["postAwardTaxHoldings"] = list(reversed(candidate["holdings"]))
        if not outsider:
            for basis in (300, 1000):
                documented_award["priceProperties"][0]["employeeBasis"] = basis
                for elect in (False, True):
                    documented_award["priceExchange"]["reduceStock"] = elect
                    result = candidate_result()
                    _, _, service, row = paid_rows(result)
                    scale = result["amountDenominator"]
                    item, = row["priceProperties"]
                    assert row["priceSection351"] is True
                    assert row["employee"]["closingBasis"] == service["providerStockBasis"] == (5000 + basis) * scale
                    assert item["issuerReceiptBasis"] == basis * scale
                    assert item["employeeRecognizedGain"] == 0
                    assert item["issuerDistributionGain"] == (1000 - basis) * scale
            documented_award["priceExchange"].pop("reduceStock")
        documented_award["priceProperties"][0]["employeeBasis"] = 1100
        documented_award["priceProperties"][0]["holdingPeriodStartsAfter"] = 20230101
        if not outsider:
            missing_election = candidate_result()
            assert missing_election["awardReview"]["code"] == "awardPriceBasisElection"
            assert missing_election["originalFormation"] == no_election["originalFormation"]
            # Check §1223(1) holding-period eligibility: unresolved, ineligible, and eligible.
            documented_award["priceExchange"]["reduceStock"] = False
            unresolved_hp = paid_rows(candidate_result())[3]
            assert unresolved_hp["propertySharesHoldingPeriodRunsAfter"] is None
            assert unresolved_hp["serviceSharesHoldingPeriodRunsAfter"] == candidate["date"]
            assert unresolved_hp["priceHoldingPeriodReview"]["code"] == "awardPropertyStockHoldingPeriod"
            for start_opt in (20230101, None):
                if start_opt is None:
                    documented_award["priceProperties"][0].pop("holdingPeriodStartsAfter")
                else:
                    documented_award["priceProperties"][0]["holdingPeriodStartsAfter"] = start_opt
                documented_award["priceProperties"][0]["tackable"] = False
                non_tackable = paid_rows(candidate_result())[3]
                assert non_tackable["propertySharesHoldingPeriodRunsAfter"] == candidate["date"]
                assert non_tackable["serviceSharesHoldingPeriodRunsAfter"] == candidate["date"]
                assert non_tackable["priceHoldingPeriodReview"] is None
            documented_award["priceProperties"][0]["tackable"] = True
            missing_date = paid_rows(candidate_result())[3]
            assert missing_date["priceSection351"] is True
            assert missing_date["propertySharesHoldingPeriodRunsAfter"] is None
            assert missing_date["serviceSharesHoldingPeriodRunsAfter"] == candidate["date"]
            assert missing_date["priceHoldingPeriodReview"]["code"] == "awardPropertyStockHoldingPeriod"
            documented_award["priceProperties"][0]["holdingPeriodStartsAfter"] = 20230101
            documented_award["priceExchange"].pop("reduceStock")
        documented_award["priceProperties"][0]["tackable"] = True
        for reduce_stock in (False, True):
            documented_award["priceExchange"]["reduceStock"] = reduce_stock
            stock_basis = 6000 if outsider or reduce_stock else 6100
            inside = 1100 if reduce_stock and not outsider else 1000
            for event in (None, vest, {"sale": dict(date=20260630, proceeds=5900)}):
                documented_award["firstEvent"] = event
                impaired = candidate_result()
                f, s, service, row = paid_rows(impaired)
                scale = impaired["amountDenominator"]
                assert [r["lots"] for r in (f,s)] == [r["lots"] for r in (father,son)]
                item, = row["priceProperties"]
                assert item["issuerReceiptBasis"] == inside * scale and item["issuerDistributionGain"] == 0
                assert service["providerStockBasis"] == stock_basis * scale
                assert item["employeeLossAfter267"] == 0
                assert row["propertySharesHoldingPeriodRunsAfter"] == (None if outsider else 20230101)
                assert row["serviceSharesHoldingPeriodRunsAfter"] == (None if outsider else candidate["date"])
                assert row["priceHoldingPeriodReview"] is None
                employee = row["employee"]
                assert employee["closingIncome"] == service["compensationIncome"] == 5000 * scale
                assert employee["closingBasis"] == service["providerStockBasis"]
                if event:
                    assert employee["eventCompensation"] == 0
                if event == vest:
                    assert employee["remainingBasisAfterEvent"] == stock_basis * scale
                elif event:
                    assert employee["remainingBasisAfterEvent"] == 0
                    assert employee["dispositionRealization"] == (5900 - stock_basis) * scale
        documented_award["priceExchange"].pop("reduceStock")
        if outsider:
            documented_award["priceLossDisallowed267"] = False
            rejected = candidate_result()
            assert (rejected["kind"], rejected["code"]) == ("invalid", "awardPriceRelatedLoss"), rejected
            documented_award["priceLossDisallowed267"] = True
            assert paid_rows(candidate_result())[3]["priceProperties"][0]["employeeLossAfter267"] == 0

            # Distinct unrelated co-founders (owners 20 and 21, no §267(c)(2)/(4)
            # family attribution) test the exact 50% by value boundary.
            unrelated_half = deepcopy(candidate)
            unrelated_half["holdings"].pop()
            for owner_id, party, holding in zip((20, 21), unrelated_half["parties"], unrelated_half["holdings"]):
                party["id"] = owner_id
                party["stockValue"] = 5000
                party["issuedClasses"][0].update(shares=50, value=5000)
                holding["owner"] = owner_id
                holding["shares"] = 50
            award_transfer, = unrelated_half["founderTransfers"]
            award_transfer.update(payer=20, recipient=21, shares=30)
            half_award = award_transfer["serviceFacts"]["restrictedIssuerAward"]
            half_award["priceExchange"]["postAwardTaxHoldings"] = deepcopy(unrelated_half["holdings"])
            for barred in (None, True, False):
                half_award["priceLossDisallowed267"] = barred
                result = cli_json([executable], input=json.dumps(unrelated_half), text=True)
                row = paid_rows(result)[3]
                assert row["priceSection351"] is False
                item, = row["priceProperties"]
                expected = None if barred is None else 0 if barred else 100 * result["amountDenominator"]
                assert item["employeeLossAfter267"] == expected

            # Unrelated co-founder 21 owns 50 of 51 shares, yet each owner holds $5,000.
            award_transfer["stockClass"] = 0
            unrelated_half["holdings"][0].update(stockClass=1, shares=1, votesPerShare=50)
            unrelated_half["parties"][0]["issuedClasses"] = [
                dict(stockClass=1, shares=1, value=5000)]
            half_award["priceExchange"]["postAwardTaxHoldings"] = deepcopy(unrelated_half["holdings"])
            result = cli_json([executable], input=json.dumps(unrelated_half), text=True)
            assert "postings" in result, result
            item, = paid_rows(result)[3]["priceProperties"]
            assert item["employeeLossAfter267"] == 100 * result["amountDenominator"]
            documented_award.pop("priceLossDisallowed267")
        documented_award["firstEvent"] = {"forfeiture": dict(date=20260630)}
        if not outsider:
            for election, stock_basis, inside_basis in ((False,6100,1000),(True,6000,1100)):
                documented_award["priceExchange"]["reduceStock"] = election
                for refund in (0,200):
                    documented_award["forfeiturePriceRefund"] = refund
                    posted = candidate_result()
                    assert "postings" in posted,posted
                    f, s, service, event = paid_rows(posted)
                    assert event["priceSection351"] is True,posted
                    assert event["employee"]["closingBasis"] == stock_basis*unit,event
                    assert service["compensationIncome"] == 5000*unit,service
                    assert event["priceProperties"][0]["issuerReceiptBasis"] == inside_basis*unit,event
                    assert event["employee"]["dispositionRealization"] is None,event
                    assert event["forfeitureBasisReview"]["code"] == "awardPriceForfeitureDestination",event
                    assert event["serviceShareForfeiture"] == dict(
                        shares=50,amountPaid=0,refund=0,recognizedLoss=0,saleOrExchange=True),event
                    assert event["propertyShareForfeitureRefund"] == refund*unit,event
                for recipient_is_founder in (False,True):
                    documented_award["forfeitedToPayingFounder"] = recipient_is_founder
                    event = paid_rows(candidate_result())[3]
                    assert event["serviceShareForfeiture"]["recognizedLoss"] == 0,event
                    assert event["forfeitureBasisReview"]["code"] == "awardPriceCompanionScope",event
                    assert event["payerBasisInForfeitedStock"] is None,event
                assert event["payerForfeitureIncome"] == 3000*unit and event["issuerForfeitureIncome"] == 5000*unit,event
                documented_award.pop("forfeiturePriceRefund")
                unstated = paid_rows(candidate_result())[3]
                assert unstated["propertyShareForfeitureRefund"] is None,unstated
                assert unstated["serviceShareForfeiture"]["refund"] == 0,unstated
                assert unstated["payerForfeitureIncome"] == event["payerForfeitureIncome"],unstated
                assert unstated["issuerForfeitureIncome"] == event["issuerForfeitureIncome"],unstated
                assert unstated["payerBasisInForfeitedStock"] is None,unstated
                assert unstated["forfeitureBasisReview"]["code"] == "awardPriceForfeitureRefund",unstated
                documented_award.pop("forfeitedToPayingFounder")
            documented_award["priceExchange"].pop("reduceStock")
        else:
            assert paid_rows(candidate_result())[3]["employee"]["dispositionRealization"] == -1000 * unit
        documented_award.pop("firstEvent")
        documented_award["priceProperties"][0].pop("holdingPeriodStartsAfter")
        documented_award["priceProperties"][0].pop("tackable")
        documented_award["priceProperties"][0]["employeeBasis"] = 300
        documented_award["priceExchange"]["postAwardTaxHoldings"] = None
        absent_register = candidate_result()
        assert absent_register["awardReview"]["code"]=="awardPriceTaxOwnership", absent_register
        assert absent_register["originalFormation"]==no_election["originalFormation"], absent_register
        documented_award["priceExchange"]["postAwardTaxHoldings"] = candidate["holdings"]
        if not outsider:
            # Change the award by one share while keeping the original issue at 80/20.
            below = deepcopy(candidate)
            award_transfer, = below["founderTransfers"]
            award_transfer["shares"] = 59
            for party, holding, count in zip(below["parties"], below["holdings"], (21,79)):
                party["stockValue"] = count * 100
                party["issuedClasses"][0].update(shares=count, value=count * 100)
                holding["shares"] = count
            award_transfer["serviceFacts"]["restrictedIssuerAward"]["priceExchange"]["postAwardTaxHoldings"] = below["holdings"]
            result = cli_json([executable], input=json.dumps(below), text=True)
            _, _, service79, award79 = paid_rows(result)
            assert award79["priceSection351"] is False
            assert award79["priceProperties"][0]["employeeRecognizedGain"] == 700 * result["amountDenominator"]
            assert service79["compensationIncome"] == 4900 * result["amountDenominator"]
        documented_award["priceExchange"]["portfolioBeforePayment"] = None
        absent_portfolio = candidate_result()
        if outsider:
            assert paid_rows(absent_portfolio)[3]["priceSection351"] is False, absent_portfolio
            assert paid_rows(absent_portfolio)[3]["priceProperties"][0]["employeeRecognizedGain"] == 700 * absent_portfolio["amountDenominator"]
        else:
            assert absent_portfolio["awardReview"]["code"] == "awardPriceClosingPortfolio", absent_portfolio
            assert absent_portfolio["originalFormation"] == no_election["originalFormation"], absent_portfolio
        # With both inputs absent, establish tax ownership before asking for a
        # potentially irrelevant portfolio. Reject an inconsistent register even
        # when no portfolio was supplied.
        documented_award["priceExchange"]["postAwardTaxHoldings"] = None
        assert candidate_result()["awardReview"]["code"] == "awardPriceTaxOwnership"
        documented_award["priceExchange"]["postAwardTaxHoldings"] = candidate["holdings"][:-1]
        wrong_register = candidate_result()
        assert (wrong_register["kind"], wrong_register["code"]) == ("invalid", "awardPriceShareEvidence"), wrong_register
        documented_award["priceExchange"]["postAwardTaxHoldings"] = candidate["holdings"]
        documented_award["priceExchange"]["diversifiesInterests"] = False
        no_diversification_no_portfolio = candidate_result()
        assert paid_rows(no_diversification_no_portfolio)[3]["priceSection351"] is (not outsider)
        documented_award["priceExchange"].pop("diversifiesInterests")
        documented_award["priceExchange"]["portfolioBeforePayment"] = dict(
            closing=candidate["date"],operatingAssetsValue=100,otherAssetsValue=0)
        high_concentration = candidate_result()
        if outsider:
            assert paid_rows(high_concentration)[2:] == paid_rows(absent_portfolio)[2:]
            f, s, _, row = paid_rows(high_concentration)
            assert row["priceSection351"] is False, high_concentration
            assert row["priceProperties"][0]["employeeRecognizedGain"] == 700 * high_concentration["amountDenominator"]
            assert [r["lots"] for r in (f,s)] == [r["lots"] for r in (father,son)]
        else:
            assert high_concentration["awardReview"]["code"]=="awardPriceCompanionScope", high_concentration
            assert high_concentration["originalFormation"]==no_election["originalFormation"], high_concentration
            # The retained portfolio crosses 80% even if the payment counts
            # entirely as a noninvestment asset at closing.
            price = documented_award["priceExchange"]
            price["portfolioBeforePayment"]["otherAssetsValue"] = 5000
            price["retainedInvestmentAssetsValue"] = 5001
            price["diversifiesInterests"] = True
            assert candidate_result()["code"] == "awardPriceShareEvidence"
            price["retainedInvestmentAssetsValue"] = 5000
            price_exception = candidate_result()
            row = paid_rows(price_exception)[3]
            assert row["priceSection351"] is False
            assert row["priceProperties"][0]["employeeRecognizedGain"] == 700*price_exception["amountDenominator"]
            price.pop("retainedInvestmentAssetsValue")
            price.pop("diversifiesInterests")
            price["portfolioBeforePayment"]["otherAssetsValue"] = 0
        # Concentration alone is insufficient when diversification is affirmatively excluded.
        documented_award["priceExchange"]["diversifiesInterests"] = False
        no_diversification = candidate_result()
        assert paid_rows(no_diversification)[2:] == paid_rows(no_diversification_no_portfolio)[2:]
        f, s, _, row = paid_rows(no_diversification)
        assert row["priceSection351"] is (not outsider)
        assert [r["lots"] for r in (f,s)] == [r["lots"] for r in (father,son)]
        documented_award["priceExchange"].pop("diversifiesInterests")
        documented_award["priceExchange"]["portfolioBeforePayment"]["closing"] = 20250101
        assert candidate_result()["code"]=="awardPriceShareEvidence"
        documented_award["priceExchange"]["portfolioBeforePayment"]["closing"] = candidate["date"]
        documented_award["priceExchange"]["independentClosingAfterFounderIssuance"] = False
        # The original closing transfers $10,000 of retained operating
        # property. Count the entire $1,000 price and prepayment other
        # assets as potentially qualifying investments.
        linked = candidate_result()
        assert linked["status"] == "qualified",linked
        f, s, serv, paid = paid_rows(linked)
        assert paid["priceSection351"] is True,linked
        units = linked["amountDenominator"]
        assert [p["lots"][0]["corporateBasis"] for p in (f,s)] == [4000*units,1500*units],linked
        assert serv["compensationIncome"] == 5000*units,serv
        assert paid["priceProperties"][0]["issuerDistributionGain"] == 700*units,paid
        linked_price = documented_award["priceExchange"]
        portfolio = linked_price["portfolioBeforePayment"]
        for other in (39000,39001):
            portfolio["otherAssetsValue"] = other
            outcome = candidate_result()
            if other == 39000:
                assert paid_rows(outcome)[3]["priceSection351"] is True,outcome
            else:
                assert (outcome["kind"],outcome["code"]) == ("gap","awardPriceLinkedClosing"),outcome
        portfolio["otherAssetsValue"] = 0
        # A recorded future portfolio or look-through can undo the closing
        # bound, and no other-assets ceiling can be inferred without a ledger.
        planned = dict(ricOrReit=False,assets=[dict(exposure={"security":{"issuer":91,"issue":1}},value=50000)])
        for evidence in (dict(laterDiversification=True),dict(ricOrReit=True),dict(plannedCompany=planned)):
            prior_investment = candidate["investment"]
            candidate["investment"] = dict(prior_investment,**evidence)
            pending = candidate_result()
            assert pending["code"] == "awardPriceLinkedClosing",pending
            candidate["investment"] = prior_investment
        candidate["postLookThrough"] = [dict(owner=0,exposure={"security":{"issuer":91,"issue":1}},value=50000)]
        pending = candidate_result()
        assert pending["code"] == "awardPriceLinkedClosing",pending
        candidate.pop("postLookThrough")
        original_lot = candidate["parties"][0]["lots"][0]
        operating_exposure = original_lot["exposure"]
        original_lot["exposure"] = "unknownInvestment"
        pending = candidate_result()
        assert pending["code"] == "awardPriceLinkedClosing",pending
        original_lot["exposure"] = operating_exposure
        del linked_price["portfolioBeforePayment"]
        pending = candidate_result()
        assert pending["code"] == "awardPriceLinkedClosing",pending
        linked_price["portfolioBeforePayment"] = portfolio


    # Two independently documented closings occur on the same day. The
    # first register has eighty shareholder votes and the second has ninety.
    successive = deepcopy(original_issuance)
    def award_holdings(employee_shares):
        return [dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
                for i,n in enumerate((100-employee_shares,employee_shares))]
    successive["holdings"] = award_holdings(90)
    for row, holding in zip(successive["parties"],successive["holdings"]):
        shares = holding["shares"]
        row.update(stockValue=100*shares,issuedClasses=[dict(stockClass=0,shares=shares,value=100*shares)])
    def independent_award(shares, price_shares, asset, basis, employee_shares):
        amount = 100*price_shares
        award = dict(validElection=True,priceProperties=[dict(price_asset(amount,basis),asset=asset)],
                     providerYearEndMonth=12,issuerYearEndMonth=12,payerCashFacts=dict(cash_facts,availableEP=amount),
                     priceExchange=dict(propertyShares=price_shares,independentClosingAfterFounderIssuance=True,
                         domesticOperatingIssuer=True,noBindingStockDisposition=True,
                         postAwardTaxHoldings=award_holdings(employee_shares),diversifiesInterests=False))
        return dict(transfer,shares=shares,purpose="compensation",
                    serviceFacts=dict(serviceRecipient="issuer",expense="ordinaryCurrent",restrictedIssuerAward=award))
    successive["founderTransfers"] = [
        independent_award(60,10,17,300,80),independent_award(10,2,23,70,90)]
    award_company = dict(name="Issuer",taxId="X",ownReturn=2)
    awards_base = dict(acquirer=award_company,transferors=[
         dict(owner=i,taxpayer=dict(name=str(i),taxId=str(i),ownReturn=i)) for i in (0,1)],
         classes=[dict(stockClass=0,valuePerShare=100,venue="neither")],
         rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    issue_records = [dict(transferIndex=i,records=dict(awards_base,acquirer=dict(award_company,ownReturn=20+i),
        transferors=[dict(owner=1,taxpayer=dict(name="1",taxId="1",ownReturn=30+i))],
        rulings=[dict(controlNumber=f"award-{i}",date=successive["date"])])) for i in (0,1)]
    def award_series(data, records):
        return cli_json([executable],input=json.dumps(dict(data,reporting=records)),text=True)
    expected_statements = None
    for records in (issue_records,issue_records[::-1]):
        combined = award_series(successive,dict(awards_base,awardPriceClosings=records))
        assert combined["status"] == "qualified", combined
        father,son = combined["postings"]
        assert [p["restrictedAward"]["priceSection351"] for p in father["founderServices"]] == [True,True], combined
        report = combined["reporting"]
        assert "awardProperty" not in report and "awardPriceProperty" not in report, report
        assert report["corporationStatement"]["property"]["other"] == dict(marketValue=10000,adjustedBasis=5500), report
        rows = report["awardPriceClosings"]
        assert [row["transferIndex"] for row in rows] == [0,1], rows
        assert all(row["issue"] is None for row in rows), rows
        for i, amount in enumerate((dict(marketValue=1000,adjustedBasis=300),dict(marketValue=200,adjustedBasis=70))):
            statements = rows[i]["statements"]
            corp = statements["corporationStatement"]
            owner, = statements["transferorStatements"]
            assert owner["attachToReturns"] == [30+i] and corp["attachToReturns"] == [20+i], statements
            assert owner["transferDates"] == corp["transferDates"] == [successive["date"]], statements
            assert owner["rulings"] == corp["rulings"] == issue_records[i]["records"]["rulings"], statements
            assert owner["property"]["other"] == corp["property"]["other"] == amount, statements
        if expected_statements is not None:
            assert report == expected_statements, report
        expected_statements = report
    incomplete = award_series(successive,dict(awards_base,awardPriceClosings=issue_records[1:]))["reporting"]
    assert incomplete["corporationStatement"] == expected_statements["corporationStatement"], incomplete
    assert incomplete["awardPriceClosings"][1] == expected_statements["awardPriceClosings"][1], incomplete
    assert incomplete["awardPriceClosings"][0]["issue"]["code"] == "awardPropertyFiling", incomplete
    legacy = award_series(successive,dict(awards_base,awardProperty=issue_records[0]["records"]))["reporting"]
    assert legacy["corporationStatement"] == expected_statements["corporationStatement"], legacy
    assert all(row["issue"]["code"] == "awardPropertyFiling" and row["statements"] is None
               for row in legacy["awardPriceClosings"]), legacy
    bad_identity = deepcopy(issue_records)
    bad_identity[1]["records"]["acquirer"]["taxId"] = "Other"
    identity = award_series(successive,dict(awards_base,awardPriceClosings=bad_identity))["reporting"]
    assert identity["awardPriceClosings"][0] == expected_statements["awardPriceClosings"][0], identity
    assert identity["awardPriceClosings"][1]["issue"]["code"] == "reportIdentity", identity
    for records in (issue_records*2,[dict(issue_records[0],transferIndex=2)]):
        invalid = award_series(successive,dict(awards_base,awardPriceClosings=records))["reporting"]
        assert invalid["code"] == "orphanAwardFiling", invalid
    wrong_ledger = deepcopy(successive)
    price = wrong_ledger["founderTransfers"][0]["serviceFacts"]["restrictedIssuerAward"]["priceExchange"]
    price["postAwardTaxHoldings"] = wrong_ledger["holdings"]
    invalid = award_series(wrong_ledger,dict(awards_base,awardPriceClosings=issue_records))
    assert invalid["code"] == "awardPriceShareEvidence", invalid
    for index in (0,1):
        pending_case = deepcopy(successive)
        award = pending_case["founderTransfers"][index]["serviceFacts"]["restrictedIssuerAward"]
        award["priceExchange"].pop("postAwardTaxHoldings")
        pending = award_series(pending_case,dict(awards_base,awardPriceClosings=issue_records))
        assert pending["status"] == "pendingIndependentAward" and pending["awardIndex"] == index, pending
        traces = pending["originalFormation"]["founderTransfers"]
        for trace in traces:
            echoed = trace["serviceFacts"]["restrictedIssuerAward"]["priceExchange"]
            assert not (set(echoed) & {"closing","closingShareValue","sameShareValueAsOriginal"}), echoed
        rows = pending["reporting"]["awardPriceClosings"]
        assert rows[index]["issue"]["code"] == "awardPriceTaxOwnership", rows
        assert rows[1-index] == expected_statements["awardPriceClosings"][1-index], rows

    basis_case = deepcopy(successive)
    award = basis_case["founderTransfers"][0]["serviceFacts"]["restrictedIssuerAward"]
    award["priceProperties"][0]["employeeBasis"] = 1200
    with_election_open = award_series(basis_case,dict(awards_base,awardPriceClosings=issue_records))
    assert with_election_open["awardReview"]["code"] == "awardPriceBasisElection", with_election_open
    basis_rows = with_election_open["reporting"]["awardPriceClosings"]
    assert basis_rows[1] == expected_statements["awardPriceClosings"][1], basis_rows
    assert basis_rows[0]["issue"] is None, basis_rows
    assert basis_rows[0]["statements"]["corporationStatement"]["property"]["lossDuplication"] == dict(
        marketValue=1000,adjustedBasis=1200), basis_rows
    dated = deepcopy(successive)
    dated_records = deepcopy(issue_records)
    closing_dates = [20251231,20260101]
    for index, day in enumerate(closing_dates):
        award = dated["founderTransfers"][index]["serviceFacts"]["restrictedIssuerAward"]
        award["priceExchange"]["closing"] = day
        award["priceExchange"]["portfolioBeforePayment"] = dict(
            closing=day,operatingAssetsValue=10000,otherAssetsValue=0)
        dated_records[index]["records"]["rulings"][0]["date"] = day
        if index == 0:
            award["priceExchange"]["sameShareValueAsOriginal"] = True
            award["priceProperties"][0].update(tackable=True,holdingPeriodStartsAfter=20200101)
        else:
            award["priceExchange"]["closingShareValue"] = 125
            award["priceProperties"][0].update(marketValue=250,tackable=False)
            award["payerCashFacts"]["availableEP"] = 250
            dated_records[index]["records"]["classes"][0]["valuePerShare"] = 125
    dated_result = award_series(dated,dict(awards_base,awardPriceClosings=dated_records))
    assert dated_result["status"] == "qualified", dated_result
    dated_father = dated_result["postings"][0]
    assert dated_father["lots"] == father["lots"]
    assert dated_father["aggregateStockBasis"] == father["aggregateStockBasis"]
    report = dated_result["reporting"]
    assert report["corporationStatement"] == expected_statements["corporationStatement"], report
    assert [row["closingDate"] for row in report["awardPriceClosings"]] == closing_dates, report
    for index, (day, row) in enumerate(zip(closing_dates, report["awardPriceClosings"])):
        statements = row["statements"]
        company = statements["corporationStatement"]
        employee, = statements["transferorStatements"]
        assert company["transferDates"] == employee["transferDates"] == [day], row
        assert company["attachToReturns"] == [20+index] and employee["attachToReturns"] == [30+index], row
        award = dated_father["founderServices"][index]["restrictedAward"]
        assert award["inclusionDate"] == award["serviceSharesHoldingPeriodRunsAfter"] == day, award
        assert award["priceProperties"][0]["founderAcquired"] == day, award
        assert award["propertySharesHoldingPeriodRunsAfter"] == [20200101,20260101][index], award
        fiscal_year_end = day//10000*100+12
        assert award["providerTaxYearEnd"] == award["issuerDeductionTaxYearEnd"] == fiscal_year_end, award
        assert award["employee"]["closingIncome"] == [5000,1000][index], award
        assert company["property"]["other"]["marketValue"] == [1000,250][index], company
    observed_input_pairs["datedAwardClosingValue"] = [
        father["founderServices"][1]["restrictedAward"]["employee"]["closingIncome"],
        dated_father["founderServices"][1]["restrictedAward"]["employee"]["closingIncome"]]
    for index, evidence in ((0,"sameShareValueAsOriginal"),(1,"closingShareValue")):
        no_value = deepcopy(dated)
        price = no_value["founderTransfers"][index]["serviceFacts"]["restrictedIssuerAward"]["priceExchange"]
        price.pop(evidence)
        pending_value = award_series(no_value,dict(awards_base,awardPriceClosings=dated_records))
        assert pending_value["awardReview"]["code"] == "awardPriceClosingValue", pending_value
        rows = pending_value["reporting"]["awardPriceClosings"]
        assert rows[index]["issue"]["code"] == "awardPriceClosingValue", rows
        assert rows[1-index] == report["awardPriceClosings"][1-index], rows
        assert pending_value["reporting"]["corporationStatement"] == report["corporationStatement"], pending_value
    no_first_value = deepcopy(dated)
    first_award = no_first_value["founderTransfers"][0]["serviceFacts"]["restrictedIssuerAward"]
    first_award["priceExchange"].pop("sameShareValueAsOriginal")
    for contradictory in ("noParcel","wrongRegister","unmodeledCompanion"):
        malformed = deepcopy(no_first_value)
        entry = malformed["founderTransfers"][0]["serviceFacts"]["restrictedIssuerAward"]
        if contradictory == "noParcel":
            entry["priceProperties"] = []
        elif contradictory == "wrongRegister":
            entry["priceExchange"]["postAwardTaxHoldings"] = malformed["holdings"]
        else:
            malformed["founderTransfers"][0]["serviceFacts"]["restrictedIssuerAward"]["validElection"] = False
        rejected = award_series(malformed,dict(awards_base,awardPriceClosings=dated_records))
        expected = "awardPriceLinkedClosing" if contradictory == "unmodeledCompanion" else "awardPriceShareEvidence"
        assert rejected["code"] == expected, rejected
    prior_unelected = deepcopy(dated)
    prior_unelected["founderTransfers"][0]["serviceFacts"]["restrictedIssuerAward"]["validElection"] = False
    dependent = award_series(prior_unelected,dict(awards_base,awardPriceClosings=dated_records))
    assert (dependent["kind"],dependent["code"]) == ("gap","awardPriceLinkedClosing"),dependent
    unelected_companion = deepcopy(dated)
    unelected_companion["founderTransfers"][1]["serviceFacts"]["restrictedIssuerAward"]["validElection"] = False
    unsettled = award_series(unelected_companion,dict(awards_base,awardPriceClosings=dated_records))
    assert unsettled["status"] == "pendingIndependentAward" and unsettled["awardIndex"] == 1,unsettled
    assert unsettled["awardReview"]["code"] == "awardPriceUnvestedRegister",unsettled
    prior = unsettled["originalFormation"]
    assert [(t["payer"], t["recipient"], t["recipientServiceIncome"]) for t in prior["knownFounderTransfers"]] == [(0, 1, 5000)],prior
    closing_reports = unsettled["reporting"]["awardPriceClosings"]
    assert closing_reports[0] == report["awardPriceClosings"][0],closing_reports
    assert closing_reports[1]["issue"]["code"] == "awardPriceUnvestedRegister",closing_reports
    assert closing_reports[1]["statements"] is None,closing_reports

    no_first_value["founderTransfers"][1]["serviceFacts"]["restrictedIssuerAward"]["validElection"] = False
    both_pending = award_series(no_first_value,dict(awards_base,awardPriceClosings=dated_records))
    assert both_pending["awardReview"]["code"] == "awardPriceClosingValue",both_pending
    final_open = both_pending["originalFormation"]
    assert final_open["awardIndex"] == 1 and final_open["awardReview"]["code"] == "awardPriceUnvestedRegister",both_pending

    corrected = deepcopy(unelected_companion)
    first_price,final_price = [t["serviceFacts"]["restrictedIssuerAward"]["priceExchange"] for t in corrected["founderTransfers"]]
    final_price["postAwardTaxHoldings"] = deepcopy(first_price["postAwardTaxHoldings"])
    property_timing_open = award_series(corrected,dict(awards_base,awardPriceClosings=dated_records))
    assert property_timing_open["awardReview"]["code"] == "awardPriceCompanionScope",property_timing_open
    assert property_timing_open["reporting"]["awardPriceClosings"][0] == report["awardPriceClosings"][0],property_timing_open
    wrong_value = deepcopy(dated)
    wrong_value["founderTransfers"][1]["serviceFacts"]["restrictedIssuerAward"]["priceExchange"].update(
        sameShareValueAsOriginal=True)
    assert award_series(wrong_value,dict(awards_base,awardPriceClosings=dated_records))["code"] == "awardPriceShareEvidence"
    dated["founderTransfers"][1]["serviceFacts"]["restrictedIssuerAward"]["firstEvent"] = {
        "vest":dict(date=20251231,marketValue=1000)}
    assert award_series(dated,dict(awards_base,awardPriceClosings=dated_records))["code"] == "restrictedFounderTrace"
    dated["founderTransfers"][1]["serviceFacts"]["restrictedIssuerAward"].pop("firstEvent")
    dated["founderTransfers"][0]["serviceFacts"]["restrictedIssuerAward"]["priceExchange"]["closing"] = 20260102
    assert award_series(dated,dict(awards_base,awardPriceClosings=dated_records))["code"] == "awardPriceShareEvidence"

    observed_input_pairs["independentAwardFilingClosings"] = [
        sum(row["statements"] is not None for row in incomplete["awardPriceClosings"]),
        sum(row["statements"] is not None for row in expected_statements["awardPriceClosings"])]

    # An employee's property participation can supply the decisive votes
    # in a common closing. The already-owned share is separate from ten
    # newly acquired shares (six for property and four for services).
    linked_gains = []
    for group in (79, 80):
        candidate = deepcopy(original_issuance)
        real_owner, employee = candidate["parties"]
        real_owner["lots"][0].update(value=(group - 1)*100, basis=3000)
        real_owner.update(stockValue=(group - 11)*100,
                          issuedClasses=[dict(stockClass=0, shares=group-11, value=(group-11)*100)])
        employee.update(lots=[], stockValue=1000,
                        issuedClasses=[dict(stockClass=0, shares=10, value=1000)])
        candidate["holdings"] = [
            dict(owner=o, stockClass=0, shares=h, votesPerShare=1)
            for o, h in ((0,group-11),(1,11),(9,100-group))]
        award = dict(validElection=True, priceProperties=[price_asset(600,200)],
                     payerCashFacts=cash_facts, priceExchange=dict(
                         propertyShares=6, independentClosingAfterFounderIssuance=False,
                         domesticOperatingIssuer=True,noBindingStockDisposition=True,
                         postAwardTaxHoldings=candidate["holdings"],diversifiesInterests=False))
        candidate["founderTransfers"] = [dict(
            transfer, shares=10, purpose="compensation",
            serviceFacts=dict(serviceRecipient="issuer",expense="ordinaryCurrent",restrictedIssuerAward=award))]
        def price_result():
            return cli_json([executable], input=json.dumps(candidate), text=True)
        # Without the common closing's tax register the linked stock
        # ownership remains open even when the issuer and price are known.
        del award["priceExchange"]["postAwardTaxHoldings"]
        missing_linked_register = price_result()
        assert (missing_linked_register["kind"],missing_linked_register["code"]) == (
            "missing","linkedAwardTaxRegister"),missing_linked_register
        award["priceExchange"]["postAwardTaxHoldings"] = candidate["holdings"]
        award["priceExchange"]["linkedRelativelySmallProperty"] = True
        assert price_result()["code"] == "awardPriceShareEvidence"
        award["priceExchange"].pop("linkedRelativelySmallProperty")
        for is_nominal in (False, True):
            price = award["priceExchange"]
            if is_nominal:
                price.update(propertyShares=1, linkedRelativelySmallProperty=True,
                             linkedPrimaryPurposeQualifiesOthers=True)
                award["priceProperties"] = [price_asset(100,50)]
            result = price_result()
            qualifies = group == 80 and not is_nominal
            assert result["status"] == ("qualified" if qualifies else "taxable"), result
            founder, = [r for r in result["postings"] if r["owner"] == 0]
            award_row, = founder["founderServices"]
            price_row, = award_row["restrictedAward"]["priceProperties"]
            scale = result["amountDenominator"]
            employer_expense = 900 if is_nominal else 400
            assert award_row["issuerDeduction"] == employer_expense*scale, result
            assert price_row["employeeRecognizedGain"] == (50 if is_nominal else 0 if qualifies else 400)*scale
            assert price_row["issuerReceiptBasis"] == (100 if is_nominal else 200 if qualifies else 600)*scale
            assert price_row["issuerDistributionGain"] == (400 if qualifies else 0)*scale
            issuer_lot, = founder["lots" if qualifies else "assetResults"]
            assert issuer_lot["recognized"] == (0 if qualifies else ((group-1)*100-3000)*scale), result
            audit = cli_json([executable,"--v1"], input=json.dumps(candidate), text=True)
            reverse = dict(candidate,parties=list(reversed(candidate["parties"])),
                           holdings=list(reversed(candidate["holdings"])))
            reversed_audit = cli_json([executable,"--v1"], input=json.dumps(reverse), text=True)
            assert reversed_audit["status"] == audit["status"] == result["status"]
            for view in (audit,reversed_audit):
                primary, = [r for r in view["postings"] if r["owner"] == 0]
                trace = primary["section351Trace"]
                assert trace["control"]["holdings"] == candidate["holdings"], trace
                assert set(trace["control"]["countedOwners"]) == ({0} if is_nominal else {0,1}), trace
                assert trace["control"]["passes"] == qualifies, trace
                assert trace["propertyLots"] == [0], trace
                assert [block["shares"] for block in trace["issuedPropertyClasses"]] == [group-1], trace
                priced, = primary["founderServices"][0]["restrictedAward"]["priceProperties"]
                assert priced["asset"] == 17 and priced["employeeRecognizedGain"] == price_row["employeeRecognizedGain"]
            if not is_nominal:
                linked_gains.append(price_row["employeeRecognizedGain"]//scale)
        if group == 80:
            # The same-closing price appears on the same corporate statement.
            price = award["priceExchange"]
            price.update(propertyShares=6)
            price.pop("linkedRelativelySmallProperty")
            price.pop("linkedPrimaryPurposeQualifiesOthers")
            award["priceProperties"] = [price_asset(600,200)]
            candidate["reporting"] = first
            report = price_result()["reporting"]
            assert report["corporationStatement"]["transferDates"] == [candidate["date"]], report
            assert report.get("awardProperty") is None, report
            amounts = report["corporationStatement"]["property"]["other"]
            assert {k: v//report["amountDenominator"] for k,v in amounts.items()} == dict(
                marketValue=8500,adjustedBasis=3200), report
            assert len(report["transferorStatements"]) == 2, report
            candidate["reporting"] = dict(first,awardPriceClosings=[dict(transferIndex=0,records=first)])
            misplaced = price_result()["reporting"]
            assert misplaced["code"] == "orphanAwardFiling", misplaced
            candidate.pop("reporting")
            price.update(propertyShares=1, linkedRelativelySmallProperty=True,
                         linkedPrimaryPurposeQualifiesOthers=True)
            award["priceProperties"] = [price_asset(100,50)]
        price.pop("linkedPrimaryPurposeQualifiesOthers")
        missing_purpose = price_result()
        assert (missing_purpose["kind"],missing_purpose["code"]) == (
            "missing","linkedAwardNominalPurpose"),missing_purpose
        price["linkedPrimaryPurposeQualifiesOthers"] = False
        assert price_result()["status"] == ("qualified" if group == 80 else "taxable")
    observed_input_pairs["linkedAwardPriceControl"] = linked_gains

    observed_input_pairs["awardPriceControl"] = employee_property_gains

    # Aggregate value and basis both equal $1,000 in each alternative.
    # Separate parcels preserve a $400 gain and a §267-disallowed $400 loss.
    flat=price_asset(1000,1000)
    gold=price_asset(700,300,True)
    silver=dict(price_asset(300,700,True),asset=23)
    gains=[]
    for parts in ([flat],[gold,silver],[silver,gold]):
        _,son,_,award=paid_rows(paid_case(0,facts=cash_facts,priceProperties=parts,priceLossDisallowed267=True))
        items=award["priceProperties"]
        assert [item["asset"] for item in items]==[part["asset"] for part in parts]
        assert award["payerDistribution"]["dividend"]==1000 and son["founderCompensationIncome"]==5000
        gains.append(sum(item["employeeRecognizedGain"] for item in items))
        assert sum(item["employeeLossAfter267"] for item in items)==0
        assert sum(item["founderReceiptBasis"] for item in items)==1000
    assert gains==[0,400,400]
    observed_input_pairs["separateAwardPriceLots"]=gains[:2]
    duplicate=paid_case(0,facts=cash_facts,priceProperties=[gold,dict(silver,asset=17)])
    assert duplicate["code"]=="restrictedFounderTrace"
    for start,kind,expected_long,expected_collectible in (
        (20240630,True,False,False),(20240629,True,True,True),(20240629,False,True,False),
        (None,False,None,False),(20240629,None,True,None),(None,True,None,None)):
        parcel=dict(gold,holdingPeriodStartsAfter=start,collectible408m=kind)
        _,_,_,award=paid_rows(paid_case(300,facts=cash_facts,priceProperties=[parcel]))
        item,=award["priceProperties"]
        assert (item["employeeLongTerm"],item["employeeLongTermCollectible"],item["founderAcquired"])==(
            expected_long,expected_collectible,20250630)
    for invalid_start in (20250631,20250701):
        parcel=dict(gold,holdingPeriodStartsAfter=invalid_start)
        assert paid_case(300,facts=cash_facts,priceProperties=[parcel])["code"]=="restrictedFounderTrace"
    # Duplicate, nonexistent and inconsistent retained-block assignments are
    # independently invalid with or without the parcel's taxable finding.
    for route in (None, False, True):
        for assignments in ([[original, 12], [original, 2988]],
                            [[outside, 3000]], [[original, 2999]]):
            rejected = service_exchange("issuer", "ordinaryCurrent", assignments=assignments,
                restricted_award=dict(validElection=True, firstEvent=vest,
                    priceProperties=[price_asset(1000, 300, route)], payerCashFacts=cash_facts))
            assert (rejected["kind"], rejected["code"]) == ("invalid", "founderServiceBasisTrace"), rejected
    for unresolved in (False,None):
        open_case=paid_case(0,facts=cash_facts,priceProperties=[price_asset(1000,300,unresolved)])
        assert open_case["awardReview"]["code"]=="awardPriceExchangeEvidence" and open_case["awardReview"]["kind"]=="missing"
        assert "originalFormation" in open_case
        # Missing characterization must not hide an invalid lot schedule.
        bad_lot = dict(price_asset(1000,300,unresolved), holdingPeriodStartsAfter=20250701)
        rejected = paid_case(0,facts=cash_facts,priceProperties=[bad_lot])
        assert (rejected["kind"],rejected["code"]) == ("invalid","restrictedFounderTrace")
        impaired = paid_case(0,facts=cash_facts,priceProperties=[price_asset(1000,1100,unresolved)])
        assert impaired["awardReview"]["code"] == "awardPriceExchangeEvidence"
        assert impaired["originalFormation"] == open_case["originalFormation"]
    forfeit=paid_case(250,False,{"forfeiture":dict(date=20260630)},cash_facts,
                      priceProperties=[price_asset(750,750)],forfeiturePriceRefund=600,forfeitedToPayingFounder=True)
    assert paid_rows(forfeit)[3]["employee"]["dispositionRealization"]==-400
    bad=paid_case(0,facts=dict(ownership=dict(unchanged,votesAfter=owned(19))),
                  priceProperties=[price_asset(1000,1000)])
    assert bad["code"]=="restrictedFounderTrace"
    unresolved=paid_case(0,priceProperties=[price_asset(1000,1000)])
    svc,=unresolved["formationPostings"][0]["founderServices"]
    assert svc["basisReview"]["code"]=="payerCashRedemption"
    assert svc["restrictedAward"]["priceProperties"][0]["founderReceiptBasis"]==1000
    for election in (False,True):
        father,son,service,award = paid_rows(paid_case(1000,election,facts=cash_facts,reverse=True))
        emp = award["employee"]
        assert (service["compensationIncome"],emp["eventCompensation"],emp["remainingBasisAfterEvent"]) == (
            (5000,0,6000) if election else (0,8000,9000))
        assert (son["aggregateStockBasis"],award["payerCash"]["dividend"]) == (7500 if election else 1500,1000)
        for event,expected in (({"sale":dict(date=20260630,proceeds=7500)},(0,1500) if election else (6500,None)),
                               ({"forfeiture":dict(date=20260630)},(0,-1000))):
            _,_,_,r = paid_rows(paid_case(1000,election,event,cash_facts))
            assert (r["employee"]["eventCompensation"],r["employee"]["dispositionRealization"])==expected
            assert r["forfeitureIsSaleOrExchange"]==(election if "forfeiture" in event else None)
    for election, refund, destination in product((True,False),(0,200,1000),(True,False)):
        _,_,_,r = paid_rows(paid_case(1000,election,{"forfeiture":dict(date=20260630)},cash_facts,
                    forfeiturePriceRefund=refund,forfeitedToPayingFounder=destination))
        assert r["employee"]["dispositionRealization"]==refund-1000
        assert r["payerBasisInForfeitedStock"]==(3000+refund if destination else None)
        assert r["issuerForfeitureIncome"]==(5000 if election else 0)
        assert r["forfeitureIsSaleOrExchange"]==election
    for event,refund in ((vest,200),({"forfeiture":dict(date=20260630)},1001)):
        assert paid_case(1000,event=event,facts=cash_facts,forfeiturePriceRefund=refund)["code"]=="restrictedFounderTrace"
    # $400 of available E&P and $250 of identified, single-basis redeemed stock.
    # Recover basis once. If §302(a) applies, the whole $1,000 is proceeds.
    # For the exchange alternative use two unrelated owners, with no attribution.
    reduced = dict(unchanged,votesBefore=owned(80),commonBefore=owned(80),votesAfter=owned(20),commonAfter=owned(20))
    for ownership,dividend,gain,exchange_gain in ((unchanged,400,350,None),(reduced,0,0,750)):
        father,son,service,award = paid_rows(paid_case(1000,facts=dict(ownership=ownership,
                    availableEP=400,basisFromContributedBlock=250)))
        cash = award["payerCash"]
        assert (cash["dividend"],cash["basisUsed"],cash["gainAboveBasis"],cash["exchangeRealization"])==(dividend,250,gain,exchange_gain)
        assert (father["aggregateStockBasis"],son["aggregateStockBasis"])==(3750,7500)
    for facts in (None,dict(ownership=unchanged),dict(ownership=unchanged,availableEP=999),
                  dict(ownership=reduced),dict(ownership=dict(unchanged,otherExchangeGround=None),availableEP=1000)):
        partial = paid_case(1000,facts=facts)
        assert partial["status"]=="qualifiedPendingCharacterization",partial
        svc, = partial["formationPostings"][0]["founderServices"]
        assert (svc["basisReview"]["code"],svc["compensationIncome"],svc["providerStockBasis"])==("payerCashRedemption",5000,6000)
    for price,facts in ((0,cash_facts),(1000,dict(ownership=dict(unchanged,ownsAnyStockAfter=False))),
                        (1000,dict(ownership=unchanged,basisFromContributedBlock=3001))):
        assert paid_case(price,facts=facts)["code"]=="restrictedFounderTrace"
    for ownership in (dict(reduced,ownsAnyStockAfter=False,votesAfter=owned(0),commonAfter=owned(0)),
                      dict(reduced,votesAfter=owned(19))):
        assert paid_case(1000,facts=dict(ownership=ownership,basisFromContributedBlock=250))["code"]=="restrictedFounderTrace"
    # All 80 shares pass to another founder. With constructive family
    # ownership the dividend is known even though the old stock basis is open.
    family_exit=paid_case(1000,facts=cash_facts,all_shares=True)
    assert family_exit["status"]=="qualifiedPendingCharacterization"
    svc,=family_exit["formationPostings"][0]["founderServices"]
    assert (svc["basisReview"]["code"],svc["restrictedAward"]["payerCash"]["dividend"])==("founderServiceCarryover",1000)
    # With unrelated parties and complete termination, all $4,000 traced
    # basis goes to the deemed sale. The stock ledger has no residual basis.
    termination=dict(reduced,votesAfter=owned(0),commonAfter=owned(0),ownsAnyStockAfter=False)
    father,son,svc,r=paid_rows(paid_case(1000,facts=dict(ownership=termination,
                                basisFromContributedBlock=4000),all_shares=True))
    assert (father["aggregateStockBasis"],son["aggregateStockBasis"],svc["compensationIncome"])==(0,9500,7000)
    assert r["payerCash"]["exchangeRealization"]==-3000 and svc["basisReview"] is None
    _,_,implicit,implicit_award = paid_rows(paid_case(1000,facts=dict(ownership=termination),all_shares=True))
    assert implicit["basisReview"] is None and implicit_award["payerCash"]["exchangeRealization"] == -3000
    assert paid_case(1000,facts=dict(ownership=termination,basisFromContributedBlock=3999),
                     all_shares=True)["code"] == "restrictedFounderTrace"
    # On full §302(a) exchange treatment, the founder gets a cost basis in
    # the property received. His realization uses the cash and property.
    _,_,svc,award=paid_rows(paid_case(250,facts=dict(ownership=termination,basisFromContributedBlock=4000),
                                       all_shares=True,priceProperties=[price_asset(750,750)]))
    assert (award["priceProperties"][0]["founderReceiptBasis"],award["payerDistribution"]["exchangeRealization"])==(750,-3000)
    assert svc["basisReview"] is None
    _,_,_,award=paid_rows(paid_case(250,facts=dict(ownership=unchanged,availableEP=400,basisFromContributedBlock=250),
                                      priceProperties=[price_asset(750,750)]))
    distribution=award["payerDistribution"]
    assert (distribution["dividend"],distribution["basisUsed"],distribution["gainAboveBasis"])==(400,250,350)
    assert award["priceProperties"][0]["founderReceiptBasis"]==750
    # Exact monetary refinement leaves the $1,000 cash dividend unchanged.
    out = paid_case(1000,facts=cash_facts,father_basis=4001)
    unit=out["amountDenominator"]
    father,son,_,award=paid_rows(out)
    assert (father["aggregateStockBasis"],son["founderCompensationIncome"],award["payerCash"]["dividend"])==(4001*unit,5000*unit,1000*unit)
    fractional=paid_case(1000,facts=dict(ownership=unchanged,availableEP=400,basisFromContributedBlock=250),
                         father_basis=4001)
    unit=fractional["amountDenominator"]
    father,_,_,award=paid_rows(fractional)
    assert father["aggregateStockBasis"]==3751*unit and award["payerCash"]["gainAboveBasis"]==350*unit
    refund=paid_case(1000,event={"forfeiture":dict(date=20260630)},facts=cash_facts,
                     father_basis=4001,forfeitedToPayingFounder=True,forfeiturePriceRefund=200)
    unit=refund["amountDenominator"]
    _,_,_,award=paid_rows(refund)
    assert award["employee"]["dispositionRealization"]==-800*unit
    assert Fraction(award["payerBasisInForfeitedStock"],unit)==Fraction(3*4001,4)+200


    capital = restricted_case(True, {"forfeiture": dict(date=20261101)},
                              expense="noCurrentDeduction", forfeitureBenefit=5500)
    assert capital["postings"][0]["founderServices"][0]["restrictedAward"]["issuerForfeitureIncome"] == 5500
    partial = restricted_case(False, vest, expense={"currentPortion": {"amount": 8000}})
    assert partial["postings"][0]["founderServices"][0]["restrictedAward"]["eventIssuerDeduction"] == 8000
    for event, changes in [(vest,dict(recipient="payingFounder")), (vest,dict(issuerYearEndMonth=0)),
                           (vest,dict(forfeitureBenefit=1)), ({"vest":dict(date=20260230,marketValue=15)},{}),
                           ({"sale":dict(date=20250630,proceeds=9000)},{})]:
        assert restricted_case(False,event,**changes)["code"] == "restrictedFounderTrace"
    # Reg. §1.1032-3(e), Example 9. A transfers ten vested X shares
    # worth $100. The basis attributed to those shares can be fractional.
    def employer_holding(owner, shares, stock_class=0, votes=1):
        return dict(owner=owner,stockClass=stock_class,shares=shares,votesPerShare=votes)

    def employer_case():
        case = deepcopy(original_issuance)
        a,b = case["parties"]
        a.update(stockValue=700,lots=[dict(a["lots"][0],value=800,basis=400,
                                            exposure={"security":{"issuer":5,"issue":0}})])
        b.update(stockValue=300,lots=[dict(b["lots"][0],value=200,basis=150)])
        case["holdings"] = [employer_holding(0,70),employer_holding(1,30)]
        case["founderTransfers"] = [dict(transfer,shares=10,purpose="compensation")]
        return case

    def evaluate_award(case, recipient, expense="ordinaryCurrent", **extra):
        case = deepcopy(case)
        case["founderTransfers"][0]["serviceFacts"] = dict(serviceRecipient=recipient,expense=expense,**extra)
        return cli_json([executable],input=json.dumps(case),text=True)

    subsidiary_holdings = [employer_holding(4,80),employer_holding(8,20)]
    employer = dict(controlledSubsidiary=dict(parent=4,employer=5,holdings=subsidiary_holdings))
    traced = [dict(lot=0,stockClass=0,shares=80,basisIncrease=100)]
    expected_pair = []
    for recipient in ("issuer",employer):
        base = employer_case()
        for expense,allowed in [("ordinaryCurrent",100),("noCurrentDeduction",0),
                                ({"currentPortion":{"amount":35}},35),(None,None)]:
            for source_basis in (400,401,832):
                base["parties"][0]["lots"][0]["basis"] = source_basis
                extra = dict(subsidiaryLots=traced) if recipient==employer else {}
                result = evaluate_award(base,recipient,expense,**extra)
                assert result["status"]=="qualified",result
                units = result["amountDenominator"]
                a,b = result["postings"]
                award, = a["founderServices"]
                assert Fraction(award["contributedBasis"],units)==Fraction(source_basis,8)
                assert a["aggregateStockBasis"]==source_basis*units and b["aggregateStockBasis"]==250*units
                assert a["outgoingFounderTransfers"][0]["payerRealizedGain"]==0
                assert award["compensationIncome"]==award["providerStockBasis"]==100*units
                current = None if allowed is None else allowed*units
                sub = award["subsidiary"]
                if recipient==employer:
                    assert (sub["parent"],sub["employer"],sub["parentBasisIncreaseInEmployer"],
                            sub["employerRecognizedOnParentStock"],sub["employerDeduction"])==(4,5,100*units,0,current)
                    assert sub["lotAdjustments"]==[dict(traced[0],basisIncrease=100*units)]
                    assert award["issuerDeduction"]==0
                else:
                    assert sub is None and award["issuerDeduction"]==current
                if expense=="ordinaryCurrent" and source_basis==400:
                    expected_pair.append(0 if sub is None else sub["parentBasisIncreaseInEmployer"]//units)
    observed_input_pairs["subsidiaryServiceRecipient"] = expected_pair
    incomplete_table=dict(employer_case(),holdings=[])
    missing_table=evaluate_award(incomplete_table,employer)
    assert (missing_table.get("kind"),missing_table.get("code"))==("missing","actualOwnership"),missing_table
    base=employer_case()
    without_lots=evaluate_award(base,employer)["postings"][0]["founderServices"][0]["subsidiary"]
    assert without_lots["lotAdjustments"] is None and without_lots["parentBasisIncreaseInEmployer"]==100
    for votes,nonvotes in product((79,80,81),repeat=2):
        hs=[employer_holding(4,votes),employer_holding(8,100-votes),employer_holding(4,nonvotes,1,0),
            employer_holding(8,100-nonvotes,1,0)]
        out=evaluate_award(base,{"controlledSubsidiary":dict(parent=4,employer=5,holdings=hs)})
        if min(votes,nonvotes)<80:
            assert out["code"]=="subsidiaryServiceTrace",out
        else:
            assert out["postings"][0]["founderServices"][0]["subsidiary"]["employerDeduction"]==100
    for patch in (dict(parent=5),dict(employer=1),dict(holdings=[]),
                  dict(holdings=subsidiary_holdings+[subsidiary_holdings[0]])):
        recipient={"controlledSubsidiary":dict(employer["controlledSubsidiary"],**patch)}
        assert evaluate_award(base,recipient)["code"] in ("subsidiaryServiceTrace","subsidiaryServiceRegister")
    for patch in (dict(lot=1),dict(stockClass=1),dict(shares=79),dict(basisIncrease=99)):
        assert evaluate_award(base,employer,subsidiaryLots=[dict(traced[0],**patch)])["code"]=="subsidiaryServiceTrace"
    assert evaluate_award(base,"issuer",subsidiaryLots=traced)["code"]=="subsidiaryServiceTrace"
    repeated=employer_case()
    first=repeated["founderTransfers"][0]
    first["shares"]=5
    repeated["founderTransfers"].append(dict(first,serviceFacts=dict(serviceRecipient=employer)))
    actual=evaluate_award(repeated,employer)
    assert [r["subsidiary"]["parentBasisIncreaseInEmployer"] for r in actual["postings"][0]["founderServices"]]==[50*actual["amountDenominator"]]*2,actual
    changed=dict(controlledSubsidiary=dict(parent=4,employer=5,holdings=[employer_holding(4,100)]))
    assert evaluate_award(repeated,changed)["code"]=="subsidiaryServiceRegister"
    print("Treasury's subsidiary compensation example passed for both employers, exact bases, two stock classes and repeated awards")
    result = service_exchange("issuer", {"currentPortion": {"amount": 1250}}, father_basis=4001)
    father, son = result["postings"]
    scale = result["amountDenominator"]
    row, = father["founderServices"]
    assert scale > 1 and Fraction(row["contributedBasis"], scale) == Fraction(12003, 4)
    assert (father["aggregateStockBasis"], row["issuerDeduction"]) == (4001*scale, 1250*scale)
    father, son = service_exchange("issuer", "ordinaryCurrent", later_gift=True)["postings"]
    assert (father["aggregateStockBasis"], son["aggregateStockBasis"]) == (2000, 9500)
    assert father["outgoingFounderTransfers"][1]["payerBasis"] == 2000
    father, son = service_exchange("issuer", None, preexisting=10, assignments=[[outside, 800]])["postings"]
    row, = father["founderServices"]
    assert row["retainedBasisAdditions"] == [[original, 2200], [outside, 800]]
    assert father["aggregateStockBasis"] == 3200 and son["aggregateStockBasis"] == 7500
    complete_exit = service_exchange("issuer", "ordinaryCurrent", all_shares=True)
    assert complete_exit["status"] == "qualifiedPendingCharacterization", complete_exit
    assert complete_exit["knownFounderTransfers"] == []
    row, = complete_exit["formationPostings"][0]["founderServices"]
    assert (row["basisReview"]["code"], row["compensationIncome"], row["contributedBasis"]) == (
        "founderServiceCarryover", 8000, 4000)
    for overrides, code in [
        (dict(purpose="gift"), "founderServicePurpose"),
        (dict(expense={"currentPortion":{"amount":6001}}), "founderServiceExpense"),
        (dict(assignments=[[outside, 12]]), "founderServiceBasisTrace"),
        (dict(assignments=[[original, 12], [original, 2988]]), "founderServiceBasisTrace"),
        (dict(assignments=[[original, 2999]]), "founderServiceBasisTrace"),
        (dict(assignments=[[original, 3001]]), "founderServiceBasisTrace"),
        (dict(recipient="payingFounder", assignments=[[original, 3000]]), "founderServiceBasisTrace"),
    ]:
        result = service_exchange(**(dict(recipient="issuer", expense=None) | overrides))
        assert result["code"] == code, result

    def gift_rows(earlier, present, steps, *, units=1):
        original = deepcopy(original_issuance)
        original["founderTransfers"] = [dict(transfer,purpose=purpose,shares=n) for purpose,n in steps]
        original["ordinaryGiftHistories"] = [dict(donor=0,donee=1,unitsPerDollar=units,
            earlierPresentGifts=earlier,presentInterestTransfers=present)]
        return cli_json([executable],input=json.dumps(original),text=True)

    pair = []
    for earlier in (0,19000,12999,13000,13001,18999,20000):
        for present in (True,False):
            posted = gift_rows(earlier,[0] if present else [],[("gift",60)])
            event, = posted["postings"][0]["outgoingFounderTransfers"]
            row = event["annualGiftExclusion"]
            cut = min(6000,max(0,19000-earlier)) if present else 0
            assert row==dict(presentInterest=present,excluded=dict(lower=cut,upper=cut),
                aboveExclusion=dict(lower=6000-cut,upper=6000-cut))
            assert event["grossGift"]==6000 and posted["postings"][1]["aggregateStockBasis"]==4500
            if present and earlier in (0,19000):
                pair.append(row["aboveExclusion"]["lower"])
    observed_input_pairs["annualGiftHistory"] = pair
    for present in ([0,1],[0],[1],[]):
        steps=gift_rows(15000,present,[("gift",30),("gift",30)])
        events=steps["postings"][0]["outgoingFounderTransfers"]
        remaining=4000
        for i,event in enumerate(events):
            used=min(3000,remaining) if i in present else 0
            remaining-=used
            assert event["annualGiftExclusion"]["excluded"]==dict(lower=used,upper=used)
    unknown=gift_rows(15000,[0,1],[("unresolved",30),("gift",30)])
    later,=unknown["knownFounderTransfers"]
    assert later["annualGiftExclusion"]["aboveExclusion"]==dict(lower=0,upper=2000)
    cents=gift_rows(1900000-1,[0],[("gift",60)],units=100)
    assert cents["postings"][0]["outgoingFounderTransfers"][0]["annualGiftExclusion"]["excluded"]==dict(lower=1,upper=1)
    for indices,unit in [([1],1),([0,0],1),([0],0)]:
        assert gift_rows(0,indices,[("gift",60)],units=unit)["code"]=="founderGiftHistory"
    def run_gift_exchange(x):
        return cli_json([executable],input=json.dumps(x),text=True)
    unpriced_loan=deepcopy(original_issuance)
    unpriced_loan.update(founderTransfers=[dict(transfer,purpose="debtPayment",shares=30,debtAllocation=dict(
            interest=1000)),dict(transfer,purpose="gift",shares=30)],
        ordinaryGiftHistories=[dict(donor=0,donee=1,unitsPerDollar=1,earlierPresentGifts=15000,
                                    presentInterestTransfers=[0,1])])
    uncertain = run_gift_exchange(unpriced_loan)
    gift, = uncertain["knownFounderTransfers"]
    assert gift["annualGiftExclusion"]["aboveExclusion"]==dict(lower=0,upper=1000)
    # Two different donors use separate exclusions, including when the son
    # returns the very block he received from his father.
    both_donors=deepcopy(original_issuance)
    both_donors["founderTransfers"]=[dict(transfer,purpose="gift",shares=70),dict(
        payer=1,recipient=0,purpose="gift",shares=10,sourceTransfer=0)]
    histories=[dict(donor=0,donee=1,unitsPerDollar=1,earlierPresentGifts=19000,presentInterestTransfers=[0]),
               dict(donor=1,donee=0,unitsPerDollar=1,earlierPresentGifts=0,presentInterestTransfers=[1])]
    for records in (histories,histories[::-1]):
        ps=run_gift_exchange(dict(both_donors,ordinaryGiftHistories=records))["postings"]
        cuts=[p["outgoingFounderTransfers"][0]["annualGiftExclusion"] for p in ps]
        assert [c["aboveExclusion"] for c in cuts]==[dict(lower=7000,upper=7000),dict(lower=0,upper=0)]
    for invalid in ([histories[0]]*2,[dict(histories[0],donee=2)],[histories[0],dict(histories[1],unitsPerDollar=100)]):
        assert run_gift_exchange(dict(both_donors,ordinaryGiftHistories=invalid))["code"]=="founderGiftHistory"
    # Shares are worth $10.50. Exact refinement scales the allowance and the
    # opening balance with the postings, leaving precisely $5 for the first gift.
    halves=deepcopy(original_issuance)
    for p,final,value,basis in zip(halves["parties"],(210,840),(840,210),(400,150)):
        p.update(stockValue=final)
        p["lots"][0].update(value=value,basis=basis)
    halves.update(founderTransfers=[dict(transfer,purpose="gift",shares=n) for n in (1,59)],
                  ordinaryGiftHistories=[dict(histories[0],earlierPresentGifts=18995,presentInterestTransfers=[0,1])])
    exact=run_gift_exchange(halves)
    scale=exact["amountDenominator"]
    assert scale>1
    first,second=exact["postings"][0]["outgoingFounderTransfers"]
    assert first["annualGiftExclusion"]["excluded"]==dict(lower=5*scale,upper=5*scale)
    assert Fraction(first["annualGiftExclusion"]["aboveExclusion"]["lower"],scale)==Fraction(11,2)
    assert Fraction(second["annualGiftExclusion"]["aboveExclusion"]["lower"],scale)==Fraction(1239,2)
    transfer.update(purpose="debtPayment", principalDischarged=6000, creditorBasis=6000)
    father, son = run()["postings"]
    event, = father["outgoingFounderTransfers"]
    assert (event["payerRealizedGain"], event["creditorRealizedGain"], son["founderCompensationIncome"]) == (3000, 0, 0)
    assert son["aggregateStockBasis"] == 7500
    transfer.update(principalDischarged=7500, creditorBasis=7500)
    assert run()["code"] == "debtReleaseTerms"
    for terms, stock_gain, gross, taxable in [
        ({"recourse": {"excludedUnder108": 500}}, 3000, 1500, 1000),
        ({"recourse": {"excludedUnder108": None}}, 3000, 1500, None),
        ("nonrecourseCollateral", 4500, 0, 0),
    ]:
        transfer["debtTerms"] = terms
        father, son = run()["postings"]
        entry, = father["outgoingFounderTransfers"]
        assert (entry["payerRealizedGain"], entry["grossDebtCancellation"],
                entry["taxableDebtCancellation"], entry["creditorRealizedGain"]) == (stock_gain, gross, taxable, -1500)
        assert son["aggregateStockBasis"] == 7500
    del transfer["debtTerms"]
    transfer["principalDischarged"] = 5900
    assert run()["code"] == "nonParSettlement"
    transfer.update(creditorBasis=5700, repurchase={"adjustedIssuePrice": 5800})
    for allowed in (None, 0, 100, 200):
        transfer["repurchase"]["deductiblePremium"] = allowed
        event, = run()["postings"][0]["outgoingFounderTransfers"]
        assert (event["repurchasePremium"], event["currentlyDeductiblePremium"],
                event["creditorRealizedGain"], event["grossDebtCancellation"]) == (200, allowed, 300, 0)
    transfer["repurchase"]["deductiblePremium"] = 201
    assert run()["code"] == "repurchaseTerms"
    transfer.update(repurchase={"adjustedIssuePrice": 6001})
    assert run()["code"] == "repurchaseTerms"
    del transfer["repurchase"]
    transfer.update(principalDischarged=4750, creditorBasis=4550, debtAllocation={
        "interest": 500, "interestPreviouslyIncluded": 200, "vestedServices": 500, "cashFromCreditor": 250})
    father, son = run()["postings"]
    event, = father["outgoingFounderTransfers"]
    assert (event["payerRealizedGain"], event["creditorRealizedGain"], event["recipientInterestIncome"],
            son["founderCompensationIncome"], son["aggregateStockBasis"]) == (3000,200,300,500,7500)
    transfer["debtAllocation"]["interestPreviouslyIncluded"] = 501
    assert run()["code"] == "debtAllocationValue"
    transfer.update(principalDischarged=4500, creditorBasis=4500, debtAllocation={"gift":1500})
    for donor_basis, gain, gain_basis, loss_basis in [
        (4000,1500,4500,4500), (8000,0,6000,6000), (12000,0,9000,6000)
    ]:
        exchange["parties"][0]["lots"][0]["basis"] = donor_basis
        father, son = run()["postings"]
        event, = father["outgoingFounderTransfers"]
        assert (event["payerRealizedGain"], event["recipientGainBasis"], event["recipientLossBasis"],
                event["grossGift"], event["creditorRealizedGain"]) == (gain,gain_basis,loss_basis,1500,0)
        assert son["aggregateStockBasis"] == 1500 + gain_basis
    exchange["parties"][0]["lots"][0]["basis"] = 4000
    del transfer["debtAllocation"]
    transfer.update(principalDischarged=6000, creditorBasis=6000)
    del transfer["creditorBasis"]
    partial = run()
    assert partial["missingFacts"] == [{"payer": 0, "recipient": 1, "field": "creditorBasis"}]
    assert [p["lots"][0]["recognized"] for p in partial["formationPostings"]] == [0, 0]
    del transfer["principalDischarged"]
    def recourse(issue, exclusion=None):
        return {"recourse":dict(adjustedIssuePrice=issue,excludedUnder108=exclusion)}

    first = dict(claimId=11, retirement=recourse(3000), shareValue=3500, interestPaid=300,
                 priorInterestIncome=80, holderBasis=2900, accruedMarketDiscount=120,
                 residualCapital=True,deductiblePremium=120)
    second = dict(claimId=12, retirement=recourse(3100,200), shareValue=2500, interestPaid=0,
                  priorInterestIncome=0,holderBasis=2700,accruedMarketDiscount=90,residualCapital=True)
    for reverse,secured,basis,discount in product((False,True),(False,True),(2700,2300,None),(0,120,450)):
        one = dict(first,accruedMarketDiscount=discount)
        two = dict(second,holderBasis=basis)
        if secured:
            two["retirement"] = {"nonrecoursePar":{"outstanding":3100}}
        transfer["notePayments"] = [two,one] if reverse else [one,two]
        out = run()
        father,son = out["postings"]
        event, = father["outgoingFounderTransfers"]
        items = {n["claimId"]:n for n in event["notePostings"]}
        assert (father["aggregateStockBasis"],son["aggregateStockBasis"]) == (1000,7500)
        assert (event["payerRealizedGain"],event["grossDebtCancellation"],event["taxableDebtCancellation"]) == (
            (3600,0,0) if secured else (3000,600,400))
        assert (event["repurchasePremium"],event["currentlyDeductiblePremium"],event["recipientInterestIncome"]) == (200,120,220)
        assert items[11]["holderRealized"] == 300 and items[11]["capitalResidual"] == 300-min(300,discount)
        assert items[11]["ordinaryMarketDiscount"] == min(300,discount)
        assert items[12]["holderRealized"] == (2500-basis if basis is not None else None)
        if basis is not None:
            assert event["creditorRealizedGain"] == 2800-basis
            assert items[12]["ordinaryMarketDiscount"] == min(90,max(0,2500-basis))
        else:
            assert event["creditorRealizedGain"] is None
    # OID can put the adjusted issue price below the retirement price despite a
    # larger face amount. The issuer's premium and holder's market discount differ.
    days = dict(discountAtAcquisition=100,daysHeld=1,daysToMaturity=3,previouslyAccounted=1)
    one = dict(first,accruedMarketDiscount=None,ratableDiscount=days)
    transfer["notePayments"] = [one,second]
    exact = run()
    e, = exact["postings"][0]["outgoingFounderTransfers"]
    assert exact["amountDenominator"] == 3
    assert e["notePostings"][0]["ordinaryMarketDiscount"] == 97
    assert e["notePostings"][0]["capitalResidual"] == 803
    assert e["notePostings"][1]["taxableCancellation"] == 1200
    for changes, code in [(dict(daysToMaturity=0),"noteDiscountPeriod"),(dict(previouslyAccounted=35),"noteDiscountHistory")]:
        transfer["notePayments"] = [dict(one,ratableDiscount=dict(days,**changes)),second]
        assert run()["code"] == code
    # Corporate-founder variant with a §249 convertible note repurchased for stock.
    for stated,annual,comparable,proven,ceiling in [(120,120,60,30,150),(121,120,60,30,90),
                                                    (120,None,60,30,90),(None,None,0,0,0)]:
        call = dict(statedCall=stated,unconditionalYearInterest=annual,comparableCall=comparable,
                    provenExcessBorrowingCost=proven)
        transfer["notePayments"] = [dict(first,convertibleCall=call,deductiblePremium=None),second]
        entry = run()["postings"][0]["outgoingFounderTransfers"][0]["notePostings"][0]
        assert entry["premiumCeiling"] == ceiling and entry["deductiblePremium"] == (None if ceiling else 0)
        transfer["notePayments"][0]["deductiblePremium"] = ceiling+1
        assert run()["code"] == "notePremiumDeduction"
    transfer["notePayments"] = [dict(first,convertibleCall=dict(call,provenExcessBorrowingCost=201)),second]
    assert run()["code"] == "convertibleBorrowingProof"
    for key,val,code in [("claimId",11,"duplicateFounderNote"),("shareValue",2501,"founderNoteValue"),
                         ("priorInterestIncome",1,"noteInterest"),("retirement",recourse(3100,601),"noteDischargeExclusion")]:
        transfer["notePayments"] = [first,dict(second,**{key:val})]
        assert run()["code"] == code
    transfer["notePayments"] = [first,dict(second,shareValue=2000)]
    partial = run()
    unpaid, = partial["unallocatedPayments"]
    assert partial["review"]["kind"] == "missing" and unpaid["unallocated"] == 500
    assert unpaid["knownNotes"][0]["holderRealized"] == 300
    assert [p["lots"][0]["corporateBasis"] for p in partial["formation"]["formationPostings"]] == [4000,1500]
    assert unpaid["payerGainBasis"] == unpaid["payerLossBasis"] == 3000
    # The son uses this incompletely characterized block to pay his own notes.
    # His original basis is unknown; those note retirements are still determined.
    chained = deepcopy(exchange)
    for owner,shares in enumerate((80,20)):
        chained["holdings"][owner]["shares"] = shares
        chained["parties"][owner]["stockValue"] = 100*shares
    chained["founderTransfers"].append(dict(payer=1,recipient=0,shares=60,sourceTransfer=0,
                                             purpose="debtPayment",notePayments=[first,second]))
    def run_exchange(x):
        return cli_json([executable],input=json.dumps(x),text=True)
    later, = run_exchange(chained)["formation"]["paymentsWithUnknownSourceBasis"]
    assert later["payerGainBasis"] is None and [n["holderRealized"] for n in later["knownNotes"]] == [300,-200]
    duplicate = deepcopy(exchange)
    duplicate["founderTransfers"] *= 2
    assert run_exchange(duplicate)["code"] == "duplicateFounderNote"
    transfer["notePayments"] = [first,second]
    transfer["principalDischarged"] = 6000
    assert run()["code"] == "founderNoteTerms"
    del transfer["principalDischarged"], transfer["notePayments"]
    transfer["purpose"] = "gift"
    transfer["shares"] = 59
    assert run()["status"] == "review"
    # Move the father below the reporting threshold only in the second step.
    # Reverse the direction of the threshold crossing by changing the property
    # contributions while holding the family's final shares fixed.
    for starting_shares, final_shares, venue, purpose in product(
            (45,50,800),(5,60),("registeredExchange","neither"),
            ("gift","compensation","debtPayment","unresolved")):
        if starting_shares <= final_shares:
            continue
        case = deepcopy(exchange)
        for i,p in enumerate(case["parties"]):
            value = starting_shares if i==0 else 1000-starting_shares
            p["lots"][0].update(value=value,basis=value//2)
            shares = final_shares if i==0 else 1000-final_shares
            case["holdings"][i]["shares"] = shares
            p["stockValue"] = shares
        moved = starting_shares-final_shares
        case["founderTransfers"] = [dict(payer=0,recipient=1,shares=moved,purpose=purpose)]
        if purpose=="debtPayment":
            case["founderTransfers"][0].update(principalDischarged=moved,creditorBasis=moved)
        case["reporting"] = dict(acquirer=dict(name="Corp",ownReturn=2),
            transferors=[dict(owner=i,taxpayer=dict(name=n,ownReturn=i)) for i,n in enumerate(("Father","Son"))],
            classes=[dict(stockClass=0,valuePerShare=1,venue=venue)],rulings=[],
            completeAttachmentsOn=[],grandfatheredAgreement=False)
        filed = run_exchange(case)["reporting"]
        threshold = 10 if venue=="neither" else 50
        assert [r["subject"]["name"] for r in filed["transferorStatements"]] == (
            ["Father","Son"] if starting_shares >= threshold else ["Son"]),filed
        totals = filed["corporationStatement"]["property"]
        assert totals["other"]["marketValue"] == 1000 and totals["recognized"]["marketValue"] == 0

    # The original issuance can also be wholly taxable even while the
    # subsequent founder payment's purpose remains to be established.
    failed = deepcopy(original_issuance)
    failed["holdings"].append(dict(owner=8,stockClass=0,shares=40,votesPerShare=1))
    for p,h in zip(failed["parties"],failed["holdings"]):
        p["issuedClasses"] = [dict(stockClass=0,shares=h["shares"],value=p["stockValue"])]
    failed["founderTransfers"][0]["purpose"] = "unresolved"
    result = run_exchange(failed)
    assert result["status"] == "pendingFounderCharacterization" and result["qualifiedIssuance"] == []
    assert [p["assetResults"][0]["recognized"] for p in result["taxableIssuance"]] == [
        p["lots"][0]["value"]-p["lots"][0]["basis"] for p in failed["parties"]]
    failed["founderTransfers"][0].update(purpose="compensation",
        serviceFacts=dict(serviceRecipient="issuer",expense="ordinaryCurrent"))
    result = run_exchange(failed)
    assert result["status"] == "taxable"
    father, son = result["postings"]
    service, = father["founderServices"]
    assert (service["contributedBasis"], service["issuerDeduction"]) == (6000,6000)
    assert father["outgoingFounderTransfers"][0]["payerRealizedGain"]==0
    assert [p["finalPropertyStockClasses"][0]["basis"] for p in (father,son)] == [8000,8000]
    assert son["founderCompensationIncome"] == 6000
    print("Father-and-son CLI cases passed for gift, compensation, debt payment, missing facts and inconsistent shares")



def check_founder_service_isolation(executable: Path) -> None:
    example = cli_json([executable, "--example"])
    base, = example["parties"]
    machine, = base["lots"]

    def holding(owner, shares):
        return dict(owner=owner,shares=shares,stockClass=0,votesPerShare=1)

    def measurement(owned, outstanding=100):
        return dict(owned=owned,outstanding=outstanding)

    def contributor(owner, value, basis, shares, cash=0):
        return dict(base,id=owner,stockValue=100*shares,cash=cash,
            issuedClasses=[dict(stockClass=0,shares=shares,value=100*shares)] if shares else [],
            lots=[dict(machine,id=owner,value=value,basis=basis,exposure={"operating":{"identity":owner}})])

    def inspect(result):
        purchase = result.get("stockPurchase")
        formation = result.get("formation", result)
        values = []
        for key in ("postings","formationPostings","qualifiedIssuance","taxableIssuance","qualifiedPostings","taxablePostings"):
            for row in formation.get(key,[]):
                trace = deepcopy(row["section351Trace"])
                trace["control"]["holdings"].sort(key=lambda h: (h["owner"],h["stockClass"]))
                values.append((row["owner"],row.get("exchangeGain"),row.get("lots"),
                               row.get("assetResults"),trace,row["originalPropertyClasses"]))
        return purchase, sorted(values), {r["owner"]:r for key in
            ("postings","formationPostings","qualifiedIssuance","taxableIssuance",
             "qualifiedPostings","taxablePostings") for r in formation.get(key,[])}, formation

    employer = {"controlledSubsidiary":dict(parent=4,employer=5,holdings=[holding(4,100)])}
    stock = dict(machine,id=7,value=50,basis=20,exposure={"security":{"issuer":6,"issue":0}})
    seller = dict(base,id=7,stockValue=0,cash=50,lots=[stock])
    measured = lambda votes: dict(votes=measurement(votes),value=measurement(votes))
    purchase = dict(owner=7,lot=7,issuer=6,acquirer=4,issuerInAcquirer=measured(0),
        sellersInIssuer=measured(50),sellersInAcquirer=measured(50),debts=[],separateCashPrice=50,
        acquiringAvailableEP=35,issuingAvailableEP=15,
        redemption=dict(votesBefore=measurement(100,200),votesAfter=measurement(85,200),
            commonBefore=measurement(100,200),commonAfter=measurement(85,200),ownsAnyIssuerStockAfter=True,
            disqualifyingSeries=False,otherExchangeGround=False))
    for shape, recipient, has_purchase, fails in product(
            ("completeExit","dual","paidDual","paidExit"),("issuer",employer,"payingFounder"),(False,True),(False,True)):
        dual = shape in ("dual","paidDual")
        paid = shape in ("paidDual","paidExit")
        if (dual and fails) or (paid and recipient!="issuer"):
            continue
        basis = 12000 if dual else 4000
        opening = [contributor(0,8000,basis,80),contributor(1,1000,500,10),contributor(2,1200,700,10,cash=200)]
        final_counts = (20,40,40) if dual else (0,90,10)
        closing = [contributor(0,8000,basis,final_counts[0]),contributor(1,1000,500,final_counts[1]),
                   contributor(2,1200,700,final_counts[2],cash=200)]
        outsider = holding(9,26 if fails else 25)
        issue = dict(example,parties=opening,holdings=[holding(0,80),holding(1,10),holding(2,10),outsider])
        tx = dict(example,parties=closing,holdings=[holding(owner,shares) for owner,shares in
                  enumerate(final_counts) if shares]+[outsider])
        if has_purchase:
            for exchange in (issue,tx):
                exchange["parties"].append(seller)
                exchange["relatedAcquisition"] = purchase
                exchange["investment"] = dict(example["investment"],existingPoolDiversifies=False)
        service = dict(serviceRecipient=recipient,expense="ordinaryCurrent",assignments=[])
        if recipient==employer:
            for exchange in (issue,tx):
                exchange["parties"][0]["lots"][0]["exposure"] = {"security":{"issuer":5,"issue":0}}
            service["subsidiaryLots"] = [dict(lot=0,stockClass=0,shares=100,
                                             basisIncrease=3000 if dual else 8000)]
        if paid:
            ownership = dict(votesBefore=measurement(100),votesAfter=measurement(100),
                commonBefore=measurement(100),commonAfter=measurement(100),ownsAnyStockAfter=True,
                disqualifyingSeries=False,otherExchangeGround=False)
            service["restrictedIssuerAward"] = dict(validElection=True,amountPaidToPayingFounder=1000,
                payerCashFacts=dict(ownership=ownership,availableEP=1000))
        compensation = dict(payer=1 if dual else 0,recipient=2 if dual else 1,shares=30 if dual else 80,
                            purpose="compensation",serviceFacts=service)
        tx["founderTransfers"] = ([dict(payer=0,recipient=1,shares=60,purpose="gift"),
            dict(compensation,sourceTransfer=0)] if dual else [compensation])
        earlier = cli_json([executable,"--v1"],input=json.dumps(issue),text=True)
        result = cli_json([executable,"--v1"],input=json.dumps(tx),text=True)
        units = result["amountDenominator"]
        assert units==earlier["amountDenominator"],(earlier,result)
        expected_purchase, expected_issuance, _, _ = inspect(earlier)
        actual_purchase, actual_issuance, rows, ordinary = inspect(result)
        assert actual_purchase==expected_purchase and actual_issuance==expected_issuance,(earlier,result)
        payer = compensation["payer"]
        award, = rows[payer]["founderServices"]
        value = 3000 if dual else 8000
        income = (value-(1000 if paid else 0))*units
        assert (award["compensationIncome"],award["providerStockBasis"])==(income,value*units),result
        if recipient!="payingFounder":
            assert award["basisReview"]["code"]=="founderServiceCarryover",result
            if not dual:
                assert not ordinary["knownFounderTransfers"],result
        elif not dual:
            assert rows[payer]["outgoingFounderTransfers"][0]["payerRealizedGain"]==(0 if fails else 4000)*units,result
        if recipient==employer:
            assert award["subsidiary"]["employerDeduction"]==income,result
            assert award["subsidiary"]["parentBasisIncreaseInEmployer"]==income,result
            assert award["subsidiary"]["lotAdjustments"]==[dict(
                lot=0,stockClass=0,shares=100,basisIncrease=income)],result
        else:
            assert award["issuerDeduction"]==(income if recipient=="issuer" else 0),result
        lot, = rows[2]["assetResults" if fails else "lots"]
        assert lot["recognized"]==(500 if fails else 200)*units,result
        if has_purchase:
            post = actual_purchase["posting"]
            assert (post["acquiringDividend"],post["issuingDividend"])==(35*units,15*units),result


def check_founder_blocks(executable: Path) -> None:
    check_founder_service_isolation(executable)
    from fractions import Fraction

    template = cli_json([executable, "--example"])
    party = template["parties"][0]

    def transaction(values, transfers, basis=4000, reverse=False):
        parties, holdings = [], []
        for owner, (shares, contributed, cost) in enumerate(zip(values, [8000, 2000, 1000], [basis, 1500, 700])):
            lot = dict(party["lots"][0], id=owner, value=contributed, basis=cost,
                       exposure={"operating": {"identity": owner}})
            parties.append(dict(party, id=owner, stockValue=shares*100, cash=0, lots=[lot]))
            holdings.append(dict(owner=owner, stockClass=0, shares=shares, votesPerShare=1))
        if reverse:
            parties.reverse()
            holdings.reverse()
        return dict(template, parties=parties, holdings=holdings, founderTransfers=transfers)

    def run(values, transfers, basis=4000, reverse=False):
        case = transaction(values, transfers, basis, reverse)
        return cli_json([executable], input=json.dumps(case), text=True)

    gift = dict(payer=0, recipient=1, shares=60, purpose="gift")
    pay = dict(payer=1, recipient=2, shares=30, purpose="compensation", sourceTransfer=0)
    # The employee pays with property for shares the payer received in the prior gift.
    # The final register cannot establish the ownership at both transfers.
    later = dict(pay, serviceFacts=dict(serviceRecipient="issuer", restrictedIssuerAward=dict(
        validElection=True, priceProperties=[dict(asset=17, marketValue=1000, employeeBasis=300)],
        priceExchange=dict(propertyShares=10, independentClosingAfterFounderIssuance=True,
            domesticOperatingIssuer=True, noBindingStockDisposition=True))))
    chained = run([20,50,40], [gift,later])
    assert chained["status"] == "pendingIndependentAward",chained
    assert chained["awardReview"]["code"] == "awardPriceTaxOwnership",chained
    original_gift = chained["originalFormation"]
    gift_event, = original_gift["knownFounderTransfers"]
    assert gift_event["payer"] == 0 and gift_event["recipient"] == 1,gift_event
    assert gift_event["grossGift"] == 6000*chained["amountDenominator"],gift_event
    assert gift_event["recipientGainBasis"] == 3000*chained["amountDenominator"],gift_event
    candidate = transaction([20,50,40],[gift,later])
    award = later["serviceFacts"]["restrictedIssuerAward"]
    award["priceExchange"]["postAwardTaxHoldings"] = candidate["holdings"]
    posted = cli_json([executable],input=json.dumps(candidate),text=True)
    rows = posted.get("formationPostings",posted.get("postings"))
    assert rows,posted
    payer = next(p for p in rows if p["owner"]==1)
    service, = payer["founderServices"]
    employee_award = service["restrictedAward"]
    unit = posted["amountDenominator"]
    assert service["compensationIncome"] == 2000*unit,service
    assert employee_award["priceSection351"] is False,employee_award
    assert employee_award["priceProperties"][0]["employeeRecognizedGain"] == 700*unit,employee_award
    award["priceExchange"]["postAwardTaxHoldings"] = [
        dict(h,shares=h["shares"]+1) if h["owner"]==2 else h for h in candidate["holdings"]]
    wrong_register = cli_json([executable],input=json.dumps(candidate),text=True)
    assert wrong_register["code"] == "awardPriceShareEvidence",wrong_register
    # The complete priced exit uses the gift block's loss basis below
    # its transfer-date FMV and realizes zero at that lower boundary.
    for price, realized in ((4000, -2000), (6000, 0)):
        case = transaction([20,20,70], [], 12000)
        donor,employee,third = case["parties"]
        donor["issuedClasses"] = [dict(stockClass=0,shares=20,value=2000)]
        employee["issuedClasses"] = [dict(stockClass=0,shares=20,value=2000)]
        third["issuedClasses"] = [dict(stockClass=0,shares=70,value=7000)]
        case["parties"].append(dict(employee,id=3,lots=[],stockValue=0,issuedClasses=[]))
        before = dict(owned=60,outstanding=110)
        after = dict(owned=0,outstanding=110)
        payer_facts = dict(ownership=dict(votesBefore=before,votesAfter=after,commonBefore=before,
                                         commonAfter=after,ownsAnyStockAfter=False,disqualifyingSeries=False))
        case["founderTransfers"] = [
            dict(gift,recipient=3),
            dict(pay,payer=3,shares=60,sourceTransfer=0,serviceFacts=dict(
                serviceRecipient="issuer",expense="ordinaryCurrent",
                restrictedIssuerAward=dict(validElection=True,
                   amountPaidToPayingFounder=price,payerCashFacts=payer_facts)))]
        result = cli_json([executable], input=json.dumps(case), text=True)
        assert result["status"] == "qualified", result
        payer, = [r for r in result["postings"] if r["owner"] == 3]
        service, = payer["founderServices"]
        scale = result["amountDenominator"]
        assert (service["contributedGainBasis"],service["contributedLossBasis"]) == (9000*scale,6000*scale)
        assert service["basisReview"] is None
        assert service["restrictedAward"]["payerCash"]["exchangeRealization"] == realized*scale

    for basis in [4000, 4001, 12000]:
        result = run([20, 50, 40], [gift, pay], basis)
        assert result["status"] == "qualified", result
        a, b, c = result["postings"]
        unit = result["amountDenominator"]
        assert [Fraction(p["aggregateStockBasis"], unit) for p in (a, b, c)] == [
            Fraction(basis, 4), 1500 + Fraction(3*basis, 8), 3700]
        event, = b["outgoingFounderTransfers"]
        assert Fraction(event["payerRealizedGain"], unit) == max(0, 3000 - Fraction(3*basis, 8))
        assert c["founderCompensationIncome"] == 3000*unit
    original = {"original": {"stockClass": 0}}
    received = {"fromTransfer": {"index": 0}}
    for basis, assigned, expected, code in [
        (4000, [], [[original, None], [received, None]], "founderServiceAllocation"),
        (4000, [[original, 500]], [[original, 500], [received, 1000]], None),
        (12000, [[original, 500]], [[original, None], [received, None]], "founderServiceCarryover"),
    ]:
        facts = dict(serviceRecipient="issuer", expense="ordinaryCurrent", assignments=assigned)
        result = run([20, 50, 40], [gift, dict(pay, serviceFacts=facts)], basis)
        if code:
            assert result["status"] == "qualifiedPendingCharacterization", result
            row, = result["formationPostings"][1]["founderServices"]
            assert row["basisReview"]["code"] == code
        else:
            a, b, c = result["postings"]
            row, = b["founderServices"]
            assert [p["aggregateStockBasis"] for p in (a,b,c)] == [1000,4500,3700]
            assert c["founderCompensationIncome"] == 3000
        formation = result.get("formationPostings",result.get("postings"))
        assert sorted((p["owner"],p["lots"][0]["recognized"]) for p in formation)==[(0,0),(1,0),(2,0)]
        assert row["retainedBasisAdditions"] == expected
        assert (row["providerStockBasis"], row["issuerDeduction"]) == (3000, 3000)
    # A foreign candidate is a fourth subscriber. Its own property basis
    # cannot change the domestic accounting for the two founder transfers.
    for donor_basis in (4000, 12000):
        service = dict(pay,serviceFacts=dict(serviceRecipient="issuer",expense="ordinaryCurrent",
                                             assignments=[[original,500]]))
        case = transaction([20,50,40],[gift,service],donor_basis)
        for owner,n in zip(case["parties"],(20,50,40)):
            owner["issuedClasses"] = [dict(stockClass=0,shares=n,value=n*100)]
        parcel = dict(case["parties"][0]["lots"][0],id=3,value=100,basis=40,exposure={"operating":{"identity":3}})
        fourth = dict(party,id=3,cash=0,stockValue=100,lots=[parcel],
                      issuedClasses=[dict(stockClass=0,shares=1,value=100)])
        receipt = dict(owner=3,stockClass=0,shares=1,votesPerShare=1)
        outbound = dict(owner=3,recipient=80,domesticIssuer=81,domesticCandidateLot=3,
                        lot=dict(parcel,id=8,value=90,basis=12,exposure={"operating":{"identity":8}}))
        for outsiders in (0,30):
            outsider = [dict(receipt,owner=9,shares=outsiders)] if outsiders else []
            registers = case["holdings"] + [receipt] + outsider
            domestic = case
            if outsiders:
                # Gross realisation on the two taxable issue completions is
                # known; the separate founders' payment purpose is still open.
                donors = [dict(p,allowableLossLots=[0]) if p["id"] == 0 and donor_basis == 12000
                          else p for p in case["parties"]]
                domestic = dict(case,parties=donors,founderTransfers=[gift,dict(pay,purpose="unresolved")])
            with_fourth = dict(domestic,parties=domestic["parties"]+[fourth],holdings=registers)
            without = dict(domestic,holdings=registers)
            for audit in (False,True):
                cmd = [executable,"--v1"] if audit else [executable]
                def assess(tx):
                    return cli_json(cmd,input=json.dumps(tx),text=True)
                full = assess(with_fourth)
                excluded = assess(without)
                linked = assess(dict(with_fourth,foreignAssetTransfer=outbound))
                assert linked["status"] == "foreignAssetTransfer", (donor_basis,outsiders,linked)
                units = linked["amountDenominator"]
                assert units == full["amountDenominator"] == excluded["amountDenominator"]
                def domestic_result(result):
                    result = {k:v for k,v in result.items() if k != "amountDenominator"}
                    for key in ("postings","formationPostings","qualifiedIssuance","taxableIssuance"):
                        if key in result:
                            result[key] = [v for v in result[key] if v["owner"] != 3]
                    return result
                assert linked["ifDomesticPropertyExchange"] == domestic_result(full), (full,linked)
                assert linked["ifNoDomesticPropertyExchange"] == domestic_result(excluded), (excluded,linked)
                if not outsiders:
                    rows = full.get("formationPostings",full.get("postings"))
                    assert all(row["exchangeGain"]["total"] == 0 for row in rows)
                    if audit:
                        observed_input_pairs.setdefault("foreignFounderBasis", []).append(
                            linked["ifDomesticPropertyExchange"]["status"])
                    if donor_basis == 12000:
                        services = next(row for row in rows if row["owner"] == 1)["founderServices"]
                        assert any(v.get("basisReview",{}).get("code") == "founderServiceCarryover"
                                   for v in services if v.get("basisReview"))
                elif donor_basis == 12000:
                    assert full["status"] == "pendingFounderCharacterization", full

    # The unresolved basis of the paying founder's retained stock does not
    # change the earlier $200 gain of the other transferor.
    later_note = dict(claimId=11,retirement={"recourse":dict(adjustedIssuePrice=500,excludedUnder108=None)},
                      shareValue=500,interestPaid=0,priorInterestIncome=0,
                      holderBasis=490,accruedMarketDiscount=0,residualCapital=True)
    for unassigned, unknown, wrap in product((False,True),(False,True),("none","purchase","history")):
        if not (unassigned or unknown):
            continue
        later_debt = dict(payer=1,recipient=2,shares=5,purpose="debtPayment",
                          notePayments=[later_note])
        if unassigned:
            later_debt["shares"] = 10
        if not unknown:
            # A separate source belonging to founder 0 remains documented.
            later_debt["payer"] = 0
        sent = later_debt["shares"]
        holdings = [20-sent*(not unknown),50-sent*unknown,40+sent]
        carry = transaction(holdings,[gift,dict(pay,serviceFacts=dict(
            serviceRecipient="issuer",expense="ordinaryCurrent")),later_debt],12000)
        for row,n in zip(carry["parties"],holdings):
            row["issuedClasses"] = [dict(stockClass=0,shares=n,value=n*100)]
        carry["parties"][2]["cash"] = 200
        carry["parties"][2]["lots"][0]["value"] = 1200
        parcel = dict(carry["parties"][0]["lots"][0],id=3,value=100,basis=40,
                      exposure={"operating":{"identity":3}})
        candidate = dict(party,id=3,cash=0,stockValue=100,lots=[parcel],
                         issuedClasses=[dict(stockClass=0,shares=1,value=100)])
        foreign = dict(owner=3,recipient=80,domesticIssuer=81,domesticCandidateLot=3,
                       lot=dict(parcel,id=8,value=90,basis=12,exposure={"operating":{"identity":8}}))
        carry["holdings"].append(dict(owner=3,stockClass=0,shares=1,votesPerShare=1))
        if wrap != "none":
            # A separately priced purchase leaves the same issuance inside
            # the operating-asset purchase wrapper.
            carry["parties"][2]["lots"].append(dict(parcel,id=4,value=60,basis=44))
            carry["parties"][2]["cash"] += 60
            carry["parties"][2]["operatingPurchaseDebt"] = dict(purchasedLots=[4],recourseAssumed=0,nonrecourseSubjectTo=0)
        if wrap == "history":
            carry["priorShareSurrender"] = dict(issuer=71,issue=3,outsideShares=49,
                jointDominance=False,holders=[dict(owner=0,date=20250401,
                    surrendered=[dict(block=72,shares=10,acquired=20200101,basis=50)],
                    retained=[dict(block=73,shares=51,acquired=20200101,basis=120)],
                    protectInvestment=True)])
        with_candidate = dict(carry,parties=carry["parties"]+[candidate])
        direct = cli_json([executable,"--v1"],input=json.dumps(carry),text=True)
        linked = cli_json([executable,"--v1"],input=json.dumps(
            dict(with_candidate,foreignAssetTransfer=foreign)),text=True)
        assert linked["status"] == "foreignAssetTransfer",(unassigned,unknown,wrap,direct,linked)
        assert linked["amountDenominator"] == direct["amountDenominator"], linked
        assert linked["ifNoDomesticPropertyExchange"] == {
            key:value for key,value in direct.items() if key != "amountDenominator"}, linked
        for field in ("ifDomesticPropertyExchange","ifNoDomesticPropertyExchange"):
            branch = linked[field]
            if wrap == "history":
                assert branch["status"] == "shareSurrender" and branch["holders"][0]["retainedTotalBasis"] == 170, branch
                branch = branch["companion"]
            if wrap != "none":
                assert branch["status"] == "operatingAssetPurchase", branch
                purchase, = branch["purchases"]
                assert purchase["owner"] == 2 and purchase["assetResults"][0]["recognized"] == 16, purchase
                branch = branch["companion"]
            if unassigned:
                assert branch["status"] == "pendingDebtAllocation", branch
                assert branch["unallocatedPayments"][0]["unallocated"] == 500, branch
                if unknown:
                    assert branch["unallocatedPayments"][0]["payerGainBasis"] is None, branch
                branch = branch["formation"]
            else:
                note, = branch["paymentsWithUnknownSourceBasis"]
                assert note["payerGainBasis"] is None, note
                assert note["knownNotes"][0]["holderRealized"] == 10, note
            assert branch["status"] == "qualifiedPendingCharacterization", branch
            postings = {r["owner"]:r for r in branch["formationPostings"]}
            assert set(postings) == {0,1,2}, postings
            assert postings[2]["exchangeGain"]["total"] == 200, postings[2]
            service, = postings[1]["founderServices"]
            assert service["basisReview"]["code"] == "founderServiceCarryover", service
            assert (service["providerStockBasis"],service["issuerDeduction"]) == (3000,3000), service

    for source, expected in [(None, "founderSourceShares"), (1, "founderSourceBlock")]:
        assert run([20, 50, 40], [gift, dict(pay, sourceTransfer=source)])["code"] == expected
    independent = dict(payer=2, recipient=0, shares=5, purpose="compensation")
    pending = run([25, 50, 35], [dict(gift, purpose="unresolved"), pay, independent])
    assert pending["status"] == "qualifiedPendingCharacterization", pending
    event, = pending["knownFounderTransfers"]
    assert (event["payer"], event["recipient"], event["value"], event["payerBasis"]) == (2, 0, 500, 350)
    for purpose in ("gift", "compensation", "debtPayment"):
        facts = dict(purpose=purpose)
        if purpose == "debtPayment":
            facts.update(principalDischarged=6000, creditorBasis=5500)
        transfers = [dict(gift, **facts), pay, independent]
        final = run([25, 50, 35], transfers)
        reversed_parties = run([25, 50, 35], transfers, reverse=True)
        assert final["postings"] == reversed_parties["postings"][::-1]
        assert final["postings"][2]["outgoingFounderTransfers"] == [event]
    print("Identified founder blocks, fractional and dual bases, overspending and independent partial postings passed")


def check_existing_pool(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    p = template["parties"][0]
    security = {"security": {"issuer": 4, "issue": 0}}
    party = dict(p, cash=0, stockValue=400, lots=[dict(p["lots"][0], value=400, basis=140, exposure=security)])
    holdings = [dict(owner=o, stockClass=0, shares=n, votesPerShare=1) for o, n in [(0, 80), (1, 20)]]

    def run(issuer, finding=None, **facts):
        existing = [] if issuer is None else [
            dict(owner=1, exposure={"security": {"issuer": issuer, "issue": 0}}, value=100)]
        case = dict(template, parties=[party], holdings=holdings, existingAssets=existing,
                    investment=dict(template["investment"], existingPoolDiversifies=finding, **facts))
        return cli_json([executable], input=json.dumps(case), text=True)

    assert run(4)["postings"][0]["aggregateStockBasis"] == 140
    assert run(4, True)["code"] == "contradictoryPoolFinding"
    assert run(5)["code"] == "poolExposureChange"
    assert run(None, True)["code"] == "absentExistingPool"
    assert run(5, False)["status"] == "qualified"
    for output in [run(5, True), run(4, laterDiversification=True)]:
        assert output["postings"][0]["assetResults"] == [dict(lot=0, recognized=260, corporateBasis=400)]
    print("Existing investment pool exposure, diversification plan and alternative factual findings passed")


def check_completeness(executable: Path) -> None:
    """A separate exact arithmetic oracle over a bounded family of valid exchanges."""
    from fractions import Fraction

    template = cli_json([executable, "--example"])
    owner = template["parties"][0]

    def run(exchange):
        return cli_json([executable], input=json.dumps(exchange), text=True)

    count = 0
    for left, right, basis, cash in product((1, 2, 4), (1, 3, 5), (1, 5, 7), (0, 2)):
        price = left + right + cash
        lots = [dict(owner["lots"][0], basis=basis, value=price)]
        classes = [dict(stockClass=i, shares=n, value=n) for i, n in enumerate((left, right))]
        party = dict(owner, lots=lots, stockValue=left + right, cash=cash, issuedClasses=classes)
        holdings = [dict(owner=0, stockClass=i, shares=n, votesPerShare=1 - i)
                    for i, n in enumerate((left, right))]
        exchange = dict(template, parties=[party], holdings=holdings)
        output = run(exchange)
        assert output["status"] == "qualified", output
        posting, = output["postings"]
        unit = output["amountDenominator"]
        gain = min(max(price - basis, 0), cash)
        outside = basis - cash + gain
        expected = {i: Fraction(outside * n, left + right) for i, n in enumerate((left, right))}
        observed = {c["stockClass"]: Fraction(c["basis"], unit) for c in posting["stockClasses"]}
        assert observed == expected
        assert Fraction(posting["aggregateStockBasis"], unit) == sum(expected.values())
        assert Fraction(posting["lots"][0]["recognized"], unit) == gain
        assert Fraction(posting["lots"][0]["corporateBasis"], unit) == min(basis + gain, price)
        count += 1

    # Basis of 1, values of 1 and 2, and a further 1/2 stock-class allocation.
    lots = [dict(owner["lots"][0], id=i, basis=1, value=v) for i, v in enumerate((1, 2))]
    classes = [dict(stockClass=i, shares=1, value=1) for i in (0, 1)]
    party = dict(owner, lots=lots, stockValue=2, cash=1, issuedClasses=classes)
    output = run(dict(template, parties=[party], holdings=[
        dict(owner=0, stockClass=i, shares=1, votesPerShare=1-i) for i in (0, 1)]))
    unit = output["amountDenominator"]
    posting, = output["postings"]
    assert [Fraction(c["basis"], unit) for c in posting["stockClasses"]] == [Fraction(5, 6)] * 2

    for fields, code, kind in [
        ({"date": 20250230}, "invalidDate", "invalid"),
        ({"date": 20240630}, "formationDate", "scope"),
        ({"integration": "unresolved"}, "integratedOwnership", "missing"),
        ({"foreignParty": True}, "internationalFacts", "missing"),
        ({"unresolved": ["independent valuation needed"]}, "callerFinding", "missing"),
    ]:
        review = run(dict(template, **fields))
        assert (review["status"], review["code"], review["kind"]) == ("review", code, kind)
        assert review["authority"] and review["reason"]
    print(f"{count} exact-allocation cases, nested allocation and structured reviews passed")

    # Keep legal chronology, identity keys, holdings and return records fixed.
    # Only the list presentation of three independently identified owners varies.
    transferred = [(4, 7, 40, 100, 0), (19, 8, 73, 120, 20), (72, 9, 38, 80, 0)]
    people = [dict(owner, id=id_, cash=cash, stockValue=value-cash, issuedClasses=[],
                   lots=[dict(owner["lots"][0], id=lot, value=value, basis=basis,
                              exposure=dict(operating=dict(identity=lot)))])
              for id_, lot, basis, value, cash in transferred]
    table = [dict(owner=p["id"], stockClass=0, shares=shares, votesPerShare=1)
             for p, shares in zip(people, (40, 40, 20))]
    facts = dict(acquirer=dict(name="Acquirer", taxId="A", ownReturn=100),
                 transferors=[dict(owner=p["id"], taxpayer=dict(
                     name=f'Owner {p["id"]}', taxId=str(p["id"]), ownReturn=p["id"])) for p in people],
                 classes=[dict(stockClass=0, valuePerShare=1, venue="neither")],
                 rulings=[], completeAttachmentsOn=[], grandfatheredAgreement=False)
    expected = {4: (40, 0, 40), 19: (73, 20, 93), 72: (38, 0, 38)}

    def amounts(postings):
        return {p["owner"]: (p["aggregateStockBasis"], p["lots"][0]["recognized"],
                            p["lots"][0]["corporateBasis"]) for p in postings}

    pending_people = deepcopy(people)
    borrower = pending_people[1]
    parcel, = borrower["lots"]
    borrower.update(cash=0, debt=20, lots=[
        dict(parcel, value=70, basis=28), dict(parcel, id=10, value=50, basis=45)])
    for order in permutations(range(len(people))):
        complete = run(dict(template, parties=[people[i] for i in order], holdings=table, reporting=facts))
        assert complete["status"] == "qualified" and amounts(complete["postings"]) == expected, complete
        filed = complete["reporting"]
        assert {row["subject"]["taxId"]: row["attachToReturns"] for row in filed["transferorStatements"]} == {
            "4": [4], "19": [19], "72": [72]}, filed
        assert filed["corporationStatement"]["property"]["recognized"] == dict(
            marketValue=120, adjustedBasis=73), filed
        partial = run(dict(template, parties=[pending_people[i] for i in order], holdings=table, reporting=facts))
        assert partial["status"] == "qualifiedGainPending", partial
        pending, = partial["pendingPostings"]
        assert (pending["owner"], pending["exchangeGain"]["total"], pending["settlementReview"]["code"]) == (
            19, 0, "liabilityWeights"), partial
        assert pending["aggregateStockBasis"] == 53, pending
        assert {row["lot"]: (row["lower"], row["upper"]) for row in pending["corporateBasisRanges"]} == {
            8: (28, 28), 10: (45, 45)}, pending
        assert amounts(partial["companion"]["postings"]) == {4: expected[4], 72: expected[72]}, partial
        pending_filing = partial.pop("reporting")
        assert partial == run(dict(template, parties=[pending_people[i] for i in order], holdings=table))
        assert pending_filing["actualReview"] is None, pending_filing
        borrower_filing = next(t for t in pending_filing["transferorStatements"] if t["subject"]["taxId"] == "19")
        assert borrower_filing["attachToReturns"] == [19], borrower_filing
        assert borrower_filing["property"]["other"] == dict(marketValue=120, adjustedBasis=73), borrower_filing
        assert pending_filing["corporationStatement"]["property"]["other"] == dict(
            marketValue=300, adjustedBasis=151), pending_filing

    ordinary = dict(template, parties=pending_people, holdings=table)
    # Another owner requires a 1:2 allocation of $1 boot. The economic
    # result uses thirds, while these forms use original parcel dollars.
    remainders = deepcopy(dict(ordinary, reporting=facts))
    payer = remainders["parties"][0]
    leg, = payer["lots"]
    payer.update(stockValue=89, cash=1, lots=[
        dict(leg, value=30, basis=12), dict(leg, id=11, value=60, basis=24)])
    for factor in (1, 3):
        scaled = deepcopy(remainders)
        for p in scaled["parties"]:
            for field in ("cash", "debt", "stockValue"):
                p[field] *= factor
            for lot in p["lots"]:
                lot["value"] *= factor
                lot["basis"] *= factor
        response = run(scaled)
        if factor == 1:
            assert response["amountDenominator"] == 3, response
        filing = response["reporting"]
        assert filing["actualReview"] is None, filing
        borrower = next(t for t in filing["transferorStatements"] if t["subject"]["taxId"] == "19")
        units = filing["amountDenominator"]
        assert borrower["property"]["other"] == dict(
            marketValue=120*factor*units, adjustedBasis=73*factor*units), filing

    # Net built-in loss prevents the unresolved owner from using this
    # ordinary-liability exception. Complete companion-owner forms survive.
    net_loss = deepcopy(dict(ordinary, reporting=facts))
    net_loss["parties"][1]["lots"][0]["basis"] = 100
    loss = run(net_loss)
    assert loss["status"] == "qualifiedGainPending", loss
    filing = loss["reporting"]
    assert filing["actualReview"]["code"] == "liabilityWeights", filing
    assert filing["corporationStatement"] is None, filing
    assert {t["subject"]["taxId"] for t in filing["transferorStatements"]} == {"4", "72"}, filing

    for allocation in range(21):
        completed = deepcopy(ordinary)
        completed["parties"][1]["debtAllocation"] = [[8, allocation], [10, 20-allocation]]
        row = next(p for p in run(completed)["postings"] if p["owner"] == 19)
        assert row["aggregateStockBasis"] == 53 and {l["lot"]: l["corporateBasis"] for l in row["lots"]} == {
            8: 28, 10: 45}, row

    # Half-unit inputs represent admissible fractional assignments of the
    # original $20 total. The report divides each basis by the same unit.
    fractional = deepcopy(ordinary)
    for p in fractional["parties"]:
        for field in ("cash", "debt", "stockValue"):
            p[field] *= 2
        for lot in p["lots"]:
            lot["value"] *= 2
            lot["basis"] *= 2
    partial = run(fractional)["pendingPostings"][0]
    assert partial["aggregateStockBasis"] == 106, partial
    for split in ((1, 39), (13, 27), (39, 1)):
        fractional["parties"][1]["debtAllocation"] = [[8, split[0]], [10, split[1]]]
        row = next(p for p in run(fractional)["postings"] if p["owner"] == 19)
        assert row["aggregateStockBasis"] == 106 and {l["lot"]: l["corporateBasis"] for l in row["lots"]} == {
            8: 56, 10: 90}, row

    # With §357(b) deemed money, the two lots have different gain ceilings.
    # The same allocations change recognition, stock basis and inside basis.
    avoidance = deepcopy(ordinary)
    avoidance["parties"][1]["avoidance"] = True
    open_weights = run(avoidance)
    assert open_weights["code"] == "liabilityWeights" and "aggregateStockBasis" not in open_weights, open_weights
    for split, gain, stock, inside in [
        ((20, 0), 20, 73, {8: 48, 10: 45}),
        ((0, 20), 5, 58, {8: 28, 10: 50}),
    ]:
        avoidance["parties"][1]["debtAllocation"] = [[8, split[0]], [10, split[1]]]
        row = next(p for p in run(avoidance)["postings"] if p["owner"] == 19)
        assert (row["exchangeGain"]["total"], row["aggregateStockBasis"]) == (gain, stock), row
        assert {l["lot"]: l["corporateBasis"] for l in row["lots"]} == inside, row
    print("Six transferor orders preserve keyed gain, basis, filing and pending results")
    print("Ordinary debt splits preserve exact basis while §357(b) alternatives differ")


def check_preferred_terms(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    original = template["parties"][0]
    ordinary = dict(stockClass=0, shares=80, value=80)
    pref = dict(stockClass=1, shares=20, value=20, limitedPreferred=True, noMeaningfulGrowth=True,
                indexedRate=False, acquiredOrRelinquishedIssuerTradable=False, plannedTradability=False, rights=[])
    holder = dict(original, cash=0, stockValue=80, issuedClasses=[ordinary])
    table = [dict(owner=0,stockClass=0,shares=80,votesPerShare=1),
             dict(owner=0,stockClass=1,shares=20,votesPerShare=0)]
    def evaluate(parties, holdings):
        return cli_json([executable],text=True,
                          input=json.dumps(dict(template,parties=parties,holdings=holdings)))
    def exercise(rights, **terms):
        issue = dict(pref, datedRights=rights)
        issue.update(terms)
        return evaluate([dict(holder,preferredIssues=[issue])],table)
    def gain(rights, **terms):
        result = exercise(rights, **terms)
        return result["postings"][0]["lots"][0]["recognized"]
    base = dict(kind="holderPut", purchaser="issuer", earliestExercise=20250630, remoteAtIssue=False,
                events=[], serviceRecipient=None, reasonableCompensation=False)
    for kind, purchaser, day in product(("holderPut","mandatoryPurchase",True,False),
                                       ("issuer","related267b","related707b","unrelated"),
                                       (20250630,20450629,20450630,20450701)):
        term = {"issuerCall":{"moreLikelyThanNot":kind}} if isinstance(kind,bool) else kind
        assert gain([dict(base,kind=term,purchaser=purchaser,earliestExercise=day)]) == (
            20 if kind is not False and purchaser != "unrelated" and day < 20450630 else 0)
    for event in (["death"],["disability"],["mentalIncompetency"],["death","disability","mentalIncompetency"]):
        for tradable, planned in product((False,True),repeat=2):
            assert gain([dict(base,events=event)],acquiredOrRelinquishedIssuerTradable=tradable,
                        plannedTradability=planned) == (20 if tradable or planned else 0)
    for recipient, employer, reasonable in product(("issuer","related267b","related707b","unrelated",None),
                                                 ("issuer","related267b","unrelated"),(False,True)):
        right = dict(base,events=[{"separation":{"employer":employer}}],serviceRecipient=recipient,
                     reasonableCompensation=reasonable)
        assert gain([right],plannedTradability=True) == (
            0 if reasonable and recipient not in ("unrelated",None) and employer != "unrelated" else 20)
    assert gain([dict(base,events=["death","other"])]) == 20
    assert gain([dict(base,remoteAtIssue=True)]) == 0
    assert gain([dict(base,remoteAtIssue=True)],indexedRate=True) == 20
    for limited, no_growth in product((False,True),repeat=2):
        assert gain([base],limitedPreferred=limited,noMeaningfulGrowth=no_growth) == (20 if limited and no_growth else 0)
    assert gain([dict(base,events=["death"]),base]) == 20
    for day in (20250629,20450229):
        assert exercise([dict(base,earliestExercise=day)])["code"] == "preferredExerciseDate"
    # A preferred-only holder has a taxable disposition under §351(g)(1).
    # Its contemporaneous issue still supplies stock for the aggregate exchange.
    def preferred_filing(common_price, basis, records=(0,1), old_law=False, allow_loss=True, grandfathered=False):
        found = dict(holder,stockValue=common_price,
                     issuedClasses=[dict(ordinary,shares=common_price,value=common_price)],
                     lots=[dict(original["lots"][0],value=common_price)])
        seller = dict(original,id=1,cash=0,stockValue=0,
                      lots=[dict(original["lots"][0],id=1,value=20,basis=basis)],
                      allowableLossLots=[1] if basis > 20 and allow_loss else [],
                      preferredIssues=[dict(pref,indexedRate=True)])
        ownership = [dict(table[0],shares=common_price),dict(table[1],owner=1)]
        report = dict(acquirer=dict(name="Issuer",ownReturn=9),
                      transferors=[dict(owner=i,taxpayer=dict(name=f"Owner {i}",ownReturn=i+10)) for i in records],
                      rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=grandfathered,
                      classes=[dict(stockClass=i,valuePerShare=1,venue="neither") for i in (0,1)])
        data = dict(template,parties=[found,seller],holdings=ownership,reporting=report)
        if old_law:
            data["preferredTransition"] = {"writtenAgreement":{"bindingFrom":19970608,"continuouslyBinding":True}}
        return cli_json([executable],input=json.dumps(data),text=True)

    for basis in (8,20,32):
        settled = preferred_filing(100,basis)
        assert settled["status"] == "mixed", settled
        filed = settled["reporting"]
        assert filed["actualReview"] is None, filed
        assert [s["subject"]["name"] for s in filed["transferorStatements"]] == ["Owner 0","Owner 1"], filed
        seller_statement = filed["transferorStatements"][1]["property"]
        bucket = "other" if basis == 20 else "recognized"
        assert seller_statement[bucket] == dict(marketValue=20,adjustedBasis=basis), filed
        assert filed["corporationStatement"]["property"][bucket]["marketValue"] == (120 if basis==20 else 20), filed
        assert seller_statement["lossDuplication"] == dict(marketValue=0,adjustedBasis=0), filed

    small = preferred_filing(2001,8,records=(0,))
    assert small["reporting"]["actualReview"] is None, small
    assert len(small["reporting"]["transferorStatements"]) == 1, small
    assert small["reporting"]["corporationStatement"]["property"]["recognized"] == dict(marketValue=20,adjustedBasis=8), small
    observed_input_pairs["taxablePreferredFilingThreshold"] = [
        len(settled["reporting"]["transferorStatements"]),
        len(small["reporting"]["transferorStatements"])]
    incomplete = preferred_filing(100,8,records=(0,))
    assert incomplete["reporting"]["actualReview"]["code"] == "reportIdentity", incomplete
    assert incomplete["reporting"]["corporationStatement"] is None, incomplete
    assert len(incomplete["reporting"]["transferorStatements"]) == 1, incomplete
    protected = preferred_filing(100,32,old_law=True)
    assert protected["status"] == "qualified", protected
    assert protected["reporting"]["transferorStatements"][1]["property"]["lossDuplication"] == dict(marketValue=20,adjustedBasis=32), protected
    pending_loss = preferred_filing(100,32,allow_loss=False)
    assert pending_loss["status"] == "mixed", pending_loss
    assert pending_loss["reporting"]["actualReview"]["code"] == "allowableLoss", pending_loss
    assert pending_loss["reporting"]["corporationStatement"] is None, pending_loss
    assert [s["subject"]["name"] for s in pending_loss["reporting"]["transferorStatements"]] == ["Owner 0"], pending_loss
    old_statement = preferred_filing(100,32,allow_loss=False,grandfathered=True)["reporting"]
    assert old_statement["actualReview"] is None, old_statement
    assert old_statement["corporationStatement"]["grandfatheredProperty"] == dict(marketValue=120,adjustedBasis=72), old_statement
    # Section 1.356-7(e), Example 6 supplies the old and new service-stock
    # terms. Exercise its paragraph (c) rule in a direct 2025 §351 exchange.
    separated = [{"separation":{"employer":"issuer"}}]
    old = dict(holder["lots"][0],exposure={"security":{"issuer":12,"issue":3}})
    def replacement_result(history, events=separated, indexed=False, extra_rights=(), source=old):
        received = dict(pref,indexedRate=indexed,datedRights=[
            dict(base,events=events,replacement=history),*extra_rights])
        return evaluate([dict(holder,lots=[source],preferredIssues=[received])],table)
    service = dict(surrenderedLot=old["id"],originalServiceRecipient="issuer",originallyReasonable=True,
                   originalEvents=separated,interveningIssues=[],similarToSurrendered=True)
    for reasonable, old_event, new_event, similar, middle in product(
            (False,True),(separated,["other"]),(separated,["death","other"]),(False,True),("none","similar","changed")):
        chain = [] if middle=="none" else [dict(issuedOn=20150630,similarToPrior=middle=="similar",events=separated)]
        facts = dict(service,originallyReasonable=reasonable,originalEvents=old_event,
                     similarToSurrendered=similar,interveningIssues=chain)
        q, = replacement_result(facts,new_event)["postings"]
        exempt = reasonable and old_event==new_event==separated and similar and middle!="changed"
        assert q["lots"][0]["recognized"] == (0 if exempt else 20)
        assert q["lots"][0]["corporateBasis"] == (40 if exempt else 60)
    for terms in [dict(indexed=True),dict(extra_rights=[base])]:
        assert replacement_result(service,**terms)["postings"][0]["lots"][0]["recognized"] == 20
    assert replacement_result(dict(service,originalServiceRecipient="unrelated"))["postings"][0]["lots"][0]["recognized"] == 20
    assert replacement_result(dict(service,interveningIssues=[dict(issuedOn=20150630,similarToPrior=True,events=[])]))["postings"][0]["lots"][0]["recognized"] == 20
    assert replacement_result(dict(service,surrenderedLot=17))["code"] == "replacementServiceStock"
    assert replacement_result(service,source=holder["lots"][0])["code"] == "replacementServiceStock"
    for days, code in [([20001001],"earlierServiceStatus"),([20260201],"serviceStockDates"),
                       ([20150229],"serviceStockDates"),([20150101,20140101],"serviceStockDates")]:
        chain = [dict(issuedOn=d,similarToPrior=True,events=separated) for d in days]
        assert replacement_result(dict(service,interveningIssues=chain))["code"] == code
    chain = [dict(issuedOn=20001002,similarToPrior=True,events=separated)]
    assert replacement_result(dict(service,interveningIssues=chain))["postings"][0]["lots"][0]["recognized"] == 0
    early = dict(service,interveningIssues=[dict(issuedOn=20001001,similarToPrior=True,events=separated)])
    for old_status in (False,True):
        q, = replacement_result(dict(early,statusAtEffectiveDate=old_status))["postings"]
        assert q["lots"][0]["recognized"] == (0 if old_status else 20)
    assert replacement_result(early,indexed=True)["postings"][0]["lots"][0]["recognized"] == 20
    assert replacement_result(dict(service,statusAtEffectiveDate=True))["code"] == "orphanEarlierServiceStatus"
    # TRA §1014(f)(2) tests the date of the transaction record. The age
    # of the surrendered stock or of a contract for unrelated property is immaterial.
    structured = dict(holder,preferredIssues=[dict(pref,indexedRate=True)])
    def transition(doc, parties=None, holdings=None, **other):
        data = dict(template,parties=parties or [structured],holdings=holdings or table,preferredTransition=doc,**other)
        return cli_json([executable],input=json.dumps(data),text=True)
    for day in (19970607,19970608,19970609):
        for form,on in [("writtenAgreement",True),("writtenAgreement",False),("rulingRequest",True),
                        ("publicAnnouncement",True),("secFiling",True),("secFiling",False)]:
            date_field = {"writtenAgreement":"bindingFrom","rulingRequest":"filedOn",
                          "publicAnnouncement":"announcedOn","secFiling":"filedOn"}[form]
            fields = {date_field:day}
            if form=="secFiling": fields["requiredSolelyByTransaction"] = on
            if form=="writtenAgreement": fields["continuouslyBinding"] = on
            old_law = day <= 19970608 and on
            out = transition({form:fields})
            q, = out["postings"]
            assert q["lots"][0]["recognized"] == (0 if old_law else 20)
            assert q["aggregateStockBasis"] == 40
            assert len(q["stockClasses"]) == (2 if old_law else 1)
    contract = {"writtenAgreement":dict(bindingFrom=19970608,continuouslyBinding=True)}
    agg = dict(original,cash=0,stockValue=0,nonqualifiedPreferred=100)
    assert transition(contract,[agg])["postings"][0]["aggregateStockBasis"] == 40
    assert transition(None,[agg])["status"] == "taxable"
    assert transition(contract,[dict(agg,stockValue=80,nonqualifiedPreferred=20,issuedClasses=[ordinary])])["code"] == "transitionIssueClasses"
    assert transition({"rulingRequest":dict(filedOn=19970229)})["code"] == "preferredTransitionDate"
    assert transition({"publicAnnouncement":dict(announcedOn=20260101)})["code"] == "preferredTransitionDate"
    # JCT's A/B example and versions with outsiders in either share class.
    # Test both orderings, appreciated and deductible loss property, and both
    # sides of the 80% threshold in voting and nonvoting stock.
    for votes, nonvotes, basis, reverse in product((79,80,100),(79,80,100),(4,16),(False,True)):
        a = dict(original,cash=0,stockValue=90,lots=[dict(original["lots"][0],value=90,basis=30)])
        b = dict(original,id=1,cash=0,stockValue=0,preferredIssues=[dict(pref,shares=nonvotes,value=10,indexedRate=True)],
                 lots=[dict(original["lots"][0],id=1,value=10,basis=basis)],allowableLossLots=[1])
        holdings = [dict(owner=i,stockClass=c,shares=n,votesPerShare=v) for i,c,n,v in
                    ((0,0,votes,1),(2,0,100-votes,1),(1,1,nonvotes,0),(2,1,100-nonvotes,0)) if n]
        result = evaluate([b,a] if reverse else [a,b],holdings)
        mixed = votes >= 80 and nonvotes >= 80
        assert result["status"] == ("mixed" if mixed else "taxable"), result
        entries = result["taxablePostings"] if mixed else result["postings"]
        sold, = [p for p in entries if p["owner"] == 1]
        assert sold["assetResults"] == [dict(lot=1,recognized=10-basis,corporateBasis=10)] and sold["stockCost"] == 10
        if mixed:
            comp, = result["qualifiedPostings"]
            assert comp["lots"][0]["recognized"] == 0 and comp["aggregateStockBasis"] == 30
    print("Dated preferred rights, statutory exceptions, JCT mixed founders and control boundaries passed")


def check_sole_owner(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    original = template["parties"][0]
    p = dict(original, stockValue=0, cash=0)
    blocks = [dict(block=i, shares=n, value=5*n, basis=b, acquired=d)
              for i,n,b,d in ((11,1,8,20220101),(12,2,6,20240301))]
    profile = dict(owner=0,stockClass=0,solventBefore=True,priorBlocks=blocks)
    def run(p, facts=profile, **extra):
        x = dict(template,date=20250801,parties=[p],holdings=[dict(owner=0,stockClass=0,shares=3,votesPerShare=1)])
        x.update(soleOwnerContribution=facts, **extra)
        return cli_json([executable],input=json.dumps(x),text=True)
    # AM 2020-005, Situations 1 and 2. With a single old block only the
    # portion attributable to the original January investment dates from then.
    one = dict(profile,priorBlocks=[dict(block=1,shares=3,value=1,basis=1,acquired=20250101)])
    for money in (True,False):
        asset = dict(original["lots"][0],id=7,value=99,basis=99 if money else 30,
                     acquired=20250301,tackable=True)
        if money: asset["exposure"] = "money"
        out = run(dict(p,lots=[asset]),one)
        assert out["status"] == "soleOwnerContribution" and out["amountDenominator"] == 1,out
        block, = out["priorBlocksAfter"]
        assert (block["prior"]["acquired"],block["finalBasis"]) == (20250101,1+asset["basis"])
        assert block["addedPeriods"] == [dict(lot=7,value=99,acquired=20250801 if money else 20250301)]
        assert out["corporateLots"][0]["recognized"] == 0
    filing = dict(acquirer=dict(name="Corp",ownReturn=2),transferors=[dict(owner=0,taxpayer=dict(name="Owner",ownReturn=1))],
                  classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],
                  completeAttachmentsOn=[],grandfatheredAgreement=False)
    for debt, basis, elect, reverse in product((0,37),(20,80,140),(False,True),(False,True)):
        asset = dict(original["lots"][0],id=7,value=100,basis=basis,acquired=20250301,tackable=True)
        party = dict(p,lots=[asset],debt=debt,reduceStock=elect)
        out = run(party,dict(profile,priorBlocks=blocks[::-1] if reverse else blocks),reporting=filing)
        assert out["status"] == "soleOwnerContribution",out
        den = out["amountDenominator"]
        gain = max(0,debt-basis)
        loss = max(0,basis+gain-100)
        increase = basis+gain-debt-(loss if elect else 0)
        asset_row, = out["corporateLots"]
        assert (asset_row["recognized"],asset_row["corporateBasis"]) == (den*gain,den*(basis+gain-(0 if elect else loss)))
        assert out["stockBasisIncrease"] == increase*den
        assert sum(r["basisIncrease"] for r in out["priorBlocksAfter"]) == increase*den
        for after in out["priorBlocksAfter"]:
            shares = after["prior"]["shares"]
            added = Fraction(shares,3)*increase
            assert after["basisIncrease"] == den*added
            assert after["finalBasis"] == after["prior"]["basis"]+den*added
            assert after["addedPeriods"] == [dict(lot=7,value=den*Fraction((100-debt)*shares,3),acquired=20250301)]
        filed = out["reporting"]
        assert len(filed["transferorStatements"])==1
        groups = filed["corporationStatement"]["property"]
        category = "lossDuplication" if loss else "recognized" if gain else "other"
        assert groups[category] == dict(marketValue=100,adjustedBasis=basis)
    # Two added assets give each previously held share three holding periods.
    cash = dict(asset,id=8,value=31,basis=31,exposure="money")
    asset.update(value=82,basis=44)
    party = dict(p,lots=[asset,cash])
    for ordered in ([asset,cash],[cash,asset]):
        out = run(dict(party,lots=ordered))
        den = out["amountDenominator"]
        assert out["stockBasisIncrease"] == 75*den
        for b in out["priorBlocksAfter"]:
            n=b["prior"]["shares"]
            assert {a["lot"]:(a["value"],a["acquired"]) for a in b["addedPeriods"]} == {
                7:(Fraction(82*n,3)*den,20250301),8:(Fraction(31*n,3)*den,20250801)}
    # $120 gross property, two original holding periods, and three old shares.
    # Aggregate basis and the block increments stay fixed as loan tracing changes.
    land = dict(asset,id=7,value=90,basis=40,acquired=20200301)
    machine = dict(asset,id=8,value=30,basis=5,acquired=20240101)
    for debt,land_loan,declared,reverse in product((40,60),(25,30,45),(False,True),(False,True)):
        machine_loan = debt-land_loan
        if not 0 <= machine_loan <= 30:
            continue
        weights = [[7,land_loan],[8,machine_loan]]
        amounts = [[7,90-land_loan],[8,30-machine_loan]]
        ls = [land,machine]
        if reverse:
            weights.reverse()
            amounts.reverse()
            ls.reverse()
        terms = dict(p,lots=ls,debt=debt,debtAllocation=weights)
        facts = dict(profile,equityByLot=amounts if declared else None)
        result = run(terms,facts,reporting=filing)
        den = result["amountDenominator"]
        excess = max(0,debt-45)
        assert result["stockBasisIncrease"] == (45+excess-debt)*den
        assert sum(r["recognized"] for r in result["corporateLots"]) == excess*den
        assert sum(r["corporateBasis"] for r in result["corporateLots"]) == (45+excess)*den
        assert result["reporting"]["corporationStatement"] is not None
        for b in result["priorBlocksAfter"]:
            weight = Fraction(b["prior"]["shares"],3)
            assert b["addedEquityValue"] == (120-debt)*den*weight
            assert b["basisIncrease"] == result["stockBasisIncrease"]*weight
            known = declared or 4*land_loan == 3*debt
            if known:
                assert b["periodReview"] is None
                actual = {r["lot"]:(r["value"],r["acquired"]) for r in b["addedPeriods"]}
                assert actual == {7:((90-land_loan)*den*weight,20200301),8:((30-machine_loan)*den*weight,20240101)}
            else:
                assert b["periodReview"]["code"] == "soleOwnerPeriodWeights" and b["addedPeriods"] == []
        if declared:
            from_equity = run(dict(terms,debtAllocation=[]),facts)
            assert from_equity["priorBlocksAfter"] == result["priorBlocksAfter"]
        same_start = run(dict(terms,lots=[land,dict(machine,acquired=20200301)]),facts)
        assert all(b["commonPeriodStart"] == 20200301 for b in same_start["priorBlocksAfter"])
    for wrong in ([[7,60],[8,30]], [[7,55],[7,25]], [[7,57],[8,23]], [[9,55],[8,25]]):
        result = run(dict(p,lots=[land,machine],debt=40,debtAllocation=[[7,35],[8,5]]),
                     dict(profile,equityByLot=wrong))
        assert result["code"] == "soleOwnerEquityTrace"
    out = run(party,dict(owner=0,stockClass=0,solventBefore=True))
    assert out["priorBlocksAfter"] is None and out["stockBasisIncrease"]==75
    assert run(party,None)["code"]=="existingOwnerContribution"
    assert run(party,dict(profile,solventBefore=False))["kind"]=="gap"
    classes = [dict(owner=0,shares=n,stockClass=i,votesPerShare=1) for i,n in ((0,2),(1,1))]
    no_rights = run(party,holdings=classes)
    assert (no_rights["kind"],no_rights["code"]) == ("missing","soleOwnerClassRights"),no_rights
    changed_rights = run(party,dict(profile,commonIssueEconomicallyUnchanged=False),holdings=classes)
    assert changed_rights["code"] == "soleOwnerRegime",changed_rights
    # Where class labels leave the economics identical, every old share
    # takes its per-share portion of both the basis and each added period.
    regs = [[0,[dict(block=11,shares=2,value=10,basis=8,acquired=20220101)]],
            [1,[dict(block=12,shares=1,value=5,basis=6,acquired=20240301)]]]
    finding = dict(owner=0,stockClass=0,solventBefore=True,commonIssueEconomicallyUnchanged=True)
    for rows in (regs,regs[::-1]):
        exact = run(party,dict(finding,equalRightsClassBlocks=rows),holdings=classes)
        by_register = run(party,dict(finding,equalRightsClassBlocks=rows,commonIssueEconomicallyUnchanged=None),holdings=classes)
        assert exact == by_register,(exact,by_register)
        den = exact["amountDenominator"]
        assert exact["status"] == "soleOwnerContribution" and exact["stockBasisAllocationReview"] is None,exact
        assert exact["stockBasisIncrease"] == exact["aggregateStockBasisIncrease"] == 75*den
        posted = {b["stockClass"]:b for b in exact["priorBlocksAfter"]}
        for cls, shares, book in ((0,2,8),(1,1,6)):
            row = posted[cls]
            assert row["basisIncrease"] == 25*shares*den
            assert row["finalBasis"] == (book+25*shares)*den
            assert {a["lot"]:(a["value"],a["acquired"]) for a in row["addedPeriods"]} == {
                7:(Fraction(82*shares,3)*den,20250301),8:(Fraction(31*shares,3)*den,20250801)}
    unresolved = run(party,finding,holdings=classes)
    assert unresolved["stockBasisAllocationReview"]["code"] == "soleOwnerClassBasis"
    assert sum(r["recognized"] for r in exact["corporateLots"]) == sum(r["recognized"] for r in unresolved["corporateLots"]) == 0
    for bad_register in ([regs[0],regs[0]],
                         [regs[0],[2,regs[1][1]]],
                         [[0,[dict(regs[0][1][0],shares=1)]],regs[1]],
                         [regs[0],[1,[dict(regs[1][1][0],value=6)]]]):
        rejected = run(party,dict(finding,equalRightsClassBlocks=bad_register),holdings=classes)
        assert rejected["code"] == "soleOwnerClassRegister", rejected
    # FSA 200028004, issue 2. The senior liquidation claim is fixed per share.
    # Apply its class-rights analysis separately from the economic waterfall.
    def check_fixed_senior():
        old_common = [dict(block=11,shares=1,basis=6,value=10,acquired=20220101),
                      dict(block=12,shares=2,basis=9,value=20,acquired=20240101)]
        old_senior = [dict(block=99,shares=2,basis=75,value=86,acquired=20210101)]
        cap = [dict(owner=0,stockClass=i,shares=n,votesPerShare=v) for i,n,v in ((0,3,0),(1,2,1))]
        cash = dict(original["lots"][0],id=7,exposure="money",value=20,basis=20)
        party = dict(p,lots=[cash])
        senior = dict(stockClass=1,priorityPerShare=50,onlyFixedLiquidationPreference=True,
                      commonIssueLeavesClassRightsUnchanged=True,priorBlocks=old_senior)
        holder = dict(profile,priorBlocks=old_common)
        def capitalization(prior=60,change=20,component=4,record=holder,held=cap,person=party,**kwargs):
            rights = dict(senior,netLiquidationBefore=prior,netLiquidationAfter=prior+change)
            rights.update(commonComponentByLot=None if component is None else [[7,component]])
            rights.update(kwargs)
            return run(person,record,soleOwnerFixedSenior=rights,holdings=held)
        def amounts(snapshot,den):
            return [Fraction(snapshot[k],den) for k in ("preferred","common")]
        pair = []
        for before in (60,110,80,99,100,-30,-10,0):
            result = capitalization(before)
            assert result["status"] == "fixedSeniorContribution",result
            den,c = result["amountDenominator"],result["classes"]
            assert result["stockBasisIncrease"] == 20*den and c["priority"] == 100*den
            assert amounts(c["beforeTransfer"],den) == [min(100,max(0,before)),max(0,before-100)]
            assert amounts(c["afterTransfer"],den) == [min(100,max(0,before+20)),max(0,before+20-100)]
            assert c["preferred"][0]["basis"] == 75*den and c["preferred"][0]["acquired"] == 20210101
            assert [(b["prior"]["block"],b["prior"]["acquired"]) for b in c["common"]] == [(11,20220101),(12,20240101)]
            for old,b in zip(old_common,c["common"]):
                expected = Fraction(20*old["shares"],3)
                assert Fraction(b["addedBasis"],den) == expected
                assert Fraction(b["closingBasis"],den) == old["basis"]+expected
                period, = b["addedPeriods"]
                assert (period["lot"],period["acquired"]) == (7,20250801)
                assert Fraction(period["value"],den) == Fraction(4*old["shares"],3)
            assert sum(b["addedBasis"] for b in c["common"]) == 20*den and c["periodReview"] is None
            if before in (60,110):
                pair.append((c["afterTransfer"]["preferred"]-c["beforeTransfer"]["preferred"])//den)
        observed_input_pairs["seniorShareValue"] = pair
        # Actual issues fall under Reg. §1.358-2(b)(2). Keep old blocks out
        # of the allocation; both new classes qualify and the total price is $20.
        # In this pair the old three common and two preferred are together
        # worth $45. Actual issue adds one $5 common and one $15 preferred:
        # four $5 common and three $15 preferred then total $65.
        initial = dict(holder,priorBlocks=[dict(b,value=5*b["shares"]) for b in old_common])
        old = capitalization(prior=0,record=initial,priorBlocks=[dict(old_senior[0],value=30)])
        old_pref = old["classes"]["preferred"][0]["basis"] // old["amountDenominator"]
        received = [dict(stockClass=i,shares=1,value=v) for i,v in ((0,5),(1,15))]
        actual = run(dict(party,stockValue=20,issuedClasses=received),None,
                     holdings=[dict(h,shares=h["shares"]+1) for h in cap])
        issued = {b["stockClass"]:b["basis"] for b in actual["postings"][0]["stockClasses"]}
        assert actual["status"]=="qualified" and issued=={0:5,1:15},actual
        observed_input_pairs["issuedPreferredCapital"] = [old_pref-75,issued[1]]
        unknown = capitalization(component=None)["classes"]
        assert all(b["addedPeriods"] is None for b in unknown["common"]) and unknown["periodReview"]["code"] == "classHoldingValues"
        assert unknown["sourceDates"] == [[7,20250801]]
        assert capitalization(record=dict(holder,priorBlocks=None))["classes"]["common"] is None
        assert capitalization(change=19)["code"] == "fixedSeniorTrace"
        assert capitalization(change=-1)["code"] == "fixedSeniorTrace"
        assert capitalization(onlyFixedLiquidationPreference=False)["code"] == "soleOwnerRegime"
        assert capitalization(commonIssueLeavesClassRightsUnchanged=False)["code"] == "soleOwnerRegime"
        for override in (dict(priorBlocks=[]),dict(priorityPerShare=0),dict(stockClass=0),
                         dict(commonComponentByLot=[[8,4]]),dict(commonComponentByLot=[[7,21]]),
                         dict(priorBlocks=[dict(old_senior[0],block=11)])):
            assert capitalization(**override)["code"] == "fixedSeniorTrace"
        # An appreciated noncash contribution brings its own basis and acquisition date.
        asset = dict(cash,exposure={"operating":{"identity":88}},acquired=20230501,value=20,basis=7)
        swapped = capitalization(component=17,held=cap[::-1],person=dict(p,lots=[asset]))
        assert swapped["stockBasisIncrease"] == 7*swapped["amountDenominator"]
        assert swapped["classes"]["sourceDates"] == [[7,20230501]]
        assert capitalization(held=[cap[0],dict(cap[1],owner=3)])["code"] == "fixedSeniorTrace"
        pref = dict(senior,netLiquidationBefore=60,netLiquidationAfter=80)
        report = dict(filing,classes=[dict(stockClass=i,valuePerShare=v,venue="neither") for i,v in ((0,10),(1,43))])
        filed = run(party,holder,soleOwnerFixedSenior=pref,holdings=cap,reporting=report)
        assert len(filed["reporting"]["transferorStatements"])==1,filed
        assert run(party,None,soleOwnerFixedSenior=pref,holdings=cap)["code"]=="fixedSeniorTrace"
    check_fixed_senior()
    for bs in ([],[blocks[0],blocks[0]], [blocks[0],dict(blocks[1],value=11)],
               [blocks[0],dict(blocks[1],acquired=20260101)]):
        assert run(party,dict(profile,priorBlocks=bs))["code"]=="soleOwnerBlocks"
    for business_exception, expected in ((True,95),(False,80)):
        terms = dict(p,lots=[dict(asset,value=100,basis=95)],deductibleDebt=20,
            transferredBusinessException=business_exception)
        result = run(terms)
        assert result["status"] == "soleOwnerContribution",result
        den = result["amountDenominator"]
        assert result["stockBasisIncrease"] == expected*den,result
        assert result["corporateLots"][0]["recognized"] == 0,result
        assert sum(r["addedEquityValue"] for r in result["priorBlocksAfter"]) == 80*den,result
    pending_basis = run(dict(p,debt=80,lots=[dict(asset,id=7,value=60,basis=10),
        dict(asset,id=8,value=60,basis=20),dict(cash,id=9,value=25,basis=25)]))
    assert pending_basis["status"] == "qualifiedGainPending",pending_basis
    q, = pending_basis["pendingPostings"]
    assert q["exchangeGain"]["total"] == 25*pending_basis["amountDenominator"],pending_basis
    assert q["aggregateStockBasis"] == 0,pending_basis
    outsiders = [dict(owner=i,shares=n,stockClass=0,votesPerShare=1) for i,n in ((0,2),(1,1))]
    assert run(party,holdings=outsiders)["code"]=="soleOwnerHoldings"
    assert run(dict(p,lots=[asset],cash=82))["code"]=="soleOwnerHoldings"
    zero_equity = run(dict(p,lots=[asset],debt=82))
    assert zero_equity["code"] == "soleOwnerRegime" and "without an equity increment" in zero_equity["reason"], zero_equity
    pre_insolvent = run(party,dict(profile,solventBefore=False))
    assert pre_insolvent["code"] == "soleOwnerRegime" and "post-contribution solvency" in pre_insolvent["reason"], pre_insolvent
    print("Sole-owner cash, appreciated and loss property, existing common blocks, liability gain and exact holding-period increments passed")


def check_property_barters(executable: Path) -> None:
    template = cli_json([executable,"--example"])
    original = template["parties"][0]
    def lot(i,price,basis):
        return dict(original["lots"][0],id=i,value=price,basis=basis,exposure={"operating":{"identity":i}})
    a = dict(original,id=0,lots=[lot(1,100,40)],stockValue=0,cash=0,otherBoot=100,
             distributedAssets=[dict(lot=8,value=100,basis=60)])
    b = dict(original,id=1,lots=[lot(2,400,120)],stockValue=400,cash=0)
    use = dict(relinquished=True,replacement=True,lossAllowed=True)
    def terms(kind,**changes):
        row = dict(surrenderedLot=1,receivedLot=8,surrenderedKind=kind,receivedKind=kind,
                   transferor=use,corporation=use,unrelated=True)
        return dict(row,**changes)
    def run(sellers,shares=80,holdings=None,**extra):
        table = [dict(owner=j,stockClass=0,shares=k,votesPerShare=1) for j,k in ((1,shares),(2,100-shares)) if k]
        return cli_json([executable],input=json.dumps(dict(template,parties=sellers,holdings=table if holdings is None else holdings,**extra)),text=True)
    filing = dict(acquirer=dict(name="V",ownReturn=9),transferors=[
        dict(owner=1,taxpayer=dict(name="B",ownReturn=8))],classes=[dict(stockClass=0,valuePerShare=5,venue="neither")],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    pair = []
    for kind,results in (("equipment",(60,100,40,100)),("usLand",(0,40,0,60))):
        seller = dict(a,propertyBarters=[terms(kind)])
        for persons in ([seller,b],[b,seller]):
            out = run(persons,reporting=filing)
            assert out["status"]=="propertyBarters" and out["untracedContracts"]==[],out
            swap, = out["barters"]
            assert (swap["owner"],swap["surrenderedLot"],swap["receivedLot"])==(0,1,8)
            t,c = swap["transferor"],swap["corporation"]
            assert (t["recognized"],t["replacementBasis"],c["recognized"],c["replacementBasis"])==results
            assert (t["realized"],c["realized"])==(60,40)
            q, = out["companion"]["postings"]
            assert q["owner"]==1 and q["aggregateStockBasis"]==120 and q["lots"][0]["corporateBasis"]==120
            assert q["lots"][0]["recognized"]==0 and out["companion"]["status"]=="qualified"
            form, = out["reporting"]["transferorStatements"]
            assert form["subject"]["name"]=="B"
        pair.append(t["recognized"])
    observed_input_pairs["operatingBarterRealty"] = pair
    # The validated barter owner has old shares but receives no issuer stock.
    # Only the uncertain fourth owner's old shares can augment the founder.
    swap_owner = dict(a,propertyBarters=[terms("equipment")])
    unknown = dict(original,id=3,stockValue=0,cash=10,debt=20,otherBoot=60,lots=[lot(4,90,70)])
    for voting, nonvoting, reverse in product((79,80),(79,80),(False,True)):
        table = [dict(owner=owner,stockClass=cls,shares=shares,votesPerShare=1-cls)
                 for cls,bound in enumerate((voting,nonvoting))
                 for owner,shares in ((0,100-bound),(1,70),(3,bound-70))]
        people = [swap_owner,b,unknown]
        result = run(people[::-1] if reverse else people,holdings=table[::-1] if reverse else table)
        assert result["status"] == "propertyBarters" and result["untracedContracts"] == [], result
        swap, = result["barters"]
        assert (swap["owner"],swap["transferor"]["recognized"],swap["corporation"]["recognized"]) == (0,60,40), swap
        issue = result["companion"]
        if voting == nonvoting == 80:
            assert issue["status"] == "pendingStocklessDisposition", issue
        else:
            assert issue["status"] == "stocklessOperatingTransfer", issue
            assert issue["review"]["code"] == "stocklessOperatingConsideration", issue
            assert issue["transfers"] == [dict(owner=3,lots=[4],debt=20)], issue
            founder, = issue["companion"]["postings"]
            assert founder["owner"] == 1 and founder["assetResults"] == [
                dict(lot=2,recognized=280,corporateBasis=400)], founder

    below = [dict(h,shares={0:21,3:9}.get(h["owner"],h["shares"])) for h in table]
    # An inferred one-for-one barter classification has no explicit contract.
    issued_b = dict(b,issuedClasses=[dict(stockClass=0,shares=70,value=400)])
    inferred = run([a,issued_b,unknown],holdings=below)
    assert inferred["status"] == "propertyBarters", inferred
    assert inferred["companion"]["status"] == "pendingStocklessDisposition", inferred
    assert inferred["companion"]["determinedCompanion"] is None, inferred
    # An actual, separately traced zero-FMV issue could count the barter
    # owner's old stock. The price trace alone cannot rule that owner out.
    mixed = dict(swap_owner,lots=swap_owner["lots"]+[lot(5,0,10)],allowableLossLots=[5],
                 zeroValueFacts=[dict(lot=5,title={"exchangedForStock":dict(stockClass=0,shares=1)})])
    separate = run([mixed,b,unknown],holdings=below)
    assert separate["status"] == "propertyBarters", separate
    assert separate["barters"][0]["transferor"]["recognized"] == 60, separate
    assert separate["companion"]["status"] == "pendingStocklessDisposition", separate

    missing = run([a,b])
    row, = missing["barters"]
    assert missing["companion"]["status"]=="qualified"
    for side,ordinary,carry in (("transferor",60,40),("corporation",40,60)):
        r = row[side]
        assert r["recognized"] is None and r["replacementBasis"] is None
        assert r["ifTaxable"]==dict(recognized=ordinary,replacementBasis=100)
        assert r["ifQualifying"]==dict(recognized=0,replacementBasis=carry)
    declined = run([dict(a,propertyBarters=[terms("usLand",corporation=dict(use,replacement=False))]),b])
    one, = declined["barters"]
    assert one["transferor"]["recognized"]==0 and one["corporation"]["recognized"]==40
    unknown_related = run([dict(a,propertyBarters=[terms("usLand",unrelated=False)]),b])["barters"][0]
    assert unknown_related["corporation"]["qualifies1031"] is None
    foreign = dict(a,propertyBarters=[terms("usLand",receivedKind="foreignLand")])
    assert run([foreign,b])["barters"][0]["transferor"]["qualifies1031"] is False
    for like in (False,True,None):
        f = dict(a,propertyBarters=[terms("foreignLand",foreignInterestsLikeKind=like)])
        assert run([f,b])["barters"][0]["transferor"]["qualifies1031"] is like
    # The ordinary purchase and a qualifying exchange are evaluated on each
    # side independently, including boot, gain below boot, and built-in loss.
    n = 0
    for source,issuer,ab,vb,kind in product((60,100),(60,100),(10,80,150),(10,80,150),("equipment","usLand")):
        to_a,to_v = max(0,source-issuer),max(0,issuer-source)
        money = [dict(lot(3,to_v,to_v),exposure="money")] if to_v else []
        p = dict(a,lots=[lot(1,source,ab),*money],otherBoot=issuer,cash=to_a,
                 distributedAssets=[dict(lot=8,value=issuer,basis=vb)],propertyBarters=[terms(kind)])
        out = run([p,b],shares=79)
        swap, = out["barters"]
        assert out["companion"]["status"]=="taxable"
        assert (swap["cashToOwner"],swap["cashToCorporation"])==(to_a,to_v)
        for who,old,acquired,paid,received in (("transferor",ab,issuer,to_v,to_a),("corporation",vb,source,to_a,to_v)):
            realized = acquired+received-old-paid
            gain = min(max(0,realized),received) if kind=="usLand" else realized
            basis = old+paid-received+gain if kind=="usLand" else acquired
            side = swap[who]
            assert (side["realized"],side["recognized"],side["replacementBasis"])==(realized,gain,basis)
        n += 1
    assert n==72
    second = dict(a,lots=[lot(1,100,40),lot(4,50,20)],otherBoot=150,
                  distributedAssets=[dict(lot=8,value=100,basis=60),dict(lot=9,value=50,basis=30)])
    first_terms=terms("usLand")
    other_terms=terms("equipment",surrenderedLot=4,receivedLot=9)
    for rows in ([first_terms,other_terms],[other_terms,first_terms]):
        out = run([dict(second,propertyBarters=rows),b])
        assert sorted((s["surrenderedLot"],s["transferor"]["recognized"]) for s in out["barters"])==[(1,0),(4,30)]
    for inputs in ([first_terms],[first_terms,first_terms],[first_terms,dict(other_terms,receivedLot=99)]):
        assert run([dict(second,propertyBarters=inputs),b])["code"]=="barterTrace"
    untraced = run([second,b])
    assert untraced["companion"]["status"]=="qualified" and untraced["barters"]==[]
    assert untraced["untracedContracts"][0]["review"]["code"]=="barterContracts"
    assert run([dict(a,distributedAssets=None),b])["companion"]["status"]=="qualified"
    for size,finding in product((400,401),(None,False,True)):
        stock = dict(lot(2,size,120),exposure={"security":{"issuer":22,"issue":0}})
        investor = dict(b,lots=[stock],stockValue=size)
        result = run([dict(a,propertyBarters=[terms("equipment")]),investor],
                     investment=dict(template["investment"],existingPoolDiversifies=finding))
        assert result["barters"][0]["transferor"]["recognized"]==60
        other = result["companion"]
        if size==401 and finding is None:
            assert other["code"]=="poolExposureChange"
        else:
            assert other["status"]==("taxable" if size==401 and finding else "qualified")
    assert run([a])["companion"] is None
    assert run([a],bankruptcyStockUsed=0)["code"] == "absentPlan"
    assert run([a],distributor355=0)["code"] == "unmatchedDistributor"
    # Same closing cap table. The single share held by the cash payer counts
    # for group control only if its owner exchanged property for issuer stock.
    cash = dict(lot(1,5,5),exposure="money")
    founder = dict(b,stockValue=395,lots=[lot(2,395,115)])
    cash_terms = terms("usMoney",receivedKind="equipment")
    buyer = dict(a,otherBoot=5,lots=[cash],distributedAssets=[dict(lot=8,value=5,basis=3)],
                 propertyBarters=[cash_terms])
    subscriber = dict(original,id=0,stockValue=5,cash=0,lots=[cash])
    table = [dict(owner=i,stockClass=0,shares=count,votesPerShare=1) for i,count in enumerate((1,79,20))]
    pair = []
    for party in (buyer,subscriber):
        for persons in ([party,founder],[founder,party]):
            result = run(persons,holdings=table)
            companion = result.get("companion",result)
            q = next(q for q in companion["postings"] if q["owner"]==1)
            if party is buyer:
                assert companion["status"] == "taxable" and q["stockCost"] == 395
                g = q["assetResults"][0]["recognized"]
                sale, = result["barters"]
                assert sale["cashToCorporation"] == 5 and sale["cashToOwner"] == 0
                assert sale["corporation"]["recognized"] == 2 and sale["corporation"]["replacementBasis"] == 5
                assert sale["transferor"]["recognized"] == 0 and sale["transferor"]["replacementBasis"] == 5
            else:
                assert companion["status"] == "qualified" and q["aggregateStockBasis"] == 115
                g = q["lots"][0]["recognized"]
            assert g == (280 if party is buyer else 0)
        pair.append(g)
    observed_input_pairs["cashBuyerOrSubscriber"] = pair
    for parcel,cost,allowed in product(("equipment","usLand"),(3,5,8),(True,False,None)):
        contract = dict(cash_terms,receivedKind=parcel,corporation=dict(lossAllowed=allowed))
        p = dict(buyer,propertyBarters=[contract],distributedAssets=[dict(lot=8,value=5,basis=cost)])
        row, = run([p,b])["barters"]
        expected = 5-cost if cost<=5 or allowed else (0 if allowed is False else None)
        assert row["corporation"]["recognized"] == expected and row["transferor"]["qualifies1031"] is False
    for bad in (dict(buyer,propertyBarters=[dict(cash_terms,receivedKind="unknown")]),
                dict(a,propertyBarters=[cash_terms])):
        assert run([bad,b])["code"] == "barterTrace"
    standalone = dict(filing,transferors=[])
    assert run([a],reporting=standalone)["reporting"]["transferorStatements"] == []
    assert run([a],reporting=dict(standalone,saleClosings304=[]))["reporting"]["code"] == "unexpectedDeemedReport"
    seller_record = dict(owner=0,taxpayer=dict(name="A",ownReturn=3))
    repeated = dict(filing,transferors=[*filing["transferors"],seller_record,seller_record])
    assert run([a,b],reporting=repeated)["reporting"]["code"] == "reportIdentity"
    machines = dict(a,lots=[lot(1,100,40),lot(6,200,80)],cash=30,otherBoot=240,debt=30,
        distributedAssets=[dict(lot=8,value=60,basis=20),dict(lot=9,value=180,basis=70)],
        debtAllocation=[[1,10],[6,20]],propertyBarters=[
            dict(first_terms,surrenderedKind="equipment",receivedKind="equipment"),
            dict(first_terms,surrenderedLot=6,receivedLot=9,surrenderedKind="equipment",receivedKind="equipment")])
    for contracts in (machines["propertyBarters"],machines["propertyBarters"][::-1]):
        result = run([dict(machines,propertyBarters=contracts),b])
        assert result["status"] == "propertyBarters" and result["companion"]["status"] == "qualified",result
        one,two = sorted(result["barters"],key=lambda r:r["surrenderedLot"])
        assert [(r["cashToOwner"],r["liabilityAssumed"],r["transferor"]["recognized"],
                 r["corporation"]["recognized"],r["corporation"]["replacementBasis"]) for r in (one,two)] == [
                    (30,10,60,40,100),(0,20,120,110,200)],result
    # A separately priced land exchange treats the single assumed mortgage
    # as boot to the relieved owner, net of that owner's cash payment.
    for replacement,corp_basis,owner_cash,corp_cash,expected in (
            (95,60,0,5,(5,40,5,70)), (80,60,10,0,(20,40,0,80))):
        money = [dict(lot(3,corp_cash,corp_cash),exposure="money")] if corp_cash else []
        land = dict(a,lots=[lot(1,100,40),*money],cash=owner_cash,debt=10,otherBoot=replacement,
            debtAllocation=[[1,10]],distributedAssets=[dict(lot=8,value=replacement,basis=corp_basis)],
            propertyBarters=[terms("usLand")])
        result = run([land,b])
        assert result["status"] == "propertyBarters" and result["companion"]["status"] == "qualified",result
        swap, = result["barters"]
        assert (swap["cashToOwner"],swap["cashToCorporation"],swap["liabilityAssumed"]) == (owner_cash,corp_cash,10)
        owner,corp = swap["transferor"],swap["corporation"]
        assert (owner["recognized"],owner["replacementBasis"],corp["recognized"],corp["replacementBasis"]) == expected,swap
        taxable = dict(land,propertyBarters=[terms("equipment",receivedKind="usLand")])
        swap, = run([taxable,b])["barters"]
        assert (swap["transferor"]["recognized"],swap["transferor"]["replacementBasis"]) == (60,replacement),swap
        assert (swap["corporation"]["recognized"],swap["corporation"]["replacementBasis"]) == (replacement-corp_basis,100),swap
    assert run([dict(machines,debtAllocation=[[1,10],[1,20]]),b])["code"] == "barterTrace"
    assert run([dict(a,propertyBarters=[first_terms],debt=2),b])["code"]=="barterTrace"
    # The same owner swaps equipment and separately buys issuer shares
    # with another valued parcel. Both contract prices are reconciled.
    two_prices = dict(a,stockValue=60,issuedClasses=[dict(stockClass=0,shares=12,value=60)],
        cash=30,debt=10,otherBoot=60,debtAllocation=[[1,10]],lots=[lot(1,100,40),lot(6,60,10)],
        distributedAssets=[dict(lot=8,value=60,basis=30)],propertyBarters=[terms("equipment",
            independentPrice=dict(closingReference="Equipment swap schedule and separate subscription",stockLots=[6]))])
    dual_reporting = dict(filing,transferors=[dict(owner=0,taxpayer=dict(name="A",ownReturn=7)),
                                               *filing["transferors"]])
    # Matching FMV totals cannot substitute for the contract's express
    # assignment of each kind of consideration to a different parcel.
    ambiguous_price = dict(two_prices,propertyBarters=[terms("equipment")])
    out = run([ambiguous_price,b])
    assert (out["kind"],out["code"]) == ("gap","barterInteraction"),out
    wrong_price = dict(two_prices,propertyBarters=[terms("equipment",
        independentPrice=dict(closingReference="Wrong subscription parcel",stockLots=[1]))])
    orphaned = dict(a,propertyBarters=[terms("equipment",
        independentPrice=dict(closingReference="No subscribed stock was issued",stockLots=[]))])
    for invalid in (wrong_price,orphaned):
        out = run([invalid,b])
        assert (out["kind"],out["code"]) == ("invalid","barterTrace"),out
    for founder_shares in (67,68):
        founder_value = founder_shares*5
        subscriber = dict(b,stockValue=founder_value,lots=[lot(2,founder_value,120)],
                          issuedClasses=[dict(stockClass=0,shares=founder_shares,value=founder_value)])
        holdings = [dict(owner=j,stockClass=0,shares=n,votesPerShare=1)
                    for j,n in ((0,12),(1,founder_shares),(2,88-founder_shares))]
        for parties in ([two_prices,subscriber],[subscriber,two_prices]):
            result = run(parties,holdings=holdings,reporting=dual_reporting)
            assert result["status"] == "propertyBarters",result
            swap, = result["barters"]
            assert (swap["owner"],swap["surrenderedLot"],swap["receivedLot"]) == (0,1,8)
            assert (swap["transferor"]["recognized"],swap["corporation"]["recognized"]) == (60,30),swap
            stock_issue = result["companion"]
            assert stock_issue["status"] == ("qualified" if founder_shares == 68 else "taxable"),stock_issue
            owner = next(p for p in stock_issue["postings"] if p["owner"] == 0)
            if founder_shares == 68:
                assert [(p["lot"],p["recognized"],p["corporateBasis"]) for p in owner["lots"]] == [(6,0,10)],owner
                assert {p["subject"]["name"] for p in result["reporting"]["transferorStatements"]} == {"A","B"},result
            else:
                assert owner["assetResults"] == [dict(lot=6,recognized=50,corporateBasis=60)],owner
    # Stock and equipment pay for the same parcel, so there is no second
    # exchange to split off. Section 1031 remains a live issue for realty.
    shared = dict(a,lots=[lot(1,100,20)],stockValue=40,otherBoot=60,
        issuedClasses=[dict(stockClass=0,shares=8,value=40)],
        distributedAssets=[dict(lot=8,value=60,basis=20)])
    for founder_shares in (71,72):
        price = founder_shares*5
        subscriber = dict(b,stockValue=price,lots=[lot(2,price,120)],
                          issuedClasses=[dict(stockClass=0,shares=founder_shares,value=price)])
        ownership = [dict(owner=j,stockClass=0,shares=n,votesPerShare=1)
                     for j,n in ((0,8),(1,founder_shares),(2,92-founder_shares))]
        for kinds in (("equipment","equipment"),("usLand","equipment"),("equipment","usLand")):
            priced = dict(shared,propertyBarters=[terms(kinds[0],receivedKind=kinds[1])])
            for parties in ([priced,subscriber],[subscriber,priced]):
                out = run(parties,holdings=ownership,reporting=dual_reporting)
                assert out["status"] == ("qualified" if founder_shares==72 else "taxable"),out
                seller = next(p for p in out["postings"] if p["owner"]==0)
                distributed, = seller["distributedAssetPostings"]
                assert (distributed["lot"],distributed["recipientBasis"],distributed["corporateRealized"]) == (8,60,40),seller
                if founder_shares == 72:
                    assert (seller["exchangeGain"]["section351b"],seller["aggregateStockBasis"],
                            seller["lots"][0]["corporateBasis"],distributed["recognized311"]) == (60,20,80,40),seller
                    assert {p["subject"]["name"] for p in out["reporting"]["transferorStatements"]} == {"A","B"},out
                else:
                    assert seller["assetResults"] == [dict(lot=1,recognized=80,corporateBasis=100)],seller
                    assert seller["stockCost"] == 40 and seller["corporateBootRealized"] == 40,seller
        if founder_shares == 72:
            dual_realty = dict(shared,propertyBarters=[terms("usLand")])
            for parties in ([dual_realty,subscriber],[subscriber,dual_realty]):
                pending = run(parties,holdings=ownership)
                assert (pending["kind"],pending["code"]) == ("gap","barterInteraction"),pending
                assert "which boot rule governs the single exchange" in pending["reason"],pending
        loss_property = dict(shared,propertyBarters=[terms("equipment")],
                             distributedAssets=[dict(lot=8,value=60,basis=75)])
        loss = run([loss_property,subscriber],holdings=ownership)
        seller = next(p for p in loss["postings"] if p["owner"]==0)
        distributed, = seller["distributedAssetPostings"]
        assert (distributed["recipientBasis"],distributed["corporateRealized"]) == (60,-15),seller
        assert distributed["recognized311"] == (0 if founder_shares==72 else None),seller
        if founder_shares==71:
            assert seller["corporateBootRealized"] == -15,seller
        loss_lot = dict(shared,lots=[lot(1,100,120)])
        if founder_shares == 72:
            for elected,stock_basis,inside in ((False,60,100),(True,40,120)):
                candidate = dict(loss_lot,reduceStock=elected,propertyBarters=[terms("equipment")])
                posted = run([candidate,subscriber],holdings=ownership)
                assert posted["status"] == "qualified",posted
                seller = next(p for p in posted["postings"] if p["owner"]==0)
                assert (seller["exchangeGain"]["section351b"],seller["aggregateStockBasis"],
                        seller["lots"][0]["corporateBasis"]) == (0,stock_basis,inside),seller
        else:
            for allowed in (True,False,None):
                record = terms("equipment",transferor=dict(use,lossAllowed=allowed),unrelated=allowed)
                candidate = dict(loss_lot,propertyBarters=[record],
                    section267CashLossLots=[1] if allowed is False else None)
                posted = run([candidate,subscriber],holdings=ownership)
                if allowed is None:
                    assert (posted["kind"],posted["code"]) == ("missing","allowableLoss"),posted
                else:
                    seller = next(p for p in posted["postings"] if p["owner"]==0)
                    assert seller["assetResults"] == [
                        dict(lot=1,recognized=-20 if allowed else 0,corporateBasis=100)],seller
        priced_land = dict(shared,propertyBarters=[first_terms])
        if founder_shares == 72:
            pending = run([priced_land,subscriber],holdings=ownership)
            assert (pending["kind"],pending["code"]) == ("gap","barterInteraction"),pending
        else:
            short = [dict(h,shares=n) for h,n in zip(ownership,(7,71,22))]
            invalid_stock_register = run([priced_land,subscriber],holdings=short)
            assert (invalid_stock_register["kind"],invalid_stock_register["code"]) == (
                "invalid","barterTrace"),invalid_stock_register
            for debt,issuer_qualifies,reverse in product((0,10),(True,False,None),(False,True)):
                contract = dict(first_terms,corporation=dict(use,replacement=issuer_qualifies))
                owner = dict(priced_land,otherBoot=60-debt,debt=debt,
                    debtAllocation=[[1,debt]] if debt else [],
                    distributedAssets=[dict(lot=8,value=60-debt,basis=20)],propertyBarters=[contract])
                parties = [owner,subscriber]
                result = run(parties[::-1] if reverse else parties,
                             holdings=ownership,reporting=dual_reporting)
                assert result["status"] == "propertyBarters",result
                posting, = result["barters"]
                transferor,issuer = posting["transferor"],posting["corporation"]
                assert posting["stockReceivedBasis"] == 40 and posting["liabilityAssumed"] == debt,posting
                assert (transferor["realized"],transferor["recognized"],transferor["replacementBasis"]) == (
                    80,40+debt,20),posting
                realized = 40-debt
                assert issuer["realized"] == realized,posting
                assert issuer["qualifies1031"] is issuer_qualifies,posting
                if issuer_qualifies is None:
                    assert (issuer["recognized"],issuer["replacementBasis"]) == (None,None),posting
                    assert issuer["ifQualifying"] == dict(recognized=0,replacementBasis=60+debt),posting
                    assert issuer["ifTaxable"] == dict(recognized=realized,replacementBasis=100),posting
                else:
                    assert (issuer["recognized"],issuer["replacementBasis"]) == (
                        (0,60+debt) if issuer_qualifies else (realized,100)),posting
                assert result["companion"]["status"] == "taxable",result
                assert result["reporting"]["corporationStatement"] is None,result
            loss = dict(priced_land,lots=[lot(1,100,120)])
            result = run([loss,subscriber],holdings=ownership)
            swap, = result["barters"]
            assert (swap["transferor"]["recognized"],swap["transferor"]["replacementBasis"]) == (0,80),swap
            taxable_owner = dict(priced_land,propertyBarters=[
                dict(first_terms,transferor=dict(use,relinquished=False))])
            result = run([taxable_owner,subscriber],holdings=ownership)
            swap, = result["barters"]
            assert (swap["transferor"]["recognized"],swap["transferor"]["replacementBasis"]) == (80,60),swap
            assert (swap["corporation"]["recognized"],swap["corporation"]["replacementBasis"]) == (0,60),swap
            for loss_allowed in (True,False,None):
                loss_use = dict(use,relinquished=False,lossAllowed=loss_allowed)
                both_losses = dict(loss,distributedAssets=[dict(lot=8,value=60,basis=75)],
                    propertyBarters=[dict(first_terms,transferor=loss_use,corporation=loss_use)])
                result = run([both_losses,subscriber],holdings=ownership)
                swap, = result["barters"]
                expected = (None,None) if loss_allowed is None else ((-20,-15) if loss_allowed else (0,0))
                assert (swap["transferor"]["recognized"],swap["corporation"]["recognized"]) == expected,swap
            majority_ownership = [dict(h,shares=n) for h,n in zip(ownership,(60,19,21))]
            minority_issue = dict(b,stockValue=95,lots=[lot(2,95,50)],
                                 issuedClasses=[dict(stockClass=0,shares=19,value=95)])
            conditional = run([priced_land,minority_issue],holdings=majority_ownership)
            swap, = conditional["barters"]
            assert swap["transferor"]["qualifies1031"] is None and swap["corporation"]["qualifies1031"] is None,swap
            contradicted = dict(priced_land,propertyBarters=[dict(first_terms,transferorIsIndividual=True)])
            invalid = run([contradicted,minority_issue],holdings=majority_ownership)
            assert (invalid["kind"],invalid["code"]) == ("invalid","barterRelatedParty"),invalid
            known_related = dict(priced_land,propertyBarters=[
                dict(first_terms,transferorIsIndividual=True,unrelated=False)])
            related = run([known_related,minority_issue],holdings=majority_ownership)
            swap, = related["barters"]
            assert swap["transferor"]["qualifies1031"] is None,swap
            assert swap["transferor"]["ifQualifying"]["recognized"] == 40,swap
    contingent = dict(a,propertyBarters=[first_terms],debt=2,
        earnouts=[dict(lot=1,rightValue=0,qualifyingDebt=0,sellingCosts=0,recapture=0,
                       years=[],terms={"maximum":{"grossPrice":150}},ended=False)])
    pending = run([contingent,b])
    assert (pending["kind"],pending["code"]) == ("gap","barterInteraction"),pending
    print("Two-party barter amounts, realty use, control, filing, untraced and separate contracts passed")


def check_authorities(executable: Path) -> None:
    """Reproduce the seven numbered examples of §1.351-1 through the JSON interface."""
    template = cli_json([executable, "--example"])
    original = template["parties"][0]

    def founder(owner, value, basis, **changes):
        lot = dict(original["lots"][0], id=owner, exposure={"operating": {"identity": owner}}, value=value, basis=basis)
        return dict(dict(original, id=owner, cash=0, stockValue=value, lots=[lot]), **changes)

    def run(parties, shares, **changes):
        holdings = [dict(owner=i, stockClass=0, shares=s, votesPerShare=1) for i, s in enumerate(shares)]
        exchange = dict(dict(template, parties=parties, holdings=holdings), **changes)
        return cli_json([executable], input=json.dumps(exchange), text=True)

    def recognition(result):
        assert result["status"] == "qualified", result
        return [sum(entry["recognized"] for entry in p["lots"]) for p in result["postings"]]

    # Two distinct dispositions can leave J holding the same five V shares.
    # The independent oracle traces which block moved and whose gain it was.
    def check_in_kind_redemption():
        p = founder(0,120,20,issuedClasses=[dict(stockClass=0,shares=1,value=120)])
        p["lots"][0]["exposure"] = {"security":dict(issuer=20,issue=2)}
        facts = dict(contributor=0,departing=1,acquirer=10,sourceIssuer=20,sourceIssue=2,
                     contributedLot=0,redeemedBlock=32,stockClass=0,redeemedShares=1,
                     redeemedBasis=50,redemptionDate=20251231,propertyValueAtRedemption=120,
                     attributedSharesAfter=0,qualifies355=False,personalPurchaseObligation=False,
                     equalizingCash=0)
        def assess(character, shares=(5,1), **updates):
            trace = dict(facts,character=character,**updates)
            return run([p],shares,inKindRedemption=trace)
        pair = []
        for character,holder_gain,v_gain,basis in (
                ("shareholderExchange",100,0,120),("separateSteps",0,100,20)):
            result = assess(character)
            assert result["status"] == "inKindRedemption",result
            row = result[character]
            assert (row["contributor"],row["departing"],row["surrenderedBlock"],row["deliveredLot"]) == (0,1,32,0)
            assert row["contributorRealized"] == 100 and row["contributorRecognized"] == holder_gain
            assert row["contributorStockBasis"] == basis and row["corporateGain"] == v_gain
            assert row["contributorReceivesOldBlock"] == (character=="shareholderExchange")
            assert row["corporateBasisBeforeDistribution"] == (None if character=="shareholderExchange" else 20)
            assert row["contributorStockAcquired"] == (20251231 if character=="shareholderExchange" else p["lots"][0]["acquired"])
            assert row["departingPropertyAcquired"] == 20251231
            assert row["departingRecognized"] == 70 and row["departingPropertyBasis"] == 120
            assert [(h["owner"],h["shares"]) for h in row["finalHoldings"]] == [(0,5)]
            assert result["separateSteps" if character=="shareholderExchange" else "shareholderExchange"] is None
            pair.append(row["contributorRecognized"])
        observed_input_pairs["integratedRedemption"] = pair
        both = assess("unresolved")
        for character in ("shareholderExchange","separateSteps"):
            assert both[character] == assess(character)[character]
        # At 4/6 the formal issue itself is taxable. Control is measured at issue.
        weak = assess("separateSteps",shares=(4,1,1))["separateSteps"]
        assert (weak["contributorRecognized"],weak["corporateBasisBeforeDistribution"],weak["corporateGain"]) == (100,120,0)
        losing = dict(p,lots=[dict(p["lots"][0],basis=150)])
        partially_known = run([losing],[4,1,1],inKindRedemption=dict(facts,character="unresolved"))
        assert partially_known["separateReview"]["code"] == "allowableLoss", partially_known
        separate = partially_known["separateSteps"]
        assert separate["departingRecognized"] == 70 and separate["corporateGain"] is None, separate
        assert separate["contributorStockBasis"] is None and separate["contributorRecognized"] is None, separate
        for character in ("separateSteps","shareholderExchange"):
            third = assess(character,shares=(4,1,1))[character]
            assert [(h["owner"],h["shares"]) for h in third["finalHoldings"]] == [(0,4),(2,1)]
        for later_value in (0,10,20,49,50,51,120,171):
            for character in ("shareholderExchange","separateSteps"):
                row = assess(character,propertyValueAtRedemption=later_value)[character]
                assert row["departingRealized"] == later_value-50
                assert row["departingRecognized"] == (later_value-50 if later_value>=50 else None)
                assert row["corporateGain"] == (max(later_value-20,0) if character=="separateSteps" else 0)
                assert row["contributorStockBasis"] == (20 if character=="separateSteps" else later_value)
        # Exercise the §362(e)(2)(C) election before the later §311 distribution.
        # At 79% J's original transfer is taxable. At 80% the built-in loss can
        # reduce either V's asset basis or J's new-stock basis.
        generated = 0
        for pct,initial_basis,elect,later in product((79,80),(20,120,150),(False,True),(100,120,140,160)):
            party = dict(p,lots=[dict(p["lots"][0],basis=initial_basis)],allowableLossLots=[0],reduceStock=elect)
            trace = dict(facts,character="unresolved",propertyValueAtRedemption=later,contributorLossAllowed=True)
            out = run([party],[pct,1,99-pct],inKindRedemption=trace)
            direct,formal = out["shareholderExchange"],out["separateSteps"]
            if pct == 79:
                corp_basis,stock_basis,j_gain = 120,120,120-initial_basis
            else:
                lower = min(initial_basis,120)
                corp_basis,stock_basis = (initial_basis,lower) if elect else (lower,initial_basis)
                j_gain = 0
            assert (formal["corporateBasisBeforeDistribution"],formal["contributorStockBasis"],
                    formal["contributorRecognized"]) == (corp_basis,stock_basis,j_gain),(trace,out)
            assert formal["corporateGain"] == max(0,later-corp_basis)
            assert direct["contributorRecognized"] == later-initial_basis and direct["corporateGain"] == 0
            assert formal["departingRecognized"] == direct["departingRecognized"] == later-50
            assert formal["finalHoldings"] == direct["finalHoldings"]
            generated += 1
        assert generated == 48
        for allowed in (False,True):
            row = assess("shareholderExchange",propertyValueAtRedemption=10,
                         contributorLossAllowed=allowed,departingLossAllowed=allowed)["shareholderExchange"]
            assert (row["contributorRecognized"],row["departingRecognized"]) == ((-10,-40) if allowed else (0,0))
        pending_character = assess("unresolved",attributedSharesAfter=2)
        assert pending_character["shareholderExchange"] == both["shareholderExchange"], pending_character
        outcome = pending_character["separateSteps"]
        assert outcome["departingRecognized"] is None and outcome["corporateGain"] == 100, outcome
        assert outcome["redemptionReview"]["code"] == "redemptionExchangeFinding", outcome
        assert assess("separateSteps",attributedSharesAfter=2,exchangeTreatment302=True)["separateSteps"] == both["separateSteps"]
        ownership = dict(votesBefore=dict(owned=3,outstanding=6),votesAfter=dict(owned=2,outstanding=5),
                         commonBefore=dict(owned=3,outstanding=6),commonAfter=dict(owned=2,outstanding=5),
                         ownsAnyStockAfter=True,disqualifyingSeries=False,otherExchangeGround=False)
        boundary = assess("separateSteps",attributedSharesAfter=2,departingOwnership302=ownership,
                          departingAvailableEP=120)["separateSteps"]
        assert boundary["departingDistribution"]["dividend"] == 120, boundary
        diluted = dict(ownership,votesAfter=dict(owned=1,outstanding=5),commonAfter=dict(owned=1,outstanding=5))
        assert assess("separateSteps",attributedSharesAfter=1,departingOwnership302=diluted)["separateSteps"] == both["separateSteps"]
        flawed = assess("separateSteps",attributedSharesAfter=2,departingOwnership302=diluted)
        assert flawed["code"] == "inKindRedemptionTrace", flawed
        dividend = assess("separateSteps",attributedSharesAfter=2,exchangeTreatment302=False)["separateSteps"]
        assert dividend["departingRealized"] is None and dividend["corporateGain"] == 100, dividend
        assert dividend["departingDistribution"]["allocationReview"]["code"] == "redemptionDistributionEarnings", dividend
        lacking_basis = assess("separateSteps",attributedSharesAfter=2,exchangeTreatment302=False,
                               departingAvailableEP=60)["separateSteps"]
        assert lacking_basis["departingDistribution"]["allocationReview"]["code"] == "redemptionDistributionBasis", lacking_basis
        dividend = assess("separateSteps",attributedSharesAfter=2,exchangeTreatment302=False,
                          departingAvailableEP=60,stockBasisAvailable301=40)["separateSteps"]
        assert dividend["departingDistribution"] == dict(amount=120,dividend=60,nondividend=60,
                            basisReduction=40,gainAboveBasis=20,allocationReview=None), dividend
        netting_requires_trace = assess("separateSteps",attributedSharesAfter=2,exchangeTreatment302=False,
                                        equalizingCash=15,cashPaidToDeparting=False)["separateSteps"]
        assert netting_requires_trace["redemptionReview"]["code"] == "redemptionCashSource", netting_requires_trace
        unknown_split = assess("separateSteps",qualifies355=True)["separateSteps"]
        assert unknown_split["corporateGain"] is None and unknown_split["departingRecognized"] == 0, unknown_split
        assert unknown_split["redemptionReview"]["code"] == "redemptionSection355HoldingDate", unknown_split
        assert unknown_split["corporationReview"]["code"] == "redemptionSection355Corporate", unknown_split
        for exempt in (False,True):
            result = assess("unresolved",qualifies355=True,redeemedAcquired=20200101,
                            corporationNonrecognition355=exempt)
            assert result["shareholderExchange"] == both["shareholderExchange"], result
            split = result["separateSteps"]
            assert (split["corporateGain"],split["departingRecognized"],split["departingPropertyBasis"]) == (
                0 if exempt else 100,0,50), split
            assert split["departingPropertyAcquired"] == 20200101, split
        observed_input_pairs["redemptionShareholderDistribution"] = [
            both["separateSteps"]["departingRecognized"], dividend["departingDistribution"]["gainAboveBasis"]]
        for changes in (dict(sourceIssue=3),dict(contributedLot=4),dict(redeemedShares=2),
                        dict(contributor=9),dict(departing=9),dict(departing=0),
                        dict(redemptionDate=20250230),dict(acquirer=20)):
            assert assess("shareholderExchange",**changes)["code"] == "inKindRedemptionTrace"
        cash_unknown = assess("unresolved",equalizingCash=1)
        assert cash_unknown["directReview"]["code"] == "redemptionCashSource", cash_unknown
        assert cash_unknown["separateSteps"]["redemptionReview"]["code"] == "redemptionCashSource", cash_unknown
        assert cash_unknown["separateSteps"]["corporateGain"] == 100, cash_unknown
        for buyer_paid in (True,False):
            cash = assess("unresolved",equalizingCash=15,cashPaidToDeparting=buyer_paid)
            old_stock = 120+(15 if buyer_paid else -15)
            assert cash["shareholderExchange"]["contributorRecognized"] == 100, cash
            assert cash["shareholderExchange"]["contributorStockBasis"] == old_stock, cash
            assert all(cash[arm]["departingRecognized"] == old_stock-50 for arm in ("shareholderExchange","separateSteps")), cash
            assert cash["separateSteps"]["corporateGain"] == 100, cash
        mismatched = assess("unresolved",shares=(5,2),redeemedShares=2)
        assert mismatched["shareholderExchange"]["finalHoldings"][0]["shares"] == 6, mismatched
        assert mismatched["separateSteps"]["finalHoldings"][0]["shares"] == 5, mismatched
        boot = dict(qualifies355=True,equalizingCash=15,cashPaidToDeparting=True,
                    redeemedAcquired=20200101,corporationNonrecognition355=True)
        unresolved_boot = assess("unresolved",**boot)["separateSteps"]
        assert unresolved_boot["departingRecognized"] == 15, unresolved_boot
        assert unresolved_boot["bootReview"]["code"] == "redemptionSection356Dividend", unresolved_boot
        split_boot = assess("unresolved",**boot,bootDividendEffect355=True,departingAvailableEP=5)["separateSteps"]
        assert (split_boot["departingBootDividend"],split_boot["departingBootGain"],
                split_boot["departingPropertyBasis"],split_boot["corporateGain"]) == (5,10,50,0), split_boot
        missing_cash = assess("unresolved",qualifies355=True,equalizingCash=15)["separateSteps"]
        assert missing_cash["redemptionReview"]["code"] == "redemptionCashSource", missing_cash

        report = dict(acquirer=dict(name="V",ownReturn=9),transferors=[
            dict(owner=0,taxpayer=dict(name="J",ownReturn=8))],
            classes=[dict(stockClass=0,valuePerShare=120,venue="neither")],
            rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
        for character,n in (("shareholderExchange",0),("separateSteps",1)):
            filed = run([p],[5,1],inKindRedemption=dict(facts,character=character),reporting=report)["reporting"]
            assert len(filed["transferorStatements"]) == n,filed
        # Holsey's unexercised option changes neither the economic postings
        # nor the independent corporate issuance. Wall's primary duty first
        # creates a separate distribution to the continuing shareholder.
        base_filing = run([p],[5,1],inKindRedemption=dict(facts,character="separateSteps"),reporting=report)
        declined = run([p],[5,1],inKindRedemption=dict(facts,character="separateSteps",
            purchaseTerms="declinedPurchaseOption"),reporting=report)
        assert declined == base_filing, declined
        open_duty = run([p],[5,1],inKindRedemption=dict(facts,character="separateSteps",
            personalPurchaseObligation=True),reporting=report)
        assert open_duty["reporting"] == base_filing["reporting"], open_duty
        assert open_duty["separateSteps"]["purchaseObligation"]["obligationReview"]["code"] == "inKindObligationDischarge", open_duty
        unresolved_duty = assess("unresolved",personalPurchaseObligation=True)
        assert unresolved_duty["separateSteps"]["purchaseObligation"]["obligationReview"]["code"] == "inKindObligationDischarge", unresolved_duty
        assert unresolved_duty["shareholderExchange"] == both["shareholderExchange"], unresolved_duty
        distribution = lambda ep: {"dischargedPrimaryObligation":dict(price=120,availableEP=ep)}
        for ep in (None,0,75,120,140):
            trace = dict(facts,character="separateSteps",personalPurchaseObligation=True,
                         purchaseTerms=distribution(ep))
            result = run([p],[5,1],inKindRedemption=trace,reporting=report)
            assert result["reporting"] == base_filing["reporting"], result
            economic = result["separateSteps"].copy()
            duty = economic.pop("purchaseObligation")
            assert economic == base_filing["separateSteps"], economic
            assert duty["distributionAmount"] == 120, duty
            if ep == 120:
                observed_input_pairs["personalPurchaseDischarge"] = [
                    declined["separateSteps"].get("purchaseObligation", {}).get("dividend", 0), duty["dividend"]]
            if ep is None:
                assert duty["dividend"] is None and duty["nondividendAmount"] is None, duty
                assert duty["obligationReview"]["code"] == "inKindObligationEarnings", duty
            else:
                assert (duty["dividend"],duty["nondividendAmount"]) == (min(120,ep),max(0,120-ep)), duty
                if ep < 120:
                    assert duty["obligationReview"]["code"] == "inKindObligationBasis", duty
                else:
                    assert duty["obligationReview"] is None, duty
        for updates in (dict(purchaseTerms=distribution(120)),
            dict(personalPurchaseObligation=True,purchaseTerms="declinedPurchaseOption"),
            dict(personalPurchaseObligation=True,purchaseTerms={
                "dischargedPrimaryObligation":dict(price=119,availableEP=120)})):
            assert assess("separateSteps",**updates)["code"] == "inKindObligationFacts", updates
        for character in ("unresolved","shareholderExchange"):
            for ep in (None, 75, 120):
                integrated_duty = assess(character, personalPurchaseObligation=True,
                                         purchaseTerms=distribution(ep))
                assert integrated_duty["directReview"]["code"] == "integratedRedemptionDuty", integrated_duty
                assert integrated_duty["shareholderExchange"] is None, integrated_duty
                known = integrated_duty["directPurchaseObligation"]
                assert {k: known[k] for k in ("shareholder","issuer","paymentDate")} == dict(
                    shareholder=facts["contributor"],issuer=facts["acquirer"],paymentDate=facts["redemptionDate"]), known
                assert known["distributionAmount"] == 120, known
                assert known["dividend"] == ep, known
                assert known["nondividendAmount"] == (None if ep is None else 120-ep), known
                if character == "unresolved":
                    monetary = {k:v for k,v in known.items() if k not in ("shareholder","issuer","paymentDate")}
                    assert integrated_duty["separateSteps"]["purchaseObligation"] == monetary, integrated_duty
        for character, duty_cash, ep in product(("unresolved", "shareholderExchange"), (7, 15), (None, 5, 20)):
            funding = dict(equalizingCash=15, cashPaidToDeparting=True, personalPurchaseObligation=True,
                           issuerCashForPurchaseDuty=duty_cash,
                           purchaseTerms={"dischargedPrimaryObligation":dict(price=duty_cash,availableEP=ep)})
            integrated = assess(character, **funding)
            direct = integrated["shareholderExchange"]
            assert "directReview" not in integrated, integrated
            assert direct["contributorStockBasis"] == (135 if ep is not None and ep >= duty_cash else None), direct
            assert direct["contributorRecognized"] == 100, direct
            assert direct["departingRecognized"] == 85 and direct["departingPropertyBasis"] == 120, direct
            assert direct["corporateGain"] == 0, direct
            duty = integrated["directPurchaseObligation"]
            assert duty["unadjustedPurchasedStockCost"] == 135 and duty["distributionAmount"] == duty_cash, duty
            assert duty["dividend"] == (None if ep is None else min(ep, duty_cash)), duty
            if character == "unresolved":
                separate = assess("separateSteps", **funding)
                assert separate["separateSteps"] == integrated["separateSteps"], (separate, integrated)
                assert separate["shareholderExchange"] is None, separate
                assert "directPurchaseObligation" not in separate, separate
                posting = separate["separateSteps"]
                assert posting["corporateGain"] == 100 and posting["departingRecognized"] == 85, posting
                assert posting["purchaseObligation"]["distributionAmount"] == duty_cash, posting
            without_source = assess(character, **(funding | dict(issuerCashForPurchaseDuty=None)))
            assert without_source["directPurchaseObligation"] == {
                k:v for k,v in duty.items() if k != "unadjustedPurchasedStockCost"}, without_source
            assert without_source["directReview"]["code"] == "integratedRedemptionDuty", without_source
            assert without_source["shareholderExchange"] is None, without_source
            for bad in (dict(cashPaidToDeparting=False), dict(equalizingCash=duty_cash-1),
                        dict(issuerCashForPurchaseDuty=duty_cash-1), dict(purchaseTerms=None)):
                assert assess(character, **(funding | bad))["code"] == "inKindObligationFacts", bad

        for terms in (dict(purchaseTerms="declinedPurchaseOption"), dict(personalPurchaseObligation=True)):
            no_payment = assess("unresolved", **terms)
            assert "directPurchaseObligation" not in no_payment, no_payment
        pending = run([p],[5,1],inKindRedemption=dict(facts,character="unresolved"),reporting=report)["reporting"]
        assert pending["actualReview"]["code"] == "compoundReporting",pending
        assert pending["redemptionAlternatives"]["shareholderExchange"]["statements"]["corporationStatement"] is None, pending
        assert pending["redemptionAlternatives"]["separateSteps"]["statements"]["corporationStatement"] == base_filing["reporting"]["corporationStatement"], pending
        companion = dict(founder(2,100,50),issuedClasses=[dict(stockClass=0,shares=1,value=100)])
        companion_report = dict(report,transferors=report["transferors"] + [
            dict(owner=2,taxpayer=dict(name="Other founder",ownReturn=10))])
        records = dict(facts,character="unresolved",companionIssueAfterSwap=True)
        out = run([p,companion],[5,1,1],inKindRedemption=records,reporting=companion_report)
        assert out["directCompanion"]["status"] == "taxable" and out["separateFormation"]["status"] == "qualified", out
        filing = out["reporting"]["redemptionAlternatives"]
        assert filing["shareholderExchange"]["statements"]["corporationStatement"] is None, filing
        assert len(filing["separateSteps"]["statements"]["transferorStatements"]) == 2, filing
        open_companion = run([p,companion],[5,1,1],inKindRedemption=dict(records,companionIssueAfterSwap=None))
        assert open_companion["directCompanion"]["code"] == "redemptionCompanionTiming", open_companion
        assert open_companion["separateFormation"]["status"] == "qualified", open_companion
        foreign_open = run([p],[5,1],inKindRedemption=records,foreignParty=True)
        assert foreign_open["status"] == "inKindRedemption", foreign_open
        assert foreign_open["directReview"]["code"] == foreign_open["separateReview"]["code"] == "internationalFacts", foreign_open
        known = foreign_open["shareholderExchange"]
        assert (known["contributorRealized"], known["departingRealized"]) == (100,70), known
        assert all(known[k] is None for k in (
            "contributorStockBasis", "contributorRecognized", "departingRecognized", "corporateGain")), known
        foreign_cash = run([p],[5,1],inKindRedemption=dict(records,equalizingCash=15,cashPaidToDeparting=None),
                           foreignParty=True)
        assert foreign_cash["directReview"]["code"] == "redemptionCashSource", foreign_cash
        assert foreign_cash["directCompanion"]["code"] == "internationalFacts", foreign_cash
        foreign_duty = run([p],[5,1],inKindRedemption=dict(records,personalPurchaseObligation=True,
                           purchaseTerms=distribution(75)),foreignParty=True)
        assert foreign_duty["directReview"]["code"] == "integratedRedemptionDuty", foreign_duty
        assert foreign_duty["directCompanion"]["code"] == "internationalFacts", foreign_duty
        duty = foreign_duty["directPurchaseObligation"]
        assert duty["distributionAmount"] == 120 and duty["dividend"] is None, duty
        assert duty["obligationReview"]["code"] == "internationalFacts", duty
        foreign_filed = run([p],[5,1],inKindRedemption=records,foreignParty=True,reporting=report)
        alternatives = foreign_filed["reporting"]["redemptionAlternatives"]
        assert all(alternatives[arm]["issue"]["code"] == "internationalFacts"
                   for arm in ("shareholderExchange","separateSteps")), alternatives
        attributed = dict(votes=dict(owned=80,outstanding=100),value=dict(owned=80,outstanding=100))
        portfolio = dict(stock=dict(facts=dict(investorAfter=attributed,effectiveFiveYearAgreement=False)))
        complete_foreign = dict(foreignAcquirer=True,additionalRegime=False,owners=[
            dict(owner=0,usPerson=True,outsideLossException=False,lots=[
                dict(lot=facts["contributedLot"],subjectBefore=True,subjectAfter=False,rule=portfolio)])])
        coupled = run([p],[5,1],inKindRedemption=records,foreignParty=True,international=complete_foreign)
        assert (coupled["kind"],coupled["code"]) == ("gap","inKindRedemptionInteraction"), coupled
        stable = run([p],[4,1,1],inKindRedemption=dict(facts,character="unresolved"),reporting=report)["reporting"]
        assert stable["transferorStatements"] == [] and stable["corporationStatement"] is None,stable

    check_in_kind_redemption()

    assert recognition(run([founder(0, 25000, 10000), founder(1, 75000, 30000)], [25, 75])) == [0, 0]
    failed = run([founder(0, 200000, 50000)], [78, 22])
    assert failed["status"] == "taxable" and failed["postings"][0]["assetResults"][0]["recognized"] == 150000
    service = run([founder(0, 18000, 10000, services=2000)], [400, 100])
    assert recognition(service) == [0] and service["postings"][0]["serviceIncome"] == 2000
    # (b)(2) Example 1 is covered independently by check_father_and_son.
    issuer = run([founder(0, 4500, 2000), founder(1, 4500, 3000),
                  founder(2, 0, 0, lots=[], services=1000)], [45, 45, 10])
    assert recognition(issuer) == [0, 0, 0] and issuer["postings"][2]["serviceIncome"] == 1000

    def check_restricted_awards():
        vest = {"vest": {"date": 20260630, "marketValue": 90}}
        award = dict(block=83, stockClass=0, shares=4, grantValue=60, validElection=True, firstEvent=vest)
        def settle_award(facts, held=100, total=60):
            # The closing table gives §368(c) tax ownership. The founder also receives stock for property.
            return run([founder(0,100,40,services=total,restrictedServiceAwards=facts)], [held,100-held] if held < 100 else [100])

        pair = []
        for elect in (True, False):
            a = dict(award,validElection=elect)
            result = settle_award([a])
            assert recognition(result) == [0], result
            party, = result["postings"]
            row, = party["serviceAwards"]
            pair.append(party["serviceIncome"])
            closing, later = (60,0) if elect else (0,90)
            assert party["aggregateStockBasis"] == 40
            assert (row["closingIncome"],row["closingBasis"],row["employeeOwnsAtClosing"]) == (closing,closing,elect)
            assert (row["eventDate"],row["eventCompensation"],row["remainingBasisAfterEvent"]) == (20260630,later,60 if elect else 90)
            assert row["holdingPeriodRunsAfter"] == (20250630 if elect else 20260630)
            taxable = settle_award([a],79)
            assert taxable["status"] == "taxable"
            tp, = taxable["postings"]
            assert tp["stockCost"] == 100+closing and tp["serviceIncome"] == closing and tp["serviceAwards"] == [row]
            for price in (35,100):
                sale = dict(a,firstEvent={"sale":dict(date=20260512,proceeds=price)})
                sold, = settle_award([sale])["postings"][0]["serviceAwards"]
                assert sold["eventCompensation"] == (0 if elect else price)
                assert sold["dispositionRealization"] == (price-60 if elect else None)
                assert sold["remainingBasisAfterEvent"] == 0
            forfeited, = settle_award([dict(a,firstEvent={"forfeiture":dict(date=20260512)})])["postings"][0]["serviceAwards"]
            assert (forfeited["closingIncome"],forfeited["eventCompensation"],forfeited["dispositionRealization"],forfeited["remainingBasisAfterEvent"]) == (closing,0,0,0)
            pending, = settle_award([dict(a,firstEvent=None)])["postings"][0]["serviceAwards"]
            assert pending["closingBasis"] == closing and pending["eventCompensation"] is None
        assert pair == [60,0]
        observed_input_pairs["restrictedServiceElection"] = pair
        mixed = settle_award([award,dict(award,block=84,grantValue=10,validElection=False)],total=77)
        assert mixed["postings"][0]["serviceIncome"] == 67
        same_year, = settle_award([dict(award,validElection=False,firstEvent={"vest":dict(date=20251201,marketValue=81)})])["postings"][0]["serviceAwards"]
        assert same_year["closingIncome"] == 0 and (same_year["eventDate"]//10000,same_year["eventCompensation"]) == (2025,81)
        # Unequal per-lot boot forces the executable to choose a finer monetary unit.
        lot_a = founder(0,2,1)["lots"][0]
        lot_b = dict(lot_a,id=1,value=1,basis=0)
        fractional = run([founder(0,3,1,lots=[lot_a,lot_b],stockValue=2,cash=1,services=60,
                                  restrictedServiceAwards=[award])],[100])
        unit = fractional["amountDenominator"]
        grant, = fractional["postings"][0]["serviceAwards"]
        assert unit > 1 and grant["closingBasis"] == 60*unit and grant["block"] == 83
        late = run([founder(0,3,1,lots=[lot_a,lot_b],stockValue=2,cash=1,services=60,
                            restrictedServiceAwards=[dict(award,validElection=False)])],[100])
        assert late["postings"][0]["serviceAwards"][0]["remainingBasisAfterEvent"] == 90*late["amountDenominator"]
        for invalid in ([award,award], [dict(award,grantValue=61)], [dict(award,grantValue=0)],
                        [dict(award,firstEvent={"vest": dict(date=20250229,marketValue=5)})],
                        [dict(award,firstEvent={"sale": dict(date=20250630,proceeds=5)})]):
            assert settle_award(invalid)["code"] == "serviceAwardTrace"
        service_only = founder(1,0,0,lots=[],services=60,restrictedServiceAwards=[dict(award,validElection=False)])
        no_block = run([founder(0,100,40),service_only],[100])
        assert recognition(no_block) == [0,0] and no_block["postings"][1]["serviceIncome"] == 0
        # Same legal-title register, 80 property shares and 21 service shares.
        # With no election only the property shares are outstanding for this tax test.
        physical = [dict(owner=i,stockClass=0,shares=q,votesPerShare=1) for i,q in enumerate((80,21))]
        for elect, shares, status in ((False,[80],"qualified"), (True,[80,21],"taxable")):
            service_only["restrictedServiceAwards"] = [dict(award,validElection=elect,shares=21)]
            result = run([founder(0,100,40),service_only], shares,recordHoldingsForAwards=physical)
            assert result["status"] == status, result
            mismatch = [80,21] if not elect else [80]
            assert run([founder(0,100,40),service_only], mismatch,recordHoldingsForAwards=physical)["code"] == "serviceAwardHoldings"
        service_only["restrictedServiceAwards"] = [award]
        assert run([founder(0,100,40),service_only],[100])["code"] == "missingHolding"

    check_restricted_awards()

    # The operating asset seller keeps some previously issued stock. Only
    # the other party receives shares for property in this formation.
    cash_report = dict(acquirer=dict(name="Acquirer",ownReturn=9),transferors=[
        dict(owner=0,taxpayer=dict(name="Founder",ownReturn=8))],classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    for reverse in (False,True):
        people = []
        for owner,basis,other_basis in ((0,30,40),(1,90,70)):
            p = founder(owner,100,other_basis)
            bought = dict(p["lots"][0],id=owner+10,value=100,basis=basis)
            p.update(lots=p["lots"]+[bought],debt=100,operatingPurchaseDebt=dict(
                recourseAssumed=100,nonrecourseSubjectTo=0,purchasedLots=[bought["id"]]))
            people.append(p)
        reporting = dict(cash_report,transferors=cash_report["transferors"]+[
            dict(owner=1,taxpayer=dict(name="Second founder",ownReturn=7))])
        out = run(people[::-1] if reverse else people,[50,50],reporting=reporting)
        assert sorted((r["owner"],r["assetResults"][0]["recognized"]) for r in out["purchases"])==[(0,70),(1,10)],out
        assert out["companion"]["status"]=="qualified"
        assert out["reporting"]["corporationStatement"]["property"]["other"]==dict(marketValue=200,adjustedBasis=110),out
        assert len(out["reporting"]["transferorStatements"])==2
        assert run(people,[50,50],foreignParty=True)["code"]=="foreignExchange"
    for held, choice, reverse in product((79,80),("unknown","allowed","disallowed"),(False,True)):
        seller = founder(1,60,75,cash=100,stockValue=0)
        gain_lot = dict(seller["lots"][0],id=2,value=40,basis=10)
        seller["lots"].append(gain_lot)
        if reverse: seller["lots"].reverse()
        if choice == "allowed": seller["allowableLossLots"] = [1]
        if choice == "disallowed": seller["section267CashLossLots"] = [1]
        ps = [founder(0,80,40),seller]
        out = run(ps[::-1] if reverse else ps,[held,100-held],reporting=cash_report)
        expected_status = "mixed" if held==80 else "taxable"
        assert out["status"] == expected_status
        rows = out["taxablePostings"] if held==80 else out["postings"]
        row = next(r for r in rows if r["owner"]==1)
        sale_lots = {l["lot"]:l for l in row["assetResults"]}
        assert sale_lots[2] == dict(lot=2,recognized=30,corporateBasis=40) and row["stockCost"] == 0
        loss, = row["cashSaleLosses"]
        assert loss["lot"] == 1 and loss["realized"] == -15 and loss["corporateBasis"] == 60
        expect = {"allowed":15,"disallowed":0,"unknown":None}[choice]
        assert loss["deductibleLoss"] == expect
        if choice == "unknown":
            assert 1 not in sale_lots and loss["lossReview"]["code"] == "allowableLoss"
        else:
            assert sale_lots[1]["recognized"] == -expect and loss["lossReview"] is None
        filing = out["reporting"]["corporationStatement"]
        if held==80:
            assert out["qualifiedPostings"][0]["aggregateStockBasis"] == 40
            assert filing["property"]["other"] == dict(marketValue=80,adjustedBasis=40)
        else:
            assert filing is None and next(r for r in rows if r["owner"]==0)["assetResults"][0]["recognized"] == 40
    seller = founder(1,100,130,cash=100,stockValue=0,section267CashLossLots=[1])
    pure = run([seller],[100],reporting=cash_report)
    assert pure["status"] == "taxable" and pure["postings"][0]["assetResults"] == [dict(lot=1,recognized=0,corporateBasis=100)]
    assert pure["reporting"]["corporationStatement"] is None
    for extra in [dict(allowableLossLots=[1]),dict(section267CashLossLots=[1,1]),dict(section267CashLossLots=[2]),
                  dict(stockValue=100,cash=0)]:
        assert run([dict(seller,**extra)],[100])["code"] == "cashSaleLossFacts"
    for debt, held in product((1,40,99),(79,80)):
        mortgage = dict(seller,cash=100-debt,debt=debt)
        out = run([founder(0,80,40),mortgage],[held,100-held])
        assert out["status"] == ("mixed" if held==80 else "taxable")
        sale = out["taxablePostings" if held==80 else "postings"][-1]
        assert sale["assetResults"] == [dict(lot=1,recognized=0,corporateBasis=100)]
        assert sale["cashSaleLosses"][0]["realized"] == -30
        assert run([dict(mortgage,debtAllocation=[[1,debt+1]])],[100])["code"]=="cashPurchaseDebt"
    # Shares for vested services, a nonsecurity issuer claim and accrued
    # interest are separately priced. None buys the seller's operating assets.
    for held, services, claim, interest in product((79,80),(0,5),(0,10),(0,3)):
        sold = founder(1,100,45,cash=65,debt=35,stockValue=0,services=services,
                       nonsecurityClaim=claim,accruedInterest=interest)
        if claim or interest:
            sold["issuerDebtFacts"] = dict(adjustedIssuePrice=claim,creditorBasis=claim,
                    excludedCancellation=0,interestPreviouslyIncluded=min(interest,1))
        result = run([founder(0,80,40),sold],[held,100-held],reporting=cash_report)
        assert result["status"]==("mixed" if held==80 else "taxable"),result
        sale = result["taxablePostings" if held==80 else "postings"][-1]
        assert sale["assetResults"]==[dict(lot=1,recognized=55,corporateBasis=100)]
        assert sale["stockCost"]==services+claim+interest and sale["serviceIncome"]==services
        if claim or interest:
            assert sale["issuerDebt"]["creditorRealized"]==0
            assert sale["issuerDebt"]["currentInterestIncome"]==interest-min(interest,1)
        if held==80:
            assert result["reporting"]["corporationStatement"]["property"]["other"]["marketValue"]==80
    print("Cash equipment sales preserve each founder at 79% and 80%, lot gains, unknown and determined deductions and purchaser cost")

    def security(owner, issuer, value):
        p = founder(owner, value, value // 2)
        p["lots"][0]["exposure"] = {"security": {"issuer": issuer, "issue": 0}}
        return p

    # Identifying the second contributed issue resolves diversification even though
    # both contributions have the same value, basis and voting percentage.
    known = security(0,7,100)
    unclassified = security(1,7,100)
    unclassified["lots"][0]["exposure"] = "unknownInvestment"
    missing = run([known,unclassified],[50,50])
    assert missing["status"] == "review" and missing["code"] == "issueIdentity",missing
    assert recognition(run([known,security(1,7,100)],[50,50])) == [0,0]
    different = run([known,security(1,8,100)],[50,50])
    assert different["status"] == "taxable" and [
        p["assetResults"][0]["recognized"] for p in different["postings"]] == [50,50],different

    for size,finding in product((400,401),(None,False,True)):
        investor = security(0,8,size)
        cash_seller = founder(1,100,30,cash=100,stockValue=0)
        plan = run([investor,cash_seller],[80,20],investment=dict(template["investment"],existingPoolDiversifies=finding))
        if size==401 and finding is None:
            assert plan["status"] == "cashSalesPendingFormation" and plan["review"]["code"] == "poolExposureChange"
        else:
            assert plan["status"] == ("taxable" if size==401 and finding else "mixed")
        sales = plan["postings"] if plan["status"]=="taxable" else plan["taxablePostings"]
        assert next(p for p in sales if p["owner"]==1)["assetResults"] == [dict(lot=1,recognized=70,corporateBasis=100)]

    first = run([security(0, 0, 10000), security(1, 0, 10000), security(2, 1, 200)],
                [50, 50, 1], investment=dict(template["investment"], insignificant=[2]))
    assert recognition(first) == [0, 0, 0]
    second = run([security(0, 0, 10000)] + [security(i, i, 200) for i in range(1, 51)], [50] + [1] * 50)
    assert second["status"] == "taxable"
    assert [p["assetResults"][0]["recognized"] for p in second["postings"]] == [5000] + [100] * 50

    placement = dict(purchaser=1, underwriter=9, cashLot=1, stockClass=0, shares=22, cash=22)
    for agent, transitory, status in [(True, False, "qualified"), (False, True, "qualified"), (False, False, "review")]:
        out = run([founder(0, 78, 40)], [78, 22], cashUnderwritings=[dict(placement, agent=agent, transitory=transitory)])
        assert out["status"] == status
    principal = dict(placement, agent=False, transitory=False, cash=30, principalResale=dict(
        issuerCash=22, resaleDate=20250801, basisAdjustment=1, sellingCosts=2, purchaserCosts=1))
    for bound, status in [(False,"qualified"), (True,"taxable")]:
        holdings = [dict(owner=0, stockClass=0, shares=78, votesPerShare=1),
                    dict(owner=1 if bound else 9, stockClass=0, shares=22, votesPerShare=1)]
        result = run([founder(0,78,40)], [], holdings=holdings, cashUnderwritings=[principal],
                     integration="bindingSale" if bound else "independent",
                     agreementDate=20250601 if bound else None)
        assert result["status"] == "principalUnderwriting", result
        issuance = result["issuance"]
        assert issuance["status"] == status and [p["owner"] for p in issuance["postings"]] == [0,9]
        line, = result["resales"]
        assert (line["issuerCash"],line["proceeds"],line["originalBasis"],line["adjustedBasis"],
                line["realized"],line["purchaserBasis"]) == (22,28,22,23,5,31)
    # For a qualified underwriting the purchaser contributes cash. For an
    # independent principal resale only the principal's issuer price was paid in.
    for mode, historical in product(("agent","transitory","principal","binding"),(False,True)):
        is_principal = mode in ("principal","binding")
        subscriber = 9 if is_principal else 1
        placement_record = principal if is_principal else dict(placement,agent=mode=="agent",transitory=mode=="transitory")
        holder_at_issue = 1 if mode=="binding" else subscriber
        table = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in [(0,78),(holder_at_issue,22)]]
        report = dict(acquirer=dict(name="Issuer",ownReturn=3),classes=[dict(stockClass=0,venue="neither",valuePerShare=1)],
                      transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,subscriber)],
                      completeAttachmentsOn=[],rulings=[],grandfatheredAgreement=historical)
        ans = run([founder(0,78,40)], [], holdings=table, cashUnderwritings=[placement_record],reporting=report,
                  integration="bindingSale" if mode=="binding" else "independent",agreementDate=20250601 if mode=="binding" else None)
        filing = ans["reporting"]
        if mode == "binding":
            assert filing["corporationStatement"] is None and filing["transferorStatements"] == []
        else:
            owners = {st["subject"]["name"]:st for st in filing["transferorStatements"]}
            assert set(owners) == {"0",str(subscriber)}
            for st,market,basis in [(owners[str(subscriber)],22,22),(filing["corporationStatement"],100,62)]:
                value = st["grandfatheredProperty"] if historical else st["property"]["other"]
                assert value == dict(marketValue=market, adjustedBasis=basis)
    holder = [dict(owner=9, stockClass=0, shares=3, votesPerShare=1)]
    u = dict(principal, cash=2, shares=1, principalResale=dict(issuerCash=1, resaleDate=20250801, basisAdjustment=0))
    prior = founder(9,2,1, issuedClasses=[dict(stockClass=0, shares=2, value=2)])
    missing_prior = run([dict(prior,issuedClasses=[])], [], holdings=holder, cashUnderwritings=[u])
    assert (missing_prior["kind"],missing_prior["code"]) == ("missing","cashPurchaserBlocks"),missing_prior
    fractional = run([prior], [], holdings=holder, cashUnderwritings=[u])
    assert fractional["amountDenominator"] == 3, fractional
    line, = fractional["resales"]
    assert (line["originalBasis"],line["realized"],line["purchaserBasis"]) == (2,4,6)
    for terms, expected in [(dict(resaleDate=20250531),"principalResaleTerms"),
                            (dict(basisAdjustment=-1),"principalBasisAdjustment")]:
        invalid = dict(u, principalResale=dict(u["principalResale"], **terms))
        assert run([prior], [], holdings=holder, cashUnderwritings=[invalid])["code"] == expected
    wrong = dict(u, agent=True)
    assert run([prior], [], holdings=holder, cashUnderwritings=[wrong])["code"] == "principalResaleTerms"

    parties = [founder(0, 60, 30), founder(1, 20, 6)]
    ordinary = [dict(owner=i, stockClass=0, shares=n, votesPerShare=1) for i, n in enumerate([60, 20, 30])]
    special = ordinary[:-1] + [dict(ordinary[-1], shares=20)]
    for order in (parties, parties[::-1]):
        out = run(order, [60, 20, 30], distributor355=0, ordinary355ControlTable=ordinary, qualified355ControlTable=special)
        assert out["status"] == "mixed"
        assert out["qualifiedPostings"][0]["owner"] == 0
        assert out["taxablePostings"][0]["assetResults"][0]["recognized"] == 14
    print("Regulatory examples, principal and qualified underwriting, exact resale basis and transferor-specific control passed")


def check_related_and_liabilities(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    original = template["parties"][0]

    def run(party, **fields):
        x = dict(dict(template, parties=[party]), **fields)
        return cli_json([executable], input=json.dumps(x), text=True)

    def fraction(owned, outstanding=100):
        return dict(owned=owned, outstanding=outstanding)

    def control(votes, value):
        return dict(votes=fraction(votes), value=fraction(value))

    stock = dict(original["lots"][0], value=50000, basis=10000, exposure={"security": {"issuer": 4, "issue": 0}})
    sale = dict(original, lots=[stock], stockValue=0, cash=50000)
    facts = dict(owner=0, lot=0, issuer=4, acquirer=5, issuerInAcquirer=control(0, 0),
                 sellersInIssuer=control(50, 50), sellersInAcquirer=control(50, 50), debts=[],
                 redemption=dict(votesBefore=fraction(100, 200), votesAfter=fraction(85, 200),
                                 commonBefore=fraction(100, 200), commonAfter=fraction(85, 200),
                                 ownsAnyIssuerStockAfter=True, disqualifyingSeries=False, otherExchangeGround=False),
                 acquiringAvailableEP=35000, issuingAvailableEP=15000)
    # One agreed cash price equals the sum of the two target block prices.
    first = dict(stock,value=30000,basis=5000)
    second = dict(stock,id=1,value=20000,basis=4000)
    complete = dict(sale,lots=[first,second])
    reduction = dict(facts["redemption"],votesBefore=fraction(100),commonBefore=fraction(100),
                     votesAfter=fraction(25),commonAfter=fraction(25),ownsAnyIssuerStockAfter=True,
                     otherExchangeGround=None)
    filing = dict(acquirer=dict(name="Purchaser",ownReturn=5),
                  transferors=[dict(owner=0,taxpayer=dict(name="Seller",ownReturn=10))],
                  classes=[],rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    bundle = dict(facts,additionalTargetLots=[1],sellersInIssuer=control(100,100),
                  redemption=reduction,acquiringAvailableEP=10000,issuingAvailableEP=0)

    def holdings(n):
        return [dict(owner=i,stockClass=0,shares=count,votesPerShare=1)
                for i,count in ((0,n),(1,100-n))]

    def run_bundle(party, **fields):
        x = dict(dict(template,parties=[party]),**fields)
        return cli_json([executable,"--v1"],input=json.dumps(x),text=True)

    block_routes = {}
    for ownership, reverse in product((49,50),(False,True)):
        terms = dict(bundle,sellersInAcquirer=control(ownership,25))
        party = dict(complete,lots=complete["lots"][::-1] if reverse else complete["lots"])
        result = run_bundle(party,relatedAcquisition=terms,holdings=holdings(ownership),reporting=filing)
        if not reverse:
            block_routes[ownership] = result["status"]
        if ownership == 49:
            assert result["status"] == "taxable", result
            row, = result["postings"]
            realized = sorted((b["lot"],b["realized"]) for b in row["preInstallmentRealized"])
            assert realized == [(0,25000),(1,16000)], row
        else:
            assert result["status"] == "relatedRedemption", result
            row = result["posting"]
            assert row["priority"]["route"] == "brotherSister" and row["exchangeTreatment"] is True
            assert row["sellerRealizedGain"] == 41000 and row["acquiredLotBasis"] == 50000, row
            assert row["acquiringDividend"] is None and row["returnedBasis"] is None, row
        checked = sorted((b["lot"],b["proceeds"],b["sellerBasis"],b["recognized"],b["buyerBasis"])
                         for b in row["targetPurchaseAmounts"])
        assert checked == [(0,30000,5000,25000,30000),(1,20000,4000,16000,20000)], result
        report = result["reporting"]
        assert report["corporationStatement"] is None and report["transferorStatements"] == [], report
        assert report["deemedContribution"] is None and report["actualReview"] is None, report

    # The independently identified FMVs are still $30k/$20k when the
    # actual contract says $29.4k/$19.6k. Check the price on both tax paths.
    discounted = dict(complete,cash=49000)
    prices = [[0,29400],[1,19600]]
    def block_price_schedule(prices):
        return dict(cashByLot=prices,bonaFideCashOnly=True,recordReference="Signed closing statement and block prices")
    for ownership, reverse in product((49,50),(False,True)):
        terms = dict(bundle,sellersInAcquirer=control(ownership,25),standaloneTargetBlockPrices=block_price_schedule(prices[::-1] if reverse else prices))
        party = dict(discounted,lots=discounted["lots"][::-1] if reverse else discounted["lots"])
        result = run_bundle(party,relatedAcquisition=terms,holdings=holdings(ownership),reporting=filing)
        if ownership == 49:
            assert result["status"] == "taxable", result
            row, = result["postings"]
        else:
            assert result["status"] == "relatedRedemption", result
            row = result["posting"]
            assert row["sellerRealizedGain"] == 40000 and row["acquiredLotBasis"] == 49000, row
        checked = sorted((b["lot"],b["proceeds"],b["sellerBasis"],b["recognized"],b["buyerBasis"])
                         for b in row["targetPurchaseAmounts"])
        assert checked == [(0,29400,5000,24400,29400),(1,19600,4000,15600,19600)], result
        assert result["reporting"]["corporationStatement"] is None, result
        assert sorted((b["lot"],b["originalFMV"]) for b in row["targetPurchaseAmounts"]) == [(0,30000),(1,20000)], row
        assert row["owner"] == 0 and result["reporting"]["transferorStatements"] == [], result
    for finding in (dict(bonaFideCashOnly=False),dict(recordReference=" ")):
        unconfirmed = dict(bundle,standaloneTargetBlockPrices=dict(block_price_schedule(prices),**finding))
        review = run_bundle(discounted,relatedAcquisition=unconfirmed,holdings=holdings(50))
        assert review["code"] == "combinedRelatedAcquisition" and review["kind"] == "gap", review

    # Actual contract proceeds can make a losing block despite total gain.
    for ownership, loss in product((49,50),("allow","deny","open")):
        terms = dict(bundle,sellersInAcquirer=control(ownership,25),
                     standaloneTargetBlockPrices=block_price_schedule([[0,4000],[1,45000]]))
        party = dict(discounted,allowableLossLots=[0] if loss == "allow" else [],
                     section267CashLossLots=[0] if loss == "deny" else None)
        result = run_bundle(party,relatedAcquisition=terms,holdings=holdings(ownership))
        row = result["postings"][0] if ownership == 49 else result["posting"]
        low, high = sorted(row["targetPurchaseAmounts"],key=lambda b: b["lot"])
        assert (low["proceeds"],low["originalFMV"],low["realized"],low["recognized"],low["buyerBasis"]) == (
            4000,30000,-1000,{"allow":-1000,"deny":0,"open":None}[loss],4000), row
        assert (high["proceeds"],high["originalFMV"],high["recognized"]) == (45000,20000,41000), row
        assert (low["lossReview"] or {}).get("code") == ("targetStockLossTreatment" if loss == "open" else None), row
        if ownership == 50:
            assert row["sellerRealizedGain"] == 40000, row

    dividend = dict(bundle,sellersInAcquirer=control(50,25),standaloneTargetBlockPrices=block_price_schedule(prices),
                    redemption=dict(reduction,votesAfter=fraction(80),commonAfter=fraction(80),otherExchangeGround=False))
    branch = run_bundle(discounted,relatedAcquisition=dividend,holdings=holdings(50),reporting=filing)
    row = branch["posting"]
    assert row["exchangeTreatment"] is False and row["priority"]["redemptionProperty"] == 49000, row
    assert row["acquiringDividend"] == 10000 and row["targetBasisReview"]["code"] == "combinedRelatedAcquisition", row
    for key in ("targetPurchaseAmounts","deemedTargetBlocks","beforeRedemptionBasis",
                "sellerBasisOfStockSold","sellerBasisAddedToAcquirerStock","acquiredLotBasis","returnedBasis",
                "gainAboveBasis","sellerRealizedGain","constructiveOwnershipBasis"):
        assert row[key] is None, (key,row)
    assert branch["reporting"]["corporationStatement"] is None, branch
    for bad_prices in ([], [[0,29400],[1,19601]], [[0,29400],[0,19600]], [[0,49000],[1,0]]):
        bad = run_bundle(discounted,relatedAcquisition=dict(bundle,standaloneTargetBlockPrices=block_price_schedule(bad_prices)),
                         holdings=holdings(50))
        assert bad["code"] == "standaloneTargetBlockPrice", bad

    observed_input_pairs["standaloneTargetControl304"] = [block_routes[49],block_routes[50]]
    at_control = dict(bundle,sellersInAcquirer=control(50,25))
    issuer_controls = dict(at_control,issuerInAcquirer=control(50,75),sellersInAcquirer=control(100,100),
                           subsidiaryStockAcquisitionCosts=0)
    subsidiary = run_bundle(complete,relatedAcquisition=issuer_controls,holdings=holdings(50))
    assert subsidiary["posting"]["priority"]["route"] == "subsidiary", subsidiary
    assert sorted(b["buyerBasis"] for b in subsidiary["posting"]["targetPurchaseAmounts"]) == [20000,30000]
    costs = run_bundle(complete,relatedAcquisition=dict(issuer_controls,subsidiaryStockAcquisitionCosts=7),
                holdings=holdings(50))["posting"]
    assert costs["acquiredLotBasis"] == 50007 and all(b["buyerBasis"] is None for b in costs["targetPurchaseAmounts"])

    remaining = dict(reduction,votesAfter=fraction(80),commonAfter=fraction(80),ownsAnyIssuerStockAfter=True)
    for finding in (None,False,True):
        terms = dict(at_control,redemption=dict(remaining,otherExchangeGround=finding))
        result = run_bundle(complete,relatedAcquisition=terms,holdings=holdings(50),reporting=filing)
        row = result["posting"]
        report = result["reporting"]
        assert report["corporationStatement"] is None and report["transferorStatements"] == [], report
        assert report["actualReview"] is None and report["deemedContribution"] is None, report
        assert row["exchangeTreatment"] is finding, row
        if finding is True:
            assert row["sellerRealizedGain"] == 41000 and report["deemedReview"] is None
        else:
            assert row["targetPurchaseAmounts"] is None, row
            assert row["acquiredLotBasis"] == (9000 if finding is False else None), row
            assert row["purchasedTargetLotIds"] == [0,1] and row["targetBasisReview"]["code"] == "combinedRelatedAcquisition"
            assert row["acquiringDividend"] == (10000 if finding is False else None), row
            assert report["deemedReview"]["code"] == (
                "deemedIssueRecords" if finding is False else "deemedReportCharacter"), report

    # Full dividend treatment fixes the deemed contribution even when a
    # target block has built-in loss. The regulation uses pre-transfer basis.
    full_dividend = dict(at_control,redemption=dict(remaining,otherExchangeGround=False),
                         acquiringAvailableEP=40000,issuingAvailableEP=10000)
    full_party = dict(complete,lots=[first,dict(second,basis=49000)])
    deemed_facts = dict(issued=[dict(owner=0,stockClass=0,shares=50000,votesPerShare=1)],
        classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],valueDenominator=1,
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    for elect, reverse in product((False,True),(False,True)):
        party = dict(full_party,lots=full_party["lots"][::-1] if reverse else full_party["lots"])
        result = run_bundle(party,relatedAcquisition=dict(full_dividend,reduceDeemedStock=elect),
            holdings=holdings(50),reporting=dict(filing,deemed304=deemed_facts))
        row = result["posting"]
        assert (row["acquiringDividend"],row["issuingDividend"]) == (40000,10000), row
        assert row["targetBasisReview"] is None, row
        assert {b["lot"]:b["corporateBasis"] for b in row["deemedTargetBlocks"]} == {
            0:5000,1:49000 if elect else 45000}, row
        report = result["reporting"]
        assert report["actualReview"] is None and report["deemedReview"] is None, report
        deemed = report["deemedContribution"]
        assert len(deemed["transferorStatements"]) == 1, deemed
        props = deemed["corporationStatement"]["property"]
        assert props["other"] == dict(marketValue=30000,adjustedBasis=5000), props
        assert props["lossDuplication"] == dict(marketValue=20000,adjustedBasis=49000), props
    # The classification of the redemption, not the size of available E&P,
    # determines whether the deemed property exchange must be reported.
    for ep, finding in product((None,10000),(False,True,None)):
        terms = dict(full_dividend,acquiringAvailableEP=ep,issuingAvailableEP=0,
                     redemption=dict(remaining,otherExchangeGround=finding))
        filing_records = dict(filing,deemed304=deemed_facts if finding is not True else None)
        result = run_bundle(full_party,relatedAcquisition=terms,holdings=holdings(50),reporting=filing_records)
        row = result["posting"]
        report = result["reporting"]
        if finding is False:
            assert row["acquiredLotBasis"] == 50000 and row["targetBasisReview"]["code"] == "combinedRelatedAcquisition", row
            assert row["returnedBasis"] is None and row["gainAboveBasis"] is None, row
            assert report["deemedReview"] is None and report["deemedContribution"]["corporationStatement"]["property"] == props, report
        else:
            assert report["deemedContribution"] is None, report
            if finding is None:
                assert report["deemedReview"]["code"] == "deemedReportCharacter", report
            else:
                assert report["deemedReview"] is None, report

    for wrong in ([],[0],[1,2]):
        assert run_bundle(complete,relatedAcquisition=dict(at_control,additionalTargetLots=wrong),
                   holdings=holdings(50))["code"] == "standaloneTargetBlocks"
    assert run_bundle(complete,relatedAcquisition=dict(at_control,sellersInAcquirer=control(49,25)),
               holdings=holdings(50))["code"] == "standaloneTargetOwnership"
    assert run_bundle(dict(complete,cash=49000),relatedAcquisition=at_control,
               holdings=holdings(50))["code"] == "combinedRelatedAcquisition"
    assert run_bundle(complete,relatedAcquisition=dict(at_control,separateCashPrice=49000),
               holdings=holdings(50))["code"] == "standaloneTargetBlocks"

    high_basis = dict(complete,lots=[first,dict(second,basis=49000)])
    for related, anchor in product((False,True),(0,1)):
        terms = dict(bundle,lot=anchor,additionalTargetLots=[1-anchor],
                     sellersInAcquirer=control(50 if related else 49,25))
        out = run_bundle(high_basis,relatedAcquisition=terms,holdings=holdings(50 if related else 49))
        r = out["posting"] if related else out["postings"][0]
        rows = sorted(r["targetPurchaseAmounts"],key=lambda b:b["lot"])
        assert [(b["lot"],b["realized"],b["recognized"]) for b in rows] == [(0,25000,25000),(1,-29000,None)]
        assert rows[1]["lossReview"]["code"] == "targetStockLossTreatment"
        if not related:
            assert r["assetResults"] == [dict(lot=0,recognized=25000,corporateBasis=30000)], r
            assert sorted((b["lot"],b["realized"]) for b in r["preInstallmentRealized"]) == [(0,25000),(1,-29000)]
            assert r["cashSaleLosses"] == [] and "assetLossReviews" not in r and "section351Trace" not in r, r
        else:
            assert r["sellerRealizedGain"] == -4000 and r["sellerBasisOfStockSold"] == 54000, r

    equipment = dict(original["lots"][0],id=91,value=100,basis=30)
    financed = dict(sale,lots=[stock,equipment],debt=100,operatingPurchaseDebt=dict(
        recourseAssumed=100,nonrecourseSubjectTo=0,purchasedLots=[91]))
    for acquiring,expected in ((49,"taxable"),(50,"relatedRedemption")):
        terms = dict(facts,sellersInAcquirer=control(acquiring,acquiring))
        out = run(financed,relatedAcquisition=terms)
        assert out["status"]=="operatingAssetPurchase",out
        assert out["purchases"][0]["assetResults"]==[dict(lot=91,recognized=70,corporateBasis=100)]
        other = out["companion"]
        assert other["status"]==expected,out
        if acquiring==50:
            assert (other["posting"]["acquiringDividend"],other["posting"]["issuingDividend"])==(35000,15000)
        else:
            assert other["postings"][0]["assetResults"]==[dict(lot=0,recognized=40000,corporateBasis=50000)]
    # Start from a valid cash acquisition. Change exactly the ownership,
    # consideration or debt record named by each validation rule.
    for change, terms, expected in [
        ({}, {"acquirer":4}, "relatedOwnership"),
        ({}, {"owner":7}, "relatedSeller"),
        ({}, {"lot":7}, "relatedStockLot"),
        ({}, {"issuer":7}, "relatedIssuer"),
        ({}, {"indirectOwnership":[dict(holder=0,corporation=4,stake=control(50,50))]}, "indirect304Ownership"),
        ({"cash":49999}, {}, "relatedPrice"),
        ({"cash":49999,"debt":1}, {}, "relatedDebtTotals"),
        ({}, {"redemption":dict(facts["redemption"],ownsAnyIssuerStockAfter=False)}, "redemptionOwnership"),
    ]:
        invalid = run(dict(sale,**change),relatedAcquisition=dict(facts,**terms))
        assert (invalid.get("kind"),invalid.get("code"))==("invalid",expected),invalid
    # The earlier protective surrender changes seller basis. The actual
    # ownership at purchase still independently selects the §304 route.
    historic = dict(issuer=4,issue=0,outsideShares=49,jointDominance=False,holders=[
        dict(owner=0,date=20250115,protectInvestment=True,
             surrendered=[dict(block=2,shares=10,basis=4000,acquired=20200101)],
             retained=[dict(block=1,shares=51,basis=10000,acquired=stock["acquired"],exchangeLot=0)])])
    for acquirer_control in (0,50):
        terms = dict(facts,issuerInAcquirer=control(0,acquirer_control),sellersInIssuer=control(51,51))
        actual = run(sale,relatedAcquisition=terms,priorShareSurrender=historic)
        after = run(dict(sale,lots=[dict(stock,basis=14000)]),relatedAcquisition=terms)
        assert actual["holders"][0]["currentLoss"]==0 and actual["companion"]["posting"]==after["posting"]
        assert actual["companion"]["posting"]["priority"]["route"]==("subsidiary" if acquirer_control else "brotherSister")
    # Reg. §1.304-5(b)(3). A contributes T stock for P stock. B receives only
    # cash. Test B's own §302 facts independently of the enlarged control group.
    def proprietary_group(issuer_a,held_b,parent=False,reverse=False):
        def blocks(left,right):
            return [dict(id=i,votes=n,value=n,creditedSellers=[i]) for i,n in enumerate((left,right)) if n]
        a = dict(original,id=0,cash=0,stockValue=issuer_a,lots=[dict(stock,id=10,value=issuer_a,basis=10)])
        price = 100-issuer_a
        b = dict(sale,id=1,cash=price,lots=[dict(stock,id=11,value=price,basis=30)])
        table = [dict(owner=i,stockClass=0,votesPerShare=1,shares=n) for i,n in enumerate((100-held_b,held_b)) if n]
        g = dict(stockTransfers=[[0,10],[1,11]],proprietaryOwners=[0,1] if held_b else [0],
                 issuerBefore=blocks(issuer_a,price),acquirerAfter=blocks(100-held_b,held_b))
        details = dict(facts,owner=1,lot=11,issuerInAcquirer=control(50,50) if parent else control(0,0),
                       sellersInIssuer=control(price,price),sellersInAcquirer=control(held_b,held_b),
                       acquiringAvailableEP=price,issuingAvailableEP=0,separateCashPrice=price,
                       proprietaryGroup=g,redemption=dict(facts["redemption"],votesBefore=fraction(price),
                       commonBefore=fraction(price),votesAfter=fraction(held_b),commonAfter=fraction(held_b),
                       ownsAnyIssuerStockAfter=bool(held_b)))
        parties = [b,a] if reverse else [a,b]
        return run(b,parties=parties,holdings=table,relatedAcquisition=details), (b,parties,table,details)
    for issuer_a,held_b,reverse in product((20,49,50,60),(0,1,49,50),(False,True)):
        out,_ = proprietary_group(issuer_a,held_b,reverse=reverse)
        purchase = out["stockPurchase"]
        if held_b==0:
            assert purchase["status"]=="taxable" and purchase["postings"][0]["assetResults"][0]["recognized"]==70-issuer_a
        else:
            r = purchase["posting"]
            assert r["priority"]["route"]=="brotherSister" and r["priority"]["redemptionProperty"]==100-issuer_a
            exchange = held_b<50 and 5*held_b < 4*(100-issuer_a)
            assert r["exchangeTreatment"]==exchange
            assert (r["sellerRealizedGain"] if exchange else r["acquiringDividend"]) == (70-issuer_a if exchange else 100-issuer_a)
        assert out["formation"]["status"]==("qualified" if 100-held_b>=80 else "taxable")
    observed_input_pairs["proprietarySellerGroup"] = [
        proprietary_group(20,n)[0]["stockPurchase"]["status"] for n in (0,1)]
    # For subsidiary priority use attribution of the acquirer shares to T.
    out,(b,parties,table,details) = proprietary_group(20,1,True)
    assert out["stockPurchase"]["posting"]["priority"]["route"]=="subsidiary"
    # The single-sale path also receives every target-lot identity explicitly.
    for reverse in (False,True):
        split = [dict(stock,id=10,value=8,basis=3),dict(stock,id=13,value=12,basis=7)]
        if reverse:
            split.reverse()
        joint = [dict(p,lots=split) if p["id"]==0 else p for p in parties]
        terms = dict(details,proprietaryGroup=dict(details["proprietaryGroup"],
                     stockTransfers=[[0,l["id"]] for l in split]+[[1,11]]))
        multiple = run(b,parties=joint,holdings=table,relatedAcquisition=terms)
        assert multiple.get("stockPurchase")==out["stockPurchase"],multiple
        issue, = multiple["formation"]["postings"]
        assert {r["lot"]:r["corporateBasis"] for r in issue["lots"]}=={10:3,13:7}
        repeated = dict(terms,proprietaryGroup=dict(terms["proprietaryGroup"],stockTransfers=[[0,10],[0,10],[1,11]]))
        assert run(b,parties=joint,holdings=table,relatedAcquisition=repeated)["code"]=="proprietaryGroup304"
    mixed = [dict(p,lots=[dict(stock,id=10,value=8,basis=3),
                  dict(original["lots"][0],id=13,value=12,basis=7)]) if p["id"]==0 else p for p in parties]
    opening_machine = dict(owner=8,exposure={"operating":{"identity":20}},value=25)
    direct = run(b,parties=mixed,holdings=table,relatedAcquisition=details,existingAssets=[opening_machine])
    assert direct["stockPurchase"]==out["stockPurchase"] and direct["formation"]["status"]=="qualified"
    assert {r["lot"]:r["corporateBasis"] for r in direct["formation"]["postings"][0]["lots"]}=={10:3,13:7}
    missing_target = dict(details,proprietaryGroup=dict(details["proprietaryGroup"],
                         stockTransfers=[[1,11]],proprietaryOwners=[1]))
    assert run(b,parties=mixed,holdings=table,relatedAcquisition=missing_target)["code"]=="proprietaryGroup304"
    independent = dict(original["lots"][0],id=99,value=0,basis=12)
    for i in (0,1):
        mixed = [dict(p,lots=p["lots"]+[independent],zeroValueFacts=[dict(lot=99,title={"abandoned":{
            "date":20250601,"use":{"business":{"lossSustained":20250601}}}})]) if p["id"]==i else p for p in parties]
        actual = run(b,parties=mixed,holdings=table,relatedAcquisition=details)
        assert actual["losses"][0]["ordinaryLoss"]==12
        assert actual["companion"]["stockPurchase"]==out["stockPurchase"] and actual["companion"]["formation"]==out["formation"]
    for patch in (dict(proprietaryOwners=[0]),dict(stockTransfers=[[0,11],[1,10]]),
                  dict(acquirerAfter=[dict(id=0,votes=100,value=100,creditedSellers=[0])])):
        bad = dict(details,proprietaryGroup=dict(details["proprietaryGroup"],**patch))
        assert run(b,parties=parties,holdings=table,relatedAcquisition=bad)["code"]=="proprietaryGroup304"
    false_ownership = dict(details["proprietaryGroup"],issuerBefore=[
        dict(id=0,votes=20,value=20,creditedSellers=[]),dict(id=1,votes=80,value=80,creditedSellers=[1])])
    assert run(b,parties=parties,holdings=table,relatedAcquisition=dict(
        details,proprietaryGroup=false_ownership))["code"]=="proprietaryGroup304"
    # X exchanges its machine with another individual at the same closing.
    # The machine changes neither the stock purchase price nor the dividend.
    barter = dict(original,id=7,lots=[dict(original["lots"][0],id=71,value=100,basis=40)],
                  stockValue=0,cash=0,otherBoot=100,distributedAssets=[dict(lot=78,value=100,basis=60)],
                  propertyBarters=[dict(surrenderedLot=71,receivedLot=78,surrenderedKind="equipment",receivedKind="equipment")])
    for parties in ([sale,barter],[barter,sale]):
        out = run(sale,parties=parties,relatedAcquisition=facts)
        assert out["status"]=="propertyBarters" and out["barters"][0]["corporation"]["recognized"]==40,out
        purchase = out["companion"]
        assert purchase["status"]=="relatedRedemption" and (purchase["posting"]["acquiringDividend"],purchase["posting"]["issuingDividend"])==(35000,15000),purchase
    # X buys Y shares under §304 and separately satisfies X's own bond.
    # Only the Y shares survive in X's portfolio. The coupon cannot enter the redemption price.
    dated = dict(issuer=5,instrument=17,purchasedOn=20250101,holdingPeriodStart=20250102,openingBasis=900,
                 marketDiscount={"excluded":dict(recordReference="Original-issue purchase record at issue price")},
                 principal={"surrendered":dict(stockValue=850,adjustedIssuePrice=1000,recapitalization=True)},
                 accruals=[dict(accruedOn=20250101,amount=40),dict(accruedOn=20250630,amount=60)])
    security = dict(interestPreviouslyIncluded=15,datedSecurity=dated,excludedCancellation=0)
    for creditor_id in (0,1):
        creditor = dict(original,id=creditor_id,lots=[],stockValue=0,cash=0,accruedInterest=100,issuerDebtFacts=security)
        if creditor_id == 0:
            parties = [dict(sale,accruedInterest=100,issuerDebtFacts=security)]
        else:
            parties = [sale,creditor]
        party_table = [dict(owner=creditor_id,stockClass=0,shares=100,votesPerShare=1)]
        result = run(sale,parties=parties,relatedAcquisition=dict(facts,separateCashPrice=50000),
                     holdings=party_table,investment=dict(template["investment"],existingPoolDiversifies=False))
        purchase = result["stockPurchase"]["posting"]
        assert purchase["acquiringDividend"] == 35000 and purchase["issuingDividend"] == 15000, result
        companion, = result["formation"]["postings"]
        assert companion["owner"] == creditor_id and companion["lots"] == []
        bond = companion["issuerDebt"]["security"]
        assert (bond["treatment"],bond["propertyStockBasis"],bond["currentInterest"],bond["issuerGrossCancellation"]) == ("section354",900,45,150)

    # Coyle v. United States, 415 F.2d 488. Modern-law reconstruction.
    # Son-held Realty shares enter attributed control, but none is the
    # father's actual retained Realty stock. He retains 303 C&R shares.
    family_stake=fraction(658,688)
    family_facts=dict(facts,individualSeller=True,sellersInIssuer=dict(votes=family_stake,value=family_stake),
        sellersInAcquirer=control(100,100),issuingAvailableEP=0,
        redemption=dict(facts["redemption"],votesBefore=family_stake,votesAfter=family_stake,
                        commonBefore=family_stake,commonAfter=family_stake))
    family_stock=dict(sale,cash=19800,lots=[dict(stock,value=19800,basis=9900)])
    sons=[dict(owner=i,stockClass=0,shares=125,votesPerShare=1) for i in (1,2,3)]
    for earnings in (0,1,9899,9900,12000,19800,None):
        p=run(family_stock,relatedAcquisition=dict(family_facts,acquiringAvailableEP=earnings),holdings=sons)["posting"]
        assert p["priority"]["route"]=="brotherSister" and p["exchangeTreatment"] is False
        assert p["acquiredLotBasis"]==p["beforeRedemptionBasis"]==9900 and p["sellerBasisAddedToAcquirerStock"]==0
        trace=p["constructiveOwnershipBasis"]
        assert trace["deemedStockBasis"]==9900
        outcomes=range(19801) if earnings is None else (earnings,)
        residuals={max(0,9900-(19800-e)) for e in outcomes}
        assert trace["residualBasis"]==dict(lower=min(residuals),upper=max(residuals))
        assert (trace["allocationIssue"] is None)==(max(residuals)==0)
        if trace["allocationIssue"] is not None:
            assert trace["allocationIssue"]["code"] == "combinedRelatedAcquisition"
            assert "retained issuer shares" in trace["allocationIssue"]["message"], trace
            assert trace["allocationIssue"]["authority"] == "§304(b)(2)–(3)", trace
        if earnings is not None:
            assert p["acquiringDividend"]==earnings and p["returnedBasis"]==min(19800-earnings,9900)
            assert p["gainAboveBasis"]==max(0,19800-earnings-9900)
    unclassified=run(family_stock,holdings=sons,relatedAcquisition=dict(family_facts,individualSeller=None,
        acquiringAvailableEP=12000))["posting"]
    assert unclassified["returnedBasis"] is None and unclassified["gainAboveBasis"] is None
    assert unclassified["constructiveOwnershipBasis"]["residualBasis"]==dict(lower=0,upper=2100)
    assert run(family_stock,relatedAcquisition=dict(family_facts,distributionStockBasis=1),
               holdings=sons)["code"]=="absentAcquirerShares"
    directly=run(family_stock,relatedAcquisition=dict(family_facts,acquiringAvailableEP=19800),
                 holdings=[dict(sons[0],owner=0,shares=1),dict(sons[0],shares=124),*sons[1:]])["posting"]
    assert directly["constructiveOwnershipBasis"] is None and directly["sellerBasisAddedToAcquirerStock"]==9900
    direct_holdings = [dict(sons[0],owner=0,shares=1),dict(sons[0],shares=124),*sons[1:]]
    direct_partial = dict(family_facts,acquiringAvailableEP=12000)
    for outside_basis, remaining, high in ((None,None,9900),(0,2100,2100),(1,None,2101)):
        exact = run(family_stock,relatedAcquisition=dict(direct_partial,distributionStockBasis=outside_basis),
                    holdings=direct_holdings)["posting"]
        assert exact["returnedBasis"] == 7800 and exact["acquiredLotBasis"] == 9900
        assert exact["sellerBasisAddedToAcquirerStock"] == remaining, exact
        assert exact["directDeemedBasisBounds"] == dict(lower=2100,upper=high)
    redemption = run(sale, relatedAcquisition=facts)
    assert redemption["status"] == "relatedRedemption"
    line = redemption["posting"]
    assert line["priority"]["route"] == "brotherSister" and line["redeemedCorporation"] == 5
    assert (line["acquiringDividend"], line["issuingDividend"], line["excessOverEP"]) == (35000, 15000, 0)
    assert line["acquiredLotBasis"] == 10000 and line["sellerBasisAddedToAcquirerStock"] is None
    assert line["directDeemedBasisBounds"] == dict(lower=0,upper=10000)
    assert line["returnedBasis"] == 0
    individual_line = run(sale, relatedAcquisition=dict(facts,individualSeller=True))["posting"]
    assert individual_line["sellerBasisAddedToAcquirerStock"] == 10000
    assert individual_line["directDeemedBasisBounds"] == dict(lower=10000,upper=10000)
    corporate_line = run(sale, relatedAcquisition=dict(facts,individualSeller=False))["posting"]
    assert corporate_line["sellerBasisAddedToAcquirerStock"] is None
    assert corporate_line["directDeemedBasisBounds"] == dict(lower=0,upper=10000)
    assessed_corporate = run(sale, relatedAcquisition=dict(facts,individualSeller=False,
        corporateDividend=dict(exDividendDate=template["date"],blocks=[
            dict(id=1,proceeds=50000,basis=10000,included=50000,deduction=4000)])))["posting"]
    assert assessed_corporate["sellerBasisAddedToAcquirerStock"] == 6000
    assert assessed_corporate["corporateDividendBlocks"][0]["basisReduction"] == 4000
    assert run(sale, relatedAcquisition=dict(facts, sellersInIssuer=control(49, 49)))["status"] == "taxable"
    assert run(sale, relatedAcquisition=dict(facts, issuerInAcquirer=control(0, 50)))["posting"]["redeemedCorporation"] == 4

    # Reg. §1.304-2(b), constructed same-day sales. The two sellers own
    # 25% each of X and 49% and 1% of Y. Y acquires 5 and 20 of X's 100
    # shares. Each §302 calculation attributes that seller's own share of Y's 25.
    def blocks(entries):
        return [dict(id=i,votes=n,value=n,creditedSellers=owners) for i,(n,owners) in enumerate(entries)]

    paired = []
    sellers = []
    for owner,shares,basis,buyer_pct in [(0,5,1000,49),(1,20,8000,1)]:
        after = (25-shares)*100 + buyer_pct*25
        char = dict(facts["redemption"], votesBefore=fraction(25), commonBefore=fraction(25),
                    votesAfter=fraction(after,10000), commonAfter=fraction(after,10000))
        paired.append(dict(facts, owner=owner,lot=owner,sellersInIssuer=control(25,25),
                           sellersInAcquirer=control(buyer_pct,buyer_pct),redemption=char,
                           acquiringAvailableEP=None,issuingAvailableEP=None))
        sellers.append(dict(sale, id=owner, cash=shares*1000,
                            lots=[dict(stock,id=owner,value=shares*1000,basis=basis)]))
    series = dict(sales=paired,relatedSales=True,issuerBlocks=blocks([(25,[0]),(25,[1]),(50,[])]),
                  acquirerBlocks=blocks([(49,[0]),(1,[1]),(50,[])]),
                  acquiringDividendBudget=3000,issuingDividendBudget=2000,currentYearOnly=True)
    def multi(group, parties=sellers, **fields):
        holdings = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in enumerate((49,1,50))]
        return run(parties[0],parties=parties,stockSaleSeries=group,**dict(dict(holdings=holdings),**fields))

    def indexed(out):
        assert out["status"] == "stockSaleSeries", out
        return {r["owner"]:r["result"] for r in out["sellers"]}

    # Same target, one exchange. B and C sell for cash and A takes only P
    # stock. Holding B's old P share changes the §304 group at exactly 50%.
    def cash_and_stock_group(target_a, held_b, buyer_a=80, reverse=False, reporting=None, disqualifying=False, dividend=0, seller_basis=4, held_c=0, other_ground=False, prior_independent=False, stock_blocks=None, cash_blocks=None, contributor_fields=None, formation_fields=None, seller_fields=None, sale_fields=None, **overrides):
        target_b = 10
        target_c = 100-target_a-target_b
        interest = [0]+([1] if held_b else [])+([2] if held_c else [])
        table = [dict(owner=o,stockClass=0,shares=n,votesPerShare=1)
                 for o,n in ((0,buyer_a),(1,held_b),(2,held_c),(8,100-buyer_a-held_b-held_c)) if n]
        contributor = dict(original,id=0,stockValue=target_a,cash=0,
                           lots=[dict(stock,id=10,value=target_a,basis=8)],
                           issuedClasses=[dict(stockClass=0,shares=buyer_a,value=target_a)])
        if stock_blocks is not None:
            contributor["lots"] = [dict(stock,id=lot,value=value,basis=basis)
                                   for lot,value,basis in stock_blocks]
        contributor.update(contributor_fields or {})
        parties = [contributor]
        offers = []
        for owner,price,retained,basis in ((1,target_b,held_b,seller_basis),(2,target_c,held_c,12)):
            parties.append(dict(sale,id=owner,cash=price,lots=[dict(stock,id=10+owner,value=price,basis=basis)]))
            offers.append(dict(facts,owner=owner,lot=10+owner,sellersInIssuer=control(price,price),
                sellersInAcquirer=control(retained,retained),acquiringAvailableEP=dividend if owner==1 else 0,issuingAvailableEP=0,
                distributionStockBasis=2 if owner==1 and retained else None,
                redemption=dict(facts["redemption"],votesBefore=fraction(price),commonBefore=fraction(price),
                    votesAfter=fraction(retained),commonAfter=fraction(retained),ownsAnyIssuerStockAfter=bool(retained),
                    disqualifyingSeries=disqualifying,otherExchangeGround=other_ground if owner==1 else False)))
        if cash_blocks is not None:
            parties[1]["lots"] = [dict(stock,id=i,value=v,basis=b) for i,v,b in cash_blocks]
            offers[0]["additionalTargetLots"] = [i for i,_,_ in cash_blocks if i != offers[0]["lot"]]
        parties[1].update(seller_fields or {})
        offers[0].update(sale_fields or {})
        group = dict(sales=offers,relatedSales=True,proprietaryOwners=interest,
            issuerBlocks=blocks([(target_a,[0]),(target_b,[1]),(target_c,[2])]),
            acquirerBlocks=blocks([(h["shares"],[h["owner"]] if h["owner"] in (0,1,2) else []) for h in table]),
            acquiringDividendBudget=0,issuingDividendBudget=0)
        group["acquiringDividendBudget"] = dividend
        if prior_independent:
            # The earlier sales predate the separate issue of A's actual P shares.
            # At that closing T's outstanding stock is unchanged and P has only 20 shares.
            del group["proprietaryOwners"]
            group["purchasesBeforeCompanion"] = True
            group["issuerBlocks"] = blocks([(target_a,[]),(target_b,[1]),(target_c,[2])])
            group["acquirerBlocks"] = blocks([(h["shares"],[h["owner"]] if h["owner"] in (1,2) else [])
                                              for h in table if h["owner"]!=0])
            for a in offers:
                held = held_b if a["owner"]==1 else held_c
                pct = fraction(held,100-buyer_a)
                a["sellersInAcquirer"] = dict(votes=pct,value=pct)
        group.update(overrides)
        if group.get("currentYearOnly"):
            group["sales"] = [dict(row,acquiringAvailableEP=None,issuingAvailableEP=None) for row in group["sales"]]
        if reverse:
            group["sales"] = group["sales"][::-1]
            parties.reverse()
        return multi(group,parties,holdings=table,reporting=reporting,**(formation_fields or {}))

    routes = {}
    for target_a,held_b,buyer_a,reverse in product((39,40,41),(0,1),(79,80),(False,True)):
        result = cash_and_stock_group(target_a,held_b,buyer_a,reverse)
        assert result["status"]=="stockPurchaseWithFormation", result
        sellers_at_issue = indexed(result["stockPurchase"])
        b,c = sellers_at_issue[1],sellers_at_issue[2]
        related = held_b==1 and target_a+10>=50
        if related:
            assert b["posting"]["priority"]["route"]=="brotherSister" and b["posting"]["exchangeTreatment"] is True
            assert b["posting"]["sellerRealizedGain"]==6 and b["posting"]["acquiredLotBasis"]==10
        else:
            assert b["status"]=="taxable" and b["postings"][0]["assetResults"][0]["recognized"]==6, b
        assert c["status"]=="taxable" and c["postings"][0]["assetResults"][0]["recognized"]==100-target_a-10-12
        expected_qualifies = buyer_a>=80
        assert result["formation"]["status"]==("qualified" if expected_qualifies else "taxable"),result
        lot = result["formation"]["postings"][0]
        assert (lot["lots"] if expected_qualifies else lot["assetResults"])[0]["recognized"]==(0 if expected_qualifies else target_a-8)
        routes[target_a,held_b,buyer_a] = b["posting"]["priority"]["route"] if related else "ordinary"
    observed_input_pairs["cashSeriesProprietaryGroup"] = [routes[40,n,80] for n in (1,0)]
    # Reg. §1.304-5(b) counts each shareholder once. Splitting A's target
    # shares into separately acquired tax lots preserves B's and C's outcomes.
    for held, buyer, ep, reverse in product((0,1),(79,80),(0,5),(False,True)):
        blocks_b = [(11,4,1),(21,6,3)]
        out = cash_and_stock_group(40,held,buyer,dividend=ep,reverse=reverse,
                                   cash_blocks=blocks_b[::-1] if reverse else blocks_b)
        assert out["status"]=="stockPurchaseWithFormation",out
        seller = indexed(out["stockPurchase"])[1]
        if held:
            redemption = seller["posting"]
            assert redemption["priority"]["route"]=="brotherSister" and redemption["exchangeTreatment"] is True
            assert {(r["id"],r["realized"]) for r in redemption["purchasedTargetBlocks"]}=={(11,3),(21,3)}
        else:
            lots = seller["postings"][0]["assetResults"]
            assert {(r["lot"],r["recognized"]) for r in lots}=={(11,3),(21,3)}
        a, = out["formation"]["postings"]
        assert a["owner"]==0
        lot, = a["lots"] if buyer==80 else a["assetResults"]
        assert (lot["lot"],lot["recognized"])==(10,0 if buyer==80 else 32)
    # One profitable target block and one loss block, with net realized loss.
    # The fact finder may settle each block's loss eligibility independently.
    for held, buyer, treatment in product((0,1),(79,80),("allowed","denied","open")):
        findings = ({"allowableLossLots":[21]} if treatment=="allowed" else
                    {"section267CashLossLots":[21]} if treatment=="denied" else {})
        out = cash_and_stock_group(40,held,buyer,cash_blocks=[(11,4,1),(21,6,11)],seller_fields=findings)
        assert out["status"]=="stockPurchaseWithFormation",out
        seller = indexed(out["stockPurchase"])[1]
        if held:
            posting = seller["posting"]
            assert posting["priority"]["route"]=="brotherSister" and posting["exchangeTreatment"] is True
            assert posting["sellerRealizedGain"] == -2 and posting["sellerBasisOfStockSold"] == 12
        else:
            posting, = seller["postings"]
            assert posting["cashSaleLosses"] == []
            assert {r["lot"]:r["recognized"] for r in posting["assetResults"]} == ({
                11:3, 21:-5 if treatment=="allowed" else 0} if treatment!="open" else {11:3})
        rows = {row["lot"]:row for row in posting["targetPurchaseAmounts"]}
        assert [(row["proceeds"],row["sellerBasis"],row["realized"],row["buyerBasis"])
                for row in (rows[11],rows[21])] == [(4,1,3,4),(6,11,-5,6)]
        assert rows[11]["recognized"]==3 and rows[11]["lossReview"] is None
        assert rows[21]["recognized"]=={"allowed":-5,"denied":0,"open":None}[treatment]
        if treatment=="open":
            assert rows[21]["lossReview"]["code"]=="targetStockLossTreatment"
        else:
            assert rows[21]["lossReview"] is None
        formation = out["formation"]
        assert formation["status"]==("qualified" if buyer==80 else "taxable")
        a, = formation["postings"]
        lot, = a["lots"] if buyer==80 else a["assetResults"]
        assert (lot["lot"],lot["recognized"])==(10,0 if buyer==80 else 32)
    conflicting = cash_and_stock_group(40,0,cash_blocks=[(11,4,1),(21,6,11)],
        seller_fields={"allowableLossLots":[21],"section267CashLossLots":[21]})
    assert conflicting["code"]=="cashSaleLossFacts"

    gains_by_shares = {}
    for actual, order in product((79,80),(False,True)):
        lots = [(10,16,3),(13,24,5)]
        if order:
            lots.reverse()
        out = cash_and_stock_group(40,1,actual,reverse=order,stock_blocks=lots)
        assert out["status"]=="stockPurchaseWithFormation",out
        sales = indexed(out["stockPurchase"])
        assert sales[1]["posting"]["exchangeTreatment"] is True and sales[1]["posting"]["sellerRealizedGain"]==6
        assert sales[2]["postings"][0]["assetResults"][0]["recognized"]==38
        issue = out["formation"]
        settled, = issue["postings"]
        if actual == 80:
            assert issue["status"]=="qualified" and settled["aggregateStockBasis"]==8
            assert {l["lot"]:(l["recognized"],l["corporateBasis"]) for l in settled["lots"]}=={10:(0,3),13:(0,5)}
        else:
            assert issue["status"]=="taxable"
            assert {l["lot"]:(l["recognized"],l["corporateBasis"]) for l in settled["assetResults"]}=={10:(13,16),13:(19,24)}
        rows = settled["lots"] if actual == 80 else settled["assetResults"]
        gains_by_shares[actual] = sum(row["recognized"] for row in rows)
    observed_input_pairs["multiLotProprietaryOwner"] = [gains_by_shares[n] for n in (79,80)]
    equipment = dict(original["lots"][0],id=13,value=24,basis=5)
    remaining_stock = dict(stock,id=10,value=16,basis=3)
    whole_target = dict(stock,id=10,value=40,basis=8)
    pure_equipment = [dict(equipment,id=10,value=40,basis=8),equipment]
    for vote_count,reverse in product((79,80),(True,False)):
        routes = []
        for donates_target,lots in ((True,[whole_target,equipment]),(False,pure_equipment)):
            result = cash_and_stock_group(40,1,vote_count,reverse=reverse,
                contributor_fields=dict(stockValue=64,issuedClasses=[dict(stockClass=0,shares=vote_count,value=64)],
                                        lots=lots[::-1] if reverse else lots),
                proprietaryOwners=[0,1] if donates_target else [1],
                formation_fields=dict(existingAssets=[dict(opening_machine,value=1)]))
            assert result["status"]=="stockPurchaseWithFormation", result
            sales=indexed(result["stockPurchase"])
            routes.append(sales[1]["status"])
            gain = sales[1]["posting"]["sellerRealizedGain"] if donates_target else sales[1]["postings"][0]["assetResults"][0]["recognized"]
            assert (gain,sales[2]["postings"][0]["assetResults"][0]["recognized"])==(6,38)
            q,=result["formation"]["postings"]
            rows=q["lots"] if vote_count==80 else q["assetResults"]
            assert {r["lot"]:(r["recognized"],r["corporateBasis"]) for r in rows} == (
                {10:(0,8),13:(0,5)} if vote_count==80 else {10:(32,40),13:(19,24)})
        assert routes==["relatedRedemption","taxable"]
    # $100 of T stock and $24 of machines. One dollar of existing
    # operating property puts X exactly at 80% investment assets.
    pair = []
    for existing in (0,1):
        result = cash_and_stock_group(40,1,contributor_fields=dict(stockValue=64,
            lots=[whole_target,equipment],issuedClasses=[dict(stockClass=0,shares=80,value=64)]),
            formation_fields=dict(existingAssets=[dict(opening_machine,value=existing)] if existing else [],
                                  investment=dict(template["investment"],existingPoolDiversifies=True)))
        pair.append(result["formation"]["status"])
        assert indexed(result["stockPurchase"])[1]["posting"]["sellerRealizedGain"]==6
    assert pair==["taxable","qualified"],pair
    observed_input_pairs["proprietaryInvestmentPool"]=pair
    observed_input_pairs["proprietaryTargetOrEquipment"]=routes
    assert cash_and_stock_group(40,1,contributor_fields=dict(lots=pure_equipment))["code"]=="seriesProprietaryGroup"
    for variant in (
            dict(contributor_fields=dict(lots=[remaining_stock,dict(equipment,exposure={"security":{"issuer":7,"issue":0}})])),
            dict(contributor_fields=dict(stockValue=39,issuedClasses=[dict(stockClass=0,shares=80,value=39)],
                 issuerPurchaseRights=dict(stockRights=0,warrants=1))),
            dict(corporateLinks=[dict(holder=8,corporation=5,stake=control(19,19))])):
        pending = cash_and_stock_group(40,1,**variant)
        assert pending.get("code")=="combinedRelatedAcquisition",pending
    for changes in (dict(proprietaryOwners=[0]),dict(proprietaryOwners=[0,1,1]),dict(proprietaryOwners=[7]),
                    dict(purchasesBeforeCompanion=True),dict(relatedSales=False)):
        assert cash_and_stock_group(40,1,**changes)["code"]=="seriesProprietaryGroup"
    # With ten old P shares B owns 10% of T through P at closing, exactly
    # B's old T percentage. The same acquisition now contains a deemed issue.
    for retained,disqualifying in ((10,False),(1,True)):
        incomplete = cash_and_stock_group(40,retained,disqualifying=disqualifying)
        assert incomplete["formation"]["code"]=="jointSeriesTiming"
        sellers_by_id = indexed(incomplete["stockPurchase"])
        assert sellers_by_id[1]["posting"]["exchangeTreatment"] is False and sellers_by_id[2]["status"]=="taxable"
    assert cash_and_stock_group(40,1,relatedSales=None)["stockPurchase"]==cash_and_stock_group(40,1)["stockPurchase"]
    actual_form = dict(acquirer=dict(name="P",ownReturn=10),transferors=[
        dict(owner=i,taxpayer=dict(name=name,ownReturn=20+i)) for i,name in enumerate(("A","B","C"))],
        classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],
        completeAttachmentsOn=[],grandfatheredAgreement=False)
    for holder in (0,1):
        args = dict(cash_blocks=[(11,4,1),(21,6,11)],seller_fields={"section267CashLossLots":[21]})
        before = cash_and_stock_group(40,holder,**args)
        with_filing = cash_and_stock_group(40,holder,reporting=actual_form,**args)
        assert with_filing["formation"] == before["formation"] and with_filing["stockPurchase"] == before["stockPurchase"]
        filing = with_filing["reporting"]
        assert filing["actualReview"] is None and filing["deemedReview"] is None
        assert filing["corporationStatement"]["property"]["other"] == dict(marketValue=40,adjustedBasis=8)
    timing = []
    for separate in (False,True):
        out = cash_and_stock_group(40,1,prior_independent=separate,reporting=actual_form)
        sales = indexed(out["stockPurchase"])
        b = sales[1]
        timing.append(b["status"])
        assert sales[2]["status"]=="taxable" and out["formation"]["status"]=="qualified",out
        assert (b["postings"][0]["assetResults"][0]["recognized"] if separate else b["posting"]["sellerRealizedGain"])==6
        filing = out["reporting"]
        assert filing["corporationStatement"]["property"]["other"] == dict(marketValue=40,adjustedBasis=8),filing
    assert timing==["relatedRedemption","taxable"],timing
    observed_input_pairs["separateProprietaryIssue"] = timing
    def interleaved(c_after, equipment=False, same_day=False):
        def owning(owner,shares):
            return dict(owner=owner,stockClass=0,shares=shares,votesPerShare=1)
        initial = [owning(1,1),owning(2,10),owning(8,9)]
        final = [owning(0,80),*initial]
        before_b = blocks([(10,[1]),(50,[2]),(40,[])])
        # P has already bought B's ten T shares. If A supplied its forty T shares
        # earlier, C indirectly holds 10% of fifty. Otherwise C holds 50% of ten.
        prior_p_t = 10 if equipment or not c_after else 50
        pct_c = 10 if c_after else 50
        pct_b = 1 if c_after else 5
        indirect_b = pct_b*prior_p_t
        credited_c = 5000+pct_c*prior_p_t
        at_c = blocks([(indirect_b,[1]),(credited_c,[2]),(10000-indirect_b-credited_c,[])])
        def buyer(holdings):
            return blocks([(h["shares"],[h["owner"]] if h["owner"] in (1,2) else []) for h in holdings])
        p0 = buyer(initial)
        final_p_t = prior_p_t+50
        post_c = pct_c*final_p_t
        after = blocks([(pct_b*final_p_t,[1]),(post_c,[2]),(10000-(pct_b+pct_c)*final_p_t,[])])
        def sale_terms(owner,owned_target,target_after,owned_buyer):
            return dict(facts,owner=owner,lot=owner,sellersInIssuer=dict(votes=owned_target,value=owned_target),
                sellersInAcquirer=control(owned_buyer,owned_buyer),acquiringAvailableEP=0,issuingAvailableEP=0,
                redemption=dict(facts["redemption"],votesBefore=owned_target,commonBefore=owned_target,
                                votesAfter=target_after,commonAfter=target_after,ownsAnyIssuerStockAfter=True))
        offers=[sale_terms(1,fraction(10),fraction(50,10000),5),
                sale_terms(2,fraction(credited_c,10000),fraction(post_c,10000),pct_c)]
        value = 10 if equipment else 40
        contributed = dict(original["lots"][0] if equipment else stock,id=0,value=value,basis=8)
        parties = [dict(original,lots=[contributed],cash=0,stockValue=value,
                        issuedClasses=[dict(stockClass=0,shares=80,value=value)])]
        for owner,price,basis in ((1,10,4),(2,50,12)):
            parties.append(dict(sale,id=owner,lots=[dict(stock,id=owner,value=price,basis=basis)],stockValue=0,cash=price))
        issue_day = 20250701
        dates = [issue_day,issue_day] if same_day else [20250615,20250715 if c_after else 20250625]
        cap_c = final if c_after else initial
        snapshots = [dict(owner=1,date=dates[0],issuerBlocks=before_b,acquirerBlocks=p0,holdings=initial),
                     dict(owner=2,date=dates[1],issuerBlocks=at_c,acquirerBlocks=buyer(cap_c),holdings=cap_c)]
        timeline = dict(snapshots=snapshots,finalIssuer=after,finalAcquirer=buyer(cap_c),
                        years=[dict(year=2025,acquiringBudget=0,issuingBudget=0)],
                        salesAfterIndependentIssue=[2] if c_after else [])
        group = dict(sales=offers,relatedSales=False,issuerBlocks=before_b,acquirerBlocks=p0,
                     acquiringDividendBudget=0,issuingDividendBudget=0,timeline=timeline)
        investment = dict(template["investment"],existingPoolDiversifies=True) if equipment else template["investment"]
        return dict(template,date=issue_day,parties=parties,holdings=final,stockSaleSeries=group,investment=investment,
                    reporting=actual_form)
    def assess_schedule(exchange):
        return cli_json([executable],input=json.dumps(exchange),text=True)
    pair = []
    for after_issue, equipment, same_day, reverse in product((False,True),(False,True),(False,True),(False,True)):
        exchange = interleaved(after_issue,equipment,same_day)
        if reverse:
            exchange["parties"].reverse()
            series_input = exchange["stockSaleSeries"]
            series_input["sales"].reverse()
            series_input["timeline"]["snapshots"].reverse()
        out = assess_schedule(exchange)
        sales = indexed(out["stockPurchase"])
        assert sales[1]["status"]=="taxable" and sales[2]["status"]==("taxable" if after_issue else "relatedRedemption"),out
        c = sales[2]
        assert (c["postings"][0]["assetResults"][0]["recognized"] if after_issue else c["posting"]["sellerRealizedGain"])==38
        if not (equipment or same_day or reverse): pair.append(c["status"])
        qualifies = not equipment or after_issue
        assert out["formation"]["status"]==("qualified" if qualifies else "taxable"),out
        filing = out["reporting"]["corporationStatement"]
        if qualifies:
            assert filing["property"]["other"]==dict(marketValue=10 if equipment else 40,adjustedBasis=8)
        else:
            assert filing is None and out["formation"]["postings"][0]["assetResults"][0]["recognized"]==2
    observed_input_pairs["interleavedProprietaryIssue"] = pair
    # The earlier sale can be a §301 redemption. Its deemed statement includes
    # C's stock alone and uses the twenty-share register from before A's actual issue.
    exchange = interleaved(False)
    g = exchange["stockSaleSeries"]
    c_offer = g["sales"][1]
    c_offer["redemption"]["disqualifyingSeries"] = True
    c_offer.update(acquiringAvailableEP=50,distributionStockBasis=12)
    g["acquiringDividendBudget"] = 50
    g["timeline"]["years"][0]["acquiringBudget"] = 50
    old_cap = g["timeline"]["snapshots"][1]["holdings"]
    terms = dict(issued=[dict(owner=2,stockClass=0,shares=50,votesPerShare=1)],
                 classes=actual_form["classes"],valueDenominator=1,rulings=[],
                 completeAttachmentsOn=[],grandfatheredAgreement=False,beforeCompanion=old_cap)
    exchange["reporting"] = dict(actual_form,deemed304=terms)
    out = assess_schedule(exchange)
    assert indexed(out["stockPurchase"])[2]["posting"]["acquiringDividend"]==50
    actual = out["reporting"]["corporationStatement"]
    deemed = out["reporting"]["deemedContribution"]["corporationStatement"]
    assert actual["property"]["other"]==dict(marketValue=40,adjustedBasis=8)
    assert deemed["property"]["other"]==dict(marketValue=50,adjustedBasis=12)
    # A dated pure cash seller can sell two identified lots while another
    # transferor has a separate stock issue and the earlier seller has no filing.
    for elect, reverse in product((False,True),(False,True)):
        bundled = deepcopy(exchange)
        bundle_series = bundled["stockSaleSeries"]
        bundle_sale = bundle_series["sales"][1]
        bundle_sale.update(additionalTargetLots=[22],reduceDeemedStock=elect)
        bundle_sale.pop("distributionStockBasis")
        c_party = bundled["parties"][2]
        original_c, = c_party["lots"]
        c_lots = [dict(original_c,value=30,basis=8),dict(original_c,id=22,value=20,basis=45)]
        c_party["lots"] = c_lots[::-1] if reverse else c_lots
        if reverse:
            bundled["parties"].reverse()
            bundle_series["sales"].reverse()
        c_records = dict(terms,beforeCompanion=old_cap)
        bundled["reporting"] = dict(actual_form,saleClosings304=[
            dict(sellers=[1]),dict(sellers=[2],statement=c_records)])
        result = assess_schedule(bundled)
        bought = indexed(result["stockPurchase"])[2]["posting"]
        units = result["amountDenominator"]
        assert bought["acquiringDividend"] == 50*units, bought
        assert {b["lot"]:b["corporateBasis"] // units for b in bought["deemedTargetBlocks"]} == {
            2:8,22:45 if elect else 42}, bought
        report = result["reporting"]
        assert report["corporationStatement"] == actual and report["actualReview"] is None, report
        prior, closing = report["saleClosings"]
        assert prior["statements"] is None and prior["issue"] is None, prior
        assert closing["issue"] is None, closing
        assert len(closing["statements"]["transferorStatements"]) == 1, closing
        statement = closing["statements"]["corporationStatement"]
        assert statement["transferDates"] == [20250625], statement
        assert statement["property"]["other"] == dict(marketValue=30,adjustedBasis=8), statement
        assert statement["property"]["lossDuplication"] == dict(marketValue=20,adjustedBasis=45), statement
    # The same package can sit alongside another dated dividend-equivalent
    # acquisition. Each price gets its own deemed issue and return record.
    two_closings = deepcopy(bundled)
    two_series = two_closings["stockSaleSeries"]
    earlier_offer = next(row for row in two_series["sales"] if row["owner"] == 1)
    earlier_offer["redemption"]["disqualifyingSeries"] = True
    earlier_offer["acquiringAvailableEP"] = 10
    two_series.update(relatedSales=True,acquiringDividendBudget=60)
    two_series["timeline"]["years"][0]["acquiringBudget"] = 60
    two_closings["reporting"]["saleClosings304"][0]["statement"] = dict(terms,
        issued=[dict(owner=1,stockClass=0,shares=10,votesPerShare=1)],beforeCompanion=old_cap)
    result = assess_schedule(two_closings)
    two_report = result["reporting"]
    assert two_report["corporationStatement"] == actual, two_report
    assert [c["statements"]["corporationStatement"]["transferDates"] for c in two_report["saleClosings"]] == [
        [20250615],[20250625]], two_report
    assert [c["statements"]["corporationStatement"]["property"]["other"]["marketValue"]
            for c in two_report["saleClosings"]] == [10,30], two_report
    observed_input_pairs["datedBundledDeemedIssue304"] = [
        sum(c["statements"] is not None for c in report["saleClosings"]),
        sum(c["statements"] is not None for c in two_report["saleClosings"])]
    terms["beforeCompanion"] = exchange["holdings"]
    out = assess_schedule(exchange)
    assert out["reporting"]["deemedReview"]["code"]=="datedDeemedIssue304" and out["reporting"]["corporationStatement"]==actual
    broken = interleaved(True)
    timeline = broken["stockSaleSeries"]["timeline"]
    for invalid in ([2,2],[8]):
        timeline["salesAfterIndependentIssue"] = invalid
        assert assess_schedule(broken)["code"]=="stockSaleSeriesFacts"
    timeline["salesAfterIndependentIssue"]=[]
    assert assess_schedule(broken)["code"]=="saleTimeline304"
    timeline["salesAfterIndependentIssue"]=[2]
    timeline["snapshots"][1]["holdings"]=timeline["snapshots"][0]["holdings"]
    assert assess_schedule(broken)["code"]=="saleTimeline304"
    for retained in (0,1):
        filing = cash_and_stock_group(40,retained,reporting=actual_form)["reporting"]
        assert filing["deemedContribution"] is None and filing["deemedReview"] is None, filing
        assert filing["corporationStatement"]["property"]["other"]==dict(marketValue=40,adjustedBasis=8),filing
        assert len(filing["transferorStatements"])==1
    common = {"atIssuePrice":{"stockClass":0}}
    def recorded(owner,cls,shares,votes,amount,units):
        h = dict(owner=owner,stockClass=cls,shares=shares,votesPerShare=votes)
        return {"recorded":{"shareDenominator":units,"blocks":[[h,amount]]}}
    # A gives $40 for n shares, B sells for $10 and keeps ten actual P
    # shares. B gets n/4 deemed shares immediately before the redemption.
    for n,dividend,basis in product((64,66,67,69,70,80),(0,6,10),(4,14)):
        fraction_issued = Fraction(n,4)
        qualifies = Fraction(n+10+fraction_issued,100+fraction_issued)>=Fraction(4,5)
        expected = None
        for joint in (common,recorded(1,0,n,1,10,4)):
            out = cash_and_stock_group(40,10,n,jointFormationIssue=joint,reporting=actual_form,
                                       dividend=dividend,seller_basis=basis)
            assert out["status"]=="stockPurchaseWithFormation",out
            sellers_now = indexed(out["stockPurchase"])
            b = sellers_now[1]["posting"]
            assert b["exchangeTreatment"] is False and b["acquiringDividend"]==dividend
            assert b["acquiredLotBasis"]==min(basis,10)
            assert b["returnedBasis"]==min(10-dividend,basis+2)
            assert b["gainAboveBasis"]==max(0,10-dividend-basis-2)
            assert sellers_now[2]["postings"][0]["assetResults"][0]["recognized"]==38
            actual = out["formation"]
            assert actual["status"]==("qualified" if qualifies else "taxable"),actual
            posted, = actual["postings"]
            lots=posted["lots" if qualifies else "assetResults"]
            assert lots[0]["recognized"]==(0 if qualifies else 32) and lots[0]["corporateBasis"]==(8 if qualifies else 40)
            file=out["reporting"]
            assert file["deemedContribution"] is None and file["actualReview"] is None and file["deemedReview"] is None,file
            assert len(file["transferorStatements"])==1+int(qualifies)
            totals=file["corporationStatement"]["property"]
            assert totals["other"]==dict(marketValue=(40 if qualifies else 0)+(10 if basis<=10 else 0),
                                        adjustedBasis=(8 if qualifies else 0)+(basis if basis<=10 else 0)),totals
            if expected is not None:
                assert expected==(actual,file)
            expected=actual,file
    # The deemed issue uses the whole $10 of the two-block §301 purchase.
    # At 67 actual shares, using only the $4 anchor would fail control.
    for n in (66,67):
        options = dict(cash_blocks=[(11,4,1),(21,6,11)],jointFormationIssue=common,dividend=5)
        def run_dividend(report):
            return cash_and_stock_group(40,10,n,reporting=report,**options)
        plain = run_dividend(None)
        filed = run_dividend(actual_form)
        assert filed["formation"] == plain["formation"] and filed["stockPurchase"] == plain["stockPurchase"]
        redemption = indexed(filed["stockPurchase"])[1]["posting"]
        assert redemption["exchangeTreatment"] is False and redemption["acquiringDividend"] == 5
        assert redemption["purchasedTargetLotIds"] == [11,21]
        assert redemption["acquiredLotBasis"] == 10 and redemption["returnedBasis"] == 5
        assert redemption["targetBasisReview"] is None
        basis = {r["lot"]: (r["sellerBasis"],r["corporateBasis"],r["lossDuplication"])
                 for r in redemption["deemedTargetBlocks"]}
        assert basis == {11:(1,1,False),21:(11,9,True)}
        filing = filed["reporting"]
        assert filing["actualReview"] is None and filing["deemedReview"] is None
        categories = filing["corporationStatement"]["property"]
        assert categories["lossDuplication"] == dict(marketValue=6,adjustedBasis=11)
        assert categories["other"] == dict(marketValue=4+(40 if n==67 else 0),adjustedBasis=1+(8 if n==67 else 0))
        formation = filed["formation"]
        assert formation["status"] == ("qualified" if n==67 else "taxable")
        a, = formation["postings"]
        gain, = a["lots"] if n==67 else a["assetResults"]
        assert gain["recognized"] == (0 if n==67 else 32)
    # Three actual target blocks. A $2 net loss is apportioned to two loss
    # blocks with gross losses $3 and $2. A valid election puts the entire
    # reduction on the deemed stock instead of the acquired target blocks.
    for elect, reverse in product((True,False),(True,False)):
        target_lots = [(11,4,1),(21,3,6),(22,3,5)]
        if reverse:
            target_lots.reverse()
        out = cash_and_stock_group(40,10,67,reverse=reverse,reporting=actual_form,dividend=5,
            cash_blocks=target_lots,jointFormationIssue=common,sale_fields={"reduceDeemedStock":elect,"individualSeller":True,"distributionStockBasis":0})
        den = out["amountDenominator"]
        if not elect:
            assert den == 5
        seller = indexed(out["stockPurchase"])[1]["posting"]
        assert seller["exchangeTreatment"] is False and seller["acquiringDividend"]==5*den
        assert seller["acquiredLotBasis"]==(12 if elect else 10)*den
        assert seller["sellerBasisAddedToAcquirerStock"]==(5 if elect else 7)*den
        lots = {r["lot"]:Fraction(r["corporateBasis"],den) for r in seller["deemedTargetBlocks"]}
        assert lots == ({11:1,21:6,22:5} if elect else {11:1,21:Fraction(24,5),22:Fraction(21,5)})
        filing = out["reporting"]
        assert filing["actualReview"] is None and filing["deemedReview"] is None
        assert filing["amountDenominator"] == den
        assert len(filing["transferorStatements"]) == 2
        categories = filing["corporationStatement"]["property"]
        assert categories["lossDuplication"] == dict(marketValue=6*den,adjustedBasis=11*den)
        assert categories["other"] == dict(marketValue=44*den,adjustedBasis=9*den)
        formed, = out["formation"]["postings"]
        assert formed["lots"][0]["recognized"]==0 and formed["aggregateStockBasis"]==8*den
    net_gain = cash_and_stock_group(40,10,67,reporting=actual_form,dividend=5,
        cash_blocks=[(11,4,1),(21,3,5),(22,3,3)],jointFormationIssue=common)
    seller = indexed(net_gain["stockPurchase"])[1]["posting"]
    assert seller["acquiredLotBasis"] == 9
    assert {r["lot"]:(r["corporateBasis"],r["lossDuplication"]) for r in seller["deemedTargetBlocks"]} == {
        11:(1,False),21:(5,False),22:(3,False)}
    filing = net_gain["reporting"]
    assert filing["actualReview"] is None and filing["deemedReview"] is None
    assert filing["corporationStatement"]["property"]["lossDuplication"] == dict(marketValue=0,adjustedBasis=0)
    assert filing["corporationStatement"]["property"]["other"] == dict(marketValue=50,adjustedBasis=17)
    # Nonvoting deemed shares cannot fill the shortfall in the vote. They
    # are still the entire nonvoting class owned by the contributing group.
    form_two=dict(actual_form,classes=[dict(actual_form["classes"][0],valuePerShare=40),
                                     dict(stockClass=1,valuePerShare=69,venue="neither")])
    result_pair=[]
    for issue,report in ((recorded(1,1,10,0,10,1),form_two),(common,actual_form)):
        out=cash_and_stock_group(40,10,69,jointFormationIssue=issue,reporting=report)
        a,=out["formation"]["postings"]
        results=a["lots" if out["formation"]["status"]=="qualified" else "assetResults"]
        result_pair.append(results[0]["recognized"])
    # Exhaust the feasible voting splits with ten retained shares, keeping
    # A+B at or above §304's 50% buyer threshold. The separate control oracle
    # uses rational shares and independently checks each possible order.
    for n in range(40,91):
        for issue,deemed_votes in ((common,Fraction(n,4)),(recorded(1,1,10,0,10,1),0)):
            correct = Fraction(n + 10 + deemed_votes,100 + deemed_votes) >= Fraction(4,5)
            prior = None
            for reverse in (False,True):
                out = cash_and_stock_group(40,10,n,reverse=reverse,jointFormationIssue=issue)
                actual = out["formation"]
                assert actual["status"]==("qualified" if correct else "taxable")
                lots = actual["postings"][0]["lots" if correct else "assetResults"]
                assert (lots[0]["recognized"],lots[0]["corporateBasis"])==((0,8) if correct else (32,40))
                current = actual,indexed(out["stockPurchase"])
                assert prior is None or current==prior
                prior = current
    print("204 joint §304 control cases matched exact voting fractions across every feasible split, two classes and both input orders")
    inconsistent = dict(form_two, classes=[dict(c,valuePerShare=1) for c in form_two["classes"]])
    wrong_prices = cash_and_stock_group(40,10,69,jointFormationIssue=recorded(1,1,10,0,10,1),reporting=inconsistent)
    assert wrong_prices["reporting"]["code"]=="jointSeriesIssueFacts" and wrong_prices["formation"]["status"]=="taxable"
    scaled_prices = dict(form_two, classes=[dict(c,valuePerShare=7*c["valuePerShare"]) for c in form_two["classes"]])
    valid = [cash_and_stock_group(40,10,69,jointFormationIssue=recorded(1,1,10,0,10,1),reporting=report)["reporting"]
             for report in (form_two,scaled_prices)]
    assert valid[0]==valid[1] and len(valid[0]["transferorStatements"])==1
    observed_input_pairs["jointRedemptionClass"]=result_pair
    assert result_pair==[32,0]
    assert cash_and_stock_group(40,10,69,jointFormationIssue={"atIssuePrice":{"stockClass":2}})["formation"]["code"]=="deemedClassPrice"
    for issue in (recorded(2,0,69,1,10,4),recorded(1,0,68,1,10,4),
                  recorded(1,0,69,0,10,4),recorded(1,0,69,1,9,4),recorded(1,0,69,1,10,0)):
        assert cash_and_stock_group(40,10,69,jointFormationIssue=issue)["code"]=="jointSeriesIssueFacts"
    assert cash_and_stock_group(40,1,jointFormationIssue=common)["code"]=="jointSeriesIssueFacts"
    missing=cash_and_stock_group(40,10,69,reporting=actual_form)["reporting"]
    assert missing["actualReview"]["code"]==missing["deemedReview"]["code"]=="jointSeriesTiming"
    for terms in ({},{"jointFormationIssue":common}):
        unresolved = cash_and_stock_group(40,10,69,other_ground=None,reporting=actual_form,**terms)
        assert unresolved["formation"]["code"]=="deemedReportCharacter"
        assert unresolved["reporting"]["deemedReview"]["code"]==unresolved["reporting"]["actualReview"]["code"]=="deemedReportCharacter"
        assert indexed(unresolved["stockPurchase"])[2]["postings"][0]["assetResults"][0]["recognized"]==38
    # Two §301 sellers share $7 of current E&P in proportion to $10 and
    # $50 cash. Money units refine, including the recorded class valuations.
    recorded_joint={"recorded":{"shareDenominator":1,"blocks":[
        [dict(owner=1,stockClass=0,shares=10,votesPerShare=1),10],
        [dict(owner=2,stockClass=0,shares=50,votesPerShare=1),50]]}}
    for joint in (common,recorded_joint):
        each=cash_and_stock_group(40,10,40,held_c=50,jointFormationIssue=joint,reporting=actual_form,
                                  acquiringDividendBudget=7,currentYearOnly=True)
        units=each["amountDenominator"]
        assert units>1 and each["formation"]["status"]=="qualified",each
        rows_joint=indexed(each["stockPurchase"])
        assert [Fraction(rows_joint[i]["posting"]["acquiringDividend"],units) for i in (1,2)]==[Fraction(7,6),Fraction(35,6)]
        report=each["reporting"]
        assert report["amountDenominator"]==1 and len(report["transferorStatements"])==3
        assert report["corporationStatement"]["property"]["other"]==dict(marketValue=100,adjustedBasis=24)
    assert cash_and_stock_group(40,10,40,held_c=50,jointFormationIssue=common,simultaneousDeemedIssue=False)["code"]=="jointSeriesIssueFacts"
    print("72 joint issue schedules tested exact deemed shares, group control, loss duplication and combined statements")
    print("24 integrated §304 cash and stock combinations preserve seller routes, §351 control and the actual filing")
    rows = indexed(multi(series))
    a,b = (rows[i]["posting"] for i in (0,1))
    assert (a["acquiringDividend"],a["issuingDividend"],a["acquiredLotBasis"]) == (3000,2000,1000)
    assert b["sellerRealizedGain"] == 12000 and b["exchangeTreatment"] is True
    assert rows == indexed(multi(dict(series,sales=paired[::-1],issuerBlocks=series["issuerBlocks"][::-1]),sellers[::-1]))
    assert all(r["status"]=="taxable" for r in indexed(multi(dict(series,relatedSales=False))).values())
    assert all(r["code"]=="relatedSalesFinding" for r in indexed(multi(dict(series,relatedSales=None))).values())
    # Overlapping constructive owners of one actual share yield a 49% union.
    overlap = blocks([(24,[0]),(24,[1]),(1,[0,1]),(51,[])])
    assert all(r["status"]=="taxable" for r in indexed(multi(dict(series,issuerBlocks=overlap))).values())
    duplicate = [dict(r,id=0) for r in overlap]
    assert multi(dict(series,issuerBlocks=duplicate))["code"] == "stockSaleSeriesFacts"
    assert multi(dict(series,sales=[paired[0],paired[0]]))["code"] == "stockSaleSeriesFacts"
    assert multi(dict(series,sales=[dict(paired[0],sellersInIssuer=control(26,26)),paired[1]]))["code"] == "stockSaleSeriesFacts"
    # A controlling parent takes priority even when the relation between sales is unknown.
    subseries = [dict(r,issuerInAcquirer=control(50,50)) for r in paired]
    assert all(r["posting"]["priority"]["route"]=="subsidiary" for r in
               indexed(multi(dict(series,sales=subseries,relatedSales=None))).values())
    # Enumerate the two independent 50% control tests. The issuer can meet
    # the threshold by votes and the acquirer by value, or vice versa. Neither
    # shareholder individually reaches half in any of these transactions.
    for iv,iw,bv,bw,connected,parent in product((49,50),(49,50),(49,50),(49,50),(False,True,None),(False,True)):
        def ownership(votes,value):
            return [dict(id=0,votes=25,value=25,creditedSellers=[0]),
                    dict(id=1,votes=votes-25,value=value-25,creditedSellers=[1]),
                    dict(id=2,votes=100-votes,value=100-value,creditedSellers=[])]
        sale_rows = [dict(r,sellersInIssuer=control(25 if j==0 else iv-25,25 if j==0 else iw-25),
                          sellersInAcquirer=control(25 if j==0 else bv-25,25 if j==0 else bw-25),
                          issuerInAcquirer=control(0,50 if parent else 0)) for j,r in enumerate(paired)]
        cap_table = [dict(owner=o,stockClass=o,shares=n,votesPerShare=1)
                     for o,n in [(0,25),(1,bv-25),(4 if parent else 2,100-bv)]]
        evaluated = indexed(multi(dict(series,sales=sale_rows,issuerBlocks=ownership(iv,iw),
                                       acquirerBlocks=ownership(bv,bw),relatedSales=connected),holdings=cap_table))
        both_controlled = max(iv,iw)>=50 and max(bv,bw)>=50
        for r in evaluated.values():
            if parent:
                assert r["posting"]["priority"]["route"]=="subsidiary"
            elif both_controlled and connected is None:
                assert r["code"]=="relatedSalesFinding"
            elif both_controlled and connected:
                assert r["posting"]["priority"]["route"]=="brotherSister"
            else:
                assert r["status"]=="taxable"
    print("96 seller-group vote, value, relatedness and subsidiary priority combinations passed")
    # Each individual owns less than 5% by value of intermediate H. The
    # grouped voting blocks may control H, which owns buyer shares by value.
    # Issuer control of H can independently trigger subsidiary priority.
    def corporate_edge(holder, company, votes, value):
        return dict(holder=holder,corporation=company,stake=control(votes,value))
    through = [dict(r,sellersInAcquirer=control(0,0)) for r in paired]
    empty_buyer = blocks([(100,[])])
    actual = [dict(owner=2,stockClass=0,shares=100,votesPerShare=1),
              dict(owner=8,stockClass=1,shares=100,votesPerShare=0)]
    def via(group):
        return indexed(multi(group,holdings=actual))
    for total,last,parent,related in product((49,50),(49,50),(False,True),(False,True,None)):
        table = [dict(id=0,votes=25,value=1,creditedSellers=[0]),
                 dict(id=1,votes=total-25,value=1,creditedSellers=[1]),
                 dict(id=2,votes=100-total,value=98,creditedSellers=[])]
        edges = [corporate_edge(8,5,0,last)]
        if parent: edges.append(corporate_edge(4,8,50,0))
        case = dict(series,sales=through,acquirerBlocks=empty_buyer,intermediaryBlocks=[[8,table]],
                    corporateLinks=edges,relatedSales=related)
        for row in via(case).values():
            if parent and last==50:
                assert row["posting"]["priority"]["route"]=="subsidiary"
            elif total==last==50 and related is None:
                assert row["code"]=="relatedSalesFinding"
            elif total==last==50 and related:
                assert row["posting"]["priority"]["route"]=="brotherSister"
            else:
                assert row["status"]=="taxable"
    # One actual block attributed to both sellers contributes only once.
    # A disconnected cycle also cannot supply the missing control.
    table = [dict(id=i,votes=v,value=w,creditedSellers=o) for i,(v,w,o) in enumerate(
             [(24,1,[0]),(24,1,[1]),(1,1,[0,1]),(51,97,[])])]
    case = dict(series,sales=through,acquirerBlocks=empty_buyer,intermediaryBlocks=[[8,table]],
                corporateLinks=[corporate_edge(8,9,50,0),corporate_edge(9,8,50,0),corporate_edge(9,5,0,50)])
    assert all(r["status"]=="taxable" for r in via(case).values())
    fifty = [dict(row,votes=v) for row,v in zip(table,(24,24,2,50))]
    reachable = dict(case,intermediaryBlocks=[[8,fifty]])
    assert all(r["posting"]["priority"]["route"]=="brotherSister" for r in via(reachable).values())
    assert via(reachable)==via(dict(reachable,corporateLinks=reachable["corporateLinks"][::-1],
                                    intermediaryBlocks=[[8,fifty[::-1]]],sales=through[::-1]))
    # Older per-seller records may supply the common corporate measurements.
    # Only the explicitly identified blocks establish the group ownership.
    legacy = dict(reachable,corporateLinks=None,sales=[
        dict(through[0],indirectOwnership=reachable["corporateLinks"]+
             [corporate_edge(0,8,26,2)]),
        dict(through[1],indirectOwnership=[reachable["corporateLinks"][0]])])
    assert via(legacy)==via(reachable)
    conflict=dict(legacy,sales=[legacy["sales"][0],dict(through[1],indirectOwnership=[corporate_edge(8,9,49,0)])])
    assert multi(conflict,holdings=actual)["code"]=="stockSaleSeriesFacts"
    wrong_stake=dict(reachable,sales=[dict(through[0],indirectOwnership=[corporate_edge(0,8,25,2)]),through[1]])
    assert multi(wrong_stake,holdings=actual)["code"]=="stockSaleSeriesFacts"
    for bad in (dict(intermediaryBlocks=[[8,table],[8,table]]),dict(intermediaryBlocks=[[5,table]]),
                dict(intermediaryBlocks=[[8,[dict(table[0],creditedSellers=[90])]]]),
                dict(corporateLinks=[corporate_edge(4,5,50,0)]),dict(corporateLinks=[corporate_edge(1,8,50,0)]),
                dict(corporateLinks=[corporate_edge(8,5,50,0)]*2)):
        assert multi(dict(case,**bad),holdings=actual)["code"]=="stockSaleSeriesFacts"
    print("24 indirect seller-group priority cases, shared blocks, disconnected cycles and malformed graphs passed")
    # An independently established series of redemptions under §302(b)(2)(D)
    # precludes the second seller's disproportionate-redemption ground.
    dividend_sales = [dict(r,redemption=dict(r["redemption"],disqualifyingSeries=True)) for r in paired]
    divided = multi(dict(series,sales=dividend_sales,acquiringDividendBudget=1,issuingDividendBudget=2))
    d = divided["amountDenominator"]
    for i,row in indexed(divided).items():
        post = row["posting"]
        ratio = Fraction((1,4)[i],5)
        assert Fraction(post["acquiringDividend"],d)==ratio
        assert Fraction(post["issuingDividend"],d)==2*ratio
    allocated = [dict(r,acquiringAvailableEP=3000,issuingAvailableEP=2000) for r in dividend_sales]
    assert multi(dict(series,sales=allocated,currentYearOnly=False))["code"]=="seriesDividendBudget"
    assert multi(dict(series,sales=allocated))["code"]=="stockSaleSeriesFacts"

    uncertain = [paired[0],dict(dividend_sales[1],redemption=dict(dividend_sales[1]["redemption"],otherExchangeGround=None))]
    partial = indexed(multi(dict(series,sales=uncertain,acquiringDividendBudget=0,issuingDividendBudget=25000)))
    assert partial[0]["posting"]["acquiringDividend"]==0 and partial[0]["posting"]["issuingDividend"]==5000
    assert partial[1]["posting"]["exchangeTreatment"] is None
    # A §302(a) seller contributes no property to the §304(a)(1) deemed
    # exchange. For a simultaneous two-seller deemed issuance, verify each
    # parcel against that seller's issue price before totaling the statement.
    form = dict(acquirer=dict(name="Y",ownReturn=10),transferors=[
        dict(owner=i,taxpayer=dict(name=name,ownReturn=i+20)) for i,name in enumerate(("A","B"))],
        classes=[],rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    issued = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in enumerate((5,20))]
    snap = dict(issued=issued[:1],classes=[dict(stockClass=0,valuePerShare=1000,venue="neither")],
                valueDenominator=1,rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    def filed(group, schedule):
        return multi(group,reporting=dict(form,deemed304=schedule))["reporting"]

    assert filed(series,None)["deemedReview"]["code"]=="deemedIssueRecords"
    only_a = filed(series,snap)["deemedContribution"]
    assert only_a["corporationStatement"]["property"]["other"]==dict(marketValue=5000,adjustedBasis=1000)
    both = dict(series,sales=dividend_sales,simultaneousDeemedIssue=True)
    combined = filed(both,dict(snap,issued=issued))["deemedContribution"]
    assert len(combined["transferorStatements"])==2
    assert combined["corporationStatement"]["property"]["other"]==dict(marketValue=25000,adjustedBasis=9000)
    assert filed(both,dict(snap,issued=[dict(issued[0],shares=20),dict(issued[1],shares=5)]))["deemedReview"]["code"]=="deemedReportShares"
    assert filed(dict(both,simultaneousDeemedIssue=False),dict(snap,issued=issued))["deemedReview"]["code"]=="saleClosingSequence"
    assert filed(dict(series,relatedSales=False),None)["corporationStatement"] is None

    # These §304 purchases are related for control, but each closes and redeems
    # its shares before the next purchase. An exact 20/400 at the second
    # closing would fall below the listed threshold if the earlier 5 remained.
    distinct = dict(both,simultaneousDeemedIssue=False)
    def closing(i, **changes):
        return dict(sellers=[i],statement=dict(dict(snap,issued=[issued[i]],
            classes=[dict(snap["classes"][0],venue="registeredExchange")],
            rulings=[dict(date=20240101+i,controlNumber=f"R{i}")]),**changes))
    events = [closing(0),closing(1)]
    def check_dated_sales():
        # X and Y each begin with 100 equal shares, 35 held by each seller.
        # Y buys one X share at each closing. Before B sells, B owns 35 X shares
        # directly and 0.35 through Y. Both years have separate E&P and returns.
        first_day, second_day = 20241230, 20250103
        h = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in enumerate((35,35,30))]
        owned = blocks([(3500,[0]),(3500,[1]),(3000,[])])
        after_a = blocks([(3435,[0]),(3535,[1]),(3030,[])])
        after_b = blocks([(3470,[0]),(3470,[1]),(3060,[])])
        def dated_row(i, before, after):
            pct = fraction(before,10000)
            return dict(paired[i],sellersInIssuer=dict(votes=pct,value=pct),sellersInAcquirer=control(35,35),
                        redemption=dict(facts["redemption"],votesBefore=pct,commonBefore=pct,
                                        votesAfter=fraction(after,10000),commonAfter=fraction(after,10000)))
        sales = [dated_row(0,3500,3435),dated_row(1,3535,3470)]
        taxpayers = [dict(p,cash=1000,lots=[dict(p["lots"][0],value=1000,basis=b)]) for p,b in zip(sellers,(400,700))]
        snapshots = [dict(owner=i,date=day,issuerBlocks=ib,acquirerBlocks=owned,holdings=h)
                     for i,day,ib in [(0,first_day,owned),(1,second_day,after_a)]]
        years = [dict(year=2024,acquiringBudget=100,issuingBudget=50),
                 dict(year=2025,acquiringBudget=700,issuingBudget=400)]
        timeline = dict(snapshots=snapshots,finalIssuer=after_b,finalAcquirer=owned,years=years)
        group = dict(series,sales=sales,issuerBlocks=owned,acquirerBlocks=owned,timeline=timeline,
                     acquiringDividendBudget=800,issuingDividendBudget=450)
        records = [dict(sellers=[i],statement=dict(snap,issued=[dict(issued[i],shares=1)]),
                        returnRecords=dict(acquirer=dict(name="Y",ownReturn=year*10),
                            transferors=[dict(owner=i,taxpayer=dict(name="AB"[i],ownReturn=year*10+1+i))]))
                   for i,year in enumerate([2024,2025])]
        def dated(g, **changes):
            return multi(g,parties=taxpayers,**dict(dict(holdings=h),**changes))
        pair = []
        for related in (True,False,None):
            result = dated(dict(group,relatedSales=related))
            rr = indexed(result)
            assert [(r["date"],r["returnYear"]) for r in result["sellers"]] == [(first_day,2024),(second_day,2025)]
            if related is None:
                assert all(r["code"]=="relatedSalesFinding" for r in rr.values())
                continue
            pair.append(sum(r["status"]=="relatedRedemption" for r in rr.values()))
            if related:
                assert [(r["posting"]["acquiringDividend"],r["posting"]["issuingDividend"]) for r in rr.values()] == [(100,50),(700,300)]
            else:
                assert [r["postings"][0]["assetResults"][0]["recognized"] for r in rr.values()] == [600,300]
        observed_input_pairs["multipleSaleDates"] = pair
        # Each $1,000 sale falls in a different calendar year, but both dates
        # fall in one June fiscal year. Spend the purchaser's E&P first, then
        # allocate issuer E&P across the residual distributions in its year.
        def period(first,last,ep):
            return dict(firstDate=first,lastDate=last,availableEP=ep)
        def source_years(split,ep):
            if split:
                return [period(20240101,20241231,ep),period(20250101,20251231,0)]
            return [period(20240701,20250630,ep)]
        def fiscal(ap,ip,**overrides):
            t=dict(timeline,sourcePeriods=dict(acquiring=ap,issuing=ip))
            del t["years"]
            return dict(group,acquiringDividendBudget=sum(p["availableEP"] for p in ap),
                        issuingDividendBudget=sum(p["availableEP"] for p in ip),timeline=t)|overrides
        def amounts(output):
            unit=output["amountDenominator"]
            rows=indexed(output)
            return [[Fraction(rows[i]["posting"][field],unit) for field in ("acquiringDividend","issuingDividend")] for i in (0,1)]
        for split_a,split_i,budget_a,budget_i in product((False,True),(False,True),(0,1,800,1000,2100),(0,1,600,2500)):
            ap,ip=source_years(split_a,budget_a),source_years(split_i,budget_i)
            first=[min(Fraction(budget_a),1000),0] if split_a else [min(Fraction(budget_a,2),1000)]*2
            remaining=[1000-f for f in first]
            if split_i:
                second=[min(budget_i,remaining[0]),0]
            else:
                total=sum(remaining)
                second=[min(total,budget_i)*Fraction(r,total) if total else 0 for r in remaining]
            outcome=dated(fiscal(ap,ip))
            assert amounts(outcome)==[list(pair) for pair in zip(first,second)],(ap,ip,outcome)
        same=dated(fiscal(source_years(False,1000),source_years(False,600)))
        crossed=dated(fiscal(source_years(True,1000),source_years(False,600)))
        assert amounts(same)==[[500,300],[500,300]] and amounts(crossed)==[[1000,0],[0,600]]
        observed_input_pairs["distinctFiscalSources304"]=[int(amounts(r)[1][1]) for r in (same,crossed)]
        schedules=fiscal(source_years(True,1000),source_years(False,600))
        reverse=dict(schedules,sales=sales[::-1],timeline=dict(schedules["timeline"],snapshots=snapshots[::-1],
                     sourcePeriods=dict(acquiring=source_years(True,1000)[::-1],issuing=source_years(False,600))))
        assert amounts(dated(reverse))==amounts(crossed)
        # Short years and full 53-week years are facts of the respective corporations.
        short=[period(first_day,first_day,1000),period(second_day,second_day,0)]
        week53=[period(20240701,20250706,600)]
        assert amounts(dated(fiscal(short,week53)))==amounts(crossed)
        for ap,ip in ((short[:1],week53),(short+short[:1],week53),
                      (short,[period(20240701,20250707,600)]),(short,[period(20241301,20250630,600)]),
                      (short+[period(20250202,20250202,5)],week53)):
            assert dated(fiscal(ap,ip))["code"]=="saleYearPools304"
        assert dated(dict(schedules,issuingDividendBudget=599))["code"]=="saleYearPools304"
        assert dated(dict(schedules,timeline=dict(schedules["timeline"],years=years)))["code"]=="saleYearPools304"
        manual=[dict(sales[0],acquiringAvailableEP=1000,issuingAvailableEP=0),
                dict(sales[1],acquiringAvailableEP=0,issuingAvailableEP=600)]
        assert amounts(dated(dict(schedules,currentYearOnly=False,sales=manual)))==amounts(crossed)
        excessive=[manual[0],dict(manual[1],acquiringAvailableEP=1)]
        assert dated(dict(schedules,currentYearOnly=False,sales=excessive))["code"]=="seriesDividendBudget"
        # Known first-period income survives the other seller's disputed §302 character.
        uncertain=[sales[0],dict(sales[1],redemption=dict(sales[1]["redemption"],otherExchangeGround=None))]
        rr=indexed(dated(dict(schedules,sales=uncertain)))
        assert rr[0]["posting"]["acquiringDividend"]==1000 and rr[0]["posting"]["issuingDividend"]==0
        assert rr[1]["posting"]["exchangeTreatment"] is None
        attached=dated(schedules,reporting=dict(form,saleClosings304=records))["reporting"]
        assert [r["statements"]["corporationStatement"]["transferDates"] for r in attached["saleClosings"]]==[[first_day],[second_day]]
        filing = dated(group,reporting=dict(form,saleClosings304=records))["reporting"]
        for i,(day,year,line) in enumerate(zip((first_day,second_day),(2024,2025),filing["saleClosings"])):
            assert line["issue"] is None, line
            corp = line["statements"]["corporationStatement"]
            holder, = line["statements"]["transferorStatements"]
            assert corp["transferDates"] == holder["transferDates"] == [day]
            assert (corp["attachToReturns"],holder["attachToReturns"]) == ([year*10],[year*10+1+i])
        for bad in (records[::-1], [dict(records[0],sellers=[0,1])]):
            assert dated(group,reporting=dict(form,saleClosings304=bad))["reporting"]["deemedReview"]["code"]=="saleClosingRecords"
        bad_before = [dict(records[0],statement=dict(records[0]["statement"],beforeCompanion=[dict(h[0],shares=100)])),records[1]]
        partial = dated(group,reporting=dict(form,saleClosings304=bad_before))["reporting"]["saleClosings"]
        assert partial[0]["issue"]["code"] == "datedDeemedIssue304" and partial[1]["issue"] is None
        original_rows = indexed(dated(group))
        assert indexed(dated(dict(group,sales=[dict(a,separateCashPrice=1000) for a in sales]))) == original_rows
        assert indexed(dated(dict(group,sales=sales[::-1],timeline=dict(timeline,years=years[::-1],snapshots=snapshots[::-1])))) == original_rows
        shifted = [dict(years[0],acquiringBudget=800),dict(years[1],acquiringBudget=0)]
        rr = indexed(dated(dict(group,timeline=dict(timeline,years=shifted))))
        assert [r["posting"]["acquiringDividend"] for r in rr.values()] == [800,0]
        # The later year's unknown §302 characterization cannot unsettle the earlier distribution.
        missing_b = dict(sales[1],redemption=dict(sales[1]["redemption"],otherExchangeGround=None))
        rr = indexed(dated(dict(group,sales=[sales[0],missing_b])))
        assert rr[0] == original_rows[0] and rr[1]["posting"]["exchangeTreatment"] is None
        for bad in (years[:1],years+[years[0]],shifted[:1]+[dict(years[1],acquiringBudget=1)]):
            assert dated(dict(group,timeline=dict(timeline,years=bad)))["code"] == "saleYearPools304"
        for day in (20241232,20251231):
            bad = [dict(snapshots[0],date=day),snapshots[1]]
            assert dated(dict(group,timeline=dict(timeline,snapshots=bad)))["code"] == "saleTimeline304"
        too_early = [dict(snapshots[0],date=20230630),snapshots[1]]
        assert dated(dict(group,timeline=dict(timeline,snapshots=too_early)))["code"] == "saleTimelineVersion"
        early_lot = dict(taxpayers[0],lots=[dict(taxpayers[0]["lots"][0],acquired=20250101)])
        assert multi(group,parties=[early_lot,taxpayers[1]],holdings=h)["code"] == "lotValueOrDate"
        # Only the later sale has a controlling parent. The §304(a)(2) priority
        # applies to it even when the group's relation is unresolved.
        change = [sales[0],dict(sales[1],issuerInAcquirer=control(50,50))]
        rr = indexed(dated(dict(group,sales=change,relatedSales=None)))
        assert rr[0]["code"] == "relatedSalesFinding" and rr[1]["posting"]["priority"]["route"] == "subsidiary"
        # The group loses interim control at the second sale, but controls both
        # companies at the series endpoints. An independent sale uses its own snapshot.
        interim = blocks([(5,[0]),(35,[1]),(60,[])])
        mids = [snapshots[0],dict(snapshots[1],acquirerBlocks=interim,holdings=[
            dict(h[0],shares=5),h[1],dict(h[2],shares=60)])]
        for final_cap, expected in [(owned,"relatedRedemption"),(interim,"taxable")]:
            g = dict(group,timeline=dict(timeline,snapshots=mids,finalAcquirer=final_cap))
            assert indexed(dated(g))[1]["status"] == expected
        # Two different dates in the same tax year still share current E&P.
        same_year = [dict(snapshots[0],date=20250102),snapshots[1]]
        pool = [dict(year=2025,acquiringBudget=1,issuingBudget=3)]
        same = dated(dict(group,timeline=dict(timeline,snapshots=same_year,years=pool),
                          acquiringDividendBudget=1,issuingDividendBudget=3))
        for r in indexed(same).values():
            assert Fraction(r["posting"]["acquiringDividend"],same["amountDenominator"]) == Fraction(1,2)
            assert Fraction(r["posting"]["issuingDividend"],same["amountDenominator"]) == Fraction(3,2)
        assert dated(dict(group,timeline=dict(timeline,snapshots=[snapshots[0]])))["code"] == "saleTimeline304"
        assert dated(dict(group,sales=[sales[0],dict(sales[1],sellersInIssuer=control(35,35))]))["code"] == "stockSaleSeriesFacts"
        # Three independently priced parcels form two annual pools. Recompute
        # each physical sale and each seller's attributed issuer fraction from
        # the shares that Y has actually purchased by that closing.
        for first_year_count, sequence in product((1,2),((0,1,2),(2,0,1),(1,2,0))):
            schedule = []
            before_rows = []
            parties = []
            price = {}
            year_by_owner = {}
            sold = [0,0,0]
            buyer_cap = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
                         for i,n in enumerate((30,30,30,10))]
            def stock_blocks():
                weights = [3000-100*q+30*sum(sold) for q in sold]
                return blocks([(w,[i]) for i,w in enumerate(weights)] + [(10000-sum(weights),[])])
            opening = stock_blocks()
            for j,i in enumerate(sequence):
                year = 2024 if j < first_year_count else 2025
                dt = year*10000+101+j
                shares = i+1
                price[i] = shares*1000
                year_by_owner[i] = year
                ib = stock_blocks()
                v = ib[i]["votes"]
                sold[i] += shares
                end = stock_blocks()[i]["votes"]
                pct = fraction(v,10000)
                schedule.append(dict(sales[0],owner=i,lot=i,sellersInIssuer=dict(votes=pct,value=pct),
                    sellersInAcquirer=control(30,30),redemption=dict(sales[0]["redemption"],votesBefore=pct,
                    commonBefore=pct,votesAfter=fraction(end,10000),commonAfter=fraction(end,10000))))
                before_rows.append(dict(owner=i,date=dt,issuerBlocks=ib,acquirerBlocks=opening,holdings=buyer_cap))
                parties.append(dict(sale,id=i,cash=price[i],lots=[dict(stock,id=i,value=price[i],basis=100)]))
            annual = [dict(year=2024,acquiringBudget=17,issuingBudget=8),
                      dict(year=2025,acquiringBudget=101,issuingBudget=26)]
            staged = dict(group,sales=schedule[::-1],issuerBlocks=opening,acquirerBlocks=opening,
                          acquiringDividendBudget=118,issuingDividendBudget=34,
                          timeline=dict(snapshots=before_rows,years=annual[::-1],finalIssuer=stock_blocks(),finalAcquirer=opening))
            result = multi(staged,parties=parties,holdings=buyer_cap)
            den = result["amountDenominator"]
            for i,row in indexed(result).items():
                y = year_by_owner[i]
                annual_price = sum(p for o,p in price.items() if year_by_owner[o] == y)
                share = Fraction(price[i],annual_price)
                post = row["posting"]
                assert Fraction(post["acquiringDividend"],den) == share*annual[y-2024]["acquiringBudget"]
                assert Fraction(post["issuingDividend"],den) == share*annual[y-2024]["issuingBudget"]
        print("Related and independent 2024–2025 purchases preserve seller dates, annual E&P and return attachments")

    check_dated_sales()

    def sequential(closings, group=distinct, **extra):
        return multi(group,reporting=dict(form,saleClosings304=closings),**extra)["reporting"]
    for old, order, old_form in product((379,380,381),((0,1),(1,0)),(False,True)):
        cap = [dict(owner=2,stockClass=0,shares=old,votesPerShare=1)]
        schedules = [closing(i,grandfatheredAgreement=(old_form and i==1)) for i in order]
        out = sequential(schedules,holdings=cap)
        assert out["actualReview"] is None and out["deemedReview"] is None
        assert out["deemedContribution"] is None and [r["sellers"] for r in out["saleClosings"]]==[[i] for i in order]
        for i,r in zip(order,out["saleClosings"]):
            assert r["issue"] is None
            filing = r["statements"]
            statement = filing["corporationStatement"]
            assert statement["rulings"]==schedules[order.index(i)]["statement"]["rulings"]
            expected = dict(marketValue=(5000,20000)[i],adjustedBasis=(1000,8000)[i])
            if i==1 and old_form:
                assert statement["grandfatheredProperty"]==expected and statement["property"] is None
            else:
                assert statement["property"]["other"]==expected and statement["grandfatheredProperty"] is None
            assert len(filing["transferorStatements"])==int(100*issued[i]["shares"]>=5*(old+issued[i]["shares"]))
    threshold_table = [dict(owner=2,stockClass=0,shares=380,votesPerShare=1)]
    jointly = multi(both,holdings=threshold_table,reporting=dict(form,deemed304=dict(snap,issued=issued,
        classes=events[1]["statement"]["classes"])))["reporting"]["deemedContribution"]
    separately = sequential(events,holdings=threshold_table)["saleClosings"][1]["statements"]
    observed_input_pairs["issueTiming304"] = [len(jointly["transferorStatements"]),len(separately["transferorStatements"])]
    for malformed in ([],[events[0]],[events[0],events[0]],[dict(sellers=[]),*events],
                      [events[0],dict(sellers=[4])],[dict(sellers=[0,1],statement=dict(snap,issued=issued))]):
        assert sequential(malformed)["deemedReview"]["code"]=="saleClosingRecords"
    assert sequential(events,both)["deemedReview"]["code"]=="saleClosingRecords"
    assert multi(distinct,reporting=dict(form,deemed304=snap,saleClosings304=events))["reporting"]["deemedReview"]["code"]=="saleClosingRecords"
    assert sequential([dict(sellers=[1,0],statement=dict(snap,issued=issued))],both)["saleClosings"][0]["statements"]==combined
    partial = sequential([dict(sellers=[0]),events[1]])["saleClosings"]
    assert partial[0]["issue"]["code"]=="deemedIssueRecords" and partial[1]["statements"] is not None
    partly_bad = sequential([closing(0,valueDenominator=2),events[1]])["saleClosings"]
    assert partly_bad[0]["issue"]["code"]=="deemedReportShares" and partly_bad[1]["issue"] is None
    partly_unknown = sequential(events,dict(series,sales=uncertain))["saleClosings"]
    assert partly_unknown[1]["issue"]["code"]=="deemedReportCharacter" and partly_unknown[0]["statements"] is not None
    ordinary = sequential([events[0],dict(sellers=[1])],series)["saleClosings"]
    assert ordinary[1]==dict(sellers=[1],statements=None,issue=None)
    assert sequential(events,series)["saleClosings"][1]["issue"]["code"]=="unexpectedDeemedReport"
    # Both returns are consolidated. Complete attachments for the first closing
    # affect only its corporate statement.
    on_same_return = dict(form,transferors=[dict(t,taxpayer=dict(t["taxpayer"],ownReturn=10)) for t in form["transferors"]],
                          saleClosings304=[closing(0,completeAttachmentsOn=[10]),events[1]])
    lines = multi(distinct,reporting=on_same_return)["reporting"]["saleClosings"]
    assert lines[0]["statements"]["corporationExceptionReturns"]==[10]
    assert lines[1]["statements"]["corporationStatement"] is not None
    print("Separate §304 closings preserve issue-specific ownership, filing thresholds, rulings, returns and partial results")

    # The third founder buys no stock from the sellers and receives all new
    # shares for equipment. The two historical sellers keep their existing stock.
    # Compare 395/495 (<80%) and 400/500 (exactly 80%).
    for new_shares,qualified in [(395,False),(400,True)]:
        equipment = dict(original,id=3,cash=0,stockValue=new_shares*1000,
                         lots=[dict(original["lots"][0],id=3,value=new_shares*1000,basis=40000)],
                         issuedClasses=[dict(stockClass=0,shares=new_shares,value=new_shares*1000)])
        before = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in enumerate((49,1,50))]
        after = before+[dict(owner=3,stockClass=0,shares=new_shares,votesPerShare=1)]
        rep = dict(form,classes=snap["classes"],transferors=form["transferors"]+[
            dict(owner=3,taxpayer=dict(name="Equipment founder",ownReturn=33))],
            deemed304=dict(snap,beforeCompanion=before))
        def with_equipment(schedule, reporting):
            return run(sale,parties=sellers+[equipment],holdings=after,stockSaleSeries=schedule,reporting=reporting)
        documented = dict(series,purchasesBeforeCompanion=True)
        combined = with_equipment(documented,rep)
        assert combined["status"]=="stockPurchaseWithFormation", combined
        assert indexed(combined["stockPurchase"])==rows
        formation = combined["formation"]
        assert formation["status"]==("qualified" if qualified else "taxable"), formation
        f = combined["reporting"]
        assert f["actualReview"] is None and f["deemedReview"] is None, f
        assert f["deemedContribution"]["corporationStatement"]["property"]["other"]==dict(marketValue=5000,adjustedBasis=1000)
        if qualified:
            assert formation["postings"][0]["aggregateStockBasis"]==40000
            assert f["corporationStatement"]["property"]["other"]==dict(marketValue=400000,adjustedBasis=40000)
        else:
            assert formation["postings"][0]["assetResults"][0]["recognized"]==355000
            assert f["corporationStatement"] is None
        derived = with_equipment(documented,dict(rep,deemed304=snap))["reporting"]
        assert derived == f
        unitemized = dict(equipment,issuedClasses=[])
        pending = run(sale,parties=sellers+[unitemized],holdings=after,stockSaleSeries=documented,
                      reporting=dict(rep,deemed304=snap))["reporting"]
        assert pending["deemedReview"]["code"]=="seriesOpeningShares" and pending["actualReview"] is None
        mismatch = dict(snap, beforeCompanion=[dict(before[0],shares=48),*before[1:]])
        bad = with_equipment(documented,dict(rep,deemed304=mismatch))["reporting"]
        assert bad["deemedReview"]["code"]=="courtDeemedIssueSnapshot" and bad["actualReview"] is None
        assert with_equipment(series,rep)["code"]=="combinedRelatedAcquisition"

    # A later award for one share changes 400/500 to 400/501 only when
    # the employee owns it for tax at issue. Both earlier cash sales are fixed.
    pair = []
    for elect in (False, True):
        grant = dict(block=42,stockClass=0,shares=1,grantValue=1000,validElection=elect)
        employee = dict(original,id=8,stockValue=0,lots=[],cash=0,services=1000,restrictedServiceAwards=[grant])
        award_holding = dict(owner=8,stockClass=0,shares=1,votesPerShare=1)
        tax_table = after + ([award_holding] if elect else [])
        forms = dict(rep,deemed304=snap,transferors=rep["transferors"]+[
            dict(owner=8,taxpayer=dict(name="Employee",ownReturn=88))])
        settings = dict(parties=sellers+[equipment,employee],holdings=tax_table,
                        recordHoldingsForAwards=after+[award_holding],stockSaleSeries=documented,reporting=forms)
        out = run(sale,**settings)
        assert out["status"]=="stockPurchaseWithFormation",out
        assert indexed(out["stockPurchase"])==rows
        filings = out["reporting"]
        assert filings["deemedReview"] is None and filings["deemedContribution"]==f["deemedContribution"]
        assert filings["actualReview"] is None
        issue = out["formation"]
        machine, worker = issue["postings"]
        if elect:
            assert issue["status"]=="taxable" and filings["corporationStatement"] is None
            gain = machine["assetResults"][0]["recognized"]
        else:
            assert issue["status"]=="qualified" and machine["aggregateStockBasis"]==40000
            assert filings["corporationStatement"]["property"]["other"]==dict(marketValue=400000,adjustedBasis=40000)
            gain = machine["lots"][0]["recognized"]
        assert worker["serviceIncome"] == (1000 if elect else 0)
        pair.append(gain)
    observed_input_pairs["awardAfterCashSales"] = pair

    # The same one-share preference physically arrives after the cash sales.
    # Indexing changes the later owner's boot without changing the earlier cap table.
    def check_earlier_cash(result):
        u = result["amountDenominator"]
        settled = indexed(result["stockPurchase"])
        first,second = (settled[o]["posting"] for o in (0,1))
        assert first["priority"]["route"] == second["priority"]["route"] == "brotherSister"
        assert (first["acquiringDividend"],first["issuingDividend"],first["acquiredLotBasis"]) == (3000*u,2000*u,1000*u)
        assert second["exchangeTreatment"] is True and second["sellerRealizedGain"] == 12000*u

    pref_pair = []
    for indexed_rate in (False, True):
        preference = dict(stockClass=1,shares=1,value=1000,limitedPreferred=True,noMeaningfulGrowth=True,
            indexedRate=indexed_rate,acquiredOrRelinquishedIssuerTradable=False,plannedTradability=False,rights=[])
        machine = dict(equipment,preferredIssues=[preference],
            lots=[dict(equipment["lots"][0],value=401000)])
        actual = after+[dict(owner=3,stockClass=1,shares=1,votesPerShare=0)]
        forms = dict(rep,classes=rep["classes"]+[dict(stockClass=1,valuePerShare=1000,venue="neither")])
        def preferred_after_sales(records):
            return run(sale,parties=sellers+[machine],holdings=actual,
                       stockSaleSeries=documented,reporting=records)
        for rec in (forms,dict(forms,deemed304=snap)):
            result = preferred_after_sales(rec)
            assert result["status"]=="stockPurchaseWithFormation",result
            check_earlier_cash(result)
            assert result["formation"]["status"]=="qualified"
            posting, = result["formation"]["postings"]
            unit = result["amountDenominator"]
            gain = 1000 if indexed_rate else 0
            assert posting["lots"][0]["recognized"]==gain*unit
            assert posting["lots"][0]["corporateBasis"]==(40000+gain)*unit
            assert posting["bootPropertyBasis"]==gain*unit
            filings = result["reporting"]
            assert filings["deemedReview"] is None and filings["deemedContribution"]==f["deemedContribution"],filings
            assert filings["actualReview"] is None
            category = "recognized" if indexed_rate else "other"
            amount = filings["corporationStatement"]["property"][category]
            assert amount==dict(marketValue=401000,adjustedBasis=40000)
        pref_pair.append(posting["lots"][0]["recognized"]//unit)
    observed_input_pairs["preferredAfterCashSales"] = pref_pair

    # Seller A holds 49 of the original 100 Y shares and later contributes
    # equipment for 154 or 155 new shares. Compute control on the later table.
    pair = []
    for units in (154,155):
        machine = dict(original["lots"][0],id=93,value=units*1000,basis=40000)
        a = dict(sellers[0],lots=[sellers[0]["lots"][0],machine],stockValue=units*1000,
                 issuedClasses=[dict(stockClass=0,shares=units,value=units*1000)])
        before = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in enumerate((49,1,50))]
        after = [dict(before[0],shares=49+units),*before[1:]]
        sales = [dict(paired[0],separateCashPrice=5000),paired[1]]
        documented = dict(series,sales=sales,purchasesBeforeCompanion=True)
        records = dict(form,classes=snap["classes"],deemed304=snap)
        out = multi(documented,[a,sellers[1]],holdings=after,reporting=records)
        assert indexed(out["stockPurchase"])==rows
        issue = out["formation"]
        report = out["reporting"]
        assert report["actualReview"] is None and report["deemedReview"] is None
        assert report["deemedContribution"]["corporationStatement"]["property"]["other"]==dict(marketValue=5000,adjustedBasis=1000)
        if units==155:
            assert issue["status"]=="qualified" and issue["postings"][0]["aggregateStockBasis"]==40000
            assert report["corporationStatement"]["property"]["other"]==dict(marketValue=155000,adjustedBasis=40000)
            gain = issue["postings"][0]["lots"][0]["recognized"]
        else:
            assert issue["status"]=="taxable" and report["corporationStatement"] is None
            gain = issue["postings"][0]["assetResults"][0]["recognized"]
        pair.append(gain)
        alt = multi(dict(documented,sales=sales[::-1]),[sellers[1],dict(a,lots=a["lots"][::-1])],holdings=after)
        assert indexed(alt["stockPurchase"])==rows and alt["formation"]==issue
        assert multi(dict(documented,sales=paired),[a,sellers[1]],holdings=after)["code"]=="combinedRelatedAcquisition"
        bad = dict(documented,sales=[dict(paired[0],separateCashPrice=5001),paired[1]])
        assert multi(bad,[a,sellers[1]],holdings=after)["code"]=="stockSaleSeriesFacts"
        assert multi(documented,[dict(a,lots=[a["lots"][0],dict(machine,id=0)]),sellers[1]],holdings=after)["code"]=="lotIdentity"
    assert pair==[114000,0]
    observed_input_pairs["cashSellerLaterEquipment"] = pair

    for indexed_rate in (False,True):
        pref = dict(preference,indexedRate=indexed_rate)
        equipment_and_pref = dict(a,preferredIssues=[pref],
            lots=[a["lots"][0],dict(machine,value=156000)])
        holders = after+[dict(owner=0,stockClass=1,shares=1,votesPerShare=0)]
        records = dict(records,classes=snap["classes"]+[dict(stockClass=1,valuePerShare=1000,venue="neither")])
        out = multi(documented,[equipment_and_pref,sellers[1]],holdings=holders,reporting=records)
        assert out["status"]=="stockPurchaseWithFormation",out
        check_earlier_cash(out)
        gain = (1000 if indexed_rate else 0)*out["amountDenominator"]
        issued, = out["formation"]["postings"]
        assert issued["lots"][0]["recognized"]==gain
        assert out["reporting"]["deemedReview"] is None and out["reporting"]["actualReview"] is None

    # The earlier cash sellers, court debtor, and ultimate creditor have
    # different roles. One seller can also receive new shares as a creditor.
    for new_shares,creditor,parent in product((499,500),(0,2),(False,True)):
        debtor = dict(original,id=3,cash=0,stockValue=1000*new_shares,
            issuedClasses=[dict(stockClass=0,shares=new_shares,value=1000*new_shares)],
            lots=[dict(original["lots"][0],id=3,value=1000*new_shares,basis=50000)])
        pay = dict(debtor=3,creditor=creditor,claimId=7,stockClass=0,shares=20,
            assets=[dict(lot=3,value=20000,basis=10000)],
            claim=dict(adjustedIssuePrice=23000,holderBasis=15000,security=False,title11Discharge=True))
        before = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in enumerate((49,1,50))]
        final = [dict(h,shares=h["shares"]+(20 if h["owner"]==creditor else 0)) for h in before]
        final.append(dict(owner=3,stockClass=0,shares=new_shares-20,votesPerShare=1))
        rep = dict(form,classes=snap["classes"],transferors=form["transferors"]+[
            dict(owner=3,taxpayer=dict(name="Debtor",ownReturn=33))],deemed304=None if parent else snap)
        plan = dict(bankruptcyStockForDebt=True,courtPayments=[pay],holdings=final,
                    courtTaxYears=[dict(debtor=3,electedBasisFirst=0,eligibleDepreciableBasis=0,
                                      attributes=[],additionalDischarges=[])],reporting=rep)
        group = dict(series,purchasesBeforeCompanion=True,sales=subseries if parent else paired)
        out = multi(group,parties=sellers+[debtor],**plan)
        assert out["status"]=="stockPurchaseWithFormation",out
        buys = indexed(out["stockPurchase"])
        if parent: assert all(r["posting"]["priority"]["route"]=="subsidiary" for r in buys.values())
        else: assert buys==rows
        court = out["formation"]
        assert court["status"]=="courtPlan" and court["typeG"] is False
        assert court["attributeReductions"][0]["totalExcluded"]==3000
        c, = court["creditorPayments"]
        assert c["creditorRecognized"]==5000 and c["assets"][0]["corporateBasis"]==20000
        rem = court["remainingExchange"]
        assert rem["status"]==("qualified" if new_shares==500 else "taxable"),rem
        report = out["reporting"]
        assert report["actualReview"] is None and report["deemedReview"] is None,report
        stmt = report["corporationStatement"]
        assert (stmt["property"]["other"] if stmt else None)==(dict(marketValue=480000,adjustedBasis=40000) if new_shares==500 else None)
        if not parent:
            distinct_plan = dict(plan,reporting=dict(rep,deemed304=None,saleClosings304=events))
            sequential_court = multi(dict(group,sales=dividend_sales,simultaneousDeemedIssue=False),
                                     parties=sellers+[debtor],**distinct_plan)["reporting"]
            assert sequential_court["corporationStatement"]==stmt and sequential_court["actualReview"] is None
            assert [c["statements"]["corporationStatement"]["property"]["other"]["marketValue"]
                    for c in sequential_court["saleClosings"]]==[5000,20000]
            assert report["deemedContribution"]["corporationStatement"]["property"]["other"]==dict(marketValue=5000,adjustedBasis=1000)
            mismatch = dict(plan,reporting=dict(rep,deemed304=dict(snap,beforeCompanion=final)))
            checked = multi(group,parties=sellers+[debtor],**mismatch)["reporting"]
            assert checked["deemedReview"]["code"]=="courtDeemedIssueSnapshot" and checked["actualReview"] is None
        assert multi(dict(group,purchasesBeforeCompanion=None),parties=sellers+[debtor],**plan)["code"]=="combinedRelatedAcquisition"
    # A documented earlier register controls §304 and filing independently
    # of a later court plan's shareholder deliveries and §351(c) views.
    earlier_day = 20250501
    dated_rows = deepcopy(rows)
    for row in dated_rows.values():
        if row.get("posting",{}).get("stockPurchaseDate") is not None:
            row["posting"]["stockPurchaseDate"] = earlier_day
    earlier = dict(group,sales=paired)
    dated = dict(earlier,timeline=dict(
        snapshots=[dict(owner=i,date=earlier_day,holdings=before,
                        issuerBlocks=group["issuerBlocks"],acquirerBlocks=group["acquirerBlocks"])
                   for i in (0,1)],
        finalIssuer=group["issuerBlocks"],finalAcquirer=group["acquirerBlocks"],
        years=[dict(year=2025,acquiringBudget=group["acquiringDividendBudget"],
                   issuingBudget=group["issuingDividendBudget"])]))
    issue = dict(snap,beforeCompanion=before)
    changed = [dict(h,shares=h["shares"]-30) if h["owner"]==3 else h for h in final]
    changed.append(dict(owner=6,stockClass=0,shares=30,votesPerShare=1))
    delivered = dict(corporateTransferor=3,shareholder=6,stockClass=0,shares=30)
    records = dict(rep,deemed304=issue)
    distribution = dict(plan,holdings=changed,distributions=[delivered],reporting=records)
    opened = multi(dated,parties=sellers+[debtor],**distribution)
    assert opened["status"]=="stockPurchaseWithFormation",opened
    assert indexed(opened["stockPurchase"])==dated_rows
    assert opened["formation"]["status"]=="courtPlan"
    assert opened["formation"]["remainingExchange"]["status"]=="qualified"
    assert opened["reporting"]["actualReview"] is None and opened["reporting"]["deemedReview"] is None
    statement = opened["reporting"]["deemedContribution"]["corporationStatement"]
    assert statement["transferDates"]==[earlier_day]
    misplaced = dict(distribution,reporting=dict(records,deemed304=dict(issue,beforeCompanion=changed)))
    inconsistent = multi(dated,parties=sellers+[debtor],**misplaced)
    assert inconsistent["reporting"]["deemedReview"]["code"]=="datedDeemedIssue304"
    assert inconsistent["reporting"]["actualReview"] is None
    assert multi(earlier,parties=sellers+[debtor],**distribution)["code"]=="combinedRelatedAcquisition"
    special = [dict(h,shares=h["shares"]-1) if h["owner"]==2 else h for h in final]
    controls355 = dict(distribution,distributor355=3,ordinary355ControlTable=final,
                       qualified355ControlTable=special)
    spun = multi(dated,parties=sellers+[debtor],**controls355)
    assert indexed(spun["stockPurchase"])==dated_rows
    assert spun["formation"]["status"]=="courtPlan",spun
    assert spun["formation"]["remainingExchange"]["status"]=="qualified",spun
    assert spun["reporting"]["deemedContribution"]==opened["reporting"]["deemedContribution"]
    # Five deemed shares combine with the seller's 49 actual shares.
    # The earlier physical listed register controls the 5% filing threshold.
    for outside, significant in ((1025,True),(1030,False)):
        at_sale = [dict(h,shares=outside) if h["owner"]==2 else h for h in before]
        sale_records = dict(dated,timeline=dict(dated["timeline"],snapshots=[
            dict(r,holdings=at_sale) for r in dated["timeline"]["snapshots"]]))
        listed = dict(records,deemed304=dict(issue,beforeCompanion=at_sale,
                      classes=[dict(snap["classes"][0],venue="registeredExchange")]))
        realized = multi(sale_records,parties=sellers+[debtor],**dict(controls355,reporting=listed))
        assert indexed(realized["stockPurchase"])==dated_rows
        assert realized["formation"]==spun["formation"]
        deemed = realized["reporting"]["deemedContribution"]
        assert bool(deemed["transferorStatements"])==significant,deemed
        assert deemed["corporationStatement"]["transferDates"]==[earlier_day]
        assert realized["reporting"]["corporationStatement"]==spun["reporting"]["corporationStatement"]
    # Changing the documented sale-date ownership below 50% changes §304,
    # while the later plan and its filing retain the same actual ownership.
    low_before = [dict(h,shares=n) for h,n in zip(before,(48,1,51))]
    low_blocks = blocks([(48,[0]),(1,[1]),(51,[])])
    low_sales = [dict(paired[0],sellersInAcquirer=control(48,48)),paired[1]]
    low = dict(dated,sales=low_sales,acquirerBlocks=low_blocks,timeline=dict(dated["timeline"],
        finalAcquirer=low_blocks,snapshots=[dict(r,holdings=low_before,acquirerBlocks=low_blocks)
                                             for r in dated["timeline"]["snapshots"]]))
    below = multi(low,parties=sellers+[debtor],**dict(controls355,reporting=dict(records,deemed304=None)))
    assert all(r["status"]=="taxable" for r in indexed(below["stockPurchase"]).values())
    assert below["formation"]==spun["formation"]
    assert below["reporting"]["deemedContribution"] is None
    assert below["reporting"]["corporationStatement"]==spun["reporting"]["corporationStatement"]

    # An unknown later ordinary view cannot replace a completed distributor
    # statement or the independently dated earlier deemed statement.
    nonvoting = dict(owner=7,stockClass=1,shares=1,votesPerShare=0)
    ordinary_party = dict(original,id=7,cash=0,stockValue=100,
        lots=[dict(original["lots"][0],id=7,value=100,basis=40)],
        issuedClasses=[dict(stockClass=1,shares=1,value=100)])
    physical = [dict(h,shares=h["shares"]+1) if h["owner"]==2 else h for h in changed]
    incomplete = dict(controls355,holdings=physical+[nonvoting],distributions=[],
        ordinary355ControlTable=None,qualified355ControlTable=final+[nonvoting],
        reporting=dict(records,classes=records["classes"]+[dict(stockClass=1,valuePerShare=100,venue="neither")],
            transferors=records["transferors"]+[dict(owner=7,taxpayer=dict(name="Subscriber",ownReturn=77))]))
    pending = multi(dated,parties=sellers+[debtor,ordinary_party],**incomplete)
    assert pending["formation"]["creditorPayments"]==spun["formation"]["creditorPayments"]
    assert pending["formation"]["remainingExchange"]["status"]=="pendingOrdinary355Control"
    report = pending["reporting"]
    assert report["actualReview"]["code"]=="ordinaryControlView" and report["deemedReview"] is None
    assert report["corporationStatement"] is None and report["corporationExceptionReturns"]==[]
    transferor, = report["transferorStatements"]
    assert transferor["subject"]["name"]=="Debtor"
    assert transferor["property"]["other"]==dict(marketValue=480000,adjustedBasis=40000)
    assert report["deemedContribution"]==spun["reporting"]["deemedContribution"]

    unclear = multi(dict(dated,relatedSales=None),parties=sellers+[debtor],**controls355)
    assert indexed(unclear["stockPurchase"])[0]["code"]=="relatedSalesFinding"
    assert unclear["formation"]==spun["formation"]
    assert unclear["reporting"]["corporationStatement"]==spun["reporting"]["corporationStatement"]
    wrong = dict(dated,timeline=dict(dated["timeline"],snapshots=[
        dict(r,holdings=[dict(h,shares=h["shares"]+1) if h["owner"]==r["owner"] else h
                         for h in before]) for r in dated["timeline"]["snapshots"]]))
    assert multi(wrong,parties=sellers+[debtor],**controls355)["code"]=="saleTimeline304"

    short_table = [dict(h,shares=1) if h["owner"]==3 else h for h in final]
    assert multi(group,parties=sellers+[debtor],**dict(plan,holdings=short_table))["code"]=="courtOpeningShares"
    assert multi(group,parties=sellers+[dict(debtor,issuedClasses=[])],**plan)["code"]=="preCourtShareIssues"
    creditor_owner = dict(plan,courtPayments=[dict(pay,debtor=0)])
    assert multi(group,parties=sellers+[debtor],**creditor_owner)["code"]=="stockSaleSeriesFacts"
    # One cash purchase can likewise precede a full qualifying G exchange.
    sole_sale = dict(facts,sellersInIssuer=control(50,50),sellersInAcquirer=control(50,50),
                     acquiringAvailableEP=None,issuingAvailableEP=None)
    one_group = dict(series,purchasesBeforeCompanion=True,sales=[sole_sale],issuerBlocks=blocks([(50,[0]),(50,[])]),
                     acquirerBlocks=blocks([(50,[0]),(50,[])]))
    one_debtor = dict(debtor,stockValue=20000,issuedClasses=[dict(stockClass=0,shares=20,value=20000)],
                      lots=[dict(debtor["lots"][0],value=20000,basis=10000)])
    before = [dict(owner=i,stockClass=0,shares=50,votesPerShare=1) for i in (0,2)]
    g = dict(corporatePartiesAndContinuity=True,courtApprovedPlan=True,substantiallyAllAssets=True,
             distributesAllProperties=True)
    term = dict(pay,creditor=2,claim=dict(pay["claim"],security=True))
    out = multi(one_group,parties=[sale,one_debtor],holdings=[before[0],dict(before[1],shares=70)],
                bankruptcyStockForDebt=True,reorganizationPlan=True,courtG=g,courtPayments=[term])
    assert indexed(out["stockPurchase"])[0]["posting"]["priority"]["route"]=="brotherSister"
    assert out["formation"]["typeG"] is True and out["formation"]["creditorPayments"][0]["assets"][0]["corporateBasis"]==10000
    # A later G creditor receives $5,000 in warrants or cash. Neither payment
    # changes the earlier seller's §304 price, route or gross dividend.
    earlier = indexed(out["stockPurchase"])[0]
    for warrants in (0,5000):
        cash = 5000-warrants
        debtor = dict(one_debtor,cash=cash,issuerPurchaseRights=dict(stockRights=0,warrants=warrants),
                      lots=[dict(one_debtor["lots"][0],value=25000,basis=12000)])
        payment = dict(term,cash=dict(amount=cash,dividendEffect=False),
                       assets=[dict(lot=3,value=20000+cash,basis=12000 if cash else 10000)],
                       claim=dict(term["claim"],adjustedIssuePrice=28000))
        if warrants:
            payment["commonWarrantAssets"] = [dict(lot=3,value=5000,basis=2000)]
        result = multi(one_group,parties=[sale,debtor],holdings=[before[0],dict(before[1],shares=70)],
                       bankruptcyStockForDebt=True,reorganizationPlan=True,courtG=g,
                       bankruptcyStockUsed=20000,courtPayments=[payment])
        assert indexed(result["stockPurchase"])[0] == earlier, result
        claim, = result["formation"]["creditorPayments"]
        assert claim["typeG"] is True and claim["grossDischarge"] == 3000
        assert (claim["creditorRecognized"],claim["creditorStockBasis"],claim["creditorWarrantBasis"]) == (
            (0,12000,3000) if warrants else (5000,15000,0))
    print("Single- and two-seller §304 purchases preceding court exchanges, reconstructed filing snapshots and 80% boundary passed")


    # Reg. §1.304-3(b). B sells all 75 of his M shares to its subsidiary X.
    # The son and daughter own the remaining 25. Before applying the waiver,
    # the family and entity attribution findings leave B in control.
    sub = dict(facts,issuerInAcquirer=control(100,100),individualSeller=True)
    waiver = dict(onlyFamilyStockAfter=True,noInterestExceptCreditor=True,agreementFiled=True,
                  prohibitedReacquisition=False,boughtRedeemedStockFromAttributedPerson=False,
                  transferredStockToAttributedHolder=False,transferredStockRedeemedInSameTransaction=False,
                  taxAvoidancePrincipalPurpose=None)
    def family(w, other=False):
        ownership = dict(votesBefore=fraction(100),votesAfter=fraction(100),commonBefore=fraction(100),
                         commonAfter=fraction(100),ownsAnyIssuerStockAfter=True,disqualifyingSeries=False,
                         otherExchangeGround=other,familyWaiver=w)
        q = run(sale,relatedAcquisition=dict(sub,redemption=ownership))
        return q["posting"]

    entity_claiming_individual_waiver = dict(sub, individualSeller=False,
        redemption=dict(sub["redemption"], familyWaiver=waiver))
    assert run(sale, relatedAcquisition=entity_claiming_individual_waiver)["code"] == "waiverSeller"

    for changes, expected in [
            ({},True), ({"onlyFamilyStockAfter":False},False), ({"noInterestExceptCreditor":False},False),
            ({"agreementFiled":False},False), ({"prohibitedReacquisition":True},False),
            ({"prohibitedReacquisition":None},None), ({"boughtRedeemedStockFromAttributedPerson":True},None),
            ({"boughtRedeemedStockFromAttributedPerson":True,"taxAvoidancePrincipalPurpose":False},True),
            ({"transferredStockToAttributedHolder":True,"taxAvoidancePrincipalPurpose":True},False),
            ({"transferredStockToAttributedHolder":True,"transferredStockRedeemedInSameTransaction":True},True)]:
        q = family(dict(waiver,**changes))
        assert q["priority"]["route"] == "subsidiary" and q["redeemedCorporation"] == 4
        assert q["exchangeTreatment"] is expected
        assert q["sellerRealizedGain"] == (40000 if expected is True else None)
        assert q["acquiringDividend"] == (35000 if expected is False else None)
    assert family(dict(waiver,prohibitedReacquisition=True),True)["exchangeTreatment"] is True

    # §302(c)(2)(C): family shares attributed to an intermediary only bring that
    # person into the agreement requirement when those same shares reach the entity.
    chain = lambda source, via, n, onward: dict(sourceOwner=source,intermediary=via,familyShares=n,sharesAttributedToEntity=onward)
    links = [chain(10,1,20,20),chain(11,1,5,2),chain(12,2,3,3),chain(13,3,50,0)]
    member = lambda i: dict(person=i,noInterestExceptCreditor=True,agreementFiled=True,
                            jointlyAndSeverallyLiable=True,prohibitedReacquisition=False,
                            transferredStockToAttributedHolder=False,transferredStockRedeemedInSameTransaction=False)
    def entity_result(kind, agreements, complete=True, chains=links, alternate=False, **changes):
        details = dict(kind=kind,entityConditions=dict(waiver,**changes),attribution=chains,
                       completeAttribution=complete,agreements=agreements)
        return run(sale,relatedAcquisition=dict(sub,individualSeller=False,
                   redemption=dict(sub["redemption"],entityWaiver=details,otherExchangeGround=alternate)))
    for kind, complete, joint, reacquired in product(("estate","trust","partnership","corporation"),
                                                   (False,True),(False,None,True),(False,None,True)):
        agreement = dict(member(2),jointlyAndSeverallyLiable=joint,prohibitedReacquisition=reacquired)
        r = entity_result(kind,[member(1),agreement],complete)["posting"]
        expected = False if joint is False or reacquired is True else (
            True if complete and joint is True and reacquired is False else None)
        assert r["exchangeTreatment"] is expected
        assert r["sellerRealizedGain"] == (40000 if expected is True else None)
        assert r["acquiringDividend"] == (35000 if expected is False else None)
    for change, expected in [(dict(agreementFiled=False),False),(dict(noInterestExceptCreditor=False),False),
            (dict(transferredStockToAttributedHolder=True),None),
            (dict(transferredStockToAttributedHolder=True,taxAvoidancePrincipalPurpose=True),False),
            (dict(transferredStockToAttributedHolder=True,taxAvoidancePrincipalPurpose=False),True),
            (dict(transferredStockToAttributedHolder=True,transferredStockRedeemedInSameTransaction=True),True)]:
        assert entity_result("estate",[member(1),dict(member(2),**change)])["posting"]["exchangeTreatment"] is expected
    assert entity_result("trust",[member(1)])["posting"]["exchangeTreatment"] is None
    assert entity_result("trust",[member(1)],alternate=True)["posting"]["exchangeTreatment"] is True
    assert entity_result("estate",[member(1),member(2)],onlyFamilyStockAfter=False)["posting"]["exchangeTreatment"] is False
    for agreements, chains in [([member(1),member(3)], links),([member(1),member(1)],links),
                               ([],[chain(1,2,1,2)]),([],[chain(1,1,3,0)]),([],links+[links[0]])]:
        assert entity_result("estate",agreements,chains=chains)["code"] == "entityWaiverRecords"
    # An individual directly retains parent shares with $7,000 basis. A fully
    # dividend-equivalent purchase moves the $10,000 sold basis to those shares.
    sub = dict(sub,retainedParentBasis=7000)
    for ep, final in [(15000,17000),(14999,None)]:
        r = run(sale,relatedAcquisition=dict(sub,issuingAvailableEP=ep))["posting"]
        assert r["remainingParentBasis"] == final and r["sellerBasisAddedToAcquirerStock"] is None
    assert run(sale,relatedAcquisition=dict(sub,individualSeller=False))["code"] == "retainedParentShares"

    basis_rows = [dict(id=i,value=v,redeemedValue=v,basis=b) for i,v,b in [(1,10000,9000),(2,40000,1000)]]
    for ep_a, ep_i, evidence, retained in product((0,1,10000,50000),(0,5000),
            ("uniformIssue","identified","reversed"),(0,7000)):
        blocks = basis_rows if evidence == "identified" else basis_rows[::-1]
        sched = "uniformIssue" if evidence == "uniformIssue" else {"identified":{"blocks":blocks}}
        acq = dict(sub,acquiringAvailableEP=ep_a,issuingAvailableEP=ep_i,redemptionSchedule=sched,
                   retainedParentBasis=retained,subsidiaryStockAcquisitionCosts=250)
        answer = run(sale,relatedAcquisition=acq)
        r, unit = answer["posting"], answer["amountDenominator"]
        excess = max(0,50000-ep_a-ep_i)
        recovery = min(10000,excess) if evidence=="uniformIssue" else sum(
            min(b["basis"], Fraction(excess*b["value"],50000)) for b in blocks)
        end = (retained+10000-recovery)*unit
        assert r["excessOverEP"] == excess*unit and r["returnedBasis"] == recovery*unit
        assert r["gainAboveBasis"] == (excess-recovery)*unit
        assert r["beforeRedemptionBasis"] == (retained+10000)*unit
        assert r["remainingParentBasis"] == end and r["remainingParentBasisBounds"] == dict(lower=end,upper=end)
        assert sum(b["recovered"] for b in r["blockRecovery"]) == recovery*unit
        assert r["acquiredLotBasis"] == 50250*unit and r["stockPurchaseDate"] == template["date"]
    parent_terms = dict(sub,acquiringAvailableEP=None,issuingAvailableEP=49000,
                        subsidiaryStockAcquisitionCosts=0,redemptionSchedule="uniformIssue")
    r = run(sale,relatedAcquisition=parent_terms)["posting"]
    assert r["remainingParentBasisBounds"] == dict(lower=16000,upper=17000) and r["remainingParentBasis"] is None
    r = run(sale,relatedAcquisition=dict(parent_terms,redemption=dict(sub["redemption"],otherExchangeGround=None)))["posting"]
    assert r["exchangeTreatment"] is None and r["remainingParentBasisBounds"] == dict(lower=7000,upper=17000)
    assert r["acquiredLotBasis"] == 50000 and r["blockRecovery"] is None
    assert run(sale,relatedAcquisition=dict(facts,subsidiaryStockAcquisitionCosts=0))["code"] == "subsidiaryStockCost"
    assert run(sale,relatedAcquisition=dict(sub,distributionStockBasis=10001))["code"] == "parentBasisLimit"
    broken = dict(parent_terms,redemptionSchedule={"identified":{"blocks":[dict(basis_rows[0],basis=9999)]}})
    assert run(sale,relatedAcquisition=broken)["code"] == "redemptionBlocks"

    # §1059(e)(1)(A)(iii): the corporation can recover only the deemed-redeemed
    # shares' basis. Different block bases must not shelter each other's gain.
    def corp_record(bs):
        return dict(exDividendDate=template["date"],blocks=bs)
    def corp_block(i,price,basis,included,deduction):
        return dict(id=i,proceeds=price,basis=basis,included=included,deduction=deduction)
    for subsidiary, ep, count, split in product((False,True),(0,20000,50000),
                                               (1,2),(False,True)):
        rows = [(1,50000,10000)] if count == 1 else [(1,10000,9000),(2,40000,1000)]
        bs, cuts, extra, caps, tails, gains = [], [], [], [], [], []
        for i,price,basis in rows:
            gross = ep*price//50000
            included = gross if split else gross//2
            deduction = included//2
            free = gross-included+deduction
            cut = min(basis,free)
            recovery = min(basis-cut,price-gross)
            bs.append(corp_block(i,price,basis,included,deduction))
            cuts.append(cut); extra.append(free-cut); caps.append(recovery)
            tails.append(basis-cut-recovery); gains.append(price-gross-recovery)
        f = dict(sub if subsidiary else facts,individualSeller=False,
                 acquiringAvailableEP=ep,issuingAvailableEP=0,corporateDividend=corp_record(bs))
        if subsidiary:
            f["subsidiaryStockAcquisitionCosts"] = 250
        r = run(sale,relatedAcquisition=f)["posting"]
        assert r["returnedBasis"] == sum(caps) and r["gainAboveBasis"] == sum(gains)
        assert r["basisAdjustmentDate1059"] == (template["date"] if ep else None)
        rs = r["corporateDividendBlocks"]
        assert [b["basisReduction"] for b in rs] == cuts and [b["extraordinaryGain"] for b in rs] == extra
        assert [b["unrecoveredBasis"] for b in rs] == tails
        assert r["acquiredLotBasis"] == (50250 if subsidiary else 10000)
        if subsidiary: assert r["remainingParentBasis"] == 7000+sum(tails)
        else: assert r["sellerBasisAddedToAcquirerStock"] == sum(tails)
    # Enumerate every compatible inclusion and deduction for a small dividend.
    small = dict(sale,lots=[dict(stock,value=12,basis=7)],cash=12)
    for inc, ded in product((None,0,4,9),(None,0,2,4)):
        if inc is not None and ded is not None and ded > inc: continue
        b = corp_block(1,12,7,inc,ded)
        f = dict(sub,individualSeller=False,acquiringAvailableEP=9,issuingAvailableEP=0,
                 retainedParentBasis=5,corporateDividend=corp_record([b]))
        q = run(small,relatedAcquisition=f)["posting"]
        row, = q["corporateDividendBlocks"]
        permitted = [9-i+d for i in range(10) for d in range(i+1) if inc in (i,None) and ded in (d,None)]
        outputs = {"nontaxedPortion":permitted,"basisReduction":[min(7,v) for v in permitted],
                   "extraordinaryGain":[max(0,v-7) for v in permitted],
                   "returnedBasis":[min(3,max(0,7-v)) for v in permitted],
                   "unrecoveredBasis":[max(0,7-v-3) for v in permitted]}
        for field, values in outputs.items():
            assert row[field] == (min(values) if min(values)==max(values) else None)
        ends = outputs["unrecoveredBasis"]
        assert q["remainingParentBasisBounds"] == dict(lower=5+min(ends), upper=5+max(ends))
    # Split an unknown $7 basis between two $6 blocks in every possible way.
    # The aggregate can be known even when both individual bases remain open.
    for ep, d1, d2 in product((0,6,12),(0,1),(0,1)):
        gross = ep//2
        charges = [6-gross+gross*d for d in (d1,d2)]
        totals = [max(0,b-charges[0])+max(0,7-b-charges[1]) for b in range(8)]
        blocks = [corp_block(i,6,None,gross,gross*d) for i,d in enumerate((d1,d2))]
        for subsidiary in (True,False):
            f = dict(sub if subsidiary else facts,individualSeller=False,
                     acquiringAvailableEP=ep,issuingAvailableEP=0,corporateDividend=corp_record(blocks))
            if subsidiary: f["retainedParentBasis"] = 5
            q = run(small,relatedAcquisition=f)["posting"]
            if subsidiary:
                assert q["remainingParentBasisBounds"] == dict(lower=5+min(totals),upper=5+max(totals))
            else:
                assert q["sellerBasisAddedToAcquirerStock"] == (min(totals) if min(totals)==max(totals) else None)
    for bad,code in [(corp_block(1,50000,10001,20000,0),"corporateDividendBlocks"),
                     (corp_block(1,50000,10000,30000,31000),"corporateDividendBlocks"),
                     (corp_block(1,50000,10000,20001,0),"corporateDividendAmount")]:
        f = dict(facts,individualSeller=False,acquiringAvailableEP=20000,issuingAvailableEP=0,corporateDividend=corp_record([bad]))
        assert run(sale,relatedAcquisition=f)["code"] == code
    assert run(sale,relatedAcquisition=dict(f,individualSeller=True))["code"] == "corporateDividendTerms"

    # Reg. §1.362-4(h), Example 7. Zero available E&P additionally exercises
    # §301 basis recovery using only the guaranteed increment to existing basis.
    loss_sale = dict(sale, lots=[dict(stock, value=60, basis=90)], cash=60)
    for election, acquired, residual in [(False,60,30), (True,90,0)]:
        for other_basis in (None, 0):
            r = run(loss_sale, relatedAcquisition=dict(facts, reduceDeemedStock=election,
                    acquiringAvailableEP=0, issuingAvailableEP=0,distributionStockBasis=other_basis))["posting"]
            assert r["acquiredLotBasis"] == acquired
            assert r["sellerBasisAddedToAcquirerStock"] == (residual if other_basis == 0 else None), r
            assert (r["returnedBasis"], r["gainAboveBasis"]) == (60,0)

    equipment = dict(original["lots"][0], id=1, value=100000, basis=40000)
    both = dict(sale, lots=[stock, equipment], cash=70000, stockValue=80000)
    tagged = dict(facts, separateCashPrice=50000)
    def cap(n, owner=0):
        return [dict(owner=owner, stockClass=0, shares=n, votesPerShare=1),
                dict(owner=2, stockClass=0, shares=100-n, votesPerShare=1)]
    report = dict(acquirer=dict(name="Buyer",ownReturn=1),transferors=[dict(owner=0,taxpayer=dict(name="Seller",ownReturn=2))],
                  classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],
                  completeAttachmentsOn=[],grandfatheredAgreement=False)
    for subsidiary, sale_treatment, held, historical in product((False,True),(False,True),(79,80),(False,True)):
        f = dict(tagged,issuerInAcquirer=control(100 if subsidiary else 0,0),
                 redemption=dict(facts["redemption"],otherExchangeGround=sale_treatment))
        filing = dict(report,grandfatheredAgreement=historical)
        h = run(both,holdings=cap(held),relatedAcquisition=f,reporting=filing)["reporting"]
        if not subsidiary and not sale_treatment:
            assert h["deemedReview"]["code"] == "deemedIssueRecords" and h["actualReview"] is None
            assert (h["corporationStatement"] is not None) == (held == 80)
        elif held == 79:
            assert h["corporationStatement"] is None and not h["transferorStatements"]
        else:
            for stmt in [h["corporationStatement"],*h["transferorStatements"]]:
                amount = dict(marketValue=100000,adjustedBasis=40000)
                if historical: assert stmt["grandfatheredProperty"] == amount and stmt["property"] is None
                else: assert stmt["property"]["recognized"] == amount and stmt["property"]["other"]["marketValue"] == 0
        pure_sale = run(sale,holdings=cap(held),relatedAcquisition=f,reporting=filing)["reporting"]
        if subsidiary or sale_treatment: assert pure_sale["corporationStatement"] is None
        else: assert pure_sale["deemedReview"]["code"] == "deemedIssueRecords"
    # A 1-share deemed issue against 19 outstanding shares is exactly 5%.
    # The later real issue of common stock must not inflate that numerator.
    # Two identical economic prices with different deemed share counts exercise
    # rational per-share values and both sides of the listing threshold.
    public = "registeredExchange"
    before = lambda n: [dict(owner=2,stockClass=0,shares=n,votesPerShare=1)]
    actual_ruling = dict(date=20250601,controlNumber="equipment")
    deemed_ruling = dict(date=20250503,controlNumber="issuer shares")
    for outsiders, n, basis, prior, historical in product((19,20,21),(1,3),(10000,70000),(True,False),(False,True)):
        actual = dict(both,lots=[dict(stock,basis=basis),equipment],
                      issuedClasses=[dict(stockClass=0,shares=100-outsiders,value=80000)])
        terms = dict(issued=[dict(owner=0,stockClass=0,shares=n,votesPerShare=1)],
                     classes=[dict(stockClass=0,valuePerShare=50000,venue=public)],valueDenominator=n,
                     beforeCompanion=before(outsiders) if prior else None,completeAttachmentsOn=[],
                     rulings=[deemed_ruling],grandfatheredAgreement=historical)
        rep = dict(report,deemed304=terms,rulings=[actual_ruling])
        h = run(actual,holdings=cap(100-outsiders),relatedAcquisition=tagged,reporting=rep)["reporting"]
        assert h["actualReview"] is None and h["deemedReview"] is None, h
        deemed = h["deemedContribution"]
        significant = (n*100 >= 5*(outsiders+n)) if prior else True
        assert len(deemed["transferorStatements"]) == int(significant)
        assert len(deemed["corporationStatement"]["counterparties"]) == int(significant)
        for stmt in [deemed["corporationStatement"],*deemed["transferorStatements"]]:
            amount = dict(marketValue=50000,adjustedBasis=basis)
            assert stmt["transferDates"] == [template["date"]] and stmt["rulings"] == [deemed_ruling]
            if historical: assert stmt["grandfatheredProperty"] == amount
            else:
                assert stmt["property"]["lossDuplication" if basis>50000 else "other"] == amount
                assert stmt["property"]["recognized"] == dict(marketValue=0,adjustedBasis=0)
        if outsiders <= 20:
            stmt = h["corporationStatement"]
            assert stmt["rulings"] == [actual_ruling] and stmt["property"]["recognized"] == dict(marketValue=100000,adjustedBasis=40000)
        else: assert h["corporationStatement"] is None
    # A nonvoting deemed class reaches the public threshold solely by value.
    # Actual shares belong to outsiders; attributed §304 control is independent.
    for old_price in (9499,9500,9501):
        dval = dict(terms,issued=[dict(owner=0,stockClass=1,shares=3,votesPerShare=0)],valueDenominator=3,
                    classes=[dict(stockClass=0,valuePerShare=3*old_price,venue=public),
                             dict(stockClass=1,valuePerShare=50000,venue=public)],beforeCompanion=None)
        z = run(sale,holdings=before(100),relatedAcquisition=facts,reporting=dict(report,deemed304=dval))["reporting"]
        assert len(z["deemedContribution"]["transferorStatements"]) == int(100*50000 >= 5*(50000+100*old_price))
    # Same-return attachment, mixed listing and partial findings for each leg.
    rep = dict(report,deemed304=dict(terms,grandfatheredAgreement=False),acquirer=dict(name="Buyer",ownReturn=2))
    def paired(rep, deal=tagged, party=both):
        return run(party,holdings=cap(80),relatedAcquisition=deal,reporting=rep)["reporting"]
    complete = run(both,holdings=cap(80),relatedAcquisition=tagged,reporting=rep)
    assert complete["formation"]["status"]=="qualified" and complete["stockPurchase"]["status"]=="relatedRedemption"
    missing = deepcopy(rep)
    missing["transferors"][0]["taxpayer"]["ownReturn"] = None
    for records in [missing,None]:
        other = run(both,holdings=cap(80),relatedAcquisition=tagged,reporting=records)
        assert {k:v for k,v in complete.items() if k!="reporting"}=={k:v for k,v in other.items() if k!="reporting"}
        if records: assert other["reporting"]["actualReview"]["code"]=="reportIdentity"
    for actual_attached, deemed_attached in product((True,False),repeat=2):
        q = paired(dict(rep,completeAttachmentsOn=[2] if actual_attached else [],
                        deemed304=dict(rep["deemed304"],completeAttachmentsOn=[2] if deemed_attached else [])))
        assert (q["corporationStatement"] is None) == actual_attached
        assert (q["deemedContribution"]["corporationStatement"] is None) == deemed_attached
    for change, code in [(dict(valueDenominator=0),"deemedReportShares"),(dict(issued=[]),"deemedReportShares"),
                         (dict(issued=[dict(terms["issued"][0],owner=9)]),"deemedReportShares"),
                         (dict(issued=terms["issued"]*2),"deemedReportShares"),
                         (dict(beforeCompanion=before(20)),"actualIssueRecords"),
                         (dict(completeAttachmentsOn=[99]),"reportAttachment")]:
        q = paired(dict(rep,deemed304=dict(rep["deemed304"],**change)))
        assert q["deemedReview"]["code"] == code and q["corporationStatement"]["property"]["recognized"]["marketValue"] == 100000
    inconsistent = dict(both,issuedClasses=[dict(stockClass=0,shares=80,value=80000)])
    q = paired(dict(rep,deemed304=dict(rep["deemed304"],beforeCompanion=before(19))),party=inconsistent)
    assert q["deemedReview"]["code"] == "deemedReportShares"
    q = paired(dict(rep,completeAttachmentsOn=[99]))
    assert q["actualReview"]["code"] == "reportAttachment" and q["deemedContribution"]["corporationStatement"] is not None
    q = paired(rep,dict(tagged,redemption=dict(facts["redemption"],otherExchangeGround=None)))
    assert q["deemedReview"]["code"] == "deemedReportCharacter" and q["corporationStatement"] is not None
    assert paired(rep,dict(tagged,issuerInAcquirer=control(100,100)))["code"] == "unexpectedDeemedReport"
    print("48 deemed and actual filing combinations, ruling and return separation, chronology and incomplete records passed")
    for subsidiary, held, cash in product((False, True), (79, 80), (0, 7000)):
        acquisition = dict(facts, issuerInAcquirer=control(50 if subsidiary else 0, 0))
        options = dict(stockRights=3000, warrants=7000)
        seller = dict(sale, stockValue=40000-cash, cash=cash, issuerPurchaseRights=options)
        answer = run(seller, relatedAcquisition=acquisition, holdings=cap(held))
        if cash:
            purchase = answer["stockPurchase"]["posting"]
            assert purchase["priority"]["redemptionProperty"] == purchase["acquiringDividend"] == cash
            assert answer["formation"]["code"] == "combinedRelatedAcquisition"
        else:
            assert answer["status"] == ("qualified" if held == 80 else "taxable")
            q, = answer["postings"]
            assert q["bootPropertyBasis"] == 10000
            if held == 80:
                assert q["lots"][0]["recognized"] == 10000 and q["corporateBootGain"] == 0
    # Section 317(a) excludes both acquirer classes and its warrants from
    # redemption property. Section 351(g) still applies to the preferred receipt.
    for subsidiary, held, pref_only, warrants, cash in product((False,True),(79,80),(False,True),(0,5000),(0,10000)):
        preferred = 50000-cash-warrants if pref_only else 20000
        common = 50000-cash-preferred-warrants
        ps = dict(sale,stockValue=common,cash=cash,nonqualifiedPreferred=preferred,
                  issuerPurchaseRights=dict(stockRights=0,warrants=warrants))
        owners = cap(held)+[dict(owner=0,stockClass=1,shares=1,votesPerShare=0)]
        acq = dict(facts,issuerInAcquirer=control(50 if subsidiary else 0,0),individualSeller=True)
        ans = run(ps,relatedAcquisition=acq,holdings=owners)
        if not cash:
            assert ans == run(ps,holdings=owners)
            post, = ans["postings"]
            if common and held == 80:
                assert post["lots"][0]["recognized"] == preferred+warrants
            else:
                assert post["assetResults"] == [dict(lot=0,recognized=40000,corporateBasis=50000)]
        else:
            r = ans["stockPurchase"]["posting"]
            assert r["acquiringDividend"] == r["priority"]["redemptionProperty"] == cash
            assert r["redeemedCorporation"] == (4 if subsidiary else 5)
            if not subsidiary:
                rs = dict(acq,redemption=dict(acq["redemption"],otherExchangeGround=True),
                          issuerSaleSchedule="uniformIssue")
                sold = run(ps,relatedAcquisition=rs,holdings=owners)
                top = sold["stockPurchase"]["posting"]
                assert (top["sellerRealizedGain"],top["sellerBasisOfStockSold"],top["acquiredLotBasis"]) == (8000,2000,10000)
                rest, = sold["formation"]["postings"]
                if common and held == 80:
                    gain = min(32000,preferred+warrants)
                    assert (rest["lots"][0]["recognized"],rest["aggregateStockBasis"],rest["bootPropertyBasis"]) == (
                        gain,8000+gain-preferred-warrants,preferred+warrants)
                else:
                    assert rest["assetResults"] == [dict(lot=0,recognized=32000,corporateBasis=40000)]
    for instrument, held, reverse in product(("preferred","warrant"),(19,20),(False,True)):
        common = dict(stockClass=0,shares=60,value=20000)
        funds = dict(sale,cash=10000,stockValue=20000,issuedClasses=[common],
                     nonqualifiedPreferred=20000 if instrument=="preferred" else 0,
                     issuerPurchaseRights=dict(stockRights=0,warrants=20000 if instrument=="warrant" else 0))
        subscriber = dict(original,id=1,cash=0,stockValue=50000,lots=[dict(equipment,value=50000,basis=17000)])
        owners = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
                  for i,n in enumerate([60,held,40-held])]
        if instrument == "preferred":
            owners.append(dict(owner=0,stockClass=1,shares=1,votesPerShare=0))
        parties = [funds,subscriber]
        if reverse: parties.reverse()
        acq = dict(facts,individualSeller=True,redemption=dict(facts["redemption"],otherExchangeGround=True),
                   issuerSaleSchedule="uniformIssue")
        result = run(funds,parties=parties,holdings=owners,relatedAcquisition=acq)
        purchase = result["stockPurchase"]["posting"]
        assert purchase["sellerRealizedGain"] == 8000 and purchase["acquiredLotBasis"] == 10000
        rest = result["formation"]
        records = {row["owner"]:row for row in rest["postings"]}
        if held == 20:
            assert rest["status"] == "qualified" and records[0]["lots"][0]["recognized"] == 20000
            assert records[1]["aggregateStockBasis"] == 17000
        else:
            assert rest["status"] == "taxable" and records[0]["assetResults"][0]["recognized"] == 32000
            assert records[1]["assetResults"][0]["recognized"] == 33000
    # One class, all surviving acquirer shares held by this individual are the new
    # block. The warrant remains ordinary §351(b) boot after the cash redemption.
    for basis, ep, warrant in product((0,10000,47000), (0,3000,10000), (5000,20000)):
        cash = 10000
        residual_stock = 50000-cash-warrant
        holder = dict(sale, lots=[dict(stock,basis=basis)], stockValue=residual_stock, cash=cash,
                      issuerPurchaseRights=dict(stockRights=0,warrants=warrant),
                      issuedClasses=[dict(stockClass=0,shares=80,value=residual_stock)])
        documented = dict(facts, individualSeller=True, acquiringAvailableEP=ep, issuingAvailableEP=0,
                          redemptionSchedule="uniformIssue")
        out = run(holder,relatedAcquisition=documented,holdings=cap(80))
        r = out["stockPurchase"]["posting"]
        formation, = out["formation"]["postings"]
        unit = out["amountDenominator"]
        gain = min(50000-basis,warrant)
        before = basis+gain-warrant
        recovered = min(cash-ep,Fraction(before*cash,residual_stock+cash))
        assert r["priority"]["redemptionProperty"] == cash*unit and r["acquiringDividend"] == ep*unit
        assert r["beforeRedemptionBasis"] == before*unit and r["acquiredLotBasis"] == (basis+gain)*unit
        assert r["returnedBasis"] == recovered*unit and r["gainAboveBasis"] == (cash-ep-recovered)*unit
        assert formation["lots"][0]["recognized"] == gain*unit and formation["bootPropertyBasis"] == warrant*unit
        assert formation["aggregateStockBasis"] == (before-recovered)*unit
    for held, basis, recovery in product((79,80), (10000,47000,60000), (None, "uniformIssue")):
        holder = dict(sale,lots=[dict(stock,basis=basis)],cash=10000,stockValue=20000,allowableLossLots=[0],
                      issuerPurchaseRights=dict(stockRights=0,warrants=20000))
        schedule = dict(facts,redemption=dict(facts["redemption"],otherExchangeGround=True),
                        issuerSaleSchedule=recovery)
        out = run(holder,holdings=cap(held),relatedAcquisition=schedule)
        r = out["stockPurchase"]["posting"]
        assert r["priority"]["redemptionProperty"] == 10000
        if recovery is None:
            assert out["formation"]["code"] == "combinedRelatedAcquisition"
            continue
        sold = basis//5
        left = basis-sold
        assert (r["sellerBasisOfStockSold"],r["sellerRealizedGain"],r["acquiredLotBasis"]) == (sold,10000-sold,10000)
        rest, = out["formation"]["postings"]
        gain = min(20000,max(0,40000-left))
        if held == 80:
            assert rest["lots"][0]["recognized"] == gain and rest["lots"][0]["corporateBasis"] == min(40000,left+gain)
            assert rest["aggregateStockBasis"] == left+gain-20000
        else:
            assert rest["assetResults"] == [dict(lot=0,recognized=40000-left,corporateBasis=40000)]
    holder["allowableLossLots"] = []
    pending = run(holder,holdings=cap(79),relatedAcquisition=schedule)
    assert pending["stockPurchase"]["posting"]["sellerRealizedGain"] == -2000
    assert pending["formation"]["code"] == "allowableLoss"
    # Uniform actual/deemed issue: only the deemed shares' ratable basis is
    # available for the extraordinary dividend, despite a larger retained basis.
    for basis, ep, deduction, warrant in product((0,10000,47000,60000),(0,7000,10000),(0,1),(5000,20000)):
        cash, remaining_value = 10000, 40000-warrant
        holder = dict(sale,lots=[dict(stock,basis=basis)],cash=cash,stockValue=remaining_value,
                      issuerPurchaseRights=dict(stockRights=0,warrants=warrant),
                      issuedClasses=[dict(stockClass=0,shares=80,value=remaining_value)])
        cd = corp_record([corp_block(0,cash,None,ep,deduction*ep)])
        f = dict(facts,individualSeller=False,acquiringAvailableEP=ep,issuingAvailableEP=0,
                 redemptionSchedule="uniformIssue",corporateDividend=cd)
        out = run(holder,relatedAcquisition=f,holdings=cap(80))
        gain = min(max(0,50000-basis),warrant)
        opening = basis+gain-warrant
        redeemed = Fraction(opening*cash,remaining_value+cash)
        cut = min(redeemed,ep*deduction)
        recovered = min(redeemed-cut,cash-ep)
        r = out["stockPurchase"]["posting"]
        row, = r["corporateDividendBlocks"]
        q, = out["formation"]["postings"]
        u = out["amountDenominator"]
        assert r["beforeRedemptionBasis"] == opening*u and r["acquiredLotBasis"] == min(50000,basis+gain)*u
        assert row["basisReduction"] == cut*u and row["extraordinaryGain"] == (ep*deduction-cut)*u
        assert r["returnedBasis"] == recovered*u and r["gainAboveBasis"] == (cash-ep-recovered)*u
        assert q["aggregateStockBasis"] == (opening-cut-recovered)*u and q["bootPropertyBasis"] == warrant*u
    for elect in (False,True):
        holder["reduceStock"] = elect
        result = run(holder,relatedAcquisition=f,holdings=cap(80))
        red = result["stockPurchase"]["posting"]
        u = result["amountDenominator"]
        assert red["acquiredLotBasis"] == (60000 if elect else 50000)*u
        assert red["beforeRedemptionBasis"] == (30000 if elect else 40000)*u
    holder["reduceStock"] = False
    excess_basis = dict(cd, blocks=[dict(cd["blocks"][0], basis=60001)])
    assert run(holder, relatedAcquisition=dict(f, corporateDividend=excess_basis),
               holdings=cap(80))["code"] == "corporateRedeemedBasis"
    # The unreported deduction may use some or all of the redeemed basis. The
    # unredeemed shares and corporate asset basis remain outside this uncertainty.
    f["corporateDividend"]["blocks"][0]["deduction"] = None
    out = run(holder,relatedAcquisition=f,holdings=cap(80))
    pend = out["formation"]
    assert pend["status"] == "qualifiedPendingRedemptionBasis"
    assert pend["remainingBasisLower"] == (opening-min(redeemed,ep))*out["amountDenominator"]
    assert pend["remainingBasisUpper"] == opening*out["amountDenominator"]
    rights_only = dict(sale, cash=0, stockValue=0, issuerPurchaseRights=dict(stockRights=0, warrants=50000))
    answer = run(rights_only, relatedAcquisition=facts, holdings=cap(99))
    assert answer["status"] == "taxable" and answer["postings"][0]["assetResults"][0]["recognized"] == 40000
    rights_for_equipment = dict(rights_only, lots=[dict(equipment, id=0, value=50000, basis=10000)])
    companion = dict(sale, id=1, lots=[dict(equipment, id=2, value=100, basis=30)], stockValue=100, cash=0)
    for held in (79, 80):
        table = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in [(1,held),(0,100-held)]]
        answer = run(rights_for_equipment, parties=[rights_for_equipment, companion], holdings=table)
        assert answer["status"] == ("taxable" if held == 79 else "mixed")
    # $50,000 for the related stock: $20,000 cash and a $30,000 par purchaser note.
    # Compare a full §301 distribution at issue with §302(a) exchange treatment.
    paid = dict(date=20270630,principal=30000,interestIncome=1500)
    debt_stock = dict(lot=0,principal=30000,qualifyingDebt=0,otherDebt=0,sellingCosts=0,
                      recapture=0,method="eligible",receipts=[paid])
    note = dict(due=20270630,useProposed351=False,lots=[debt_stock])
    seller = dict(sale,cash=20000,otherBoot=30000,purchaseNote=note)
    # No separate-price assertion is needed when different transferors own the
    # only lot financed by the note and the equipment bought with actual stock.
    independent = dict(original,id=1,stockValue=100000,cash=0,lots=[equipment])
    for subsidiary, exchange_sale, held, reverse in product((False,True),(False,True),(79,80),(False,True)):
        acq = dict(facts,issuerInAcquirer=control(50 if subsidiary else 0,0),
                   redemption=dict(facts["redemption"],otherExchangeGround=exchange_sale))
        parties = [seller,independent]
        if reverse: parties.reverse()
        whole = run(seller,parties=parties,holdings=cap(held,1),relatedAcquisition=acq)
        explicit = run(seller,parties=parties,holdings=cap(held,1),
                       relatedAcquisition=dict(acq,separateNotePrice=50000))
        assert whole == explicit
        purchase = whole["stockPurchase"]["posting"]
        assert purchase["priority"]["redemptionProperty"] == 50000
        assert [row["gain"] for row in purchase["redemptionNote"]["years"]] == (
            [16000,24000] if exchange_sale else [0,0])
        q, = whole["formation"]["postings"]
        assert q["owner"] == 1
        if held == 80: assert q["aggregateStockBasis"] == 40000
        else: assert q["assetResults"][0]["recognized"] == 60000
    # Seller-paid costs reduce ordinary installment profit without
    # reducing the gross stock price or moving payments to the §351 issue.
    for votes, reverse, declared, election in product((79,80),(False,True),(False,True),("eligible","electedOut")):
        stock50 = dict(stock,value=50,basis=10)
        financed_stock = dict(debt_stock,principal=30,sellingCosts=5,method=election,
                              receipts=[dict(paid,principal=30,interestIncome=3)])
        stock_seller = dict(seller,lots=[stock50],cash=20,otherBoot=30,
                            purchaseNote=dict(note,lots=[financed_stock]))
        owner = dict(independent,lots=[dict(equipment,id=1,value=100,basis=40)],stockValue=100,
                     issuedClasses=[dict(stockClass=0,shares=25,value=100)])
        register = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in ((0,100-votes),(1,votes))]
        parties = [stock_seller,owner]
        if reverse:
            parties.reverse()
            register.reverse()
        terms = dict(facts,sellersInIssuer=control(49,49),sellersInAcquirer=control(100-votes,100-votes),
                     redemption=None,separateNotePrice=50 if declared else None)
        transaction = dict(template,parties=parties,holdings=register,relatedAcquisition=terms)
        result = cli_json([executable,"--v1"],input=json.dumps(transaction),text=True)
        assert result["status"] == "stockPurchaseWithFormation", result
        assert result["stockPurchase"]["status"] == "taxable", result
        units = result["amountDenominator"]
        sold, = result["stockPurchase"]["postings"]
        sale_note, = sold["installment"]
        assert sale_note["contractPrice"] == 50*units and sold["preInstallmentRealized"] == [
            dict(lot=0,realized=35*units)], sold
        assert [r["gain"] for r in sale_note["years"]] == [v*units for v in (
            (14,21) if election == "eligible" else (35,0))], sale_note
        assert [r["interestIncome"] for r in sale_note["years"]] == [0,3*units], sale_note
        assert sale_note["issueNoteBasis"] == (9 if election == "eligible" else 30)*units
        assert sold["assetResults"][0]["corporateBasis"] == 50*units, sold
        formation = result["formation"]
        assert formation["status"] == ("qualified" if votes == 80 else "taxable"), formation
        founder, = formation["postings"]
        assert founder["owner"] == 1 and founder["installment"] == [], founder
        row, = founder.get("lots",founder.get("assetResults"))
        assert row["recognized"] == (0 if votes == 80 else 60)*units, founder
        assert founder["section351Trace"]["control"]["holdings"] == register, founder
        if not reverse and election == "eligible":
            reporting = dict(filing,grandfatheredAgreement=False,classes=[dict(stockClass=0,valuePerShare=4,venue="neither")],
                transferors=[dict(owner=1,taxpayer=dict(name="Founder",ownReturn=7))])
            result_filed = cli_json([executable,"--v1"],
                input=json.dumps(dict(transaction,reporting=reporting)),text=True)
            filing_result = result_filed.pop("reporting")
            assert result_filed == result and filing_result["deemedContribution"] is None, filing_result
            statement = filing_result["corporationStatement"]
            if votes == 80:
                assert statement["property"]["other"] == dict(marketValue=100,adjustedBasis=40), statement
                grandfathered = dict(reporting,grandfatheredAgreement=True)
                prior_form = cli_json([executable,"--v1"],
                    input=json.dumps(dict(transaction,reporting=grandfathered)),text=True)
                prior_statement = prior_form.pop("reporting")["corporationStatement"]
                assert prior_form == result and prior_statement["property"] is None, prior_statement
                assert prior_statement["grandfatheredProperty"] == dict(marketValue=100,adjustedBasis=40), prior_statement
            else:
                assert statement is None, filing_result

    # Two contracts can share a note schedule, with separate principal and
    # costs by asset. The retained machine's own $20 note supplies boot.
    for votes in (79,80):
        stock50 = dict(stock,value=50,basis=10)
        machine = dict(equipment,id=1,value=100,basis=40)
        stock_note = dict(debt_stock,principal=30,sellingCosts=5,
                          receipts=[dict(paid,principal=30,interestIncome=3)])
        issue_note = dict(debt_stock,lot=1,principal=20,method="electedOut",
                          receipts=[dict(paid,principal=20,interestIncome=2)])
        p = dict(seller,lots=[stock50,machine],cash=20,otherBoot=50,stockValue=80,
                 issuedClasses=[dict(stockClass=0,shares=20,value=80)],
                 purchaseNote=dict(note,lots=[stock_note,issue_note]))
        terms = dict(facts,sellersInIssuer=control(49,49),sellersInAcquirer=control(votes,votes),
                     redemption=None,separateNotePrice=50)
        result = run(p,relatedAcquisition=terms,holdings=cap(votes))
        assert result["status"] == "stockPurchaseWithFormation", result
        units = result["amountDenominator"]
        stock_post, = result["stockPurchase"]["postings"]
        financed_stock, = stock_post["installment"]
        assert financed_stock["lot"] == 0 and financed_stock["installmentProfit"] == 35*units
        formation = result["formation"]
        assert formation["status"] == ("qualified" if votes == 80 else "taxable"), formation
        founder, = formation["postings"]
        row, = founder.get("lots",founder.get("assetResults"))
        assert (row["lot"],row["recognized"]) == (1,(20 if votes == 80 else 60)*units), founder
        retained, = founder["installment"]
        assert retained["lot"] == 1 and retained["closingGain"] == (20 if votes == 80 else 60)*units, retained
        if votes == 80:
            assert founder["exchangeGain"]["section351b"] == 20*units, founder
            related = dict(terms,sellersInIssuer=control(50,50))
            assert run(p,relatedAcquisition=related,holdings=cap(votes))["code"] == "financedStockTerms"
            undivided = dict(terms,separateNotePrice=None)
            unspecified = run(p,relatedAcquisition=undivided,holdings=cap(votes))
            assert unspecified["code"] == "notePurchasePriceTrace"
            ordinary_joint = run(p,relatedAcquisition=dict(undivided,ratableCashExchange=True),holdings=cap(votes))
            assert ordinary_joint == run(p,relatedAcquisition=None,holdings=cap(votes)), ordinary_joint
            known_joint = dict(undivided,ratableCashExchange=True,sellersInIssuer=control(50,50))
            mixed_price = dict(p,otherBoot=55,stockValue=75,
                               issuedClasses=[dict(stockClass=0,shares=20,value=75)],
                               distributedAssets=[dict(lot=11,value=5,basis=4)])
            unsupported = run(mixed_price, relatedAcquisition=known_joint, holdings=cap(votes))
            assert unsupported["status"] == "pendingJointNotePrice", unsupported
            assert unsupported["review"]["kind"] == "gap" and unsupported["review"]["code"] == "splitInstallmentNote", unsupported
            money = unsupported["jointNotePriceBounds"]
            assert (money.pop("owner"),money.pop("lot")) == (0,0), money
            den = unsupported["amountDenominator"]
            assert {k: Fraction(value,den) for k,value in money.items()} == {
                "cash": Fraction(20,3), "purchaserNote": 30, "otherPropertyLower": 0, "otherPropertyUpper": 5,
                "issuerStockLower": Fraction(25,3), "issuerStockUpper": Fraction(40,3)}, unsupported
            split = run(p,relatedAcquisition=known_joint,holdings=cap(votes))
            assert run(dict(p, distributedAssets=[]),relatedAcquisition=known_joint,holdings=cap(votes)) == split
            assert split["status"] == "stockPurchaseWithFormation", split
            assert split["formation"]["kind"] == "missing", split
            assert split["formation"]["code"] == "jointNoteRedemptionCharacter", split
            den = split["amountDenominator"]
            known = split["stockPurchase"]["posting"]
            assert {k: Fraction(v, den) for k,v in known["jointTargetPrice"].items()} == {
                "cash": Fraction(20, 3), "purchaserNote": 30, "issuerStock": Fraction(40, 3)}, known
            (companion_lot, companion_price), = known["jointCompanionPrices"]
            assert companion_lot == 1 and {k: Fraction(v, den) for k,v in companion_price.items()} == {
                "cash": Fraction(40, 3), "purchaserNote": 20, "issuerStock": Fraction(200, 3)}, known
            treated = dict(known_joint, redemption=dict(facts["redemption"], otherExchangeGround=True),
                           issuerSaleSchedule="uniformIssue")
            unknown_expenses = run(p, relatedAcquisition=treated, holdings=cap(votes))
            before = unknown_expenses["stockPurchase"]["posting"]
            assert before["sellerBasisOfStockSold"] is not None and before["sellerRealizedGain"] is None
            assert before["redemptionNote"] is None
            assert unknown_expenses["formation"]["code"] == "jointNoteStockExpenses", unknown_expenses
            unknown_shares = run(p, relatedAcquisition=dict(treated, issuerSaleSchedule=None), holdings=cap(votes))
            assert unknown_shares["formation"]["code"] == "jointNoteSoldShares", unknown_shares
            assert unknown_shares["stockPurchase"]["posting"]["jointTargetPrice"] == known["jointTargetPrice"]
            retained_expense = run(p, relatedAcquisition=dict(treated, jointNoteRedemptionSellingCosts=4),
                                   holdings=cap(votes))
            pending_cost = retained_expense["formation"]
            assert pending_cost["status"] == "pendingJointNoteCompanionCost", pending_cost
            missing_fee = pending_cost["review"]
            assert missing_fee["kind"] == "missing" and missing_fee["code"] == "jointNoteCompanionCostRecords", retained_expense
            priced_sale = retained_expense["stockPurchase"]["posting"]
            assert Fraction(priced_sale["sellerRealizedGain"],retained_expense["amountDenominator"]) == Fraction(76,3), priced_sale
            fee = dict(amount=1,recordReference="Owner-paid counsel invoice for negotiating the retained §351 property transfer")
            witnessed = dict(treated,jointNoteRedemptionSellingCosts=4,jointNoteShareholderFacilitativeCost=fee)
            researched = run(p,relatedAcquisition=witnessed,holdings=cap(votes))
            assert researched["stockPurchase"] == retained_expense["stockPurchase"], researched
            unaffected = dict(independent,lots=[dict(equipment,id=21,value=40,basis=15)],stockValue=40,
                              issuedClasses=[dict(stockClass=0,shares=10,value=40)])
            fee_table = [dict(owner=i,stockClass=0,shares=shares,votesPerShare=1)
                         for i,shares in ((0,80),(1,10),(2,10))]
            fee_reporting = dict(acquirer=dict(name="Purchaser",ownReturn=5),
                transferors=[dict(owner=i,taxpayer=dict(name="Fee payer" if i==0 else "Other transferor",ownReturn=10+i))
                             for i in (0,1)],
                classes=[dict(stockClass=0,valuePerShare=4,venue="neither")],
                rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
            with_other = run(p,parties=[p,unaffected],relatedAcquisition=witnessed,holdings=fee_table,reporting=fee_reporting)
            filed = with_other["reporting"]
            assert filed["actualReview"]["code"] == "splitInstallmentNote", filed
            assert filed["corporationStatement"] is None, filed
            other_return, = filed["transferorStatements"]
            assert other_return["attachToReturns"] == [11], filed
            fd = filed["amountDenominator"]
            assert other_return["property"]["other"] == dict(marketValue=40*fd,adjustedBasis=15*fd), other_return

            pending = researched["formation"]
            assert pending["status"] == "pendingJointNoteCompanionCost", pending
            den = researched["amountDenominator"]
            assert pending["affectedOwner"] == 0 and pending["unclassifiedCost"] == den, pending
            assert pending["beforeCost"]["status"] == "qualified", pending
            assert Fraction(pending["invariantGain"]["section351b"],den) == Fraction(100,3), pending
            actual_bounds = {r["lot"]:(Fraction(r["lower"],den),Fraction(r["upper"],den))
                             for r in pending["corporateBasisRanges"]}
            assert actual_bounds == {0:(Fraction(8,3),Fraction(11,3)),1:(Fraction(220,3),Fraction(223,3))}, pending
            review = pending["review"]
            assert review["kind"] == "gap" and review["code"] == "splitInstallmentNote", researched
            assert "(g)(1) is reserved" in review["reason"] and "§362" in review["reason"], review
            below_fee = run(p,relatedAcquisition=dict(witnessed,sellersInAcquirer=control(79,79)),holdings=cap(79))
            below_pending = below_fee["formation"]
            assert below_pending["beforeCost"]["status"] == "taxable", below_pending
            assert below_pending["review"]["kind"] == "missing", below_pending
            assert below_pending["review"]["code"] == "jointNoteTaxableFeeAllocation", below_pending
            def retained_gains(output, rows):
                unit = output["amountDenominator"]
                return {r["lot"]:Fraction(r["recognized"],unit) for r in rows[0]["assetResults"]}
            before_gains = retained_gains(below_fee,below_pending["beforeCost"]["postings"])
            for taxable_lot in (0,1):
                sold_fee = dict(witnessed,sellersInAcquirer=control(79,79),
                                jointNoteShareholderFacilitativeCost=dict(fee,taxableDispositionLot=taxable_lot))
                settled_fee = run(p,relatedAcquisition=sold_fee,holdings=cap(79))
                assert settled_fee["formation"]["status"] == "taxable", settled_fee
                gains = retained_gains(settled_fee,settled_fee["formation"]["postings"])
                assert gains == {i:g-(i==taxable_lot) for i,g in before_gains.items()}, settled_fee
                assert settled_fee["stockPurchase"] == below_fee["stockPurchase"], settled_fee
                for r in settled_fee["formation"]["postings"][0]["assetResults"]:
                    unit = settled_fee["amountDenominator"]
                    assert Fraction(r["corporateBasis"],unit) == (100 if r["lot"]==1 else Fraction(40,3)), settled_fee
            for existing_cost in (0,2):
                cash_companion = dict(p,otherBoot=30,stockValue=100,
                    issuedClasses=[dict(stockClass=0,shares=20,value=100)],
                    purchaseNote=dict(note,lots=[stock_note,dict(issue_note,principal=0,receipts=[],
                                                                 method="eligible",sellingCosts=existing_cost,
                                                                 recapture=3 if existing_cost else 0)]))
                cash_terms = dict(witnessed,sellersInAcquirer=control(79,79))
                cash_before = run(cash_companion,relatedAcquisition=cash_terms,holdings=cap(79))
                cash_gains = retained_gains(cash_before,cash_before["formation"]["beforeCost"]["postings"])
                assert cash_gains[1] == 60-existing_cost, cash_before
                if existing_cost:
                    equipment_ledger = next(n for n in cash_before["formation"]["beforeCost"]["postings"][0]["installment"]
                                            if n["lot"] == 1)
                    assert equipment_ledger["immediateRecapture"] == 3*cash_before["amountDenominator"], cash_before
                no_fee = dict(cash_companion,purchaseNote=dict(note,lots=[
                    dict(stock_note,sellingCosts=4),cash_companion["purchaseNote"]["lots"][1]]))
                no_fee_terms = dict(cash_terms,jointNoteShareholderFacilitativeCost=None)
                cash_settled = run(no_fee,relatedAcquisition=no_fee_terms,holdings=cap(79))
                assert retained_gains(cash_settled,cash_settled["formation"]["postings"]) == cash_gains, cash_settled
                assert cash_settled["stockPurchase"] == cash_before["stockPurchase"], cash_settled
                for taxable_lot in (0,1):
                    cash_terms_selected = dict(cash_terms,jointNoteShareholderFacilitativeCost=
                                               dict(fee,taxableDispositionLot=taxable_lot))
                    cash_actual = run(cash_companion,relatedAcquisition=cash_terms_selected,holdings=cap(79))
                    assert cash_actual["formation"]["status"] == "taxable", cash_actual
                    assert retained_gains(cash_actual,cash_actual["formation"]["postings"]) == {
                        i:g-(i==taxable_lot) for i,g in cash_gains.items()}, cash_actual
                    assert cash_actual["stockPurchase"] == cash_before["stockPurchase"], cash_actual
            for invalid_fee in (dict(fee,amount=2),dict(fee,recordReference=" "),dict(fee,taxableDispositionLot=9)):
                bad = run(p,relatedAcquisition=dict(witnessed,jointNoteShareholderFacilitativeCost=invalid_fee),holdings=cap(votes))
                assert bad["code"] == "jointNoteFacilitativeCostFacts" and bad["kind"] == "invalid", bad

            allocated = run(p, relatedAcquisition=dict(treated, jointNoteRedemptionSellingCosts=5), holdings=cap(votes))
            assert run(p, relatedAcquisition=dict(treated, jointNoteRedemptionSellingCosts=6),
                       holdings=cap(votes))["code"] == "jointNoteRedemptionExpenses"
            den = allocated["amountDenominator"]
            bought = allocated["stockPurchase"]["posting"]
            assert Fraction(bought["sellerBasisOfStockSold"], den) == Fraction(22, 3), bought
            assert Fraction(bought["sellerRealizedGain"], den) == Fraction(73, 3), bought
            assert [Fraction(row["gain"], den) for row in bought["redemptionNote"]["years"]] == [
                Fraction(146, 33), Fraction(219, 11)], bought
            assert allocated["formation"]["status"] == "qualified", allocated["formation"]
            operating, = allocated["formation"]["postings"]
            lots = {row["lot"]: row for row in operating["lots"]}
            assert Fraction(lots[0]["corporateBasis"], den) == Fraction(8, 3), lots
            assert lots[0]["recognized"] == 0, lots
            assert Fraction(lots[1]["recognized"], den) == Fraction(100, 3), lots
            assert Fraction(lots[1]["corporateBasis"], den) == Fraction(220, 3), lots
            companion_note, = operating["installment"]
            assert Fraction(companion_note["closingGain"], den) == Fraction(100, 3), companion_note
            assert Fraction(companion_note["contractPrice"], den) == Fraction(100, 3), companion_note
            assert Fraction(operating["aggregateStockBasis"], den) == Fraction(128, 3), operating
            below = run(p, relatedAcquisition=dict(treated, jointNoteRedemptionSellingCosts=5,
                sellersInAcquirer=control(79,79)), holdings=cap(79))
            assert below["formation"]["status"] == "taxable", below
            taxed, = below["formation"]["postings"]
            amounts = {row["lot"]: Fraction(row["recognized"], below["amountDenominator"])
                       for row in taxed["assetResults"]}
            assert amounts == {0: Fraction(32, 3), 1: 60}, taxed
            # The $1 outside the disposition is traceable to a shareholder-
            # paid organization bill. It enters only the basis in issued stock.
            expense = dict(amount=1, recordReference="Shareholder counsel incorporation invoice and payment")
            unallocated_bill = dict(treated,jointNoteShareholderOrganizationCost=expense)
            assert run(p,relatedAcquisition=unallocated_bill,holdings=cap(votes))["code"] == "jointNoteOrganizationCostTrace"
            no_note = dict(p,cash=30,otherBoot=0,stockValue=120,purchaseNote=None,
                           issuedClasses=[dict(stockClass=0,shares=20,value=120)])
            assert run(no_note,relatedAcquisition=unallocated_bill,holdings=cap(votes))["code"] == "jointNoteOrganizationCostTrace"
            orphaned = run(no_note,relatedAcquisition=dict(treated,jointNoteDistributedAssetLots=[[11,0]]),
                           holdings=cap(votes))
            assert orphaned["code"] == "jointNoteDistributedAssetTrace", orphaned
            for held in (79,80):
                documented = dict(treated, sellersInAcquirer=control(held,held), jointNoteRedemptionSellingCosts=4,
                                  jointNoteShareholderOrganizationCost=expense)
                posted = run(p, relatedAcquisition=documented, holdings=cap(held))
                den = posted["amountDenominator"]
                purchase = posted["stockPurchase"]["posting"]
                assert Fraction(purchase["shareholderOrganizationBasis"],den) == 1, purchase
                assert Fraction(purchase["sellerRealizedGain"],den) == Fraction(76,3), purchase
                assert Fraction(purchase["redemptionNote"]["issueNoteBasis"],den) == Fraction(102,11), purchase
                before = retained_expense["stockPurchase"]["posting"]["redemptionNote"]
                before_den = retained_expense["amountDenominator"]
                assert Fraction(before["issueNoteBasis"],before_den) == Fraction(
                    purchase["redemptionNote"]["issueNoteBasis"],den), purchase
                assert [Fraction(row["gain"],den) for row in purchase["redemptionNote"]["years"]] == [
                    Fraction(152,33), Fraction(228,11)], purchase
                result = posted["formation"]
                companion, = result["postings"]
                financed, = [n for n in companion["installment"] if n["lot"] == 1]
                if held == 80:
                    assert result["status"] == "qualified", result
                    assert Fraction(companion["aggregateStockBasis"],den) == Fraction(131,3), companion
                    basis = {row["lot"]: Fraction(row["corporateBasis"],den) for row in companion["lots"]}
                    assert basis == {0: Fraction(8,3), 1: Fraction(220,3)}, companion
                    assert Fraction(financed["closingGain"],den) == Fraction(100,3), financed
                else:
                    assert result["status"] == "taxable", result
                    assert Fraction(companion["stockCost"],den) == 81, companion
                    basis = {row["lot"]: Fraction(row["corporateBasis"],den) for row in companion["assetResults"]}
                    assert basis == {0: Fraction(40,3), 1: 100}, companion
                    assert Fraction(financed["closingGain"],den) == 60, financed
                assert Fraction(financed["issueNoteBasis"],den) == 20, financed
                contradiction = dict(documented, jointNoteShareholderOrganizationCost=dict(expense,amount=2))
                assert run(p,relatedAcquisition=contradiction,holdings=cap(held))["code"] == "jointNoteOrganizationCostTrace"
            # The same $5 parcel can pay for the related shares or the
            # machinery. Assign it by identity and charge §311 exactly once.
            priced = dict(treated, jointNoteRedemptionSellingCosts=5)
            for destination in (0, 1):
                trace = [[11,destination]]
                result = run(mixed_price, relatedAcquisition=dict(priced,jointNoteDistributedAssetLots=trace),
                             holdings=cap(votes))
                den = result["amountDenominator"]
                bought = result["stockPurchase"]["posting"]
                assert result["formation"]["status"] == "qualified", result
                assert bought["jointNoteDistributedAssetLots"] == trace, bought
                target_price = bought["jointTargetPrice"]
                (parcel, companion_price), = bought["jointCompanionPrices"]
                assert parcel == 1 and sum(target_price.values()) == 50*den, bought
                assert sum(companion_price.values()) == 100*den, bought
                assert target_price["otherProperty"] == (5*den if destination == 0 else 0), bought
                assert companion_price["otherProperty"] == (5*den if destination == 1 else 0), bought
                red_price = Fraction(110,3)+(5 if destination == 0 else 0)
                assert Fraction(bought["priority"]["redemptionProperty"],den) == red_price, bought
                assert Fraction(bought["sellerBasisOfStockSold"],den) == red_price/5, bought
                assert Fraction(bought["sellerRealizedGain"],den) == red_price*4/5-5, bought
                assert Fraction(bought["redemptionNote"]["years"][0]["payments"],den) == red_price-30, bought
                assert Fraction(bought["redemptionPropertyGain311"],den) == (1 if destination == 0 else 0), bought
                assert bought["redemptionPropertyAssets"] == (
                    [dict(asset=11,recipientBasis=5*den,recognized311=den)] if destination == 0 else []), bought
                formed, = result["formation"]["postings"]
                assert Fraction(formed["corporateBootGain"],den) == (1 if destination == 1 else 0), formed
                assert Fraction(formed["exchangeGain"]["section351b"],den) == (
                    Fraction(100,3)+(5 if destination == 1 else 0)), formed
                assert Fraction(formed["aggregateStockBasis"],den) == 50-red_price/5, formed
                split_report = dict(acquirer=dict(name="Purchaser",ownReturn=5),
                    transferors=[dict(owner=0,taxpayer=dict(name="Seller",ownReturn=10))],
                    classes=[dict(stockClass=0,valuePerShare=4,venue="neither")],
                    rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
                with_filing = run(mixed_price, relatedAcquisition=dict(priced,jointNoteDistributedAssetLots=trace),
                                  holdings=cap(votes),reporting=split_report)
                split_filing = with_filing.pop("reporting")
                assert with_filing == result, with_filing
                corporate = split_filing["corporationStatement"]
                fd = split_filing["amountDenominator"]
                assert corporate["property"]["recognized"] == dict(marketValue=100*fd,adjustedBasis=40*fd), corporate
                assert corporate["property"]["other"] == dict(
                    marketValue=(50-red_price)*fd,adjustedBasis=(10-red_price/5)*fd), corporate
            double = dict(mixed_price,distributedAssets=[dict(lot=11,value=2,basis=4),dict(lot=12,value=3,basis=1)])
            two = dict(priced,jointNoteDistributedAssetLots=[[11,0],[12,1]])
            two_reported = run(double,relatedAcquisition=two,holdings=cap(votes))
            den = two_reported["amountDenominator"]
            bought = two_reported["stockPurchase"]["posting"]
            assert bought["redemptionPropertyAssets"] == [dict(asset=11,recipientBasis=2*den,recognized311=0)], bought
            assert bought["redemptionPropertyGain311"] == 0, bought
            formed, = two_reported["formation"]["postings"]
            assert formed["corporateBootGain"] == 2*den, formed
            before_control = run(double,relatedAcquisition=dict(two,sellersInAcquirer=control(79,79)),holdings=cap(79))
            den = before_control["amountDenominator"]
            assert before_control["formation"]["status"] == "taxable", before_control
            posted, = before_control["formation"]["postings"]
            assert posted["stockCost"] == 75*den, posted
            companion_lot = next(row for row in posted["assetResults"] if row["lot"] == 1)
            assert companion_lot["recognized"] == 60*den, posted
            foreign = run(mixed_price,relatedAcquisition=dict(priced,jointNoteDistributedAssetLots=[[11,0]]),
                          holdings=cap(votes),foreignParty=True)
            assert foreign["kind"] == "missing" and foreign["code"] == "internationalFacts", foreign
            possible_reorg = run(mixed_price,relatedAcquisition=dict(priced,jointNoteDistributedAssetLots=[[11,0]]),
                                 holdings=cap(votes),reorganizationPlan=True)
            assert possible_reorg["kind"] == "gap" and possible_reorg["code"] == "splitInstallmentNote", possible_reorg
            for trace in ([], [[20,1]], [[11,20]], [[11,0],[11,1]]):
                rejected = run(mixed_price, relatedAcquisition=dict(priced,jointNoteDistributedAssetLots=trace),
                               holdings=cap(votes))
                assert rejected["code"] == "jointNoteDistributedAssetTrace", rejected
            too_much = dict(mixed_price, otherBoot=65, stockValue=65,
                issuedClasses=[dict(stockClass=0,shares=20,value=65)],
                distributedAssets=[dict(lot=11,value=15,basis=4)])
            overpaid = run(too_much, relatedAcquisition=dict(priced,jointNoteDistributedAssetLots=[[11,0]]),
                           holdings=cap(votes))
            assert overpaid["code"] == "jointNoteDistributedAssetTrace", overpaid
            dividend_mixed = dict(mixed_price, issuedClasses=[dict(stockClass=0,shares=80,value=75)],
                purchaseNote=dict(note,lots=[dict(stock_note,sellingCosts=0),issue_note]))
            dividend_terms = dict(known_joint,individualSeller=True,distributionStockBasis=None,
                redemption=dict(facts["redemption"],otherExchangeGround=False))
            for destination in (0,1):
                result = run(dividend_mixed,relatedAcquisition=dict(dividend_terms,
                    jointNoteDistributedAssetLots=[[11,destination]]),holdings=cap(votes))
                den = result["amountDenominator"]
                red = result["stockPurchase"]["posting"]
                formed, = result["formation"]["postings"]
                assert result["formation"]["status"] == "qualified", result
                assert Fraction(red["acquiringDividend"],den) == Fraction(110,3)+(5 if destination == 0 else 0), red
                assert Fraction(red["redemptionNote"]["issueNoteBasis"],den) == 30, red
                assert not any(r["gain"] for r in red["redemptionNote"]["years"]), red
                assert Fraction(red["redemptionPropertyGain311"],den)+Fraction(formed["corporateBootGain"],den) == 1
                # A single documented joint issue places the deemed stock
                # in the significance register and reports each source once.
                issued = dict(dividend_mixed,issuedClasses=[dict(stockClass=0,shares=360,value=75)])
                table = [dict(owner=0,stockClass=0,shares=360,votesPerShare=1),
                         dict(owner=2,stockClass=0,shares=90,votesPerShare=1)]
                deemed_row = dict(owner=0,stockClass=0,shares=200 if destination == 0 else 176,votesPerShare=1)
                split_issue_input = dict(split_report,simultaneous304Issue=deemed_row)
                filed = run(issued,relatedAcquisition=dict(dividend_terms,jointNoteDistributedAssetLots=[[11,destination]]),
                            holdings=table,reporting=split_issue_input)["reporting"]
                fd = filed["amountDenominator"]
                property_report = filed["corporationStatement"]["property"]
                assert property_report["other"] == dict(marketValue=50*fd,adjustedBasis=10*fd), filed
                assert property_report["recognized"] == dict(marketValue=100*fd,adjustedBasis=40*fd), filed

            no_cost = dict(p, issuedClasses=[dict(stockClass=0, shares=80, value=80)],
                           purchaseNote=dict(note, lots=[dict(stock_note, sellingCosts=0), issue_note]))
            dividend = run(no_cost, relatedAcquisition=dict(known_joint, individualSeller=True,
                distributionStockBasis=None, redemption=dict(facts["redemption"], otherExchangeGround=False)),
                holdings=cap(votes))
            red = dividend["stockPurchase"]["posting"]
            den = dividend["amountDenominator"]
            assert [row["gain"] for row in red["redemptionNote"]["years"]] == [0, 0], red
            assert Fraction(red["redemptionNote"]["issueNoteBasis"], den) == 30, red
            assert Fraction(red["beforeRedemptionBasis"], den) == 50, red
            qualified, = dividend["formation"]["postings"]
            assert dividend["formation"]["status"] == "qualified", dividend
            assert Fraction(qualified["aggregateStockBasis"], den) == 50, qualified
            lots = {row["lot"]: row for row in qualified["lots"]}
            assert Fraction(lots[0]["corporateBasis"], den) == 10, lots
            assert Fraction(lots[1]["recognized"], den) == Fraction(100, 3), lots


    # Thirty in cash is allocated by the closing-value schedule and the
    # $20 target note supplies the rest of the $30 corporate dividend.
    # Uniform deemed shares carry 30/110 of the $50 opening stock basis.
    note_tax = dict(debt_stock, principal=20,
                    receipts=[dict(paid,principal=20,interestIncome=3)])
    equip_finance = dict(debt_stock, lot=1, principal=20, method="electedOut",
                        receipts=[dict(paid,principal=20,interestIncome=2)])
    corporate_holder = dict(seller, lots=[dict(stock,value=50,basis=10),
                                           dict(equipment,id=1,value=100,basis=40)],
                            cash=30, otherBoot=40, stockValue=80,
                            issuedClasses=[dict(stockClass=0,shares=80,value=80)],
                            purchaseNote=dict(note,lots=[note_tax,equip_finance]))
    for deduction in (None, 10, 20):
        record = dict(exDividendDate=template["date"],
                      blocks=[dict(id=0,proceeds=30,basis=None,included=30,deduction=deduction)])
        acq = dict(facts,ratableCashExchange=True,individualSeller=False,redemptionSchedule="uniformIssue",
                   corporateDividend=record)
        output = run(corporate_holder, relatedAcquisition=acq, holdings=cap(80))
        assert output["status"] == "stockPurchaseWithFormation", output
        sale_result = output["stockPurchase"]["posting"]
        den = output["amountDenominator"]
        assert Fraction(sale_result["beforeRedemptionBasis"],den) == 50, sale_result
        assert Fraction(sale_result["redemptionNote"]["issueNoteBasis"],den) == 20, sale_result
        row, = sale_result["corporateDividendBlocks"]
        assert Fraction(row["openingBasisBounds"]["lower"],den) == Fraction(150,11), row
        assert row["openingBasisBounds"]["lower"] == row["openingBasisBounds"]["upper"], row
        formation = output["formation"]
        if deduction is None:
            assert formation["status"] == "qualifiedPendingRedemptionBasis", formation
            assert formation["review"]["code"] == "corporateDividendReturn", formation
            assert Fraction(formation["remainingBasisLower"],den) == Fraction(400,11), formation
            assert Fraction(formation["remainingBasisUpper"],den) == 50, formation
            shareholder, = formation["preRedemptionPostings"]
        else:
            assert formation["status"] == "qualified", formation
            shareholder, = formation["postings"]
            assert Fraction(shareholder["aggregateStockBasis"],den) == max(Fraction(400,11),50-deduction)
            assert Fraction(row["extraordinaryGain"],den) == max(0,deduction-Fraction(150,11))
        equipment_result = next(x for x in shareholder["lots"] if x["lot"] == 1)
        assert Fraction(equipment_result["recognized"],den) == 40, equipment_result
        assert Fraction(equipment_result["corporateBasis"],den) == 80, equipment_result

    unclear = run(corporate_holder, relatedAcquisition=dict(acq,redemptionSchedule=None), holdings=cap(80))
    pending = unclear["formation"]
    assert pending["review"]["code"] == "corporateDividendReturn", unclear
    assert Fraction(pending["remainingBasisLower"],unclear["amountDenominator"]) == 20, unclear
    bad_block = dict(record["blocks"][0],basis=51)
    bad_facts = dict(acq,redemptionSchedule=None,corporateDividend=dict(record,blocks=[bad_block]))
    assert run(corporate_holder, relatedAcquisition=bad_facts, holdings=cap(80))["code"] == "jointNoteCorporateBasis"

    # A joint ratable cash schedule puts exactly $20 of $60 on the
    # $50 stock lot. Its traced $30 note supplies the rest. Compare this
    # with settlement documents spelling out the same two prices.
    for subsidiary, exchange_sale, reverse in product((False, True), repeat=3):
        stock_note = dict(debt_stock, principal=30,
                          receipts=[dict(paid, principal=30, interestIncome=3)])
        issue_note = dict(debt_stock, lot=1, principal=20, method="electedOut",
                          receipts=[dict(paid, principal=20, interestIncome=2)])
        owner = dict(seller, lots=[dict(stock, value=50, basis=10),
                                   dict(equipment, id=1, value=100, basis=40)],
                     cash=60, otherBoot=50, stockValue=40,
                     issuedClasses=[dict(stockClass=0, shares=20, value=40)],
                     purchaseNote=dict(note, lots=[stock_note, issue_note]))
        if reverse:
            owner["lots"].reverse()
            owner["purchaseNote"]["lots"].reverse()
        acq = dict(facts, issuerInAcquirer=control(50 if subsidiary else 0, 0),
                   redemption=dict(facts["redemption"], otherExchangeGround=exchange_sale))
        traced = run(owner, relatedAcquisition=dict(acq, ratableCashExchange=True), holdings=cap(80))
        explicit = run(owner, relatedAcquisition=dict(acq, separateNotePrice=50), holdings=cap(80))
        assert traced == explicit and traced["status"] == "stockPurchaseWithFormation", traced
        den = traced["amountDenominator"]
        purchase = traced["stockPurchase"]["posting"]
        assert purchase["priority"]["redemptionProperty"] == 50*den, purchase
        assert [r["gain"] for r in purchase["redemptionNote"]["years"]] == (
            [16*den, 24*den] if exchange_sale else [0, 0]), purchase
        issue, = traced["formation"]["postings"]
        installment, = issue["installment"]
        assert installment["lot"] == 1 and installment["closingGain"] == 60*den, issue

    for votes in (79,80):
        wholly_financed_stock = dict(stock,value=50,basis=10)
        finance = dict(debt_stock,principal=50,receipts=[dict(paid,principal=50,interestIncome=3)])
        residual = dict(debt_stock,lot=1,principal=20,method="electedOut",
                        receipts=[dict(paid,principal=20,interestIncome=2)])
        holder = dict(seller,lots=[wholly_financed_stock,dict(equipment,id=1,value=100,basis=40)],
                      cash=0,otherBoot=70,stockValue=80,
                      issuedClasses=[dict(stockClass=0,shares=20,value=80)],
                      purchaseNote=dict(note,lots=[finance,residual]))
        facts_full = dict(facts,sellersInIssuer=control(49,49),sellersInAcquirer=control(votes,votes),
                          redemption=None)
        x = run(holder,relatedAcquisition=facts_full,holdings=cap(votes))
        explicit = run(holder,relatedAcquisition=dict(facts_full,separateNotePrice=50),holdings=cap(votes))
        assert x == explicit and x["status"] == "stockPurchaseWithFormation", x
        assert x["stockPurchase"]["postings"][0]["installment"][0]["installmentProfit"] == 40
        filed = run(holder,relatedAcquisition=facts_full,holdings=cap(votes),reporting=rep)
        filed_explicit = run(holder,relatedAcquisition=dict(facts_full,separateNotePrice=50),
                             holdings=cap(votes),reporting=rep)
        assert filed == filed_explicit

    # A seller's unsettled loss allowance does not erase the independently
    # priced companion's determined exchange gain.
    p = dict(seller,lots=[dict(stock,value=50,basis=10)],cash=20,otherBoot=30,
        purchaseNote=dict(note,lots=[dict(debt_stock,principal=30,sellingCosts=45,
                                         receipts=[dict(paid,principal=30,interestIncome=3)])]))
    founder = dict(independent,lots=[dict(equipment,id=1,value=100,basis=40)],stockValue=100)
    terms = dict(facts,sellersInIssuer=control(49,49),sellersInAcquirer=control(21,21),redemption=None)
    register = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in ((0,21),(1,79))]
    answer = run(p,parties=[p,founder],holdings=register,relatedAcquisition=terms)
    assert answer["stockPurchase"]["code"] == "allowableLoss", answer
    assert answer["formation"]["postings"][0]["assetResults"][0]["recognized"] == 60, answer

    for ep in (0,50000):
        res = run(seller,relatedAcquisition=dict(facts,acquiringAvailableEP=ep,issuingAvailableEP=0),
                  reporting=rep)["reporting"]
        assert res["deemedContribution"]["corporationStatement"]["property"]["other"] == dict(marketValue=50000,adjustedBasis=10000)
    q = run(seller,relatedAcquisition=dict(sub,redemptionSchedule="uniformIssue",acquiringAvailableEP=3000,
            issuingAvailableEP=0,subsidiaryStockAcquisitionCosts=200))["posting"]
    assert (q["acquiredLotBasis"],q["remainingParentBasis"],q["returnedBasis"],q["gainAboveBasis"]) == (50200,7000,10000,37000)
    assert q["redemptionNote"]["issueNoteBasis"] == 30000
    exchange = dict(facts["redemption"],otherExchangeGround=True)
    for family_route, as_sale, method in product((False,True),(False,True),("eligible","mandatoryCurrent")):
        subfacts = dict(facts,issuerInAcquirer=control(50 if family_route else 0,0),
                        redemption=exchange if as_sale else facts["redemption"])
        s = dict(seller,purchaseNote=dict(note,lots=[dict(debt_stock,method=method)]))
        out = run(s,relatedAcquisition=subfacts)
        p = out["posting"]
        n = p["redemptionNote"]
        assert p["priority"]["redemptionProperty"] == 50000
        assert p["redeemedCorporation"] == (4 if family_route else 5)
        assert [y["interestIncome"] for y in n["years"]] == [0,1500]
        if as_sale:
            assert p["sellerRealizedGain"] == 40000 and p["acquiringDividend"] is None
            assert [y["gain"] for y in n["years"]] == ([16000,24000] if method=="eligible" else [40000,0])
        else:
            assert (p["acquiringDividend"],p["issuingDividend"],n["issueNoteBasis"]) == (35000,15000,30000)
            assert [y["gain"] for y in n["years"]] == [0,0]
            assert n["years"][-1]["remainingNoteBasis"] == 0
            if not family_route:
                assert p["acquiredLotBasis"] == 10000
                assert p["sellerBasisAddedToAcquirerStock"] is None
                assert p["directDeemedBasisBounds"] == dict(lower=0,upper=10000)
    unknown = dict(facts,redemption=dict(facts["redemption"],otherExchangeGround=None))
    p = run(seller,relatedAcquisition=unknown)["posting"]
    assert p["exchangeTreatment"] is None and p["redemptionNote"] is None
    unfinanced = dict(debt_stock,lot=1,principal=0,receipts=[])
    financed = dict(both,cash=40000,otherBoot=30000,purchaseNote=dict(note,lots=[debt_stock,unfinanced]))
    for control_percent in [79,80]:
        out = run(financed,relatedAcquisition=dict(facts,separateNotePrice=50000),holdings=cap(control_percent))
        purchase = out["stockPurchase"]["posting"]
        assert purchase["priority"]["redemptionProperty"] == 50000
        assert purchase["redemptionNote"]["issueNoteBasis"] == 30000
        rest, = out["formation"]["postings"]
        if control_percent == 80:
            assert [(l["recognized"],l["corporateBasis"]) for l in rest["lots"]] == [(20000,60000)]
        else:
            assert rest["assetResults"] == [dict(lot=1,recognized=60000,corporateBasis=100000)]
        assert rest["installment"] == []
    assert run(financed,relatedAcquisition=dict(tagged,separateNotePrice=50000))["code"] == "financedStockTerms"

    # An expressly priced stock purchase removes only its own residual class.
    # The equipment carries the business liability on the independent sale.
    expense = dict(id=7,price=20000,expense=20000,previouslyDeducted=0,sellerPrice="closing",
                   sellerMethod={"accrual":{"allEvents":{"dated":{"date":template["date"]}},"performance":"afterReport"}},
                   buyerMethod="cashPayment",payment="afterReport",expresslyAssumed=True,businessExpense=True)
    schedule = dict(throughDate=20251231,tradeOrBusiness=True,avoidanceDetermination=False,
                    allocation={"residual":{"classes":[[0,2],[1,5]]}},obligations=[expense])
    expense_sale = dict(both,cash=50000,deductibleDebt=20000,expenseSchedule=schedule)
    combined = run(expense_sale,holdings=cap(79),relatedAcquisition=tagged)
    redeemed = combined["stockPurchase"]["posting"]
    assert (redeemed["acquiringDividend"],redeemed["issuingDividend"]) == (35000,15000)
    remaining, = combined["formation"]["postings"]
    assert remaining["assetResults"] == [dict(lot=1,recognized=60000,corporateBasis=80000)]
    assert [a["lot"] for a in remaining["expenseAssets"]] == [1]
    # Only the separately priced equipment carries the contingent purchase right.
    e = dict(lot=1,rightValue=60000,qualifyingDebt=0,sellingCosts=0,recapture=0,
             terms={"maximum":{"grossPrice":160000}},years=[dict(year=2025,principal=0,interest=0)],
             ended=False,buyerRightCost=55000)
    financed = dict(both,stockValue=20000,cash=70000,otherBoot=60000,earnouts=[e])
    out = run(financed,holdings=cap(79),relatedAcquisition=tagged)
    redemption_leg = out["stockPurchase"]["posting"]
    assert (redemption_leg["acquiringDividend"],redemption_leg["issuingDividend"]) == (35000,15000)
    p, = out["formation"]["postings"]
    assert p["assetResults"] == [dict(lot=1,recognized=30000,corporateBasis=95000)]
    # Notice 2012-15 §4.03. The $100 §304 dividend and the $50 §367
    # stock gain are separate. A GRA must survive the deemed redemption.
    ft = dict(stock,value=100,basis=50)
    us = dict(sale,lots=[ft],cash=100)
    ownership = control(100,100)
    acquisition = dict(facts,sellersInIssuer=ownership,sellersInAcquirer=ownership,
                       acquiringAvailableEP=200,issuingAvailableEP=20,
                       individualSeller=True,distributionStockBasis=0)
    for initial,continuing,untaxed in product((False,True),(False,True),(0,49,50,51)):
        terms = dict(investorAfter=ownership,effectiveFiveYearAgreement=initial)
        row = dict(lot=0,subjectBefore=True,subjectAfter=False,rule={"stock":{"facts":terms}})
        inter = dict(foreignAcquirer=True,additionalRegime=False,
                     owners=[dict(owner=0,usPerson=True,outsideLossException=False,lots=[row])],
                     notice304=dict(neitherTaxedNorCfcEP=untaxed,earnings1248=10,
                                    agreementCoversRedemption=continuing))
        q = run(us,foreignParty=True,international=inter,relatedAcquisition=acquisition)
        p = q["posting"]
        special = p["international"]
        authority_review = special["independentAuthorityReview"]
        assert (authority_review["kind"],authority_review["code"],authority_review["authority"]) == (
            "gap","foreignExchange","§367, §362(e)"), authority_review
        assert "§1.304-7(d), Example 2" in authority_review["message"] and "direct shareholder" in authority_review["message"], authority_review
        gain = 0 if initial and continuing else 50
        assert (special["gain367a"],special["gainTreatedAsDividend1248"],special["deferredUnderAgreement"]) == (gain,min(gain,10),50-gain)
        assert p["acquiredLotBasis"] == 50+gain
        assert p["sellerBasisAddedToAcquirerStock"] == max(0,50+gain-(80 if untaxed>50 else 0))
        assert (special["acquirerPoolExcluded"],p["acquiringDividend"],p["issuingDividend"]) == (
            untaxed>50,0 if untaxed>50 else 100,20 if untaxed>50 else 0)
    # The foreign §304 references are required even when the price is
    # unseparated or the Notice 2012-15 findings have not been supplied.
    for notice in (None, inter["notice304"]):
        international = dict(inter,notice304=notice)
        for related, owners, code in (
            (dict(acquisition,owner=77),inter["owners"],"relatedSeller"),
            (dict(acquisition,lot=77),inter["owners"],"relatedStockLot"),
            (acquisition,[dict(inter["owners"][0],owner=77)],"internationalOwners"),
            (acquisition,[dict(inter["owners"][0],lots=[])],"internationalProperty"),
        ):
            rejected = run(us,foreignParty=True,international=dict(international,owners=owners),
                           relatedAcquisition=related)
            assert (rejected["kind"],rejected["code"]) == ("invalid",code), rejected
    unmatched = run(us,foreignParty=True,international=dict(inter,notice304=None,
                    owners=[dict(inter["owners"][0],owner=77)]))
    assert (unmatched["kind"],unmatched["code"]) == ("invalid","internationalOwners"), unmatched

    def check_separately_priced_foreign_issue():
        # A complete cash price for stock leaves the equipment entirely in
        # the separately documented actual stock issue of the same transferee.
        equipment = dict(original["lots"][0],id=1,value=100,basis=40,
                         exposure={"operating":{"identity":1}})
        separate = dict(acquisition,separateCashPrice=100)
        sources = dict(neitherTaxedNorCfcEP=0,earnings1248=10)
        for same_owner, us_founder, sale_subject in (
                (True,True,True),(False,True,True),(False,False,True),(False,False,False),(False,False,None)):
            for owned, notice_state in product((79,80),("missing","unknownGRA","noGRA","covered")):
                buyer = 0 if same_owner else 1
                founder = dict(original,id=buyer,cash=0,stockValue=100,lots=[equipment],
                               issuedClasses=[dict(stockClass=0,shares=owned,value=100)])
                parties = [dict(founder,cash=100,lots=[ft,equipment])] if same_owner else [us,founder]
                stock_owner = control(owned if same_owner else 100-owned,owned if same_owner else 100-owned)
                stock_rule = dict(lot=0,subjectBefore=True,subjectAfter=False,
                    rule={"stock":{"facts":dict(investorAfter=stock_owner,effectiveFiveYearAgreement=True)}})
                operating_rule = dict(lot=1,subjectBefore=bool(sale_subject),subjectAfter=bool(sale_subject),
                    rule="tangible" if us_founder else "noOutboundTransfer",actualSaleSubject=sale_subject)
                foreign = dict(foreignAcquirer=True,additionalRegime=False,owners=[
                    dict(owner=0,usPerson=True,outsideLossException=False,
                         lots=[stock_rule,operating_rule] if same_owner else [stock_rule])])
                if not same_owner:
                    foreign["owners"].append(dict(owner=buyer,usPerson=us_founder,
                        outsideLossException=False,lots=[operating_rule]))
                if notice_state != "missing":
                    foreign["notice304"] = dict(sources)
                    if notice_state != "unknownGRA":
                        foreign["notice304"]["agreementCoversRedemption"] = notice_state == "covered"
                table = [dict(owner=buyer,stockClass=0,shares=owned,votesPerShare=1),
                         dict(owner=9 if same_owner else 0,stockClass=0,shares=100-owned,votesPerShare=1)]
                # In the different-owner case the founder is a wholly owned
                # corporation of the seller. §304 attribution and the actual
                # §351 stock register therefore answer different questions.
                retained_target = owned if same_owner else 100
                redemption = dict(separate["redemption"],votesBefore=fraction(100),commonBefore=fraction(100),
                                  votesAfter=fraction(retained_target),commonAfter=fraction(retained_target))
                terms = dict(separate,sellersInAcquirer=stock_owner if same_owner else ownership,redemption=redemption)
                if owned == 79:
                    parties.reverse()
                    foreign["owners"].reverse()
                    table.reverse()
                transaction = dict(template,parties=parties,holdings=table,relatedAcquisition=terms,
                                   foreignParty=True,international=foreign)
                outcome = cli_json([executable,"--v1"],input=json.dumps(transaction),text=True)
                assert outcome["status"] == "stockPurchaseWithFormation", outcome
                sale_leg = outcome["stockPurchase"]
                if notice_state in ("missing","unknownGRA"):
                    assert sale_leg["code"] == ("foreign304Notice" if notice_state=="missing"
                                                else "foreign304AgreementCoverage"), sale_leg
                else:
                    stock_post = sale_leg["posting"]
                    taxable = 0 if notice_state == "covered" else 50
                    assert stock_post["acquiringDividend"] == 100 and stock_post["issuingDividend"] == 0, stock_post
                    assert stock_post["international"]["gain367a"] == taxable, stock_post
                    assert stock_post["acquiredLotBasis"] == 50+taxable, stock_post
                actual = outcome["formation"]
                assert actual["status"] == ("qualified" if owned==80 else "taxable"), actual
                posting, = actual["postings"]
                assert posting["owner"] == buyer, posting
                audit = posting["section351Trace"]
                assert audit["propertyLots"] == [1] and audit["control"]["countedOwners"] == [buyer], audit
                assert audit["control"]["passes"] == (owned==80), audit
                if owned == 80:
                    assert posting["lots"][0]["recognized"] == (60 if us_founder else 0), posting
                else:
                    row, = posting["internationalSales"]
                    assert row["gainBeforeJurisdiction"] == 60, row
                    assert row["taxableUSGain"] == (60 if sale_subject else 0 if sale_subject is False else None), row

                if same_owner and owned == 80 and notice_state == "covered":
                    # A single taxpayer supplies $50 gain in deferred stock and
                    # $40 operating loss. Separate loss-duplication settlement
                    # can differ from the $190/$200 aggregate basis test.
                    lossy_equipment = dict(equipment,basis=140)
                    joint_owner = dict(transaction,parties=[dict(parties[0],lots=[ft,lossy_equipment])])
                    out = cli_json([executable,"--v1"],input=json.dumps(joint_owner),text=True)
                    assert (out["kind"],out["code"]) == ("gap","foreignExchange"), out

        # Reg. §1.362-3(f), Examples 2 and 3. $175 stock basis and
        # $40 operating basis against $200 combined FMV reset both
        # importation properties if they share one §362 transaction.
        # Separately settling the operating owner would retain $40.
        taxable_later = dict(foreign,owners=[
            dict(foreign["owners"][0],lots=[dict(stock_rule,subjectBefore=False,subjectAfter=True)]),
            dict(foreign["owners"][1],lots=[dict(operating_rule,subjectBefore=False,subjectAfter=True)])])
        joint_imports = dict(transaction,parties=[dict(us,lots=[dict(ft,basis=175)]),founder],
                             international=taxable_later)
        outcome = cli_json([executable,"--v1"],input=json.dumps(joint_imports),text=True)
        assert (outcome["kind"],outcome["code"]) == ("gap","foreignExchange"), outcome

        # This post-closing roster does not establish how shared consideration
        # should be assigned without the separate-price finding.
        unpriced = dict(transaction,relatedAcquisition=dict(terms,separateCashPrice=None))
        outcome = cli_json([executable,"--v1"],input=json.dumps(unpriced),text=True)
        assert (outcome["status"],outcome["code"]) == ("review","foreignExchange"), outcome

        # An omitted notice cannot convert an identified issuer contradiction
        # into a merely missing legal determination.
        no_notice = dict(foreign)
        del no_notice["notice304"]
        contradictory = dict(transaction,international=no_notice,relatedAcquisition=dict(terms,issuer=7))
        outcome = cli_json([executable,"--v1"],input=json.dumps(contradictory),text=True)
        assert (outcome["kind"],outcome["code"]) == ("invalid","relatedIssuer"), outcome

        # Missing references are malformed records even when the entire notice
        # is absent. That notice cannot establish any of these identities.
        malformed = (
            (dict(transaction,relatedAcquisition=dict(terms,owner=12)), "relatedSeller"),
            (dict(transaction,relatedAcquisition=dict(terms,lot=12)), "relatedStockLot"),
            (dict(transaction,international=dict(no_notice,owners=no_notice["owners"][1:])), "internationalOwners"),
            (dict(transaction,international=dict(no_notice,owners=[
                dict(no_notice["owners"][0],lots=[]),*no_notice["owners"][1:]])), "internationalProperty"),
        )
        for bad, code in malformed:
            no_finding = dict(bad["international"])
            no_finding.pop("notice304",None)
            outcome = cli_json([executable,"--v1"],input=json.dumps(dict(bad,international=no_finding)),text=True)
            assert (outcome["kind"],outcome["code"]) == ("invalid",code), outcome

    check_separately_priced_foreign_issue()

    # Reg. §1.304-4(c), examples 1 and 2. Use separately documented
    # eligible pools and zero untaxed non-CFC amounts for the foreign limits.
    # Only the amount and source of the dividend are substituted.
    direct = dict(acquisition,acquiringAvailableEP=0,issuingAvailableEP=100)
    assert run(us, foreignParty=True, international=inter)["code"] == "orphanForeignRedemption"
    treaty_case = dict(inter,notice304=dict(inter["notice304"],neitherTaxedNorCfcEP=0))
    def candidate(i,ep,**extra):
        fields = dict(corporation=i,control=ownership,foreignCorporation=True,connectedStep=True,
                      principalAvoidancePurpose=True,availableEP=ep)
        return dict(fields,**extra)
    first_receipts = []
    second_receipts = []
    for purpose in (False,True,None):
        acquiring = candidate(6,200,neitherTaxedNorCfcEP=0,principalAvoidancePurpose=purpose)
        p = run(us,foreignParty=True,international=treaty_case,
                relatedAcquisition=dict(direct,potentialAcquiringSource=acquiring))["posting"]
        assert p["redeemedCorporation"]==5 and p["excessOverEP"]==0
        seen = {(r["acquiringSource"],r["issuingSource"],r["acquiringDividend"],r["issuingDividend"])
                for r in p["dividendSources"]}
        actual,substituted = (5,4,0,100),(6,4,100,0)
        assert seen==({actual,substituted} if purpose is None else {substituted if purpose else actual})
        if purpose is not None:
            first_receipts.append(p["acquiringDividend"])
        else:
            assert p["acquiringDividend"] is None and p["gainAboveBasis"]==0
        target = dict(us,lots=[dict(ft,basis=100)])
        issuing = candidate(7,150,principalAvoidancePurpose=purpose)
        p = run(target,foreignParty=True,international=treaty_case,relatedAcquisition=dict(
            direct,issuingAvailableEP=0,potentialIssuingSource=issuing))["posting"]
        expected = (None,None) if purpose is None else ((100,0) if purpose else (0,100))
        assert (p["issuingDividend"],p["excessOverEP"]) == expected
        assert p["redeemedCorporation"]==5 and p["international"]["gain367a"]==0
        assert [r["issuingSource"] for r in p["dividendSources"]] == ([4,7] if purpose is None else [7 if purpose else 4])
        if purpose is not None:
            second_receipts.append(p["issuingDividend"])
    observed_input_pairs["deemedAcquiringDividendSource"] = first_receipts
    observed_input_pairs["deemedIssuingDividendSource"] = second_receipts
    for stake,nexus,untaxed in product((49,50),(False,True),(50,51,None)):
        candidate_a = candidate(6,200,control=control(stake,0),connectedStep=nexus,neitherTaxedNorCfcEP=untaxed)
        p = run(us,foreignParty=True,international=treaty_case,relatedAcquisition=dict(
            direct,potentialAcquiringSource=candidate_a))["posting"]
        substitution = stake==50 and nexus
        expected = 0 if not substitution or untaxed==51 else (None if untaxed is None else 100)
        assert p["acquiringDividend"]==expected and p["excessOverEP"]==0
        assert p["international"]["gain367a"]==0
        assert {r["acquiringSource"] for r in p["dividendSources"]} == ({6} if substitution else {5})
    # Unknown purpose can still leave every dollar determined when both
    # possible acquiring pools suffice. A §302 exchange has no §301 dividend.
    domestic = candidate(6,60000,foreignCorporation=False,principalAvoidancePurpose=None)
    p = run(sale,relatedAcquisition=dict(facts,acquiringAvailableEP=50000,potentialAcquiringSource=domestic))["posting"]
    assert (p["acquiringDividend"],p["issuingDividend"],p["excessOverEP"])==(50000,0,0)
    assert {r["acquiringSource"] for r in p["dividendSources"]}=={5,6}
    p = run(sale,relatedAcquisition=dict(facts,potentialAcquiringSource=domestic,
            redemption=dict(facts["redemption"],otherExchangeGround=True)))["posting"]
    assert p["dividendSources"] is None and p["acquiringDividend"] is None and p["sellerRealizedGain"]==40000
    acq = dict(domestic,availableEP=12000)
    iss = dict(domestic,corporation=7,availableEP=9000)
    p = run(sale,relatedAcquisition=dict(facts,potentialAcquiringSource=acq,potentialIssuingSource=iss))["posting"]
    amounts = {(r["acquiringSource"],r["issuingSource"]):(r["acquiringDividend"],r["issuingDividend"],r["excess"])
               for r in p["dividendSources"]}
    assert amounts == {(5,4):(35000,15000,0),(6,4):(12000,15000,23000),
                       (5,7):(35000,9000,6000),(6,7):(12000,9000,29000)}
    assert p["excessOverEP"] is None
    for field,trace,pool in (("potentialAcquiringSource",dict(acq,corporation=4),15000),
                             ("potentialIssuingSource",dict(iss,corporation=5),35000)):
        overlap = dict(facts,**{field:trace})
        limited = run(sale,relatedAcquisition=overlap)
        assert limited["status"] == "pendingPurchaseDateControl", limited
        assert limited["cashPrice"] == 50000 and limited["exchangeTreatment"] is False, limited
        assert (limited["recordedRoute"],limited["candidateRoute"]) == ("brotherSister","subsidiary"), limited
        assert limited["review"]["kind"] == "missing" and limited["review"]["code"] == "purchaseDateControlConflict", limited
        assert "posting" not in limited and limited["sellerRealizedGain"] is None, limited
        assert limited["commonDividend"] is None, limited
        limited_filing = run(sale,relatedAcquisition=overlap,reporting=rep)["reporting"]
        assert limited_filing["kind"] == "missing" and limited_filing["code"] == "purchaseDateControlConflict", limited_filing
        ledger = dict(corporation=trace["corporation"],recordReference="Same corporation: acquisition-date eligible earnings and profits ledger")
        rejected = run(sale,relatedAcquisition=dict(overlap,sharedDividendAccount=ledger))
        assert rejected["code"] == "sharedDividendAccountFacts" and rejected["kind"] == "invalid", rejected
        matched = dict(trace,availableEP=pool,principalAvoidancePurpose=True)
        verified = dict(facts,issuerInAcquirer=control(100,100),sharedDividendAccount=ledger,**{field:matched})
        settled = run(sale,relatedAcquisition=verified)["posting"]
        assert settled["priority"]["redemptionProperty"] == 50000 and settled["exchangeTreatment"] is False, settled
        assert settled["acquiringDividend"] == pool and settled["issuingDividend"] == 0, settled
        assert settled["excessOverEP"] == 50000-pool and "dividendSourceReview" not in settled, settled
        source, = settled["dividendSources"]
        assert source["acquiringSource"] == source["issuingSource"] == trace["corporation"], source
        unverified = dict(verified,sharedDividendAccount=None)
        unresolved_account = run(sale,relatedAcquisition=unverified)["posting"]
        assert unresolved_account["dividendSourceReview"]["code"] == "sharedDividendAccountRecords", unresolved_account
        for negative in (dict(connectedStep=False),dict(principalAvoidancePurpose=False)):
            separated = dict(verified,**{field:dict(matched,**negative)})
            ordinary_pools = run(sale,relatedAcquisition=separated)["posting"]
            assert "dividendSourceReview" not in ordinary_pools, ordinary_pools
            assert (ordinary_pools["acquiringDividend"],ordinary_pools["issuingDividend"],
                    ordinary_pools["excessOverEP"]) == (35000,15000,0), ordinary_pools
        ambiguous = dict(verified,**{field:dict(matched,principalAvoidancePurpose=None)})
        outcome = run(sale,relatedAcquisition=ambiguous)["posting"]
        assert outcome["dividendSourceReview"]["code"] == "sharedDividendAccountPurpose", outcome
        amounts = {(p["acquiringDividend"],p["issuingDividend"],p["excess"]) for p in outcome["dividendSources"]}
        assert amounts == {(35000,15000,0),(pool,0,50000-pool)}, outcome
        same_ep_wrong_time = dict(verified,issuerInAcquirer=control(0,0))
        assert run(sale,relatedAcquisition=same_ep_wrong_time)["code"] == "sharedDividendAccountFacts"
        dated = dict(trace,controlMeasuredOn=template["date"])
        for proven_negative in (dict(connectedStep=False),dict(principalAvoidancePurpose=False)):
            contradicted = dict(facts,**{field:dict(dated,**proven_negative)})
            cash_post = run(sale,relatedAcquisition=contradicted)
            assert cash_post["cashPrice"] == 50000 and cash_post["exchangeTreatment"] is False, cash_post
            assert cash_post["review"]["code"] == "purchaseDateControlConflict" and "posting" not in cash_post, cash_post
            dividend = cash_post["commonDividend"]
            assert (dividend["acquiringSource"],dividend["issuingSource"]) == (5,4), dividend
            assert (dividend["acquiringDividend"],dividend["issuingDividend"],dividend["excess"]) == (35000,15000,0), dividend
        historical = dict(facts,**{field:dict(trace,controlMeasuredOn=20240101,principalAvoidancePurpose=True)})
        current = run(sale,relatedAcquisition=historical)["posting"]
        assert (current["acquiringDividend"],current["issuingDividend"],current["excessOverEP"]) == (35000,15000,0), current
        assert "dividendSourceReview" not in current and current["acquiredLotBasis"] == 10000, current
        false_reference = dict(verified,sharedDividendAccount=dict(ledger,recordReference=" "))
        assert run(sale,relatedAcquisition=false_reference)["code"] == "sharedDividendAccountFacts"
        exact_sale = dict(facts,redemption=dict(facts["redemption"],otherExchangeGround=True),**{field:dated})
        sale_entry = run(sale,relatedAcquisition=exact_sale)
        assert sale_entry["exchangeTreatment"] is True and sale_entry["sellerRealizedGain"] == 40000, sale_entry
        assert "posting" not in sale_entry, sale_entry
        independent = dict(exact_sale,sellersInIssuer=control(49,49),sellersInAcquirer=control(49,49))
        for ground in (True,False,None):
            redemption = dict(facts["redemption"],otherExchangeGround=ground)
            for negative in (dict(connectedStep=False),dict(principalAvoidancePurpose=False)):
                disputed = dict(independent,redemption=redemption,**{field:dict(dated,**negative)})
                pending = run(sale,relatedAcquisition=disputed)
                assert pending["status"] == "pendingPurchaseDateControl", pending
                assert pending["review"]["code"] == "purchaseDateControlConflict", pending
                assert (pending["recordedRoute"],pending["candidateRoute"]) == ("ordinary","subsidiary"), pending
                assert pending["cashPrice"] == 50000 and "posting" not in pending, pending
                assert pending["commonDividend"] is None, pending
                assert pending["exchangeTreatment"] == (True if ground is True else None), pending
                assert pending["sellerRealizedGain"] == (40000 if ground is True else None), pending

                zero_control = dict(disputed,**{field:dict(dated,control=control(0,0),**negative)})
                zero_post = run(sale,relatedAcquisition=zero_control)
                assert zero_post["status"] == "taxable", zero_post
                ordinary_lot, = zero_post["postings"][0]["assetResults"]
                assert ordinary_lot["recognized"] == 40000 and ordinary_lot["corporateBasis"] == 50000, zero_post

                full_control = dict(disputed,issuerInAcquirer=control(100,100))
                subsidiary = run(sale,relatedAcquisition=full_control)["posting"]
                assert subsidiary["priority"]["redemptionProperty"] == 50000, subsidiary
                assert subsidiary["redeemedCorporation"] == 4 and subsidiary["exchangeTreatment"] == ground, subsidiary
                assert subsidiary["sellerRealizedGain"] == (40000 if ground is True else None), subsidiary
    bad = dict(facts,potentialAcquiringSource=dict(domestic,corporation=5))
    assert run(sale,relatedAcquisition=bad)["code"]=="dividendSourceTrace"
    for key,bad,code in [("neitherTaxedNorCfcEP",101,"foreignDividendMeasure")]:
        invalid = dict(inter,notice304=dict(inter["notice304"],**{key:bad}))
        assert run(us,international=invalid,relatedAcquisition=acquisition)["code"] == code
    assert run(us,international=inter,relatedAcquisition=dict(acquisition,acquiringAvailableEP=None))["code"] == "foreignAcquirerEP"
    # The purchaser's note pays for the equipment alone. The cash purchase of
    # issuer stock keeps its §304 priority, price and dividend.
    clear = dict(lot=0,principal=0,qualifyingDebt=0,otherDebt=0,sellingCosts=0,recapture=0,
                 method="eligible",receipts=[])
    financed = dict(clear,lot=1,principal=40000,qualifyingDebt=20000)
    notes = dict(due=20270630,useProposed351=False,lots=[clear,financed])
    combined = run(dict(expense_sale,stockValue=40000,otherBoot=40000,purchaseNote=notes),
                   holdings=cap(79),relatedAcquisition=tagged)
    assert combined["stockPurchase"]["posting"]["acquiringDividend"] == 35000
    p, = combined["formation"]["postings"]
    assert p["assetResults"] == [dict(lot=1,recognized=30000,corporateBasis=80000)]
    assert [row["lot"] for row in p["installment"]] == [1]
    for n, debt, traced in product((79,80), (0,20000), (False,True)):
        joint = dict(both, stockValue=150000-debt, cash=0, debt=debt, debtAllocation=[[0,debt],[1,0]])
        facts_joint = dict(facts, debts=[dict(amount=debt, incurredToAcquireStock=traced,
                               priorSellerStockAttributedExceptOptions=False, priorSellerTerminatedInBoth=False)] if debt else [])
        out = run(joint, holdings=cap(n), relatedAcquisition=facts_joint)
        if debt and (n == 79 or not traced):
            assert out["status"] == "stockPurchaseWithFormation"
            posting = out["stockPurchase"]["posting"]
            assert (posting["priority"]["redemptionProperty"], posting["acquiringDividend"]) == (debt,debt)
            assert out["formation"]["code"] == "combinedRelatedAcquisition"
        elif n == 79:
            assert [l["recognized"] for l in out["postings"][0]["assetResults"]] == [40000,60000]
        else:
            assert out["postings"][0]["aggregateStockBasis"] == 50000-debt
    for n, status in [(79, "taxable"), (80, "qualified")]:
        for route, pct in [("relatedRedemption", 50), ("taxable", 49)]:
            out = run(both, holdings=cap(n), relatedAcquisition=dict(tagged, sellersInIssuer=control(pct,pct)))
            assert out["status"] == "stockPurchaseWithFormation", out
            purchase, other = out["stockPurchase"], out["formation"]
            assert purchase["status"] == route and other["status"] == status
            if route == "taxable":
                assert purchase["postings"][0]["assetResults"] == [dict(lot=0, recognized=40000, corporateBasis=50000)]
            else:
                assert purchase["posting"] == line
            posting, = other["postings"]
            if status == "qualified":
                lot, = posting["lots"]
                assert (lot["lot"], lot["recognized"], lot["corporateBasis"], posting["aggregateStockBasis"]) == (1,20000,60000,40000)
            else:
                assert posting["assetResults"] == [dict(lot=1, recognized=60000, corporateBasis=100000)]
    assert run(both, relatedAcquisition=dict(tagged, separateCashPrice=50001))["code"] == "separateStockPrice"
    assert run(both, relatedAcquisition=facts)["code"] == "combinedRelatedAcquisition"
    # One undivided cash-and-shares price. Only the stock lot's cash enters §304.
    # Vary gain on equipment independently of redemption and E&P on the related shares.
    ratable = dict(facts, ratableCashExchange=True, individualSeller=True,
                   sellersInIssuer=control(100,100),sellersInAcquirer=control(80,80),
                   redemption=dict(facts["redemption"], votesBefore=fraction(100), votesAfter=fraction(80),
                                   commonBefore=fraction(100),commonAfter=fraction(80)))
    for cash, equip_basis, reverse in product((30000, 70000), (40000, 95000), (False,True)):
        lots = [stock,dict(equipment,basis=equip_basis)]
        party = dict(both,lots=lots[::-1] if reverse else lots,cash=cash,stockValue=150000-cash,
                     issuedClasses=[dict(stockClass=0,shares=80,value=150000-cash)])
        out = run(party,holdings=cap(80),relatedAcquisition=ratable)
        unit = out["amountDenominator"]
        dividend = Fraction(cash,3)
        operating_gain = min(100000-equip_basis, cash-dividend)
        p = out["stockPurchase"]["posting"]
        assert (p["acquiringDividend"],p["issuingDividend"],p["returnedBasis"]) == (dividend*unit,0,0)
        entry, = out["formation"]["postings"]
        by_id = {l["lot"]: l for l in entry["lots"]}
        assert (by_id[0]["recognized"],by_id[0]["corporateBasis"]) == (0,10000*unit)
        assert (by_id[1]["recognized"],by_id[1]["corporateBasis"]) == (operating_gain*unit,(equip_basis+operating_gain)*unit)
        stock_basis = (10000+equip_basis+operating_gain-(cash-dividend))*unit
        assert entry["aggregateStockBasis"] == stock_basis
        assert entry["stockClasses"] == [dict(stockClass=0,shares=80,basis=stock_basis)]
    # A single documented issue precedes the §301 redemption. The other
    # founder's 8 physical shares meet 5% of 160, but fall below 5% of 170.
    issued = dict(owner=0,stockClass=0,shares=10,votesPerShare=1)
    issuer_px = dict(both,cash=30000,stockValue=120000,issuedClasses=[dict(stockClass=0,shares=120,value=120000)])
    # Another founder owns the nonvoting class. The seller's entire direct
    # holding is still the one common issue used for the redemption calculation.
    for preferred, ep, reverse in product((False,True),(0,10000,None),(False,True)):
        entrant = dict(original,id=1,lots=[dict(equipment,id=2,value=25000,basis=15000)],cash=0,
                       stockValue=0 if preferred else 25000,nonqualifiedPreferred=25000 if preferred else 0)
        table = [dict(owner=0,stockClass=0,shares=120,votesPerShare=1),
                 dict(owner=2,stockClass=0,shares=30,votesPerShare=1),
                 dict(owner=1,stockClass=1,shares=25,votesPerShare=0)]
        ps = [issuer_px,entrant]
        output = run(issuer_px,parties=ps[::-1] if reverse else ps,holdings=table[::-1] if reverse else table,
                     relatedAcquisition=dict(ratable,acquiringAvailableEP=ep,issuingAvailableEP=0,
                                             sellersInAcquirer=dict(votes=dict(owned=120,outstanding=150),
                                                                    value=dict(owned=120,outstanding=175)),
                                             redemptionSchedule="uniformIssue" if ep==0 else None))
        leg = output["formation"]
        purchase = output["stockPurchase"]["posting"]
        u = output["amountDenominator"]
        assert purchase["priority"]["redemptionProperty"] == 10000*u
        if ep is None:
            assert leg["status"] == "qualifiedPendingRedemptionBasis"
            qs = leg["preRedemptionPostings"]
            assert (leg["remainingBasisLower"],leg["remainingBasisUpper"]) == (40000*u,50000*u)
        else:
            assert leg["status"] == ("mixed" if preferred else "qualified"),leg
            qs = leg["qualifiedPostings" if preferred else "postings"]
        seller = next(q for q in qs if q["owner"]==0)
        remaining = 50000 if ep!=0 else 50000-Fraction(50000,13)
        assert seller["aggregateStockBasis"] == remaining*u
        if preferred:
            assert leg["taxablePostings"][0]["assetResults"] == [dict(lot=2,recognized=10000*u,corporateBasis=25000*u)]
        else:
            assert next(q for q in qs if q["owner"]==1)["aggregateStockBasis"] == 15000*u
    def joint_statement(n, historic, ep, schedule, **report_changes):
        entrant = dict(original,id=1,cash=0,lots=[dict(equipment,id=2,value=n*1000,basis=1500)],stockValue=n*1000)
        table = [dict(owner=i,stockClass=0,shares=v,votesPerShare=1) for i,v in enumerate((120,n,40-n))]
        filing = dict(report,grandfatheredAgreement=historic,simultaneous304Issue=issued,
                      classes=[dict(stockClass=0,valuePerShare=1000,venue="registeredExchange")],
                      transferors=[*report["transferors"],dict(owner=1,taxpayer=dict(name="Entrant",ownReturn=3))])
        filing.update(report_changes)
        return run(issuer_px,parties=[issuer_px,entrant],holdings=table,reporting=filing,
                   relatedAcquisition=dict(ratable,acquiringAvailableEP=ep,issuingAvailableEP=0,redemptionSchedule=schedule))
    for n,historical,ep,schedule in product((8,9),(True,False),(None,0,10000),(None,"uniformIssue")):
        answer = joint_statement(n,historical,ep,schedule)
        filing = answer["reporting"]
        assert filing["deemedContribution"] is None and filing["deemedReview"] is None and filing["actualReview"] is None
        assert filing["amountDenominator"] == 1
        assert [s["subject"]["name"] for s in filing["transferorStatements"]] == (["Seller","Entrant"] if n==9 else ["Seller"])
        corporate = filing["corporationStatement"]
        if historical:
            assert corporate["grandfatheredProperty"] == dict(marketValue=150000+n*1000,adjustedBasis=51500)
        else:
            assert corporate["property"]["recognized"] == dict(marketValue=100000,adjustedBasis=40000)
            assert corporate["property"]["other"] == dict(marketValue=50000+n*1000,adjustedBasis=11500)
        if ep is None and schedule is None:
            assert answer["formation"]["status"] == "qualifiedPendingRedemptionBasis"
    for field,value in (("owner",1),("stockClass",1),("shares",9),("votesPerShare",0)):
        assert joint_statement(9,False,0,None,simultaneous304Issue=dict(issued,**{field:value}))["reporting"]["code"] == "simultaneousIssueFacts"
    assert joint_statement(9,False,0,None,deemed304=rep["deemed304"])["reporting"]["code"] == "simultaneousIssueFacts"
    print("24 simultaneous-issue filing combinations check redemption timing, the other subscriber's threshold and incomplete E&P")
    # Allocate cash to both assets, then remove the *sold* portion of the
    # parent-stock block before measuring aggregate built-in loss on the remainder.
    for sold_first, equip_basis, election in product((0,40000),(30000,120000),(False,True)):
        lots = [dict(stock,basis=75000),dict(equipment,basis=equip_basis)]
        px = dict(both,lots=lots,cash=30000,stockValue=120000,reduceStock=election)
        sched = {"identified":{"blocks":[dict(id=0,value=10000,redeemedValue=10000,basis=sold_first),
                     dict(id=1,value=40000,redeemedValue=0,basis=75000-sold_first)]}}
        sale_facts = dict(ratable,redemption=dict(ratable["redemption"],otherExchangeGround=True),
                          issuerSaleSchedule=sched)
        ans = run(px,holdings=cap(80),relatedAcquisition=sale_facts)
        buy = ans["stockPurchase"]["posting"]
        assert buy["sellerRealizedGain"] == (10000-sold_first)*ans["amountDenominator"]
        residual, = ans["formation"]["postings"]
        unit = ans["amountDenominator"]
        op_gain = min(20000,max(0,100000-equip_basis))
        initial = (75000-sold_first,equip_basis+op_gain)
        net_loss = max(0,sum(initial)-140000)
        losses = (max(0,initial[0]-40000),max(0,initial[1]-100000))
        for b,c,loss in zip(residual["lots"],initial,losses):
            reduction = Fraction(net_loss*loss,sum(losses)) if sum(losses) and not election else 0
            assert b["corporateBasis"] == (c-reduction)*unit
        assert residual["aggregateStockBasis"] == (sum(initial)-20000-(net_loss if election else 0))*unit
    split = run(party,holdings=cap(80),relatedAcquisition=dict(ratable,acquiringAvailableEP=5000,issuingAvailableEP=50000))
    share = split["stockPurchase"]["posting"]
    unit = split["amountDenominator"]
    assert (share["acquiringDividend"],share["issuingDividend"]) == (5000*unit,(dividend-5000)*unit)
    assert split["formation"]["status"] == "qualified"
    subsidiary_joint = run(party,holdings=cap(80),
        relatedAcquisition=dict(ratable,issuerInAcquirer=control(50,50)))
    assert subsidiary_joint["formation"]["code"]=="combinedRelatedAcquisition"
    # The seller's corporate dividend records can change redemption basis
    # and tax without changing equipment gain or its transferee basis.
    for held, seller_type, ep, reverse in product((79,80),(False,None),(0,10000,None),(False,True)):
        owner = dict(both,lots=[stock,dict(equipment,basis=95000)],cash=30000,stockValue=120000,
                     issuedClasses=[dict(stockClass=0,shares=held,value=120000)])
        if reverse:
            owner["lots"].reverse()
        fields = dict(ratable,individualSeller=seller_type,acquiringAvailableEP=ep,issuingAvailableEP=0)
        out = run(owner,holdings=cap(held),relatedAcquisition=fields)
        buy, formation = out["stockPurchase"]["posting"],out["formation"]
        assert buy["priority"]["redemptionProperty"]==10000 and buy["acquiringDividend"]==ep
        recovery = 0 if ep == 10000 else None
        assert buy["returnedBasis"]==recovery and buy["gainAboveBasis"]==recovery
        assert formation["review"]["code"]=="jointRedemptionBasis304"
        if held==80:
            assert formation["status"]=="qualifiedPendingRedemptionBasis",formation
            assert formation["remainingBasisLower"]==80000 and formation["remainingBasisUpper"]==90000
            assert buy["beforeRedemptionBasis"]==90000 and buy["acquiredLotBasis"]==10000
            pre, = formation["preRedemptionPostings"]
            assert {l["lot"]:(l["recognized"],l["corporateBasis"]) for l in pre["lots"]}=={
                0:(0,10000),1:(5000,100000)}
            assert pre["aggregateStockBasis"]==90000
        else:
            assert formation["status"]=="pendingJointRedemption"
            assert formation["assetResults"]==[dict(lot=1,recognized=5000,corporateBasis=100000)]
            assert buy["beforeRedemptionBasis"] is None and buy["acquiredLotBasis"] is None
    corporate = dict(ratable,individualSeller=False,acquiringAvailableEP=10000,issuingAvailableEP=0)
    record = dict(both,lots=[stock,dict(equipment,basis=95000)],cash=30000,stockValue=120000,
                  issuedClasses=[dict(stockClass=0,shares=120,value=120000)])
    register = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in ((0,120),(2,30))]
    filed = run(record,holdings=register,relatedAcquisition=corporate,
                reporting=dict(report,simultaneous304Issue=issued))
    assert filed["formation"]["status"]=="qualifiedPendingRedemptionBasis"
    assert filed["reporting"]["actualReview"] is None and filed["reporting"]["deemedContribution"] is None
    categories = filed["reporting"]["corporationStatement"]["property"]
    assert categories["recognized"]==dict(adjustedBasis=95000,marketValue=100000)
    assert categories["other"]==dict(adjustedBasis=10000,marketValue=50000)
    no_issue = run(record,holdings=register,relatedAcquisition=corporate,reporting=report)
    assert no_issue["formation"]==filed["formation"]
    assert no_issue["reporting"]["code"]=="compoundReporting"
    fractional = dict(record,cash=30001,stockValue=119999,
                      issuedClasses=[dict(stockClass=0,shares=120,value=119999)])
    exact = cli_json([executable,"--v1"],text=True,input=json.dumps(dict(template,
        parties=[fractional],holdings=register,relatedAcquisition=corporate)))
    unit = exact["amountDenominator"]
    assert unit==3,exact
    assert Fraction(exact["stockPurchase"]["posting"]["priority"]["redemptionProperty"],unit)==Fraction(30001,3)
    posting = exact["formation"]["preRedemptionPostings"][0]
    assert posting["exchangeGain"]["section351b"]==5000*unit
    audit = posting["section351Trace"]
    assert Fraction(audit["cash"],unit)==Fraction(60002,3)
    assert audit["control"]["passes"] and set(audit["propertyLots"])=={0,1}
    prior_individual = cli_json([executable,"--v1"],text=True,input=json.dumps(dict(template,
        parties=[fractional],holdings=register,relatedAcquisition=dict(corporate,individualSeller=True))))
    old = prior_individual["formation"]["preRedemptionPostings"][0]
    assert old["lots"]==posting["lots"] and old["exchangeGain"]==posting["exchangeGain"]
    assert old["section351Trace"]==audit
    unspecified_character = dict(corporate,redemption=None)
    unknown = run(record,holdings=register,relatedAcquisition=unspecified_character)
    assert unknown["formation"]["code"]=="combinedRelatedAcquisition"
    # Section 301 applies independently to the shares receiving the distribution.
    # Initial common-stock basis of 90,000 follows from formation, before the redemption.
    party = dict(both,lots=[stock,dict(equipment,basis=95000)],cash=30000,stockValue=120000,
                 issuedClasses=[dict(stockClass=0,shares=80,value=120000)])
    def block(i,value,basis,redeemed):
        return dict(id=i,value=value,basis=basis,redeemedValue=redeemed)
    rows = [block(7,5000,0,5000),block(8,5000,5000,5000),block(9,120000,85000,0)]
    def recovery(schedule, ae, ie, **fields):
        return run(party,holdings=cap(80),relatedAcquisition=dict(
            ratable, redemptionSchedule=schedule, acquiringAvailableEP=ae, issuingAvailableEP=ie, **fields))
    for ae,ie,schedule in product((0,2000,10000), (0,3000,10000),
            ("uniformIssue",{"identified":{"blocks":rows}},{"identified":{"blocks":rows[::-1]}})):
        out = recovery(schedule, ae, ie)
        unit = out["amountDenominator"]
        redemption_line = out["stockPurchase"]["posting"]
        excess = 10000-min(10000,ae+ie)
        expected = min(Fraction(90000,13),excess) if schedule == "uniformIssue" else Fraction(excess,2)
        assert redemption_line["beforeRedemptionBasis"] == 90000*unit
        assert (redemption_line["returnedBasis"],redemption_line["gainAboveBasis"]) == (expected*unit,(excess-expected)*unit)
        assert sum(row["recovered"] for row in redemption_line["blockRecovery"]) == expected*unit
        q, = out["formation"]["postings"]
        assert q["aggregateStockBasis"] == q["originalPropertyClasses"][0]["basis"] == (90000-expected)*unit
        assert [l["corporateBasis"] for l in q["lots"]] == [10000*unit,100000*unit]
    # Unknown E&P changes final shareholder basis while leaving asset results stable.
    out = recovery({"identified":{"blocks":rows}},None,3000)
    q = out["formation"]
    assert q["status"] == "qualifiedPendingRedemptionBasis" and q["review"]["code"] == "redemptionBasisFacts"
    assert [q["remainingBasisLower"],q["remainingBasisUpper"]] == [86500,90000]
    assert q["preRedemptionPostings"][0]["lots"][1]["corporateBasis"] == 100000
    assert recovery("uniformIssue",None,10000)["formation"]["status"] == "qualified"
    zero = [dict(r,basis=(90000 if r["id"] == 9 else 0)) for r in rows]
    out = recovery({"identified":{"blocks":zero}},None,0)
    assert out["stockPurchase"]["posting"]["returnedBasis"] == 0
    assert out["stockPurchase"]["posting"]["gainAboveBasis"] is None
    assert out["formation"]["postings"][0]["aggregateStockBasis"] == 90000
    assert recovery(None,0,0)["formation"]["review"]["code"] == "redemptionBasisFacts"
    for key,n in (("id",8),("value",4000),("basis",23),("redeemedValue",3000)):
        bad = [dict(rows[0],**{key:n}),*rows[1:]]
        assert recovery({"identified":{"blocks":bad}},0,0)["code"] == "redemptionBlocks"
    assert recovery("uniformIssue",0,0,distributionStockBasis=1000)["code"] == "redemptionScheduleTerms"
    assert recovery(None,0,0,distributionStockBasis=90001)["code"] == "redemptionBasisLimit"
    assert recovery(None,2000,3000,distributionStockBasis=3500)["formation"]["postings"][0]["aggregateStockBasis"] == 86500
    # A owns 50% of the issuer before, and 30% constructively after a sale
    # to a 60%-owned acquirer. The property-transferor group ends at 79% or 80%.
    exchange_facts = dict(ratable,sellersInIssuer=control(50,50),sellersInAcquirer=control(60,60),
        redemption=dict(ratable["redemption"],votesBefore=fraction(50),votesAfter=fraction(30),
                        commonBefore=fraction(50),commonAfter=fraction(30)))
    contributing = dict(original,id=1,cash=0,lots=[dict(equipment,id=2,value=20000,basis=15000)],stockValue=20000)
    seller = dict(party,issuedClasses=[dict(stockClass=0,shares=60,value=120000)])
    def sale_result(owners, facts, **terms):
        table = [dict(owner=i,stockClass=0,shares=v,votesPerShare=1) for i,v in enumerate((60,owners-60,100-owners))]
        return run(seller,parties=[seller,contributing],holdings=table,relatedAcquisition=facts,**terms)
    schedules = [("uniformIssue",2000),({"identified":{"blocks":[block(3,10000,4000,10000),
                                                                  block(4,40000,6000,0)]}},4000)]
    for group,(schedule,sold) in product((79,80),schedules):
        out = sale_result(group,dict(exchange_facts,issuerSaleSchedule=schedule))
        unit = out["amountDenominator"]
        p = out["stockPurchase"]["posting"]
        assert p["exchangeTreatment"] and p["acquiringDividend"] is None
        assert (p["sellerRealizedGain"],p["sellerBasisOfStockSold"],p["acquiredLotBasis"]) == (
            (10000-sold)*unit,sold*unit,10000*unit)
        assert p["stockPurchaseDate"] == template["date"] and sum(b["sellerBasis"] for b in p["issuerStockSales"]) == sold*unit
        q,other = out["formation"]["postings"]
        if group == 80:
            assert out["formation"]["status"] == "qualified" and other["aggregateStockBasis"] == 15000*unit
            assert [b["corporateBasis"] for b in q["lots"]] == [(10000-sold)*unit,100000*unit]
            assert q["lots"][1]["recognized"] == 5000*unit and q["aggregateStockBasis"] == (90000-sold)*unit
        else:
            assert out["formation"]["status"] == "taxable" and other["assetResults"][0]["recognized"] == 5000*unit
            assert [b["corporateBasis"] for b in q["assetResults"]] == [40000*unit,100000*unit]
            assert (p["sellerRealizedGain"] + sum(b["recognized"] for b in q["assetResults"])) == 45000*unit
    # All prices in these statements are pre-transfer. The identified issuer
    # block and equipment have different bases and belong to different categories.
    for cash, historical, order, identified in product((30000,30001),(False,True),(False,True),(False,True)):
        price = Fraction(cash,3)
        sold_basis = Fraction(4000) if identified else price/5
        if identified and price.denominator != 1:
            continue  # Explicit block amounts in the input are integer units.
        schedule = schedules[int(identified)][0]
        px = dict(seller,cash=cash,stockValue=150000-cash,
                  issuedClasses=[dict(stockClass=0,shares=60,value=150000-cash)])
        if order:
            px["lots"] = px["lots"][::-1]
        ff = dict(report,grandfatheredAgreement=historical,transferors=[
            *report["transferors"],dict(owner=1,taxpayer=dict(name="Contributor",ownReturn=3))])
        table = [dict(owner=i,stockClass=0,shares=v,votesPerShare=1) for i,v in enumerate((60,20,20))]
        ans = run(px,parties=[contributing,px] if order else [px,contributing],holdings=table,
                  relatedAcquisition=dict(exchange_facts,issuerSaleSchedule=schedule),reporting=ff)
        filing = ans["reporting"]
        den = filing["amountDenominator"]
        assert den == ans["amountDenominator"] and filing["deemedContribution"] is None
        by_name = {st["subject"]["name"]:st for st in filing["transferorStatements"]}
        def asserted(amount, value, basis):
            assert amount == dict(marketValue=value*den,adjustedBasis=basis*den), (amount,value,basis,den)
        for st,extra_value,extra_basis in [(by_name["Seller"],0,0),(filing["corporationStatement"],20000,15000)]:
            if historical:
                asserted(st["grandfatheredProperty"],150000-price+extra_value,105000-sold_basis+extra_basis)
            else:
                asserted(st["property"]["recognized"],100000,95000)
                asserted(st["property"]["other"],50000-price+extra_value,10000-sold_basis+extra_basis)
        independent = by_name["Contributor"]
        asserted(independent["grandfatheredProperty"] if historical else independent["property"]["other"],20000,15000)
    assert sale_result(79,dict(exchange_facts,issuerSaleSchedule="uniformIssue"),reporting=report)["reporting"]["corporationStatement"] is None
    assert sale_result(80,dict(exchange_facts,issuerSaleSchedule="uniformIssue"),reporting=rep)["reporting"]["code"] == "unexpectedDeemedReport"
    print("Joint-price sale statements reconcile identified and fractional issuer-stock basis, equipment and a second owner")
    special = [dict(owner=i, stockClass=0, shares=n, votesPerShare=1) for i,n in enumerate((60,20,20))]
    ordinary = [dict(h,shares=(30 if h["owner"] == 2 else h["shares"])) for h in special]
    for distributor in (0,1):
        out = sale_result(80,dict(exchange_facts,issuerSaleSchedule="uniformIssue",individualSeller=(distributor != 0)),distributor355=distributor,
                          qualified355ControlTable=special,ordinary355ControlTable=ordinary)
        other = out["formation"]
        assert other["status"] == "mixed" and other["qualifiedPostings"][0]["owner"] == distributor
        if distributor == 0:
            assert other["qualifiedPostings"][0]["aggregateStockBasis"] == 88000
        else:
            assert other["taxablePostings"][0]["assetResults"][0]["recognized"] == 32000
    assert sale_result(80,dict(exchange_facts,redemptionSchedule="uniformIssue"))["code"] == "redemptionScheduleCharacter"
    assert recovery(None,0,0,issuerSaleSchedule="uniformIssue")["code"] == "issuerSaleScheduleTerms"
    assert run(both,relatedAcquisition=dict(tagged,ratableCashExchange=True))["code"] == "jointCashTerms"
    duplicate = dict(both, lots=[stock, dict(equipment, id=0)])
    assert run(duplicate, relatedAcquisition=tagged)["code"] == "lotIdentity"
    # Separate seller and contributor. Include the sold stock in the buyer's asset test.
    entrant = dict(original, id=1, lots=[dict(equipment, value=8000, basis=5000, exposure=stock["exposure"])],
                   stockValue=8000, cash=0)
    other = run(sale, parties=[sale, entrant], holdings=cap(80, 1), relatedAcquisition=facts)
    standalone=run(sale,holdings=cap(80,1),relatedAcquisition=facts)["posting"]
    assert standalone["acquiringDividend"]==line["acquiringDividend"] and standalone["beforeRedemptionBasis"]==10000
    assert standalone["sellerBasisAddedToAcquirerStock"]==0
    assert other["stockPurchase"]["posting"] == standalone
    assert other["formation"]["postings"][0]["owner"] == 1
    entrant["lots"][0]["exposure"] = {"security": {"issuer": 6, "issue": 0}}
    partial = run(sale, parties=[sale, entrant], holdings=cap(80, 1), relatedAcquisition=facts)
    assert partial["stockPurchase"]["posting"] == standalone
    assert partial["formation"]["code"] == "poolExposureChange"
    # Refinement in the other leg must scale the documented sale price and E&P as well.
    thirds = dict(both, cash=50000, stockValue=3,
                  lots=[stock, dict(equipment, value=3, basis=1)],
                  issuedClasses=[dict(stockClass=0, shares=2, value=2),dict(stockClass=1, shares=1, value=1)])
    holdings = [dict(owner=0, stockClass=c, shares=n, votesPerShare=1) for c,n in [(0,2),(1,1)]]
    out = run(thirds, holdings=holdings, relatedAcquisition=tagged,
              investment=dict(template["investment"], existingPoolDiversifies=False))
    assert out["amountDenominator"] == 3
    assert out["stockPurchase"]["posting"]["priority"]["redemptionProperty"] == 150000
    assert [c["basis"] for c in out["formation"]["postings"][0]["stockClasses"]] == [2,1]

    trace = dict(tagged,potentialAcquiringSource=dict(domestic,principalAvoidancePurpose=True,availableEP=2),
                 potentialIssuingSource=dict(domestic,corporation=7,principalAvoidancePurpose=True,availableEP=3))
    scaled = run(thirds,holdings=holdings,relatedAcquisition=trace,
                 investment=dict(template["investment"],existingPoolDiversifies=False))
    assert scaled["amountDenominator"]==3 and scaled["formation"]==out["formation"]
    p = scaled["stockPurchase"]["posting"]
    assert (p["acquiringDividend"],p["issuingDividend"],p["excessOverEP"]) == (6,9,149985)
    assert [(r["acquiringSource"],r["issuingSource"]) for r in p["dividendSources"]] == [(6,7)]
    # Mixed cash, buyer stock and assumed acquisition debt. The ordinary boot-only
    # formula would put the cash in §351(b); §304 sends it to the redemption rules.
    mixed = dict(sale, cash=10, stockValue=70, debt=20, lots=[dict(stock, value=100, basis=50)])
    debt = dict(amount=20, incurredToAcquireStock=True, priorSellerStockAttributedExceptOptions=False,
                priorSellerTerminatedInBoth=False)
    for related, terminated, expected in [(False, False, 10), (True, False, 30), (True, True, 10)]:
        liability = dict(debt, priorSellerStockAttributedExceptOptions=related, priorSellerTerminatedInBoth=terminated)
        priority = run(mixed, relatedAcquisition=dict(facts, debts=[liability]))["posting"]["priority"]
        assert (priority["redemptionProperty"], priority["acquisitionDebtOutside304"]) == (expected, 30-expected)

    for n, expected, status in [(40, 10, "qualified"), (39, 30, "taxable")]:
        peer = dict(original, id=1, lots=[dict(equipment, value=100, basis=40)], stockValue=100, cash=0)
        holdings = [dict(owner=o, stockClass=0, shares=q, votesPerShare=1) for o,q in [(0,40),(1,n),(2,60-n)]]
        for order in [[mixed,peer],[peer,mixed]]:
            result = run(mixed, parties=order, holdings=holdings, relatedAcquisition=dict(facts, debts=[debt]))
            assert result["stockPurchase"]["posting"]["priority"]["redemptionProperty"] == expected
            other = result["formation"]
            assert other["status"] == status and [p["owner"] for p in other["postings"]] == [1]

    bank = dict(acquiredBankControlOn=20230630, acquiredUnderPlan=True, bankControlTransferred=True,
                formedStatutoryBankHoldingCompany=True, propertyRecipientsInHoldingCompany=control(49, 49),
                sellerInHoldingCompany=fraction(9), securities=30)
    issue = dict(mixed, stockValue=60, otherBoot=30, bootBasisToCorporation=30, debt=0)
    bad_bank = run(issue,relatedAcquisition=dict(facts,bankFormation=dict(bank,acquiredBankControlOn=20250230)))
    assert bad_bank.get("code")=="bankFormationFacts",bad_bank
    for changes, expected in [({}, 10), ({"sellerInHoldingCompany": fraction(10)}, 40),
                              ({"acquiredBankControlOn": 20230629}, 40)]:
        result = run(issue, relatedAcquisition=dict(facts, bankFormation=dict(bank, **changes)))
        priority = result["posting"]["priority"]
        assert (priority["redemptionProperty"], priority["bankSecuritiesOutside304"]) == (expected, 40-expected)

    # A §302 exchange uses ownership of the issuing corporation and does not consume E&P.
    exchange_facts = dict(facts["redemption"], votesAfter=fraction(70, 200), commonAfter=fraction(70, 200))
    line = run(sale, relatedAcquisition=dict(facts, redemption=exchange_facts))["posting"]
    assert line["exchangeTreatment"] is True and line["sellerRealizedGain"] == 40000
    assert line["acquiringDividend"] is None and line["issuingDividend"] is None
    unresolved = dict(facts["redemption"], otherExchangeGround=None)
    line = run(sale, relatedAcquisition=dict(facts, redemption=unresolved))["posting"]
    assert line["exchangeTreatment"] is None and line["priority"]["redemptionProperty"] == 50000

    lots = [dict(original["lots"][0], id=i, basis=b, value=100) for i, b in enumerate((20, 80))]
    p = dict(original, cash=0, lots=lots, stockValue=150, debt=50, debtAllocation=[[0,50],[1,0]])
    line, = run(p)["postings"]
    assert ([l["stockBasis"] for l in line["lots"]], line["aggregateStockBasis"]) == ([-30, 80], 50)
    lots = [dict(l, basis=b) for l, b in zip(lots, (90, 100))]
    for amount, reduction in [(0, 0), (20, 20), (40, 30)]:
        p = dict(original, cash=0, lots=lots, stockValue=160, deductibleDebt=40, nonexcepted358hAmount=amount)
        line, = run(p)["postings"]
        assert (line["reduction358h"], line["aggregateStockBasis"]) == (reduction, 190-reduction)
    tainted = dict(original, cash=0, stockValue=50, debt=30, deductibleDebt=20, avoidance=True)
    line, = run(tainted)["postings"]
    assert (line["lots"][0]["recognized"], line["aggregateStockBasis"]) == (50, 40)
    print("Section 304 cash and combined acquisitions, loss-stock elections, group debt priority and aggregate basis cases passed")


def check_reporting(executable: Path) -> None:
    x = cli_json([executable, "--example"])
    seed = x["parties"][0]
    lot = seed["lots"][0]
    def party(i, value, basis, cash=0):
        return dict(seed, id=i, lots=[dict(lot, id=i, value=value, basis=basis)],
                    stockValue=value-cash, cash=cash)
    def taxpayer(name, ret, shareholders=None):
        return dict(name=name, ownReturn=ret, cfcShareholderReturns=shareholders)
    def holding(i, c, n, v=1):
        return dict(owner=i, stockClass=c, shares=n, votesPerShare=v)
    def share_class(c, price, venue):
        return dict(stockClass=c, valuePerShare=price, venue=venue)
    def run():
        return cli_json([executable], input=json.dumps(x), text=True)
    x["parties"] = [party(0, 100, 80, 20), party(1, 90, 120)]
    f = x["reporting"] = dict(acquirer=taxpayer("Acquirer", 12, [10, 13]),
            transferors=[dict(owner=0, taxpayer=taxpayer("Small holder", 10)),
                         dict(owner=1, taxpayer=taxpayer("Large holder", 12, [14, 15]))],
            classes=[], rulings=[dict(date=20250601, controlNumber="test-ruling")],
            completeAttachmentsOn=[], grandfatheredAgreement=False)
    def amt(v, b):
        return dict(marketValue=v, adjustedBasis=b)
    # An incomplete or mistyped tax-return attachment leaves a valid exchange readable.
    for audit in (False, True):
        cmd = [executable, "--v1"] if audit else [executable]
        physical = dict(x,holdings=[holding(0,0,40),holding(1,0,40),holding(2,0,20)])
        physical.pop("reporting")
        baseline = cli_json(cmd,input=json.dumps(physical),text=True)
        assert baseline["status"] == "qualified", baseline
        malformed = ({}, "missing statement", dict(f,classes="not an array"),
                     dict(f,acquirer=dict(f["acquirer"],misspelledReturn=1)))
        for raw in malformed:
            combined = cli_json(cmd,input=json.dumps(dict(physical,reporting=raw)),text=True)
            issue = combined.pop("reporting")
            assert combined == baseline and (issue["kind"],issue["code"]) == ("invalid","reportingInput"), issue
            if isinstance(raw,dict) and "misspelledReturn" in raw.get("acquirer",{}):
                assert "$.reporting.acquirer.misspelledReturn" in issue["reason"], issue
        invalid = subprocess.run(cmd,input=json.dumps(dict(physical,parties="not an array",reporting={})),
                                 text=True,capture_output=True)
        assert invalid.returncode == 2 and not invalid.stdout, invalid
    for venue, held in product(("registeredExchange", "associationQuotation", "neither"), (1, 4, 5, 6)):
        x["holdings"] = [holding(0,0,held), holding(1,0,80-held), holding(2,0,20)]
        f["classes"] = [share_class(0,1,venue)]
        r = run()["reporting"]
        corp = r["corporationStatement"]
        significant = held >= (1 if venue == "neither" else 5)
        assert [t["name"] for t in corp["counterparties"]] == (
            ["Small holder", "Large holder"] if significant else ["Large holder"])
        assert corp["title"] == "STATEMENT PURSUANT TO § 1.351-3(b) BY Acquirer, A TRANSFEREE CORPORATION"
        assert r["transferorStatements"][-1]["title"] == "STATEMENT PURSUANT TO § 1.351-3(a) BY Large holder, A SIGNIFICANT TRANSFEROR"
        assert corp["attachToReturns"] == [12,10,13] and corp["rulings"] == f["rulings"]
        assert corp["property"] == dict(importation=amt(0,0), lossDuplication=amt(90,120),
                                         recognized=amt(100,80), other=amt(0,0))
        assert r["transferorStatements"][-1]["attachToReturns"] == [12,14,15]
        assert r["permanentRecords"] and corp["transferDates"] == [20250630]
        if held in (4, 5):
            full_records = f["transferors"]
            f["transferors"] = full_records[1:]
            incomplete = run()["reporting"]
            f["transferors"] = full_records
            if significant:
                assert incomplete["actualReview"]["code"] == "reportIdentity", incomplete
                assert incomplete["corporationStatement"] is None, incomplete
                assert incomplete["transferorStatements"] == r["transferorStatements"][-1:], incomplete
                invalid = dict(full_records[0],taxpayer=taxpayer("Small holder", None))
                f["transferors"] = [invalid,*full_records[1:]]
                assert run()["reporting"] == incomplete
                f["transferors"] = full_records
            else:
                assert incomplete == r, incomplete
    issuer = f["acquirer"]
    f["acquirer"] = taxpayer("Acquirer", None)
    assert run()["reporting"]["code"] == "reportIdentity"
    f["acquirer"] = issuer
    f["completeAttachmentsOn"] = [12]
    r = run()["reporting"]
    assert r["corporationStatement"]["attachToReturns"] == [10,13] and r["corporationExceptionReturns"] == [12]
    f["completeAttachmentsOn"] = [13]
    r = run()
    assert r["status"] == "qualified" and r["reporting"]["code"] == "reportAttachment"
    f["completeAttachmentsOn"] = []
    # Finite value information for an unpriced nonvoting class cannot
    # change the significance of either owner if vote or the fraction bound
    # already resolves the answer.
    x["holdings"] = [holding(0,0,4),holding(1,0,96),holding(1,1,100,0)]
    f["classes"] = [share_class(0,100,"registeredExchange")]
    full_records = f["transferors"]
    f["transferors"] = full_records[1:]
    bounded = run()["reporting"]
    assert bounded["actualReview"] is None and bounded["corporationStatement"] is not None, bounded
    assert [row["subject"]["name"] for row in bounded["transferorStatements"]] == ["Large holder"], bounded
    for price in (0,1,100000):
        f["classes"].append(share_class(1,price,"neither"))
        assert run()["reporting"] == bounded
        f["classes"].pop()
    f["transferors"] = full_records

    x["holdings"] = [holding(0,0,1),holding(1,0,99),holding(0,1,10,0),holding(1,1,90,0)]
    pending_price = run()["reporting"]
    assert pending_price["actualReview"]["code"] == "reportClassEvidence", pending_price
    assert pending_price["corporationStatement"] is None, pending_price
    assert [row["subject"]["name"] for row in pending_price["transferorStatements"]] == ["Large holder"], pending_price
    f["transferors"][0]["mixedListingRule"] = "privateThreshold"
    pending_venue = run()["reporting"]
    assert pending_venue["actualReview"]["code"] == "reportClassEvidence", pending_venue
    assert pending_venue["transferorStatements"] == pending_price["transferorStatements"], pending_venue
    f["transferors"][0].pop("mixedListingRule")
    for price, statements in ((1,1),(1000,2)):
        f["classes"].append(share_class(1,price,"registeredExchange"))
        assert len(run()["reporting"]["transferorStatements"]) == statements
        f["classes"].pop()
    for conflict in (share_class(0,5,"neither"),share_class(9,5,"neither")):
        f["classes"].append(conflict)
        assert run()["reporting"]["code"] == "reportClasses"
        f["classes"].pop()
    # No valuation can raise a 0.5% share fraction in every class to
    # either threshold. The other founder clears even 5% by votes alone.
    x["holdings"] = [holding(0,0,1),holding(1,0,199),holding(0,1,1,0),holding(1,1,199,0)]
    f["classes"] = []
    f["transferors"] = full_records[1:]
    wholly_unpriced = run()["reporting"]
    assert wholly_unpriced["actualReview"] is None, wholly_unpriced
    assert [r["subject"]["name"] for r in wholly_unpriced["transferorStatements"]] == ["Large holder"], wholly_unpriced
    assert wholly_unpriced["corporationStatement"]["property"] == dict(
        importation=amt(0,0),lossDuplication=amt(90,120),recognized=amt(100,80),other=amt(0,0)), wholly_unpriced
    for prices in ((0,0),(1,10000),(10000,1)):
        f["classes"] = [share_class(c,price,"neither") for c,price in enumerate(prices)]
        assert run()["reporting"] == wholly_unpriced
    # Exactly 1% in a nonvoting class can matter if that class has positive
    # value and the company-wide value comes from that class.
    x["holdings"] = [holding(1,0,100),holding(0,1,1,0),holding(1,1,99,0)]
    f["classes"] = []
    f["transferors"] = full_records
    at_threshold = run()["reporting"]
    assert at_threshold["actualReview"]["code"] == "reportClassEvidence", at_threshold
    for price,count in ((0,1),(1,2)):
        f["classes"] = [share_class(0,0,"neither"),share_class(1,price,"neither")]
        assert len(run()["reporting"]["transferorStatements"]) == count
    # One percent by value is sufficient for a private nonvoting holding even when
    # vote is below 1%. Both owners together control every class.
    x["holdings"] = [holding(1,0,100), holding(0,1,1,0), holding(1,1,99,0)]
    f["classes"] = [share_class(0,0,"registeredExchange"),share_class(1,1,"neither")]
    assert len(run()["reporting"]["transferorStatements"]) == 2
    f["classes"][1]["venue"] = "registeredExchange"
    assert len(run()["reporting"]["transferorStatements"]) == 1
    x["holdings"] = [holding(1,0,99),holding(0,0,1),holding(0,1,1,0),holding(1,1,99,0)]
    f["classes"][1]["venue"] = "neither"
    r = run()
    assert r["status"] == "qualified", r
    partial = r["reporting"]
    assert partial["actualReview"]["code"] == "mixedListingThreshold", partial
    assert partial["corporationStatement"] is None, partial
    assert [row["subject"]["name"] for row in partial["transferorStatements"]] == ["Large holder"], partial
    for rule, count in [("publicThreshold",1),("privateThreshold",2)]:
        f["transferors"][0]["mixedListingRule"] = rule
        assert len(run()["reporting"]["transferorStatements"]) == count
    f["classes"][1]["venue"] = "registeredExchange"
    partial = run()["reporting"]
    assert (partial["actualReview"]["kind"],partial["actualReview"]["code"]) == ("invalid","reportMixedRule"), partial
    assert [row["subject"]["name"] for row in partial["transferorStatements"]] == ["Large holder"], partial
    f["classes"][1]["venue"] = "neither"
    f["grandfatheredAgreement"] = True
    history = run()["reporting"]
    assert history["corporationStatement"]["grandfatheredProperty"] == amt(190,200)
    assert history["corporationStatement"]["property"] is None
    assert [q["grandfatheredProperty"] for q in history["transferorStatements"]] == [amt(100,80),amt(90,120)]
    for signed in (20160327,20160328,20160329):
        x["agreementDate"] = signed
        h = run()["reporting"]
        if signed < 20160328: assert h["corporationStatement"]["grandfatheredProperty"] == amt(190,200)
        else: assert h["code"] == "historicAgreementDate"
    x["agreementDate"] = None
    f["grandfatheredAgreement"] = False
    # Fractional formation postings do not change the units of the original property records.
    x["parties"] = [dict(party(0,100,80,1),lots=[dict(lot,id=0,value=50,basis=10),dict(lot,id=2,value=50,basis=70)])]
    x["holdings"] = [holding(0,0,100)]
    f["classes"] = [share_class(0,1,"neither")]
    f["transferors"] = f["transferors"][:1]
    f["transferors"][0].pop("mixedListingRule")
    out = run()
    r = out["reporting"]
    assert out["amountDenominator"] > 1 and r["amountDenominator"] == 1
    prop = r["corporationStatement"]["property"]
    assert prop["recognized"] == amt(50,10) and prop["other"] == amt(50,70)
    f["classes"] = f["classes"]*2
    assert run()["reporting"]["code"] == "reportClasses"
    x["holdings"] = [holding(0,0,79),holding(1,0,21)]
    x["parties"][0]["allowableLossLots"] = [2]
    r = run()["reporting"]
    assert r["corporationStatement"] is None and not r["transferorStatements"]
    print("Reg. §1.351-3 transferor and corporate statements, CFC returns, exceptions, exact thresholds and pre-transfer amounts passed")


def check_zero_owner_control(executable: Path) -> None:
    exchange = cli_json([executable, "--example"])
    owner, = exchange["parties"]
    owner.update(cash=0, stockValue=100)
    lot, = owner["lots"]
    def zero_owner(i):
        return dict(owner, id=i, lots=[dict(lot, id=i, basis=50, value=0)], stockValue=0,
                    zeroValueFacts=[dict(lot=i, title="conveyed")])
    first, second = zero_owner(1), zero_owner(2)
    def run():
        return cli_json([executable], input=json.dumps(exchange), text=True)
    records = dict(acquirer=dict(name="Issuer",ownReturn=9),
        transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1,2)],
        classes=[dict(stockClass=c,valuePerShare=1,venue="neither") for c in (0,1)],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    for votes, expect_known in ((79, False), (80, True)):
        holdings = [dict(owner=i,stockClass=c,shares=n,votesPerShare=v)
                    for c,v in ((0,1),(1,0)) for i,n in enumerate((votes,1,2,97-votes))]
        result = cli_json([executable], input=json.dumps(dict(exchange,
            parties=[first,owner,second],holdings=holdings,reporting=records)), text=True)
        assert result["status"] == "pendingZeroOwners", result
        filed = result["reporting"]
        if expect_known:
            statement, = filed["transferorStatements"]
            assert statement["subject"]["name"] == "0", filed
            assert statement["property"]["other"] == dict(marketValue=100,adjustedBasis=40), filed
            assert filed["actualReview"]["code"] == "zeroExchangeEvidence", filed
            assert filed["corporationStatement"] is None and not filed["corporationExceptionReturns"], filed
            known = records["transferors"][0]
            for extra in (known,dict(known,owner=99)):
                invalid = cli_json([executable],input=json.dumps(dict(exchange,
                    parties=[first,owner,second],holdings=holdings,
                    reporting=dict(records,transferors=[known,extra]))),text=True)
                issue = invalid.pop("reporting")
                assert (issue["kind"],issue["code"]) == ("invalid","reportIdentity"), issue
                assert invalid == {k:v for k,v in result.items() if k != "reporting"}, invalid
        else:
            assert filed["code"] == "zeroExchangeEvidence", filed
    for venue, basis in product(("registeredExchange", "neither"), (0, 1)):
        parcels = [dict(p,lots=[dict(p["lots"][0],basis=basis)]) for p in (first,second)]
        cap = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
               for i,n in enumerate((80,1,2,17))]
        filing = dict(records,transferors=records["transferors"][:1],
            classes=[dict(stockClass=0,valuePerShare=1,venue=venue)])
        out = cli_json([executable],input=json.dumps(dict(exchange,
            parties=[owner,*parcels],holdings=cap,reporting=filing)),text=True)
        assert out["status"] == "pendingZeroOwners", out
        report = out["reporting"]
        if venue == "registeredExchange" and not basis:
            assert report["actualReview"] is None, report
            assert report["corporationStatement"]["property"]["other"] == dict(marketValue=100,adjustedBasis=40), report
        else:
            assert report["corporationStatement"] is None, report
            assert report["actualReview"]["code"] == "zeroExchangeEvidence", report
    # Only newly issued shares distributed by the corporate transferor are
    # restored to its cap table under §351(c)(1).
    for issued, delivered, expected in [(1, 1, "taxable"), (2, 2, "qualified"), (1, 2, None)]:
        corporate = dict(first, lots=[dict(first["lots"][0], basis=0)],
                         zeroValueFacts=[dict(lot=1, title={"exchangedForStock": dict(stockClass=1, shares=issued)})])
        exchange["parties"] = [owner, corporate]
        exchange["holdings"] = [dict(owner=i, stockClass=c, votesPerShare=1, shares=n)
                                for i, c, n in [(0, 0, 78), (2, 1, delivered), (3, 0, 22-delivered)]]
        exchange["distributions"] = [dict(corporateTransferor=1, shareholder=2, stockClass=1, shares=delivered)]
        out = run()
        if expected is None:
            assert out["kind"] == "invalid" and out["code"] == "distributedIssueShares", out
        else:
            assert out["status"] == expected, out
    exchange["distributions"] = []
    for votes, nonvoting, nominal, reverse in product((76, 77, 79, 80), (76, 77, 79, 80), (False, True), (False, True)):
        first["nominalForQualification"] = nominal
        exchange["parties"] = [second, owner, first] if reverse else [owner, first, second]
        exchange["holdings"] = [dict(owner=i, stockClass=c, votesPerShare=v, shares=n)
                                for c, v, nums in [(0, 3, [votes, 1, 2, 97-votes]),
                                                   (1, 0, [nonvoting, 2, 1, 97-nonvoting])]
                                for i, n in enumerate(nums)]
        result = run()
        assert result["status"] == "pendingZeroOwners" and set(result["owners"]) == {1, 2}
        assert result["review"]["code"] == "zeroExchangeEvidence"
        outcomes = {votes + a + 2*b >= 80 and nonvoting + 2*a + b >= 80
                    for a in range(1 if nominal else 2) for b in range(2)}
        answers = ([result["companions"]] if len(outcomes) == 1 else
                   [result["ifNoneQualify"], result["ifAllEligibleQualify"]])
        assert len(answers) == len(outcomes)
        for r, qualifies in zip(answers, sorted(outcomes)):
            assert r["status"] == ("qualified" if qualifies else "taxable")
            posting, = r["postings"]
            assert posting["owner"] == 0
            if qualifies:
                assert posting["aggregateStockBasis"] == 40 and posting["lots"][0]["corporateBasis"] == 40
            else:
                assert posting["assetResults"] == [dict(lot=0, recognized=60, corporateBasis=100)]
    # Corporate A distributed two newly issued units in each class. B's
    # original interest alone is disputed. Test deliveries to B or an
    # outsider; the endorsed shares must count only for A in the §351 test.
    for votes,nonvoting,recipient,reverse in product((76,77,78),(76,77,78),(1,2),(False,True)):
        case=deepcopy(exchange)
        b=dict(first,nominalForQualification=False)
        case["parties"]=[b,owner] if reverse else [owner,b]
        case["distributions"]=[dict(corporateTransferor=0,shareholder=recipient,stockClass=c,shares=2)
                               for c in ((1,0) if reverse else (0,1))]
        case["holdings"]=[]
        for c,count,v in ((0,votes,3),(1,nonvoting,0)):
            b_shares=3 if recipient==1 else 1
            case["holdings"].extend(dict(owner=o,stockClass=c,votesPerShare=v,shares=n)
                for o,n in enumerate((count,b_shares,100-count-b_shares)))
        out=cli_json([executable],input=json.dumps(case),text=True)
        states=sorted({min(votes+2+n,nonvoting+2+n)>=80 for n in (0,1)})
        branches=([out["companions"]] if len(states)==1 else [out["ifNoneQualify"],out["ifAllEligibleQualify"]])
        assert out["owners"]==[1] and out["review"]["code"]=="zeroExchangeEvidence"
        for qualifies,r in zip(states,branches):
            row,=r["postings"]
            gains=row["lots"] if qualifies else row["assetResults"]
            assert (gains[0]["recognized"],gains[0]["corporateBasis"])==((0,40) if qualifies else (60,100))
    for sent in (0,2):
        case=dict(exchange,parties=[owner,dict(first,nominalForQualification=False)],
              holdings=[dict(owner=o,stockClass=0,votesPerShare=1,shares=n) for o,n in enumerate((77,1,22))],
              distributions=[dict(corporateTransferor=0,shareholder=2,stockClass=0,shares=sent)] if sent else [])
        out=cli_json([executable],input=json.dumps(case),text=True)
        if sent==0:
            pair=[out["companions"]["postings"][0]["assetResults"][0]["recognized"]]
        else:
            pair.append(out["ifAllEligibleQualify"]["postings"][0]["lots"][0]["recognized"])
    observed_input_pairs["distributedZeroOwnerControl"]=pair
    # Two known property transfers and two zero-value owners. A later issue
    # adds ten P shares to C in the ordinary view. The §355 distributor's
    # view excludes that issue. Intermediate memberships can reverse which
    # property transfer qualifies even when both extremes move together.
    def register(counts):
        return [dict(owner=o,stockClass=0,votesPerShare=1,shares=n) for o,n in enumerate(counts) if n]
    def possibilities(new_shares,nominal=False,reverse=False,invalid_ordinary=False):
        d=dict(owner,id=0,lots=[dict(lot,id=0,value=40,basis=10)],stockValue=40)
        a=dict(owner,id=3,lots=[dict(lot,id=3,value=38,basis=18)],stockValue=38)
        b=dict(first,nominalForQualification=nominal)
        parties=[d,b,second,a]
        special=[40,2,1,38,19]
        ordinary=special[:]
        ordinary[2]+=new_shares
        case=dict(exchange,parties=parties[::-1] if reverse else parties,holdings=register(ordinary),
                  ordinary355ControlTable=register(ordinary),qualified355ControlTable=register(special),distributor355=0)
        if invalid_ordinary:
            case["ordinary355ControlTable"]+=case["ordinary355ControlTable"][:1]
        out=cli_json([executable],input=json.dumps(case),text=True)
        if invalid_ordinary:
            assert out["code"]=="invalidOrdinaryTable"
            return
        assert out["status"]=="pendingZeroControlViews" and out["distributor"]==0,out
        assert set(out["fixedPropertyOwners"])=={0,3} and set(out["owners"])=={1,2}
        eligible={2} if nominal else {1,2}
        assert set(out["eligibleOwners"])==eligible
        def flags(subset):
            def controls(table):
                return 5*sum(table[o] for o in {0,3}|subset)>=4*sum(table)
            return (controls(ordinary),controls(special))
        expected={flags(set(subset)) for n in range(len(eligible)+1) for subset in combinations(eligible,n)}
        observed=set()
        for row in out["controlCases"]:
            key=(row["ordinaryControl"],row["distributorControl"])
            example=set(row["exampleEligibleOwners"])
            assert example<=eligible and flags(example)==key and key not in observed
            observed.add(key)
            r=row["companions"]
            rows=r["qualifiedPostings"]+r["taxablePostings"] if r["status"]=="mixed" else r["postings"]
            gains={q["owner"]: (q["lots"] if "lots" in q else q["assetResults"])[0]["recognized"] for q in rows}
            assert gains=={0:0 if key[1] else 30,3:0 if key[0] else 20},(r,key)
        assert observed==expected
        return len(observed)
    for new_shares,nominal,reverse in product((0,1,5,10,32),(False,True),(False,True)):
        possibilities(new_shares,nominal,reverse)
    # Thirty-two disputed voting blocks, with the same two tables in
    # opposite orders. The off-diagonal control results are impossible.
    count=32
    d=dict(owner,id=0,lots=[dict(lot,id=0,value=40,basis=10)],stockValue=40)
    a=dict(owner,id=33,lots=[dict(lot,id=33,value=24,basis=18)],stockValue=24)
    disputed=[zero_owner(n) for n in range(1,count+1)]
    table=register([40]+[1]*count+[24,4])
    many=dict(exchange,parties=[d,a]+disputed,holdings=table,ordinary355ControlTable=table,
              qualified355ControlTable=table[::-1],distributor355=0)
    out=cli_json([executable],input=json.dumps(many),text=True,timeout=15)
    assert [(c["ordinaryControl"],c["distributorControl"]) for c in out["controlCases"]]==[(False,False),(True,True)]
    possibilities(10,invalid_ordinary=True)
    observed_input_pairs["zeroOwner355Views"]=[possibilities(n) for n in (0,10)]
    # The distributor always qualifies, while the ordinary contributor
    # qualifies in only some views. Its missing return record leaves the
    # distributor's own statement available, including under witness replay.
    d = dict(owner,id=0,lots=[dict(lot,id=0,value=40,basis=10)],stockValue=40)
    a = dict(owner,id=3,lots=[dict(lot,id=3,value=38,basis=18)],stockValue=38)
    special, ordinary = register([42,2,1,38,17]), register([42,2,11,38,17])
    corporate = dict(name="Issuer",ownReturn=7,cfcShareholderReturns=[8,10])
    distributor = dict(owner=0,taxpayer=dict(name="Distributor",ownReturn=7,cfcShareholderReturns=[8,9]))
    for reverse in (False, True):
        parties = [d,dict(first,nominalForQualification=False),second,a]
        report_facts = dict(records, acquirer=corporate, transferors=[distributor],
            classes=records["classes"][:1],completeAttachmentsOn=[8,7] if reverse else [7,8])
        case = dict(exchange,parties=parties[::-1] if reverse else parties,holdings=ordinary,
            ordinary355ControlTable=ordinary,qualified355ControlTable=special,distributor355=0,
            reporting=report_facts)
        result = cli_json([executable],input=json.dumps(case),text=True)
        assert result["status"] == "pendingZeroControlViews", result
        assert {c["ordinaryControl"] for c in result["controlCases"]} == {True,False}, result
        assert all(c["distributorControl"] for c in result["controlCases"]), result
        filed = result["reporting"]
        statement, = filed["transferorStatements"]
        assert statement["subject"]["name"] == "Distributor", statement
        assert statement["attachToReturns"] == [7,8,9], statement
        assert filed["actualReview"]["code"] == "zeroExchangeEvidence", filed
        assert filed["corporationStatement"] is None and not filed["corporationExceptionReturns"], filed

    old_table = exchange["holdings"]
    first["nominalForQualification"] = False
    for role, votes, reverse in product(("cash","services","preferred"),(78,79,80),(False,True)):
        receiver = dict(owner,id=2,lots=[dict(lot,id=2,value=20,basis=8)],stockValue=0)
        if role == "cash": receiver.update(cash=20)
        if role == "services": receiver.update(lots=[],services=20)
        if role == "preferred": receiver.update(nonqualifiedPreferred=20)
        parties = [owner,first,receiver]
        if reverse: parties.reverse()
        exchange["parties"] = parties
        exchange["holdings"] = [dict(owner=i,stockClass=0,votesPerShare=1,shares=n)
                                for i,n in enumerate([votes,1,99-votes])]
        result = run()
        assert result["status"] == "pendingZeroOwners"
        known_votes = votes+(99-votes if role=="preferred" else 0)
        outcomes = sorted({known_votes+n>=80 for n in (0,1)})
        branches = ([result["companions"]] if len(outcomes)==1 else
                    [result["ifNoneQualify"],result["ifAllEligibleQualify"]])
        assert len(outcomes) == len(branches)
        for eligible, branch in zip(outcomes,branches):
            all_rows = branch.get("postings",[])+branch.get("qualifiedPostings",[])+branch.get("taxablePostings",[])
            founders = {p["owner"]:p for p in all_rows}
            assert set(founders) == {0,2}
            if eligible: assert founders[0]["aggregateStockBasis"] == 40
            else: assert founders[0]["assetResults"][0]["recognized"] == 60
            if role=="services": assert founders[2]["serviceIncome"] == 20
            else: assert founders[2]["assetResults"][0]["recognized"] == 12
    exchange["holdings"] = old_table
    exchange["parties"] = [first,owner,second]
    first["zeroValueFacts"] = []
    assert run()["code"] == "zeroValueTitle"
    first["zeroValueFacts"] = [dict(lot=1, title="conveyed")]
    first["cash"] = 1
    exchange["parties"] = [first, owner, second]
    assert run()["code"] == "founderReconciliation"
    print("64 two-class, two-disputed-owner control cases checked against every admissible contributor set")


def check_share_surrenders(executable):
    template = cli_json([executable,"--example"])
    owner, = template["parties"]
    lot, = owner["lots"]
    share = dict(lot,exposure={"security":{"issuer":9,"issue":3}},value=200,basis=120)
    owner.update(cash=0,stockValue=200,lots=[share])
    def parcel(i,n,basis,date=20200101,**terms):
        return dict(block=i,shares=n,acquired=date,basis=basis,**terms)
    kept = parcel(1,51,120,exchangeLot=0)
    given = parcel(2,10,50)
    holder = dict(owner=0,date=20250401,surrendered=[given],retained=[kept],protectInvestment=True)
    def run(holders, outside=49, joint=False, people=None, **options):
        event = dict(issuer=9,issue=3,holders=holders,outsideShares=outside,jointDominance=joint)
        x = dict(template,priorShareSurrender=event,parties=[owner] if people is None else people,**options)
        return cli_json([executable],input=json.dumps(x),text=True)
    filing = dict(acquirer=dict(name="NewCo",ownReturn=9),transferors=[
        dict(owner=0,taxpayer=dict(name="Investor",ownReturn=8))],
        classes=[dict(stockClass=0,valuePerShare=2,venue="neither")],rulings=[],
        completeAttachmentsOn=[],grandfatheredAgreement=False)
    results=[]
    for purpose,finding in ((True,None),(False,{"abandonedInvestmentStock":{"taxYearEnd":20251231}})):
        h = dict(holder,protectInvestment=purpose,finding=finding)
        out = run([h],reporting=filing)
        assert out["status"]=="shareSurrender" and (out["issuer"],out["issue"])==(9,3),out
        r, = out["holders"]
        b = 170 if purpose else 120
        assert (r["outstandingAfter"],r["controllingSharesAfter"],r["retainedTotalBasis"],r["currentLoss"])==(100,51,b,170-b)
        assert r["shortTermCapitalLoss"]==0 and r["longTermCapitalLoss"]==170-b
        assert r["retained"][0]["addedBasis"]==b-120 and r["treatmentReview"] is None
        q, = out["companion"]["postings"]
        assert q["aggregateStockBasis"]==q["lots"][0]["corporateBasis"]==b and q["lots"][0]["recognized"]==0
        assert out["reporting"]["corporationStatement"]["property"]["other"]["adjustedBasis"]==b
        results.append(q["aggregateStockBasis"])
    observed_input_pairs["retainedShareSurrender"] = results
    # A holder's earlier stock in the formation corporation's unrelated issuer is
    # sold or contributed according to the normal 80% rule at the second closing.
    for n,retained,prior in product((79,80),(49,50,51),(0,50)):
        h = dict(holder,retained=[dict(kept,shares=retained)],surrendered=[dict(given,basis=prior)])
        cutoff=100-retained
        table = [dict(owner=i,stockClass=0,votesPerShare=1,shares=k) for i,k in enumerate((n,100-n))]
        out = run([h],outside=cutoff,holdings=table)
        row, = out["holders"]
        if retained<=50:
            assert row["treatmentReview"]["code"]=="surrenderCharacter"
            if prior==0:
                assert row["currentLoss"]==0 and row["retainedTotalBasis"]==120
                assert out["companion"]["status"]==("qualified" if n==80 else "taxable")
                continue
            assert row["currentLoss"] is None
            assert out["companion"]["code"]=="retainedParcelBasis"
            continue
        posting, = out["companion"]["postings"]
        if n==79:
            assert posting["assetResults"][0]["recognized"]==200-120-prior
        else:
            assert posting["aggregateStockBasis"]==120+prior
    # Formation issuer itself repurchases nothing and issues new common for
    # equipment. Its old 51 retained shares and 49 outside shares survive.
    same = dict(holder,retained=[dict(kept,exchangeLot=None)])
    def shares(i,n):
        return dict(owner=i,stockClass=3,votesPerShare=1,shares=n)
    machine = dict(owner,lots=[dict(lot,value=200,basis=40)])
    issue_gains = []
    for n in (144,145):
        new = [shares(0,n)]
        table = [shares(0,51+n),shares(1,49)]
        equipment = dict(machine,issuedClasses=[dict(stockClass=3,value=200,shares=n)])
        out = run([same],people=[equipment],holdings=table,surrenderIssuerNewShares=new)
        q, = out["companion"]["postings"]
        results = q["assetResults"] if n==144 else q["lots"]
        issue_gains.append(results[0]["recognized"])
        assert out["holders"][0]["retainedTotalBasis"]==170
        if n==145: assert q["aggregateStockBasis"]==40
        assert run([same],people=[equipment],holdings=table,surrenderIssuerNewShares=[shares(0,n-1)])["code"]=="surrenderClosing"
    observed_input_pairs["surrenderIssuerControl"] = issue_gains
    bad = dict(template,surrenderIssuerNewShares=[],priorShareSurrender=None)
    assert cli_json([executable],input=json.dumps(bad),text=True)["code"]=="surrenderClosingContext"

    # Two surrenders on different dates. The spouses' jointly exercised
    # dominance does not pool their bases, even when only one is a contributor.
    first = dict(holder,retained=[dict(kept,shares=42)],surrendered=[dict(given,shares=10)])
    second = dict(holder,owner=1,date=20250501,retained=[parcel(1,16,30)],surrendered=[parcel(2,4,70)])
    for reverse,joint in product((False,True),(False,True)):
        people = [second,first] if reverse else [first,second]
        out = run(people,joint=joint,outside=28)
        rows = {r["owner"]:r for r in out["holders"]}
        assert (rows[0]["outstandingAfter"],rows[1]["outstandingAfter"])==(90,86)
        assert [rows[i]["retainedTotalBasis"] for i in (0,1)]==([170,100] if joint else [None,None])
        assert out["companion"]["status"]==("qualified" if joint else "review")
    # Supreme Court holding with the two exact share quantities and tax
    # bases (cents) in the appellate record. Dates are shifted to 2024/25;
    # opening share counts implement the published rounded percentages.
    peter = dict(holder,date=20241222,surrendered=[parcel(2,116146,19778164)],
                 retained=[parcel(1,806490-116146,800000)])
    karla = dict(holder,owner=1,date=20250115,surrendered=[parcel(2,80000,19125761)],
                 retained=[parcel(1,313635-80000,600000)])
    source = run([peter,karla],joint=True,outside=424875,people=[dict(owner,lots=[dict(lot,value=200)])])
    for r,prior,increment in zip(source["holders"],(800000,600000),(19778164,19125761)):
        assert r["currentLoss"]==0 and r["retainedTotalBasis"]==prior+increment
        assert r["retained"][0]["addedBasis"]==increment
    # Equal proportional surrenders in a single class preserve relative interests.
    small = dict(holder,owner=1,retained=[parcel(1,5,20)],surrendered=[parcel(2,1,12)])
    large = dict(holder,retained=[dict(kept,shares=50)],surrendered=[dict(given,shares=10)])
    out = run([large,small],outside=0)
    assert [r["retainedTotalBasis"] for r in out["holders"]]==[170,32]
    extra = parcel(3,1,15)
    h = dict(holder,retained=[kept,extra])
    out = run([h])
    assert out["holders"][0]["retainedTotalBasis"]==185
    assert out["companion"]["code"]=="retainedParcelBasis"
    out = run([dict(h,retained=[kept,dict(extra,allocatedBasis=12)])])
    assert out["companion"]["postings"][0]["aggregateStockBasis"]==158
    # Enumerate every nonnegative allocation of an owner's surrendered
    # basis. A parcel is settled iff every completion gives it the same amount.
    for total,mask in product((0,1,4,7),range(8)):
        known = [total//2,(total-total//2)//2,total-total//2-(total-total//2)//2]
        blocks = [dict(kept),parcel(3,1,15),parcel(4,2,30)]
        for j,block in enumerate(blocks):
            if mask & (1<<j):
                block["allocatedBasis"] = known[j]
        completions = [(a,b,total-a-b) for a in range(total+1) for b in range(total-a+1)
                       if all((a,b,total-a-b)[j]==v for j,v in enumerate(known) if mask & (1<<j))]
        out = run([dict(holder,retained=blocks,surrendered=[dict(given,basis=total)])])
        row, = out["holders"]
        assert row["retainedTotalBasis"]==165+total
        for j,block in enumerate(row["retained"]):
            values = {v[j] for v in completions}
            assert block["addedBasis"]==(next(iter(values)) if len(values)==1 else None)
        first = row["retained"][0]["addedBasis"]
        if first is None: assert out["companion"]["code"]=="retainedParcelBasis"
        else: assert out["companion"]["postings"][0]["aggregateStockBasis"]==120+first
    # Known history with an unrelated independent contribution.
    machine = dict(owner,lots=[dict(lot,value=200,basis=30)])
    out = run([dict(holder,retained=[parcel(1,20,120)])],people=[machine])
    assert out["holders"][0]["currentLoss"] is None and out["companion"]["postings"][0]["aggregateStockBasis"]==30
    capped = dict(h,surrendered=[parcel(2,8,20,20241231),parcel(4,2,30,20240101)],
                  protectInvestment=False,finding={"abandonedInvestmentStock":{"taxYearEnd":20251231}})
    r, = run([capped])["holders"]
    assert (r["shortTermCapitalLoss"],r["longTermCapitalLoss"],r["currentLoss"])==(20,30,50)
    # An unrelated fractional §351 adjustment causes the whole exchange to
    # retry; source blocks and reporting must retain their original units.
    mixed = dict(owner,stockValue=250,lots=[dict(share,basis=240),dict(lot,id=6,value=0,basis=45),
                     dict(lot,id=7,value=50,basis=43)],
                 zeroValueFacts=[dict(lot=6,title="conveyed")])
    out = run([dict(holder,retained=[dict(kept,basis=240)])],people=[mixed],reporting=filing)
    unit = out["amountDenominator"]
    r, = out["holders"]
    assert unit>1 and r["retainedTotalBasis"]==290*unit and r["surrenderedBasis"]==50*unit
    totals = out["reporting"]["corporationStatement"]["property"]
    assert sum(t["adjustedBasis"] for t in totals.values())==378*out["reporting"]["amountDenominator"]
    for bad in (dict(holder,date=template["date"]),dict(holder,surrendered=[dict(given,shares=0)]),
                dict(holder,retained=[kept,kept]),dict(holder,retained=[dict(kept,allocatedBasis=49)]),
                dict(holder,finding={"abandonedInvestmentStock":{"taxYearEnd":20251231}})):
        assert run([bad])["code"]=="surrenderRegister"
    for bad in (dict(kept,exchangeLot=99),dict(kept,basis=121),dict(kept,acquired=20191231),parcel(1,51,120)):
        assert run([dict(holder,retained=[bad])])["code"]=="surrenderExchangeLot"
    print("Retained-share basis, two dated holders, control boundaries, filing, capital-loss dates and exact units passed")


def exercise_abandonments(executable):
    template = cli_json([executable, "--example"])
    owner, = template["parties"]
    productive, = owner["lots"]
    owner.update(stockValue=100, cash=0)
    parcel = dict(productive, id=1, value=0, basis=50)
    use = {"business": {"lossSustained": 20241215}}
    def surrendered(use, *, end=None):
        return dict(lot=1, title={"abandoned": dict(date=20250601, use=use, fiscalYearEnd=end)})
    def run(people, **options):
        return cli_json([executable], input=json.dumps(dict(template, parties=people, **options)), text=True)
    def mixed(fact, lot=parcel):
        return dict(owner, lots=[productive, lot], zeroValueFacts=[fact])

    conveyed = run([mixed(dict(lot=1,title="conveyed"))])["postings"][0]
    history = dict(date=20231101,basisBefore=70,amount=20)
    fact = dict(surrendered(use),priorLoss=history)
    result = run([mixed(fact)])
    loss, = result["losses"]
    assert loss == dict(owner=0,lot=1,basisBefore=50,relinquished=20250601,taxDate=20241215,
                        ordinaryLoss=50,shortTermCapitalLoss=0,longTermCapitalLoss=0,personalLossDisallowed=0)
    settled, = result["companion"]["postings"]
    assert [(r["lot"],r["corporateBasis"],r["recognized"]) for r in settled["lots"]] == [(0,40,0)]
    assert [(r["lot"],r["corporateBasis"]) for r in conveyed["lots"]] == [(0,40),(1,50)]
    observed_input_pairs["abandonedOrConveyed"] = [conveyed["aggregateStockBasis"],settled["aggregateStockBasis"]]
    # For every combination, independently allocate the surviving net built-in
    # loss. The abandoned lot never enters either side of the §362(e)(2) election.
    for basis,abandoned_basis,retained_basis,elect,reverse in product(
            (40,100), (0,75), (0,50,90), (False,True), (False,True)):
        retained = dict(parcel,id=2,basis=retained_basis)
        lots = [dict(productive,basis=basis),dict(parcel,basis=abandoned_basis),retained]
        facts = [surrendered(use),dict(lot=2,title="conveyed")]
        p = dict(owner,lots=lots[::-1] if reverse else lots,zeroValueFacts=facts,reduceStock=elect)
        result = run([p])
        loss, = result["losses"]
        q, = result["companion"]["postings"]
        reduction = max(0,basis+retained_basis-100)
        assert loss["ordinaryLoss"]==abandoned_basis
        assert q["aggregateStockBasis"]==basis+retained_basis-(reduction if elect else 0)
        actual = {row["lot"]:row["corporateBasis"] for row in q["lots"]}
        assert actual == {0:basis,2:retained_basis-(0 if elect else reduction)}

    personal, = run([mixed(surrendered("personalUse"))])["losses"]
    assert personal["personalLossDisallowed"] == 50 and personal["ordinaryLoss"] == 0
    orphan = dict(owner,id=1,stockValue=0,lots=[parcel],zeroValueFacts=[fact])
    filing = dict(acquirer=dict(name="V",ownReturn=9),transferors=[
        dict(owner=i,taxpayer=dict(name=name,ownReturn=2+i)) for i,name in enumerate(("Founder","Former owner"))],
        classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],
        completeAttachmentsOn=[],grandfatheredAgreement=False)
    for n,reverse in product((79,80),(False,True)):
        people = [owner,orphan] if reverse else [orphan,owner]
        table = [dict(owner=i,stockClass=0,shares=k,votesPerShare=1) for i,k in enumerate((n,1,99-n))]
        result = run(people,holdings=table,reporting=filing)
        branch = result["companion"]
        assert branch["status"] == ("qualified" if n==80 else "taxable")
        entry, = branch["postings"]
        parcels = entry["lots"] if n==80 else entry["assetResults"]
        assert entry["owner"]==0 and parcels[0]["recognized"]==(0 if n==80 else 60)
        statements = result["reporting"]["transferorStatements"]
        assert [s["subject"]["name"] for s in statements] == (["Founder"] if n==80 else [])
    pending = run([owner,orphan],integration="unresolved")
    assert pending["companion"]["code"] == "integratedOwnership" and pending["losses"][0]["ordinaryLoss"] == 50
    bad = run([mixed(dict(fact,priorLoss=dict(history,amount=21)))])
    assert bad["code"] == "priorLossBasis"
    assert run([mixed(fact,dict(parcel,value=1))])["code"] == "abandonmentFacts"
    assert run([dict(mixed(fact),debt=5)])["code"] == "abandonmentDebtSource"
    assert run([dict(mixed(fact),debt=5,debtAllocation=[[1,5]])])["code"] == "abandonmentFacts"

    # A counted debt schedule cannot establish the source of a separate deductible liability.
    financed = dict(mixed(fact),stockValue=95,deductibleDebt=5,debtAllocation=[[0,0],[1,0]],
                    transferredBusinessException=True)
    assert run([financed])["code"]=="abandonmentDebtSource"
    financed["abandonmentDeductibleDebt"] = [[0,5]]
    out = run([financed])
    assert out["losses"][0]["ordinaryLoss"]==50 and out["companion"]["postings"][0]["aggregateStockBasis"]==40
    for invalid in ([[1,5]],[[0,4]],[[0,2],[0,3]],[[77,5]]):
        assert run([dict(financed,abandonmentDeductibleDebt=invalid)])["code"]=="abandonmentFacts"
    assert run([dict(owner,abandonmentDeductibleDebt=[])])["code"]=="abandonmentFacts"
    assert run([dict(financed,debtAllocation=[[0,0],[1,0],[1,0]])])["code"]=="liabilityAllocation"
    standalone = run([orphan],reporting=dict(filing,transferors=filing["transferors"][1:]))
    assert standalone["companion"]["status"]=="otherTreatment" and standalone["reporting"]["transferorStatements"]==[]

    share = dict(parcel,exposure={"security":{"issuer":9,"issue":1}},acquired=20240615)
    def frac(n):
        return dict(owned=n,outstanding=100)
    def corporate(votes,value,receipts):
        return {"domesticCorporateStock":{"affiliation":dict(direct=dict(votes=frac(votes),value=frac(value)),
                                                             operatingReceipts=frac(receipts))}}
    # Reg. §1.165-5(j), Example 1. X owns Y, but only directly held Z shares count.
    x = mixed(surrendered(corporate(19,19,100)),share)
    y = dict(orphan,id=2,lots=[dict(share,id=2)],zeroValueFacts=[dict(surrendered(corporate(81,81,100)),lot=2)])
    for people in ([x,y],[y,x]):
        rows = {r["owner"]:r for r in run(people)["losses"]}
        assert rows[0]["longTermCapitalLoss"]==50 and rows[0]["taxDate"]==20251231
        assert rows[2]["ordinaryLoss"]==50 and rows[2]["taxDate"]==20250601
        observed_input_pairs["directAffiliateAbandonment"] = [rows[i]["ordinaryLoss"] for i in (0,2)]
    for votes,value,receipts in product((79,80),(79,80),(90,91)):
        r, = run([mixed(surrendered(corporate(votes,value,receipts)),share)])["losses"]
        ordinary = votes>=80 and value>=80 and receipts>90
        assert (r["ordinaryLoss"],r["longTermCapitalLoss"]) == ((50,0) if ordinary else (0,50))
    short, = run([mixed(surrendered("investmentStock",end=20250630),dict(share,acquired=20240630))])["losses"]
    assert short["shortTermCapitalLoss"]==50 and short["taxDate"]==20250630
    for end in (20250531,20250615,20260630):
        assert run([mixed(surrendered("investmentStock",end=end),share)])["code"]=="abandonmentFacts"
    assert run([mixed(surrendered("investmentStock"))])["code"]=="abandonmentFacts"
    # Exact-unit retry for a separate contribution must scale the abandonment once.
    fractional = dict(owner,lots=[dict(productive,basis=99),dict(parcel,id=3,basis=2),dict(parcel,id=4,basis=1),parcel],
                      zeroValueFacts=[dict(lot=i,title="conveyed") for i in (3,4)]+[fact])
    out = run([fractional])
    assert out["amountDenominator"]==3 and out["losses"][0]["ordinaryLoss"]==150
    assert out["zeroValueHistory"][-1]["priorLoss"]["amount"]==60


def check_zero_value_and_issuer_debt(executable: Path) -> None:
    exercise_abandonments(executable)
    template = cli_json([executable, "--example"])
    owner = template["parties"][0]
    base = owner["lots"][0]
    other = dict(base, id=1, value=0, basis=50)
    zero = dict(lot=1, title="conveyed")
    owner.update(stockValue=100, cash=0, zeroValueFacts=[zero])

    def run():
        return cli_json([executable], input=json.dumps(template), text=True)

    def bases():
        data = run()
        q, = data["postings"]
        den = data["amountDenominator"]
        return (Fraction(q["aggregateStockBasis"], den),
                {l["lot"]: Fraction(l["corporateBasis"], den) for l in q["lots"]})

    for base_basis, residual, election, reverse in product((40, 80, 100), (0, 20, 50), (False, True), (False, True)):
        base["basis"], other["basis"] = base_basis, residual
        owner.update(lots=[other, base] if reverse else [base, other], reduceStock=election)
        total = base_basis + residual
        cut = max(0, total - 100)
        assert bases() == (total - (cut if election else 0),
                           {0: base_basis, 1: residual - (0 if election else cut)})
    owner.update(lots=[base, other, dict(other, id=2, basis=1)], reduceStock=False,
                 zeroValueFacts=[zero, dict(lot=2, title="conveyed")])
    base["basis"], other["basis"] = 99, 2
    zero["priorLoss"] = dict(date=20241231, basisBefore=12, amount=8, laterAdjustment=-2)
    assert bases() == (102, {0: 99, 1: Fraction(2, 3), 2: Fraction(1, 3)})
    assert run()["zeroValueHistory"][0]["priorLoss"] == dict(date=20241231, basisBefore=36, amount=24, laterAdjustment=-6)
    zero["priorLoss"]["amount"] = 9
    assert run()["code"] == "priorLossBasis"
    zero.pop("priorLoss")
    owner.update(lots=[base, other], zeroValueFacts=[])
    assert run()["code"] == "zeroValueTitle"
    owner["zeroValueFacts"] = [zero, zero]
    assert run()["code"] == "zeroValueReference"
    owner["zeroValueFacts"] = [zero]
    table = template["holdings"] = [dict(owner=i, stockClass=0, shares=n, votesPerShare=1)
                                    for i, n in [(0,79),(1,21)]]
    assert run()["code"] == "allowableLoss"
    owner["allowableLossLots"] = [1]
    line, = run()["postings"]
    assert line["assetResults"] == [dict(lot=0, recognized=1, corporateBasis=100),
                                    dict(lot=1, recognized=-2, corporateBasis=0)]
    zero.update(title={"extinguished": {"date": 20250101}})
    assert run()["code"] == "extinguishedLot"
    other["basis"] = 0
    owner["debtAllocation"] = [[1,1]]
    assert run()["code"] == "extinguishedLot"
    owner["debtAllocation"] = []
    assert len(run()["postings"][0]["assetResults"]) == 1
    installments = dict(due=20270630,useProposed351=True,lots=[
        dict(lot=0,principal=20,qualifyingDebt=0,otherDebt=0,sellingCosts=0,recapture=0,
             method="eligible",receipts=[dict(date=20270630,principal=20,interestIncome=2)]),
        dict(lot=1,principal=0,qualifyingDebt=0,otherDebt=0,sellingCosts=0,recapture=0,
             method="electedOut",receipts=[]),
    ])
    owner.update(stockValue=80,otherBoot=20,purchaseNote=installments)
    financed = run()
    assert financed["status"] == "taxable", financed
    assert [item["lot"] for item in financed["postings"][0]["installment"]] == [0]
    installments["lots"][1]["sellingCosts"] = 1
    assert run()["code"] == "extinguishedNoteSource"
    owner.update(stockValue=100,otherBoot=0,purchaseNote=None)
    owner.update(lots=[base], zeroValueFacts=None, allowableLossLots=[])
    creditor = dict(owner, id=1, lots=[], stockValue=0, nonsecurityClaim=16, accruedInterest=5)
    template["parties"].append(creditor)
    for held, creditor_basis, included, excluded in product((79,80), (4,16,20), (0,3,5), (None,0,4)):
        table[0]["shares"], table[1]["shares"] = held, 100-held
        creditor["issuerDebtFacts"] = dict(adjustedIssuePrice=20, creditorBasis=creditor_basis,
                                          interestPreviouslyIncluded=included, excludedCancellation=excluded)
        data = run()
        assert data["status"] == ("qualified" if held == 80 else "taxable")
        p, c = data["postings"]
        if held == 79:
            assert (p["assetResults"][0]["recognized"], c["stockCost"]) == (1,21)
        else:
            assert (p["lots"][0]["recognized"], c["aggregateStockBasis"]) == (0,0)
        assert c["issuerDebt"] == dict(claimStockValue=16, interestStockValue=5,
                                      creditorRealized=16-creditor_basis, currentInterestIncome=5-included,
                                      issuerGrossCancellation=4, issuerTaxableCancellation=None if excluded is None else 4-excluded)
    creditor["issuerDebtFacts"] = None
    assert all(run()["postings"][1]["issuerDebt"][key] is None for key in
               ("creditorRealized","currentInterestIncome","issuerGrossCancellation","issuerTaxableCancellation"))
    creditor["issuerDebtFacts"] = dict(interestPreviouslyIncluded=6)
    assert run()["code"] == "issuerInterestInclusion"
    creditor["issuerDebtFacts"] = dict(adjustedIssuePrice=20, excludedCancellation=5)
    assert run()["code"] == "issuerDebtExclusion"
    def check_dated_interest():
        opener = dict(owner,lots=[dict(base,id=0,value=100,basis=40)],stockValue=100)
        holder = dict(creditor,nonsecurityClaim=0,accruedInterest=100)
        grant = dict(issuer=12,instrument=9,purchasedOn=20250101,holdingPeriodStart=20250102,
                     openingBasis=700,principal="outstanding",
                     marketDiscount={"excluded":dict(recordReference="Separate §1278 status review")})
        def assess(bond, *, shares=(71,10,19), included=15, extra=None, swap=False, **other):
            parties = [opener,dict(holder,issuerDebtFacts=dict(datedSecurity=bond,
                       interestPreviouslyIncluded=included,excludedCancellation=0))]
            cap = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in enumerate(shares)]
            x = dict(template,parties=parties[::-1] if swap else parties,holdings=cap)
            x.update(extra or {})
            return cli_json([executable],input=json.dumps(dict(x,**other)),text=True)

        def schedule(before, principal="outstanding", basis=700):
            return dict(grant,openingBasis=basis,principal=principal,accruals=[
                dict(accruedOn=20250101 if before else 20250102,amount=40),
                dict(accruedOn=20250601,amount=60)])
        report = dict(acquirer=dict(name="Issuer",ownReturn=9),
                      transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1)],
                      classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],
                      completeAttachmentsOn=[],grandfatheredAgreement=False)
        pair = []
        for before in (True,False):
            pre = 40 if before else 0
            post = 100-pre
            terms = schedule(before)
            data = assess(terms,reporting=report)
            if before:
                assert data["status"] == "pendingPurchasedArrears", data
                assert data["ifHolderDoesNotCount"]["status"] == "taxable"
                assert data["ifHolderCounts"]["status"] == "qualified"
                assert data["purchasedArrears"] == pre and data["currentInterest"] == post-15
                pair.append(data["excludedInterestStock"])
            else:
                assert data["status"] == "taxable", data
                c = next(p for p in data["postings"] if p["owner"] == 1)
                bond = c["issuerDebt"]["security"]
                pair.append(bond["excludedInterestStock"])
                assert (bond["remainingBondBasis"],bond["principalStockValue"],bond["purchasedArrears"]) == (700,0,0)
                assert bond["currentInterest"] == post-15 and bond["propertyStockBasis"] == 0
                assert c["stockCost"] == 100
                assert data["reporting"]["transferorStatements"] == []
            for recap, held, reverse in product((True,False),(68,70),(False,True)):
                retire = {"surrendered": dict(stockValue=800,adjustedIssuePrice=1000,recapitalization=recap)}
                terms = schedule(before,retire)
                if reverse: terms["accruals"].reverse()
                result = assess(terms,shares=(held,10,90-held),swap=reverse)
                qualified = held >= 70
                assert result["status"] == ("qualified" if qualified else "taxable"), result
                c = next(p for p in result["postings"] if p["owner"] == 1)
                issuer = c["issuerDebt"]
                b = issuer["security"]
                assert b["treatment"] == ("section354" if recap else "section351" if qualified else "taxable")
                assert b["remainingBondBasis"] == 0 and b["principalStockValue"] == 800
                assert b["realizedOnProperty"] == 100+pre and b["recognizedOnProperty"] == (0 if recap or qualified else 100+pre)
                assert b["propertyStockBasis"] == (700 if recap or qualified else 800+pre)
                assert b["excludedInterestStock"] == post and b["currentInterest"] == post-15
                assert issuer["issuerTaxableCancellation"] == issuer["issuerGrossCancellation"] == 200
                if qualified:
                    assert c["lots"] == [] and c["aggregateStockBasis"]+c["interestConsideration"] == 700+post
                else:
                    assert c["assetResults"] == [] and c["stockCost"] == b["propertyStockBasis"]+post
        # Companion boot allocation forces third-dollar units for the assessment.
        # The ordinary §351 statement still uses input dollars for every owner.
        first_lot = dict(base,value=2,basis=1)
        second_lot = dict(base,id=4,value=1,basis=0)
        fractional = dict(opener,lots=[first_lot,second_lot],stockValue=2,cash=1)
        traced = dict(holder,issuerDebtFacts=dict(datedSecurity=schedule(True),interestPreviouslyIncluded=15))
        retired = schedule(True, {"surrendered": dict(stockValue=800, adjustedIssuePrice=1000, recapitalization=False)})
        full = dict(holder,issuerDebtFacts=dict(datedSecurity=retired,interestPreviouslyIncluded=15))
        result = assess(retired,extra=dict(parties=[fractional,full]),reporting=report)
        den = result["amountDenominator"]
        assert den > 1 and result["postings"][1]["aggregateStockBasis"] == 700*den
        assert result["postings"][1]["issuerDebt"]["security"]["remainingBondBasis"] == 0
        filed = result["reporting"]
        assert filed["amountDenominator"] == 1 and any(t["property"]["other"] == dict(marketValue=840,adjustedBasis=700)
                                                      for t in filed["transferorStatements"])
        pending = assess(schedule(True),extra=dict(parties=[fractional,traced]))
        den = pending["amountDenominator"]
        assert den > 1 and pending["purchasedArrears"] == 40*den and pending["currentInterest"] == 45*den
        assert pending["ifHolderCounts"]["status"] == "qualified"
        assert pair == [60,100]
        observed_input_pairs["accrualHoldingPeriod"] = pair
        terms = schedule(True)
        assert assess(terms,included=61)["code"] == "issuerInterestInclusion"
        for invalid in (dict(terms,holdingPeriodStart=20250101),dict(terms,purchasedOn=20250229),
                        dict(terms,accruals=[dict(accruedOn=20250701,amount=100)]),
                        dict(terms,accruals=[dict(accruedOn=20250501,amount=99)])):
            assert assess(invalid)["code"] == "securityCouponTrace"
        # The creditor also supplies equipment for ordinary shares plus cash.
        equipment = dict(base,id=31,value=100,basis=22)
        mixed_holder = dict(traced,lots=[equipment],stockValue=90,cash=10)
        mixed = assess(terms,extra=dict(parties=[opener,mixed_holder]))
        assert mixed["status"] == "pendingPurchasedArrears", mixed
        assert mixed["purchasedArrears"] == 40 and mixed["excludedInterestStock"] == 60, mixed
        assert mixed["currentInterest"] == 45, mixed
        assert mixed["companionReview"]["code"] == "purchasedCouponPropertyShares", mixed
        assert mixed.get("ifHolderCounts") is None and mixed.get("ifHolderDoesNotCount") is None, mixed
        # The dated coupon facts stay known with ordinary assumed debt.
        # The property and coupon shares still need the closing register.
        explicit_zero = dict(mixed_holder,debtAllocation=[[31,0]])
        assert assess(terms,extra=dict(parties=[opener,explicit_zero])) == mixed
        financed_holder = dict(mixed_holder, cash=0, debt=10)
        financed = assess(terms,extra=dict(parties=[opener,financed_holder]))
        assert financed["status"] == "pendingPurchasedArrears", financed
        assert (financed["purchasedArrears"],financed["excludedInterestStock"],financed["currentInterest"]) == (40,60,45), financed
        assert financed["companionReview"]["code"] == "purchasedCouponPropertyShares", financed
        special_debt = dict(financed_holder,avoidance=True)
        rejected = assess(terms,extra=dict(parties=[opener,special_debt]))
        assert rejected["code"] == "issuerSecurityInteraction", rejected
        excess = assess(dict(terms,openingBasis=39))
        assert excess["review"]["code"] == "purchasedArrearsBasis"
        assert excess["excludedInterestStock"] == 60
        assert excess["ifHolderDoesNotCount"]["status"] == "taxable"
        assert excess["ifHolderCounts"]["status"] == "qualified"
        assert assess(terms,included=None)["currentInterest"] is None
        # The surrendered security is an incoming investment for diversification,
        # but is absent from the issuer's post-exchange 80% asset calculation.
        retired = schedule(False,{"surrendered":dict(stockValue=800,adjustedIssuePrice=1000,recapitalization=False)})
        investment_asset = dict(base,exposure={"security":dict(issuer=44,issue=0)},value=80,basis=20)
        security_holder = dict(holder,issuerDebtFacts=dict(datedSecurity=retired,interestPreviouslyIncluded=15))
        investment_parties = [dict(opener,lots=[investment_asset],stockValue=80),security_holder]
        at_close = [dict(owner=9,exposure={"operating":dict(identity=40)},value=30)]
        under = assess(retired,extra=dict(parties=investment_parties,existingAssets=at_close,
            investment=dict(template["investment"],laterDiversification=True)))
        assert under["status"] == "qualified", under
        ric = assess(retired,extra=dict(parties=investment_parties,investment=dict(template["investment"],ricOrReit=True)))
        assert ric["status"] == "taxable" and "investment-company" in ric["authority"], ric
        for allowed in (None,True,False):
            terms = dict(schedule(False,{"surrendered":dict(stockValue=80,adjustedIssuePrice=100,recapitalization=False)},120),
                         currentLossAllowed=allowed)
            loss = assess(terms,shares=(60,10,30))["postings"][1]["issuerDebt"]["security"]
            assert loss["recognizedOnProperty"] == (None if allowed is None else -40 if allowed else 0)
        print("Dated issuer coupons preserve purchased arrears, creditor control, recapitalization, stock basis and issuer cancellation")

    check_dated_interest()
    print("36 zero-value basis and ordering cases, fractional and extinguished lots, and 54 issuer debt cases passed")


def check_court_plan(executable: Path) -> None:

    base = cli_json([executable, "--example"])
    first = base["parties"][0]
    first.update(stockValue=100, cash=0, issuedClasses=[dict(stockClass=0, shares=100, value=100)])
    second = dict(first, id=1, stockValue=20, issuedClasses=[dict(stockClass=0, shares=20, value=20)],
                  lots=[dict(first["lots"][0], id=1, value=20, basis=15)])
    base.update(parties=[first, second], bankruptcyStockForDebt=True)

    def holding(owner, shares):
        return dict(owner=owner, stockClass=0, shares=shares, votesPerShare=1)

    def payment(debtor, claim_id, amount, basis, creditor=2):
        return dict(debtor=debtor, creditor=creditor, claimId=claim_id, stockClass=0, shares=amount,
                    assets=[dict(lot=debtor, value=amount, basis=basis)], claim=dict(
                        adjustedIssuePrice=amount+10, holderBasis=amount+5, security=False,
                        title11Discharge=True, allowableHolderLoss=True))

    def run(x):
        return cli_json([executable], input=json.dumps(x), text=True)

    # One debtor pays 20 of its 100 shares to a creditor. Missing terms and
    # contradictory ownership or price records have distinct remedies.
    table = [holding(0,80), holding(1,20), holding(2,20)]
    transfer = payment(0,1,20,10)
    assert run(dict(base, holdings=table))["code"] == "courtPlanValue"
    assert run(dict(base, holdings=table, bankruptcyStockUsed=121))["code"] == "excessCourtPlanValue"
    traced = dict(base, holdings=table, courtPayments=[transfer])
    assert run(traced)["remainingExchange"]["status"] == "qualified"

    # A qualified underwriter introduces an independent cash subscriber.
    # The debtor has retained common and cash boot from two operating lots.
    debtor = dict(first, stockValue=90, cash=20,
                  issuedClasses=[dict(stockClass=0, shares=90, value=90)],
                  lots=[dict(first["lots"][0], value=65, basis=28),
                        dict(first["lots"][0], id=3, value=45, basis=20)])
    subscription = dict(purchaser=1, underwriter=7, cashLot=8, cash=10,
                        shares=10, stockClass=0)
    for outside, through_agent, reverse in product((0, 1), (False, True), (False, True)):
        hs = [holding(0,70), holding(1,10), holding(2,20)]
        if outside:
            hs.append(holding(4,1))
        if reverse:
            hs.reverse()
        txn = dict(base, parties=[dict(debtor, lots=debtor["lots"][::-1] if reverse else debtor["lots"])],
                   holdings=hs, courtPayments=[payment(0,1,20,8)],
                   courtRetainedConsideration=[0],
                   cashUnderwritings=[dict(subscription, agent=through_agent, transitory=not through_agent)])
        for audit in (False, True):
            out = cli_json([executable, "--v1"] if audit else [executable], input=json.dumps(txn), text=True)
            assert out["status"] == "courtPlan" and out["typeG"] is False, out
            creditor, = out["creditorPayments"]
            assert creditor["assets"][0]["recognized"] == 12 and creditor["grossDischarge"] == 10
            result = out["remainingExchange"]
            assert result["status"] == ("taxable" if outside else "qualified"), result
            by_owner = {r["owner"]:r for r in result["postings"]}
            key = "assetResults" if outside else "lots"
            denomination = out["amountDenominator"]
            assert {r["lot"]:r["recognized"] for r in by_owner[0][key]} == {
                0:(25 if outside else 10)*denomination, 3:(25 if outside else 10)*denomination}
            assert by_owner[1][key][0]["recognized"] == 0
    report = dict(acquirer=dict(name="Issuer",ownReturn=9),
                  classes=[dict(stockClass=0,venue="neither",valuePerShare=1)],
                  transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1)],
                  completeAttachmentsOn=[],rulings=[],grandfatheredAgreement=False)
    filed = run(dict(txn, holdings=[holding(0,70), holding(1,10), holding(2,20)], reporting=report))
    statements = filed["reporting"]
    owners = {row["subject"]["name"]:row["property"] for row in statements["transferorStatements"]}
    assert set(owners) == {"0","1"}
    assert owners["0"]["recognized"] == dict(marketValue=90,adjustedBasis=40)
    assert owners["1"]["other"] == dict(marketValue=10,adjustedBasis=10)
    assert statements["corporationStatement"]["property"]["recognized"] == owners["0"]["recognized"]
    assert statements["corporationStatement"]["property"]["other"] == owners["1"]["other"]
    second_class = dict(subscription, cashLot=10, stockClass=1, cash=80, shares=80,
                        agent=False, transitory=True)
    for other_shares in (20, 21):
        two_class = run(dict(txn, cashUnderwritings=txn["cashUnderwritings"]+[second_class],
                             holdings=[holding(0,70),holding(1,10),holding(2,20),
                                       dict(holding(1,80),stockClass=1,votesPerShare=0),
                                       dict(holding(4,other_shares),stockClass=1,votesPerShare=0)]))
        assert two_class["remainingExchange"]["status"] == ("qualified" if other_shares == 20 else "taxable")
    assert run(dict(txn, holdings=[holding(0,70), holding(7,10), holding(2,20)]))["code"] == "underwritingHoldings"
    assert run(dict(txn, cashUnderwritings=[dict(subscription, agent=True, transitory=False,
                                                 cashLot=3)]))["code"] == "lotIdentity"
    assert run(dict(txn, cashUnderwritings=[dict(subscription, agent=False, transitory=False)]))["code"] == "partialBankruptcy"
    assert run(dict(txn, reorganizationPlan=True))["code"] == "partialBankruptcy"
    assert run(dict(txn, holdings=[holding(0,70),holding(1,11),holding(2,20)]))["code"] == "partialBankruptcy"
    for expected, fields in (
        ("courtHoldings", dict(holdings=[holding(0,80), holding(0,20)])),
        ("courtIssuedClass", dict(courtPayments=[dict(transfer, stockClass=7)])),
        ("courtConsiderationOwner", dict(courtRetainedConsideration=[1])),
        ("courtDebtAllocation", dict(parties=[dict(first, debtAllocation=[[99,0]]), second])),
        ("courtClassPrice", dict(parties=[first, dict(second, issuedClasses=[
            dict(stockClass=0, shares=10, value=20)])])),
        ("courtIssueBlocks", dict(parties=[dict(first, issuedClasses=[
            dict(stockClass=0, shares=99, value=99)]), second])),
    ):
        assert run(traced | fields)["code"] == expected

    paid_in_full = run(dict(base,parties=[first],courtPayments=[payment(0,1,100,first["lots"][0]["basis"])],
                            holdings=[holding(2,100)]))
    assert paid_in_full["remainingExchange"]["status"]=="otherTreatment",paid_in_full
    assert paid_in_full["creditorPayments"][0]["grossDischarge"]==10
    for n, case, allowed in product((20,24,25), (True,False), (None,False,True)):
        pay = payment(0,1,n,10)
        pay["claim"].update(title11Discharge=case, otherExcluded=None if case else 4,
                            allowableHolderLoss=allowed)
        x = dict(base, courtPayments=[pay], holdings=[holding(0,100-n),holding(1,20),holding(2,n)])
        out = run(x)
        assert out["status"] == "courtPlan" and out["typeG"] is False
        c, = out["creditorPayments"]
        assert (c["stockValue"], c["assets"][0]["recognized"], c["assets"][0]["corporateBasis"],
                c["creditorRealized"], c["creditorRecognized"], c["creditorStockBasis"],
                c["grossDischarge"], c["taxableDischarge"]) == (
                    n,n-10,n,-5,None if allowed is None else (-5 if allowed else 0),n,10,0 if case else 6)
        retained = out["remainingExchange"]
        if n <= 24:
            assert retained["status"] == "qualified"
            assert [p["aggregateStockBasis"] for p in retained["postings"]] == [30,15]
        else:
            assert retained["status"] == "taxable"
            assert [p["assetResults"][0]["recognized"] for p in retained["postings"]] == [45,5]

    # The creditor takes shares for one whole property. The purchaser's note
    # finances a different machine retained in the debtor's exchange.
    clear = dict(lot=0, principal=0, qualifyingDebt=0, otherDebt=0, sellingCosts=0,
                 recapture=0, method="eligible", receipts=[])
    for n, method, reverse in product((20,21), ("eligible","electedOut"), (False,True)):
        credit_lot = dict(first["lots"][0], value=n, basis=8)
        machine = dict(first["lots"][0], id=3, value=100, basis=40)
        funded = dict(clear, lot=3, principal=20, method=method,
                      receipts=[dict(date=20270630,principal=20,interestIncome=2)])
        note = dict(due=20270630,useProposed351=True,lots=[clear,funded])
        retained_issue = dict(stockClass=0,shares=80,value=80)
        residual = dict(first,lots=[machine],stockValue=80,issuedClasses=[retained_issue],
                        otherBoot=20,purchaseNote=dict(note,lots=[funded]))
        h = [holding(0,80),holding(2,n)]
        direct = run(dict(base,parties=[residual],holdings=h,bankruptcyStockForDebt=False))
        assert direct["status"] == ("qualified" if n == 20 else "taxable")
        debtor = dict(residual,lots=[credit_lot,machine],stockValue=80+n,
                      issuedClasses=[dict(retained_issue,shares=80+n,value=80+n)],purchaseNote=note)
        if reverse:
            debtor["lots"].reverse()
            note["lots"].reverse()
        txn = dict(base,parties=[debtor],holdings=h,courtPayments=[payment(0,1,n,8)],
                   courtRetainedConsideration=[0])
        out = run(txn)
        assert out["status"] == "courtPlan" and out["remainingExchange"] == {
            k:v for k,v in direct.items() if k not in ("amountDenominator","reporting")}
        c, = out["creditorPayments"]
        assert c["assets"][0]["recognized"] == n-8 and c["creditorStockBasis"] == n
        assert run(dict(txn,courtRetainedConsideration=[])) == out
        overlapping = dict(note,lots=[dict(funded,lot=0),dict(clear,lot=3)])
        assert run(dict(txn,parties=[dict(debtor,purchaseNote=overlapping)]))["code"] == "courtFinancedCreditorSource"

        # The documented note can fund the residual interest in the same
        # identified source parcel. The creditor's traced slice stays outside.
        whole = dict(machine,id=0,value=100+n,basis=48)
        residual_note = dict(note,lots=[dict(funded,lot=0)])
        together = dict(txn,parties=[dict(debtor,lots=[whole],purchaseNote=residual_note)])
        on_residual = run(together)
        compared = run(dict(base,parties=[dict(residual,lots=[dict(machine,id=0)],purchaseNote=residual_note)],
                            holdings=h,bankruptcyStockForDebt=False))
        assert on_residual["status"] == "courtPlan" and on_residual["remainingExchange"] == {
            k:v for k,v in compared.items() if k not in ("amountDenominator","reporting")}, on_residual
        assert on_residual["creditorPayments"][0]["assets"][0]["recognized"] == n-8, on_residual
        assert run(dict(together,courtRetainedConsideration=[])) == on_residual
        undecided = run(dict(together,reorganizationPlan=True))
        assert undecided["status"] == "courtPlan" and undecided["typeG"] is None, undecided
        assert undecided["remainingExchange"]["code"] == "courtRetainedNoteDelivery", undecided

        if not reverse:
            proportional = dict(together, courtRetainedConsideration=[],
                                courtPayments=[dict(together["courtPayments"][0],assets=[],proRataLot=0)])
            posted = run(proportional)
            assert posted["status"] == "courtPlan", posted
            asset, = posted["creditorPayments"][0]["assets"]
            den = posted["amountDenominator"]
            assert Fraction(asset["basis"],den) == Fraction(48*n,100+n)
            assert Fraction(asset["recognized"],den) == n-Fraction(48*n,100+n)

        if method == "eligible":
            e = dict(lot=3, rightValue=20, qualifyingDebt=0, sellingCosts=0, recapture=0,
                     years=[dict(year=2025,principal=0,interest=0),dict(year=2026,principal=20,interest=2)],
                     terms={"maximum":{"grossPrice":100}},ended=True,buyerRightCost=20)
            capped = dict(debtor,purchaseNote=None,earnouts=[e])
            result = run(dict(txn,parties=[capped]))
            assert result["status"] == "courtPlan" and result["creditorPayments"] == out["creditorPayments"]
            remaining = result["remainingExchange"]
            if n == 21:
                cp, = remaining["postings"]
                earn, = cp["contingentSales"]
                assert earn["closingGain"] == 48 and [y["gain"] for y in earn["years"]] == [48,12]
                assert cp["assetResults"] == [dict(lot=3,recognized=48,corporateBasis=100)]
            else:
                assert remaining["status"] == "qualifiedGainPending"
                assert remaining["pendingPostings"][0]["settlementReview"]["code"] == "qualifiedInstallment"
            invalid = run(dict(txn,parties=[dict(capped,earnouts=[dict(e,lot=0)])]))
            assert invalid["code"] == "courtEarnoutCreditorSource" and invalid["kind"] == "invalid", invalid
            unresolved_plan = run(dict(txn,parties=[dict(capped,earnouts=[dict(e,lot=0)])],
                                       reorganizationPlan=True))
            assert unresolved_plan["code"] == "contingentInstallment", unresolved_plan
            shared_source = dict(capped,lots=[whole],earnouts=[dict(e,lot=0)])
            same_parcel = run(dict(txn,parties=[shared_source]))
            assert same_parcel["status"] == "courtPlan", same_parcel
            dispute = same_parcel["remainingExchange"]
            if n == 21:
                taxable, = dispute["postings"]
                posted, = taxable["contingentSales"]
                assert posted["lot"] == 0 and [y["gain"] for y in posted["years"]] == [48,12], posted
                assert taxable["assetResults"] == [dict(lot=0,recognized=48,corporateBasis=100)], taxable
            else:
                pending, = dispute["pendingPostings"]
                assert pending["exchangeGain"]["total"] == 20, pending
            assert same_parcel["creditorPayments"] == result["creditorPayments"], same_parcel
            too_small_lots = [dict(whole,value=n+10,basis=12),dict(machine,value=90,basis=36)]
            too_small = run(dict(txn,parties=[dict(shared_source,lots=too_small_lots)]))
            assert too_small["code"] == "courtEarnoutCreditorSource", too_small
            bad_recapture = run(dict(txn,parties=[dict(shared_source,earnouts=[dict(e,lot=0,recapture=61)])]))
            assert bad_recapture["code"] == "earnoutRecords", bad_recapture
            broken_year = run(dict(txn,parties=[dict(shared_source,
                earnouts=[dict(e,lot=0,years=[e["years"][0],dict(e["years"][1],year=2027)])])]))
            assert broken_year["code"] == "earnoutRecords", broken_year

    # Two claims on the same original lot and same recipient, plus a second debtor.
    x = dict(base, holdings=[holding(0,80), holding(1,16), holding(2,24)], courtPayments=[
        payment(0,1,12,6), payment(0,2,8,2), payment(1,1,4,3)])
    x["bankruptcyStockUsed"] = 24
    out = run(x)
    assert [p["aggregateStockBasis"] for p in out["remainingExchange"]["postings"]] == [32,12]
    assert [p["assets"][0]["recognized"] for p in out["creditorPayments"]] == [6,6,1]
    reversed_x = dict(x, parties=x["parties"][::-1], courtPayments=x["courtPayments"][::-1])
    rev = run(reversed_x)
    assert rev["remainingExchange"]["postings"][::-1] == out["remainingExchange"]["postings"]
    assert rev["creditorPayments"][::-1] == out["creditorPayments"]

    # Debtor 0 also receives boot and relief of debt. Both belong to its
    # retained exchange under the documented agreement.
    boot = deepcopy(x)
    boot["parties"][0].update(cash=5, debt=10, debtAllocation=[[0,10]])
    boot["parties"][0]["lots"][0]["value"] = 115
    assert run(boot)["code"] == "partialBankruptcy"
    boot["courtRetainedConsideration"] = [0]
    out = run(boot)
    first_post, second_post = out["remainingExchange"]["postings"]
    assert (first_post["lots"][0]["recognized"], first_post["lots"][0]["corporateBasis"],
            first_post["aggregateStockBasis"], second_post["aggregateStockBasis"]) == (5,37,22,12)
    assert out["creditorPayments"][0]["assets"][0]["recognized"] == 6

    # Keep an identified issuer warrant in the debtor's residual exchange.
    # Only the twenty common shares pay the creditor’s claim.
    for new_shares,rights in product((99,100),((20,0),(0,20),(5,15))):
        p = dict(first,stockValue=new_shares,issuedClasses=[dict(stockClass=0,shares=new_shares,value=new_shares)],
                 issuerPurchaseRights=dict(stockRights=rights[0],warrants=rights[1]),
                 lots=[dict(first["lots"][0],value=new_shares+20,basis=40)])
        plan = dict(base,parties=[p],courtPayments=[payment(0,1,20,10)],
                    holdings=[holding(0,new_shares-20),holding(2,20)],courtRetainedConsideration=[0])
        result = run(plan)
        item, = result["remainingExchange"]["postings"]
        assert result["creditorPayments"][0]["stockValue"]==20 and item["bootPropertyBasis"]==20
        if new_shares==100:
            assert (item["lots"][0]["recognized"],item["aggregateStockBasis"],item["corporateBootGain"])==(20,30,0)
        else:
            assert item["assetResults"]==[dict(lot=0,recognized=69,corporateBasis=99)] and item["corporateBootRealized"]==0
        assert run(dict(plan,courtRetainedConsideration=[]))["code"]=="partialBankruptcy"

    def court_report(owners,historical=False):
        return dict(acquirer=dict(name="Transferee",ownReturn=7),
                    transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in owners],
                    classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],
                    completeAttachmentsOn=[],grandfatheredAgreement=historical)
    for txn, historical in product((x,reversed_x,boot),(False,True)):
        filing = run(dict(txn,reporting=court_report((0,1),historical)))["reporting"]
        statements = {st["subject"]["name"]:st for st in filing["transferorStatements"]}
        assert set(statements) == {"0","1"} and filing["amountDenominator"] == 1
        has_boot = txn is boot
        for owner,v,b in [("0",95 if has_boot else 80,32),("1",16,12)]:
            st = statements[owner]
            amount = st["grandfatheredProperty"] if historical else st["property"]["recognized" if has_boot and owner=="0" else "other"]
            assert amount == dict(marketValue=v,adjustedBasis=b)
        corp = filing["corporationStatement"]
        if historical:
            assert corp["grandfatheredProperty"] == dict(marketValue=111 if has_boot else 96,adjustedBasis=44)
        elif has_boot:
            assert corp["property"]["recognized"] == dict(marketValue=95,adjustedBasis=32)
            assert corp["property"]["other"] == dict(marketValue=16,adjustedBasis=12)
        else:
            assert corp["property"]["other"] == dict(marketValue=96,adjustedBasis=44)

    # The same payment may consume a fractional interest of a homogeneous asset.
    frac = deepcopy(base)
    frac["parties"][0].update(issuedClasses=[dict(stockClass=0, shares=3, value=100)])
    frac.update(parties=[frac["parties"][0]], courtPayments=[dict(payment(0,1,1,0), assets=[], proRataLot=0)],
                holdings=[holding(0,2),holding(2,1)])
    q = run(frac)
    assert q["amountDenominator"] == 3
    event, = q["creditorPayments"]
    assert (event["shares"],event["stockValue"],event["assets"][0]["basis"]) == (1,100,40)
    retained, = q["remainingExchange"]["postings"]
    assert retained["assetResults"] == [dict(lot=0,recognized=120,corporateBasis=200)]

    # Three already-owned shares put the debtor above 80% after the same
    # delivery, with a two-thirds residual property interest on its statement.
    qualified_fraction = dict(frac,holdings=[holding(0,5),holding(2,1)],reporting=court_report((0,)))
    filing = run(qualified_fraction)["reporting"]
    assert filing["amountDenominator"] == 3
    assert filing["corporationStatement"]["property"]["other"] == dict(marketValue=200,adjustedBasis=80)

    # A documented §368(a)(1)(G) plan competes with §351. Court oversight
    # alone does not confer either §354 nonrecognition or the §108 exclusion.
    full = dict(base, parties=[first], holdings=[holding(2,100)], courtPayments=[payment(0,1,100,40)])
    full["courtPayments"][0]["claim"].update(holderBasis=90, security=True)
    for reorg, eligible, recognized, asset_basis, creditor_gain, stock_basis in [
        (False,False,60,100,10,100), (True,True,0,40,0,90), (True,False,None,None,None,None)
    ]:
        cond = dict(corporatePartiesAndContinuity=True, courtApprovedPlan=eligible,
                    substantiallyAllAssets=True, distributesAllProperties=True) if reorg else None
        out = run(dict(full, reorganizationPlan=reorg, courtG=cond,reporting=court_report(())))
        assert out["reporting"]["corporationStatement"] is None and out["reporting"]["transferorStatements"] == []
        c, = out["creditorPayments"]
        assert out["typeG"] == (True if eligible else None if reorg else False)
        assert c["debtorShareDispositionRecognized"] == (0 if not reorg or eligible else None)
        assert (c["assets"][0]["recognized"],c["assets"][0]["corporateBasis"],c["creditorRecognized"],
                c["creditorStockBasis"],c["taxableDischarge"]) == (recognized,asset_basis,creditor_gain,stock_basis,0)
    # The same $30 at-par purchaser note pays the same creditor while
    # either financing its own parcel or sharing one price with stock.
    for distinct, is_g, reverse in product((False, True), repeat=3):
        debtor, = full["parties"]
        if distinct:
            parcels = [dict(debtor["lots"][0]), dict(debtor["lots"][0], id=1, value=30, basis=10)]
        else:
            parcels = [dict(debtor["lots"][0], value=130, basis=50)]
        if reverse:
            parcels.reverse()
        pay = deepcopy(full["courtPayments"][0])
        pay.update(assets=[dict(lot=l["id"], value=l["value"], basis=l["basis"]) for l in parcels],
                   propertyLots=[22], noteAssetSources=[[22, 1 if distinct else 0]])
        pay["claim"].update(adjustedIssuePrice=130, holderBasis=90)
        debtor = dict(debtor, lots=parcels, otherBoot=30, distributedAssets=[dict(lot=22, value=30, basis=30)])
        cond = dict(corporatePartiesAndContinuity=True, courtApprovedPlan=True,
                    substantiallyAllAssets=True, distributesAllProperties=True)
        txn = dict(full, parties=[debtor], courtPayments=[pay], reorganizationPlan=is_g,
                   courtG=cond if is_g else None)
        out = run(txn)
        assert out["status"] == "courtPlan" and out["typeG"] is is_g, out
        creditor, = out["creditorPayments"]
        assert (creditor["creditorRecognized"], creditor["creditorStockBasis"]) == (
            (30, 90) if is_g else (40, 100)), creditor
        assert sum(a["recognized"] for a in creditor["assets"]) == (0 if is_g else 80), creditor
        assert sum(a["corporateBasis"] for a in creditor["assets"]) == (50 if is_g else 130), creditor
        invalid = dict(pay, noteAssetSources=[[22, 12345]])
        assert run(dict(txn, courtPayments=[invalid]))["code"] == "courtNoteSource"

    # The same $30 acquirer note can be a statutory replacement security.
    # Old stated principal determines which face amount is boot, independently
    # of the $130 adjusted issue price and the $90 adjusted basis.
    for old_principal, is_g in product((20,30,40),(False,True)):
        debtor, = full["parties"]
        assets = [dict(debtor["lots"][0],value=130,basis=50)]
        pay = deepcopy(full["courtPayments"][0])
        pay.update(assets=[dict(lot=0,value=130,basis=50)],propertyLots=[22],
                   noteAssetSources=[[22,0]], replacementSecurity=dict(lot=22,
                     oldStatedPrincipal=old_principal,newStatedPrincipal=30,surrenderedFairValue=130))
        pay["claim"].update(adjustedIssuePrice=130,holderBasis=90)
        debtor = dict(debtor,lots=assets,otherBoot=30,distributedAssets=[dict(lot=22,value=30,basis=30)])
        cond = dict(corporatePartiesAndContinuity=True,courtApprovedPlan=True,
                    substantiallyAllAssets=True,distributesAllProperties=True)
        transaction = dict(full,parties=[debtor],courtPayments=[pay],reorganizationPlan=is_g,
                           courtG=cond if is_g else None)
        answer = run(transaction)
        assert answer["typeG"] is is_g, answer
        credibility, = answer["creditorPayments"]
        den = answer["amountDenominator"]
        note = credibility["replacementSecurity"]
        assert credibility["creditorProperty"] == [], credibility
        q = min(old_principal,30)
        assert Fraction(note["amountTreatedAsBoot"],den) == (30-q if is_g else 30), note
        assert Fraction(credibility["creditorRecognized"],den) == (30-q if is_g else 40), credibility
        assert Fraction(credibility["creditorStockBasis"],den) == (
            Fraction(9000,100+q) if is_g else 100), credibility
        assert Fraction(note["basis"],den) == (Fraction(90*q,100+q)+30-q if is_g else 30), note
        if is_g:
            pending = run(dict(transaction,courtG=dict(cond,courtApprovedPlan=False)))
            pending_credit, = pending["creditorPayments"]
            assert pending["typeG"] is None and pending_credit["creditorRecognized"] is None, pending
            assert pending_credit["replacementSecurity"]["basis"] is None, pending_credit
        bad = deepcopy(transaction)
        bad["courtPayments"][0]["replacementSecurity"]["newStatedPrincipal"] = 29
        assert run(bad)["code"] == "courtReplacementSecurity"
        for surrendered_value in (120, 131):
            for evidence in (None, "", "Approved plan consideration and creditor payment ledger"):
                unequal = deepcopy(transaction)
                unequal["courtPayments"][0]["replacementSecurity"].update(
                    surrenderedFairValue=surrendered_value, exclusiveExchangeReference=evidence)
                reply = run(unequal)
                if is_g and surrendered_value == 120 and not evidence:
                    assert (reply["kind"], reply["code"]) == ("gap", "partialBankruptcy"), reply
                    assert "trace the value received" in reply["reason"], reply
                    continue
                [unequal_creditor] = reply["creditorPayments"]
                unequal_units = reply["amountDenominator"]
                for field in ("creditorRealized", "creditorRecognized", "grossDischarge"):
                    assert Fraction(unequal_creditor[field], unequal_units) == Fraction(credibility[field], den), reply
                unequal_note = unequal_creditor["replacementSecurity"]
                assert Fraction(unequal_note["amountTreatedAsBoot"], unequal_units) == Fraction(note["amountTreatedAsBoot"], den), reply
                if is_g and surrendered_value == 131:
                    issue = unequal_creditor["creditorBasisReview"]
                    assert (issue["kind"], issue["code"]) == ("gap", "partialBankruptcy"), issue
                    assert issue["authority"] == "§351(e)(2)", issue
                    assert "Reg. §1.358-2(a)(2)(iii)(A)" in issue["reason"], issue
                    assert unequal_creditor["creditorStockBasis"] is None and unequal_note["basis"] is None, reply
                    assert unequal_creditor["debtorShareDispositionRecognized"] == 0, reply
                    loss = deepcopy(unequal)
                    loss["courtPayments"][0]["claim"]["holderBasis"] = 150
                    loss_answer = run(loss)
                    [loss_creditor] = loss_answer["creditorPayments"]
                    assert Fraction(loss_creditor["creditorRealized"], loss_answer["amountDenominator"]) == -20, loss_answer
                    assert loss_creditor["creditorRecognized"] == 0, loss_answer
                    assert loss_creditor["creditorStockBasis"] is None, loss_answer
                else:
                    assert "creditorBasisReview" not in unequal_creditor, reply
                    assert Fraction(unequal_creditor["creditorStockBasis"], unequal_units) == Fraction(credibility["creditorStockBasis"], den), reply
                    assert Fraction(unequal_note["basis"], unequal_units) == Fraction(note["basis"], den), reply

    cash_plan = deepcopy(full)
    cash_plan.update(reorganizationPlan=True, courtG=dict(corporatePartiesAndContinuity=True,
                     courtApprovedPlan=True, substantiallyAllAssets=True, distributesAllProperties=True))
    cash_plan["parties"][0]["cash"] = 20
    cash_plan["parties"][0]["lots"][0]["value"] = 120
    pay, = cash_plan["courtPayments"]
    pay["assets"][0]["value"] = 120
    pay["claim"]["adjustedIssuePrice"] = 130
    for holder_basis, effect, ep in product((70,110,120,130), (False,True,None), (0,7,30,None)):
        pay["cash"] = dict(amount=20, dividendEffect=effect, ratableEP=ep)
        pay["claim"]["holderBasis"] = holder_basis
        out = run(cash_plan)
        event, = out["creditorPayments"]
        gain = min(20,max(0,120-holder_basis))
        dividend = (0 if gain == 0 or effect is False or ep == 0
                    else min(gain,ep) if effect is True and ep is not None else None)
        assert event["typeG"] is True
        assert (event["creditorRealized"],event["creditorRecognized"],event["creditorStockBasis"],
                event["creditorDividend"],event["creditorExchangeGain"]) == (
            120-holder_basis,gain,holder_basis+gain-20,dividend,None if dividend is None else gain-dividend)
        assert (event["stockValue"],event["cashPaid"],event["grossDischarge"],
                event["assets"][0]["recognized"],event["assets"][0]["corporateBasis"]) == (100,20,10,0,40)
    # One surrendered security, stock and a zero-principal common warrant.
    # Value and basis on the asset side are independent of the creditor basis.
    def warrant_plan(stock, warrant, cash, holder_basis, g=True):
        total = stock + warrant + cash
        warrant_basis = 8 if warrant else 0
        debtor = dict(first, stockValue=stock, cash=cash,
                      issuedClasses=[dict(stockClass=0, shares=stock, value=stock)],
                      issuerPurchaseRights=dict(stockRights=0, warrants=warrant),
                      lots=[dict(first["lots"][0], value=total, basis=40)])
        pay = payment(0,1,stock,40-warrant_basis)
        pay["assets"][0]["value"] = stock+cash
        if warrant:
            pay["commonWarrantAssets"] = [dict(lot=0, value=warrant, basis=warrant_basis)]
        pay["claim"].update(holderBasis=holder_basis, adjustedIssuePrice=total+10, security=True)
        pay["cash"] = dict(amount=cash, dividendEffect=False)
        return dict(base, parties=[debtor], holdings=[holding(2,stock)], bankruptcyStockUsed=stock,
                    courtPayments=[pay], reorganizationPlan=g, courtG=cash_plan["courtG"] if g else None)

    pair = []
    for warrant, cash in [(20,0),(0,20)]:
        outcome = run(warrant_plan(80,warrant,cash,60))
        claim, = outcome["creditorPayments"]
        pair.append(Fraction(claim["creditorRecognized"], outcome["amountDenominator"]))
    observed_input_pairs["creditorWarrantG"] = [int(n) for n in pair if n.denominator == 1]

    for stock,warrant,cash in [(80,20,0),(80,0,20),(81,19,0),(61,23,7)]:
        price = stock+warrant+cash
        for hb in (0,60,price-1,price,price+1):
            result = run(warrant_plan(stock,warrant,cash,hb))
            assert result["typeG"] is True, result
            event, = result["creditorPayments"]
            d = result["amountDenominator"]
            gain = min(cash,max(0,price-hb))
            basis = hb+gain-cash
            assert event["stockValue"] == stock*d and event["commonWarrantValue"] == warrant*d
            assert event["shares"] == stock and event["creditorBasisDenominator"] == 1
            assert event["creditorRealized"] == (price-hb)*d and event["creditorRecognized"] == gain*d
            assert Fraction(event["creditorStockBasis"],d) == Fraction(basis*stock,stock+warrant)
            assert Fraction(event["creditorWarrantBasis"],d) == Fraction(basis*warrant,stock+warrant)
            assert sum(a["corporateBasis"] for a in event["assets"]) == 40*d
            assert all(a["recognized"] == 0 for a in event["assets"])
            assert event["grossDischarge"] == 10*d and event["taxableDischarge"] == 0

    ordinary = warrant_plan(80,20,0,60,False)
    outcome = run(ordinary)
    claim, = outcome["creditorPayments"]
    assert [claim[k] for k in ("creditorRecognized","creditorStockBasis","creditorWarrantBasis")] == [40,80,20]
    assert [(a["recognized"],a["corporateBasis"]) for a in claim["assets"]] == [(48,80)]
    issuer, = outcome["remainingExchange"]["postings"]
    assert issuer["assetResults"] == [dict(lot=0,recognized=12,corporateBasis=20)]

    # The old shareholder takes all 80 voting shares. Only the creditor's
    # warrant-funded slice belongs to its G exchange, with no creditor cap-table row.
    only = warrant_plan(80,20,0,14)
    only["courtPayments"][0].update(shares=0, assets=[], stockClass=91)
    only["courtPayments"][0]["claim"]["adjustedIssuePrice"] = 30
    only.update(bankruptcyStockUsed=0, holdings=[holding(4,80)], assetPlan=dict(target=0,acquirer=9,
        stockClass=0,shareholders=[dict(owner=4,sharesReceived=80,cash=0,acquirerLots=[],targetProperty=[],
        blocks=[dict(block=3,value=80,basis=36)],dividendEffect=False)]))
    outcome = run(only)
    assert outcome["typeG"] is True, outcome
    claim, = outcome["creditorPayments"]
    assert [claim[k] for k in ("shares","stockValue","creditorStockBasis","creditorWarrantBasis",
                                "creditorRealized","creditorRecognized","grossDischarge")] == [0,0,0,14,6,0,10]
    assert outcome["remainingExchange"]["status"] == "assetReorganization"
    ordinary_only = dict(only, courtG=None, reorganizationPlan=False, assetPlan=None, holdings=[holding(0,80)])
    outcome = run(ordinary_only)
    claim, = outcome["creditorPayments"]
    assert claim["creditorRecognized"] == 6 and claim["creditorWarrantBasis"] == 20 and claim["assets"] == []
    assert outcome["remainingExchange"]["postings"][0]["lots"][0]["recognized"] == 20
    assert run(dict(ordinary_only,bankruptcyStockUsed=20))["code"] == "courtPaymentTotal"

    # The debtor keeps an additional $10 of issuer warrants. All $30 are §351
    # boot on its retained property; the recipient of the $20 warrants has no votes for them.
    for retained_stock in (79,80):
        txn = warrant_plan(100,20,0,60,False)
        debtor, = txn["parties"]
        debtor["issuerPurchaseRights"]["warrants"] = 30
        debtor["lots"][0].update(value=130,basis=40)
        claim, = txn["courtPayments"]
        paid = 100-retained_stock
        claim.update(shares=paid,assets=[dict(lot=0,value=paid,basis=8)])
        txn.update(holdings=[holding(0,retained_stock),holding(2,paid)],
                   bankruptcyStockUsed=paid,courtRetainedConsideration=[0])
        outcome = run(txn)
        remaining = outcome["remainingExchange"]
        assert remaining["status"] == ("qualified" if retained_stock == 80 else "taxable"), outcome
        post, = remaining["postings"]
        if retained_stock == 80:
            assert post["aggregateStockBasis"] == 32 and post["lots"][0]["recognized"] == 30
        else:
            assert post["assetResults"] == [dict(lot=0,recognized=77,corporateBasis=109)]
        assert run(dict(txn,courtRetainedConsideration=[]))["code"] == "partialBankruptcy"

    pending = warrant_plan(80,20,0,60)
    pending["courtPayments"][0]["claim"]["security"] = False
    outcome = run(dict(pending,reporting=court_report(())))
    claim, = outcome["creditorPayments"]
    assert outcome["typeG"] is None and outcome["remainingExchange"]["code"] == "partialBankruptcy"
    assert outcome["reporting"]["code"] == "compoundReporting"
    assert [claim[k] for k in ("creditorRecognized","creditorStockBasis","creditorWarrantBasis")] == [40,80,20]
    for bad, code in [([], "courtWarrantSource"), ([dict(lot=3,value=20,basis=8)], "courtWarrantSource"),
                      ([dict(lot=0,value=0,basis=8)], "courtWarrantSource"),
                      ([dict(lot=0,value=10,basis=4)]*2, "courtWarrantSource"),
                      ([dict(lot=0,value=21,basis=8)], "courtWarrantValue")]:
        txn = deepcopy(ordinary)
        txn["courtPayments"][0]["commonWarrantAssets"] = bad
        assert run(txn)["code"] == code
    assert run(dict(ordinary,bankruptcyStockUsed=100))["code"] == "courtPaymentTotal"

    # Replace part or all of the $20 cash boot with an identified corporate
    # asset. Creditor stock basis depends on total boot. Acquirer realization
    # and creditor basis depend on the delivered asset itself.
    for prop, asset_basis, claim_basis in product((1,10,20),(0,8,25),(80,109,120,125)):
        plan = deepcopy(cash_plan)
        debtor, = plan["parties"]
        creditor, = plan["courtPayments"]
        debtor.update(cash=20-prop,otherBoot=prop,distributedAssets=[dict(lot=51,value=prop,basis=asset_basis)])
        creditor.update(propertyLots=[51],cash=dict(amount=20-prop,dividendEffect=True,ratableEP=3))
        creditor["claim"]["holderBasis"] = claim_basis
        event, = run(plan)["creditorPayments"]
        gain = min(20,max(0,120-claim_basis))
        assert event["stockValue"] == 100 and event["cashPaid"] == 20-prop
        assert (event["creditorRecognized"],event["creditorStockBasis"],event["creditorDividend"]) == (
            gain,claim_basis+gain-20,min(3,gain))
        assert event["creditorProperty"] == [dict(lot=51,recipientBasis=prop,corporateRealized=prop-asset_basis,
                                                  recognized311=None)]
        assert event["assets"][0]["recognized"] == 0 and event["assets"][0]["corporateBasis"] == 40
    # The debtor conveys the equipment to Newco, but delivers pledged land
    # from its own balance sheet directly to the holder of a recourse claim.
    # Asset price is 100, claim consideration is 115, and only stock worth
    # 100 is counted by §351(e)(2). Land basis never enters Newco's books.
    for g, security, land_basis, allowed, hb in product((False,True),(False,True),(5,15,20),(True,False,None),(80,108,125)):
        z = deepcopy(full)
        if g:
            z.update(reorganizationPlan=True,courtG=dict(cash_plan["courtG"]))
        pay = z["courtPayments"][0]
        pay["debtorCollateral"]=[dict(lot=81,value=15,basis=land_basis,lossAllowed=allowed)]
        pay["claim"].update(security=security,holderBasis=hb,adjustedIssuePrice=120,allowableHolderLoss=True)
        pay["cash"]=dict(amount=0,dividendEffect=True,ratableEP=4)
        event, = run(z)["creditorPayments"]
        evidence = True if g and security else None if g else False
        assert event["typeG"] is evidence and event["stockValue"]==100
        assert event["grossDischarge"]==5 and event["taxableDischarge"]==0
        assert event["creditorRealized"]==115-hb and len(event["assets"])==1
        gross = 15-land_basis
        recognized = gross if gross>=0 or allowed is True else 0 if allowed is False else None
        assert event["debtorCollateral"]==[dict(lot=81,creditorBasis=15,debtorRealized=gross,debtorRecognized=recognized)]
        gain = min(15,max(0,115-hb))
        if evidence:
            assert (event["creditorRecognized"],event["creditorStockBasis"],event["creditorDividend"])==(gain,hb+gain-15,min(gain,4))
        elif evidence is False or not security:
            assert (event["creditorRecognized"],event["creditorStockBasis"])==(115-hb,100)
    for reused in (0,51):
        collision = deepcopy(plan)
        collision["courtPayments"][0]["debtorCollateral"]=[dict(lot=reused,value=3,basis=1)]
        assert run(collision)["code"]=="courtCollateralIdentity"
    z = deepcopy(frac)
    z["courtPayments"][0]["debtorCollateral"]=[dict(lot=81,value=2,basis=1)]
    fractional = run(z)
    d = fractional["amountDenominator"]
    event, = fractional["creditorPayments"]
    assert Fraction(event["stockValue"],d)==Fraction(100,3)
    assert Fraction(event["debtorCollateral"][0]["creditorBasis"],d)==2
    assert Fraction(event["creditorRealized"],d)==Fraction(100,3)+2-6

    # Court-approved direct G. The claimant receives 40 shares, 10 in cash
    # and 8 of debtor land. Old shareholders receive the other 60 shares,
    # 10 in cash and 4 of target-owned property. The shareholder's exchange
    # establishes the §354/356 distribution even for a nonsecurity claim.
    mixed_g = deepcopy(cash_plan)
    mixed_g["parties"][0]["lots"][0]["basis"]=60
    debtor_payment = mixed_g["courtPayments"][0]
    debtor_payment.update(shares=40,assets=[dict(lot=0,value=50,basis=25)],
                          cash=dict(amount=10,dividendEffect=False),debtorCollateral=[dict(lot=81,value=8,basis=2)])
    debtor_payment["claim"].update(adjustedIssuePrice=68,holderBasis=20)
    equity = dict(owner=4,sharesReceived=60,cash=10,acquirerLots=[],
                  targetProperty=[dict(lot=82,value=4,basis=1)],blocks=[dict(block=3,value=74,basis=50)],
                  dividendEffect=False)
    mixed_g.update(assetPlan=dict(target=0,acquirer=9,stockClass=0,shareholders=[equity]),
                   holdings=[holding(2,40),holding(4,60)])
    # Replace the shareholder's $10 cash with the debtor's same-price
    # at-par acquirer note, independently traced to the retained price.
    funded = dict(lot=0, principal=10, qualifyingDebt=0, otherDebt=0,
                  sellingCosts=0, recapture=0, method="eligible",
                  receipts=[dict(date=20270630, principal=10, interestIncome=1)])
    note_plan = deepcopy(mixed_g)
    note_plan["parties"][0].update(cash=10, otherBoot=10,
        purchaseNote=dict(due=20270630, useProposed351=False, lots=[funded]))
    note_plan["assetPlan"]["shareholders"][0].update(cash=0, acquirerLots=[83])
    undecided = run(note_plan)
    assert undecided["status"] == "courtPlan" and undecided["typeG"] is None, undecided
    assert undecided["remainingExchange"]["code"] == "courtRetainedNoteDelivery", undecided
    known_payment, = undecided["creditorPayments"]
    den = undecided["amountDenominator"]
    assert Fraction(known_payment["stockValue"],den) == 40, known_payment
    assert Fraction(known_payment["cashPaid"],den) == 10, known_payment
    source, = known_payment["assets"]
    assert (Fraction(source["value"],den),Fraction(source["basis"],den)) == (50,25), source
    note_plan["courtG"]["retainedNoteDistributions"] = [[0, 83]]
    known = run(note_plan)
    assert known["status"] == "courtPlan" and known["typeG"] is True, known
    direct = known["remainingExchange"]
    assert direct["status"] == "assetReorganization", direct
    known_holder, = direct["merger"]["shareholders"]
    paid_in_cash, = run(mixed_g)["remainingExchange"]["merger"]["shareholders"]
    assert (known_holder["recognized"], known_holder["blocks"][0]["replacementBasis"]) == (
        paid_in_cash["recognized"], paid_in_cash["blocks"][0]["replacementBasis"]), known_holder
    unexpected_delivery = dict(note_plan["courtG"], retainedNoteDistributions=[[0, 89]])
    assert run(dict(note_plan, courtG=unexpected_delivery))["code"] == "courtRetainedNoteDistribution"

    for security, same_owner, outside in product((False,True),(False,True),(0,99,100)):
        z = deepcopy(mixed_g)
        z["courtPayments"][0]["claim"]["security"]=security
        if same_owner:
            z["assetPlan"]["shareholders"][0]["owner"]=2
            z["holdings"]=[holding(2,100)]
        if outside:
            z["parties"].append(dict(first,id=7,stockValue=outside,
                lots=[dict(first["lots"][0],id=7,value=outside,basis=15)],
                issuedClasses=[dict(stockClass=0,shares=outside,value=outside)]))
            z["holdings"].append(holding(7,outside))
        z["reporting"]=court_report((7,) if outside else ())
        result = run(z)
        assert result["status"]=="courtPlan" and result["typeG"] is True, result
        claim, = result["creditorPayments"]
        assert (claim["grossDischarge"],claim["stockValue"],claim["creditorRealized"],
                claim["creditorRecognized"],claim["creditorStockBasis"]) == (10,40,38,18 if security else 38,20 if security else 40)
        assert claim["debtorCollateral"][0]["debtorRecognized"]==6
        rem = result["remainingExchange"]
        merger = rem["merger"]
        assert merger["reorganizationType"]=="G" and merger["targetDistributionGain"]==3
        assert merger["acquiredAssets"]==[dict(lot=0,basis=35)] and claim["assets"][0]["corporateBasis"]==25
        owner, = merger["shareholders"]
        assert owner["recognized"]==14 and owner["blocks"][0]["replacementBasis"]==50
        expected_filing = None
        if outside:
            assert rem["companion"]["status"]==("qualified" if outside==100 else "taxable")
            if outside==100: expected_filing=dict(marketValue=100,adjustedBasis=15)
        else:
            assert rem["companion"] is None
        stmt = result["reporting"]["corporationStatement"]
        assert (stmt["property"]["other"] if stmt else None)==expected_filing
    # A complete Type G distribution under §354(b)(1) preserves the
    # remaining asset's carryover basis even when its assumed debt exceeds it.
    indebted_g = deepcopy(mixed_g)
    debtor = indebted_g["parties"][0]
    debtor["debt"] = 40
    debtor["lots"][0]["value"] += 40
    indebted_g["courtRetainedConsideration"] = [0]
    outcome = run(indebted_g)
    assert outcome["typeG"] is True and outcome["remainingExchange"]["status"] == "assetReorganization", outcome
    merger = outcome["remainingExchange"]["merger"]
    assert merger["targetExchangeGain"] == 0 and merger["targetDistributionGain"] == 3, merger
    assert merger["acquiredAssets"] == [dict(lot=0,basis=35)], merger
    for omitted in ("substantiallyAllAssets", "distributesAllProperties"):
        incomplete = run(dict(indebted_g,courtG=dict(indebted_g["courtG"], **{omitted: False})))
        assert incomplete["typeG"] is None and incomplete["remainingExchange"]["code"] == "partialBankruptcy", incomplete

    # All three origins coexist. Newco contributes a second boot property,
    # the target distributes it unchanged to its old stockholder, and the
    # pledged land continues to pass directly to the creditor.
    z = deepcopy(mixed_g)
    z["parties"][0].update(cash=10,otherBoot=10,distributedAssets=[dict(lot=85,value=10,basis=6)])
    z["assetPlan"]["shareholders"][0].update(cash=0,acquirerLots=[85])
    z["assetPlan"]["statutoryMerger"]=True
    z["assetPlan"]["commonRequirements"]=True
    resp = run(z)["remainingExchange"]
    merger = resp["merger"]
    assert merger["reorganizationType"]=="G" and "(G)" in resp["authority"]
    owner, = merger["shareholders"]
    assert {q["lot"]:(q["sourceCorporation"],q["acquirerRealized"],q["targetDistributionGain"])
            for q in owner["property"]}=={82:(0,0,3),85:(9,4,0)}
    z = deepcopy(mixed_g)
    z["holdings"]=[holding(2,99),holding(5,1)]
    z["assetPlan"]["shareholders"][0]["owner"]=2
    assert run(z)["code"]=="courtFinalOwner"
    z = deepcopy(mixed_g)
    z["assetPlan"]["shareholders"][0]["targetProperty"][0]["lot"]=81
    assert run(z)["code"]=="courtCollateralIdentity"
    z = deepcopy(mixed_g)
    z["courtG"]["substantiallyAllAssets"]=False
    pending = run(z)
    assert pending["typeG"] is None and pending["remainingExchange"]["code"]=="partialBankruptcy"
    assert pending["creditorPayments"][0]["grossDischarge"]==10
    print("108 recourse-collateral combinations, fractional posting and 12 mixed creditor/shareholder G plans passed")

    # Reg. §1.1017-1(b)(2): discharged debts of 20 and 80, with 40 used
    # on earlier attributes. Exactly 12 and 48 advance to the basis stage.
    def attr(id, kind, year, amount, **extra):
        return dict(id=id,kind=kind,year=year,amount=amount,**extra)
    ledger = dict(debtor=0,electedBasisFirst=0,eligibleDepreciableBasis=0,additionalDischarges=[[9,80]],
        attributes=[attr(1,"operatingLoss",2025,10),attr(2,"operatingLoss",2020,3),attr(3,"operatingLoss",2019,7),
                    attr(4,"businessCredit",2023,4,creditOrder=2),attr(5,"businessCredit",2024,1,creditOrder=1),
                    attr(6,"minimumTaxCredit",2026,1),attr(7,"capitalLoss",2025,2)])
    tax = deepcopy(full)
    tax["courtPayments"][0]["claim"]["adjustedIssuePrice"]=120
    for rev in (False,True):
        out = run(dict(tax,courtTaxYears=[dict(ledger,attributes=ledger["attributes"][::-1] if rev else ledger["attributes"])]))
        row, = out["attributeReductions"]
        assert out["attributeReviews"]==[] and row["totalExcluded"]==100
        assert [r["opening"]["id"] for r in row["reductions"]]==[1,3,2,5,4,6,7]
        assert [(r["claimId"],r["appliedBeforeOrdinaryBasis"],r["remainingForOrdinaryBasis"]) for r in row["byDebt"]]==[(1,8,12),(9,32,48)]
        assert row["remainingForBasisAndLaterAttributes"]==60
    # Vary the election, the exclusion and which credit consumes the residual.
    # Use Fractions to check a one- or two-dollar discharge against a credit.
    for gross,elected,credit in product(range(7),(0,1),("businessCredit","minimumTaxCredit")):
        if elected>gross: continue
        z = deepcopy(tax)
        z["courtPayments"][0]["claim"]["adjustedIssuePrice"]=100+gross
        r = attr(7,credit,2026 if credit=="minimumTaxCredit" else 2025,1)
        if credit=="businessCredit": r["creditOrder"]=1
        account = dict(ledger,electedBasisFirst=elected,eligibleDepreciableBasis=2,additionalDischarges=[],attributes=[r])
        out = run(dict(z,courtTaxYears=[account],reporting=court_report(())))
        row, = out["attributeReductions"]
        cut, = row["reductions"]
        d = out["amountDenominator"]
        use = min(3,gross-elected)
        assert Fraction(cut["reduction"],d)==Fraction(use,3) and Fraction(cut["remaining"],d)==1-Fraction(use,3)
        assert Fraction(row["remainingForBasisAndLaterAttributes"],d)==gross-elected-use
        assert out["reporting"]["corporationStatement"] is None
    # Actual claim evidence can distinguish an insolvency exclusion from
    # another exclusion. A missing finding leaves the underlying exchange visible.
    z = deepcopy(tax)
    z["courtPayments"][0]["claim"].update(title11Discharge=False,otherExcluded=15)
    out = run(dict(z,courtTaxYears=[ledger]))
    assert out["creditorPayments"][0]["taxableDischarge"]==5
    assert out["attributeReductions"]==[] and out["attributeReviews"][0]["review"]["code"]=="courtExclusionCategory"
    noted = dict(ledger,subjectFromOtherExclusions=[[1,15]])
    informed = run(dict(z,courtTaxYears=[noted]))
    assert Fraction(informed["attributeReductions"][0]["totalExcluded"],informed["amountDenominator"])==95
    assert run(dict(z,courtTaxYears=[dict(noted,subjectFromOtherExclusions=[[1,16]])]))["code"]=="courtExclusionTrace"
    z["courtPayments"][0]["claim"]=None
    assert run(dict(z,courtTaxYears=[ledger]))["attributeReviews"][0]["review"]["code"]=="courtExcludedPrincipal"
    assert run(dict(tax,courtTaxYears=[ledger,ledger]))["code"]=="courtTaxYearDebtor"
    assert run(dict(tax,courtTaxYears=[dict(ledger,additionalDischarges=[[1,4]])]))["code"]=="courtTaxYearLedger"
    assert run(dict(tax,courtTaxYears=[dict(ledger,electedBasisFirst=1)]))["code"]=="courtTaxYearLedger"
    assert run(dict(base,courtTaxYears=[ledger]))["code"]=="courtTaxYearContext"
    # Reg. §1.1017-1(c)(3) example. The $10 election leaves a $20
    # ordinary basis limit (100 - 10 - 70), even with another $90 of COD.
    def parcel(id, kind, basis, claim=None):
        return dict(lot=id,category=kind,basis=basis,securedClaim=claim)
    schedule = dict(adjustedBasisAndMoneyAfterDischarge=100,liabilitiesAfterDischarge=70,
        property=[parcel(12,"otherBusinessOrInvestment",45),parcel(13,"otherBusinessOrInvestment",45)],
        passiveLoss=0,passiveCredit=0,foreignCredits=[])
    tax100 = deepcopy(tax)
    tax100["courtPayments"][0]["claim"]["adjustedIssuePrice"]=200
    empty = dict(ledger,electedBasisFirst=10,eligibleDepreciableBasis=80,attributes=[],additionalDischarges=[])
    def late(z, account, profile):
        out = run(dict(z,courtTaxYears=[dict(account,ordinaryBasisRegister=profile)]))
        assert "attributeReductions" in out, out
        return out["attributeReductions"][0]["laterAttributes"],out["amountDenominator"]
    end,d = late(tax100,empty,schedule)
    assert (end["ordinaryBasisLimit"],end["basisReduction"],end["permanentlyExcludedExcess"])==(20,20,70)
    assert [r["remaining"] for r in end["property"]]==[35,35]

    # Keep the physical closing lien and both opening bases fixed. Section
    # 1.1017-1(d) changes which tier bears the same $30 reduction.
    tax30 = deepcopy(tax)
    tax30["courtPayments"][0]["claim"]["adjustedIssuePrice"] = 130
    account30 = dict(empty,electedBasisFirst=0)
    def event(added, purpose=None, date=20241230, order=0):
        return dict(date=date,added=added,order=order,principalBasisPurpose=purpose)
    def lien(*changes, lot=12, claim=1, discharge=None, real=True):
        return dict(lot=lot,claimId=claim,dischargeDate=discharge or tax30["date"],
                    realProperty=real,changes=list(changes))
    def collateral_book(pledged, histories, machine=40):
        building = parcel(12,"securedReal",60,1) if pledged else parcel(12,"otherBusinessOrInvestment",60)
        return dict(schedule,property=[building,parcel(13,"otherBusinessOrInvestment",machine),
                    parcel(14,"inventoryOrReceivables",2)],securityHistory=histories)
    def remaining(post,unit):
        return {b["lot"]:Fraction(b["remaining"],unit) for b in post["property"]}
    pair = []
    for added in (True,False):
        for purpose in (False,True,None):
            book = collateral_book(added,[lien(event(added,purpose))])
            result,d = late(tax30,account30,book)
            assert result["basisReduction"]==30*d and result["permanentlyExcludedExcess"]==0
            outcomes = {bool(s["securedLiens"]):remaining(s,d) for s in result["securityOutcomes"]}
            alternatives = (True,False) if purpose is None else (added != purpose,)
            assert set(outcomes)==set(alternatives)
            for pledged,values in outcomes.items():
                assert values=={12:30 if pledged else 42,13:40 if pledged else 28,14:2}
            if purpose is None:
                assert result["property"] is None and result["propertyReview"]["code"]=="courtLienPurpose"
                assert [(b["lot"],b["remaining"]["minimum"],b["remaining"]["maximum"]) for b in result["parcelBounds"]]==[
                    (12,30*d,42*d),(13,28*d,40*d),(14,2*d,2*d)]
                assert result["determinedWhenPartial"]==[dict(lot=14,reduction=0,remaining=2*d)]
            elif added:
                pair.append(int(remaining(result,d)[12]))
    observed_input_pairs["changedCourtSecurity"] = pair
    for date,expected in ((20240629,30),(20240630,42),(20240701,42),(tax30["date"],42)):
        result,d = late(tax30,account30,collateral_book(True,[lien(event(True,True,date))]))
        assert remaining(result,d)[12]==expected
    # For a March 1 discharge, the intervening leap day is outside the
    # preceding civil year. A fixed 365/366-day shortcut can misclassify it.
    march = dict(tax30,date=20250301)
    for date,expected in ((20240229,30),(20240301,42)):
        result,d = late(march,account30,collateral_book(True,[lien(event(True,True,date),discharge=march["date"])]))
        assert remaining(result,d)[12]==expected
    # A later commercial act settles the earlier unknown. Reversing storage
    # order must preserve the outcome even for two changes on the same date.
    steps = [event(True),event(False,False,order=1)]
    for ordered in (steps,steps[::-1]):
        result,d = late(tax30,account30,collateral_book(False,[lien(*ordered)]))
        assert remaining(result,d)[12]==42 and len(result["securityOutcomes"])==1
    result,d = late(tax30,account30,collateral_book(True,[lien(event(True))],machine=41))
    assert {remaining(o,d)[12] for o in result["securityOutcomes"]}=={30,60-Fraction(1800,101)}
    for histories in ([lien()], [lien(event(False))], [lien(event(True),event(True,order=1))],
                      [lien(event(True),event(False))], [lien(event(True,date=20250229))],
                      [lien(event(True,date=20250701))], [lien(event(True),discharge=20250629)],
                      [lien(event(True),real=False)], [lien(event(True),lot=999)], [lien(event(True),claim=999)],
                      [lien(event(True)),lien(event(True))]):
        book = collateral_book(True,histories)
        assert run(dict(tax30,courtTaxYears=[dict(account30,ordinaryBasisRegister=book)]))["code"]=="courtLienHistory"
    # Independent liens can generate four distinct effective registers.
    # Each must match a run supplied with its fully adjudicated findings.
    histories = [lien(event(True)),lien(event(False),lot=13,real=False)]
    possible = {}
    for a,b in product((True,False),repeat=2):
        known = [lien(event(True,a)),lien(event(False,b),lot=13,real=False)]
        out,d = late(tax30,account30,collateral_book(True,known))
        possible[tuple(map(tuple,out["securityOutcomes"][0]["securedLiens"]))] = remaining(out,d)
    assert len(possible)==4
    for order in (histories,histories[::-1]):
        out,d = late(tax30,account30,collateral_book(True,order))
        assert {tuple(map(tuple,o["securedLiens"])):remaining(o,d) for o in out["securityOutcomes"]}==possible
    # A separate excluded discharge uses its own anniversary.
    separate = dict(account30,additionalDischarges=[[9,10]])
    book = collateral_book(False,[lien(event(False,True,20240830),claim=9,discharge=20251030)])
    out,d = late(tax30,separate,book)
    assert out["securityOutcomes"][0]["securedLiens"]==[]

    # Corporate partner owns a $60 investment partnership interest and a $40
    # machine. Holding both physical liens empty, switch the $30 additional
    # discharge from its direct unsecured debt to its partnership COD share.
    no_personal_cod = deepcopy(tax)
    no_personal_cod["courtPayments"][0]["claim"]["adjustedIssuePrice"] = 100
    partner_year = dict(account30,additionalDischarges=[[9,30]])
    plain = collateral_book(False,[])
    pair = []
    for trace in ([],[[12,9]]):
        out,d = late(no_personal_cod,partner_year,dict(plain,partnershipDischarges=trace))
        values = remaining(out,d)
        assert values == ({12:30,13:40,14:2} if trace else {12:42,13:28,14:2})
        assert out["basisReduction"]==30*d
        pair.append(int(values[12]))
    observed_input_pairs["partnershipCourtDebt"] = pair
    # Disregarding a recent physical release or honoring it yields the same
    # outside-basis deduction because the partnership attribution still applies.
    history = [lien(event(False),lot=12,claim=9,real=False)]
    out,d = late(no_personal_cod,partner_year,dict(plain,securityHistory=history,partnershipDischarges=[[12,9]]))
    assert len(out["securityOutcomes"])==1 and remaining(out,d)[12]==30 and out["propertyReview"] is None
    partner_debts = dict(partner_year,additionalDischarges=[[9,11],[10,19]])
    out,d = late(no_personal_cod,partner_debts,dict(plain,partnershipDischarges=[[12,9],[12,10]]))
    assert remaining(out,d)=={12:30,13:40,14:2}
    for trace in ([[12,1]],[[12,9],[13,9]],[[12,42]],[[14,9]],[[900,9]]):
        account = dict(partner_year,ordinaryBasisRegister=dict(plain,partnershipDischarges=trace))
        assert run(dict(no_personal_cod,courtTaxYears=[account]))["code"]=="courtPartnershipDischarge"
    # Pledged realty and personalty precede other business assets, inventory
    # and personal-use assets. Permute the register independently of legal order.
    pools = [("securedReal",10),("securedPersonal",20),("otherBusinessOrInvestment",15),
             ("inventoryOrReceivables",12),("personalUse",9)]
    for amount,reverse in product((0,2,10,18,30,37,46,58,70),(False,True)):
        lots = [parcel(20+j,k,b,1 if j<2 else None) for j,(k,b) in enumerate(pools)]
        if reverse: lots.reverse()
        reg = dict(schedule,liabilitiesAfterDischarge=0,property=lots)
        z = deepcopy(tax)
        z["courtPayments"][0]["claim"]["adjustedIssuePrice"]=100+amount
        result,d = late(z,dict(empty,electedBasisFirst=0),reg)
        observed = {r["lot"]:Fraction(r["reduction"],d) for r in result["property"]}
        left = amount
        for j,(_,basis) in enumerate(pools):
            expected = min(left,basis)
            assert observed[20+j]==expected
            left-=expected
        assert result["permanentlyExcludedExcess"]==left*d
    # The two secured debts have $12 and $48 left. After the trace to
    # each claim's own realty, A's residual $2 reaches the general class.
    established = dict(kind="bindingFederalTaxDetermination",reference="Stipulated tax determination for this fixture")
    profile = dict(schedule,ordinaryBasisAuthority=established,adjustedBasisAndMoneyAfterDischarge=200,liabilitiesAfterDischarge=0,
        property=[parcel(50,"securedReal",10,1),parcel(51,"securedReal",100,9),parcel(52,"otherBusinessOrInvestment",48)])
    end,d = late(tax,ledger,profile)
    cuts = {r["lot"]:Fraction(r["reduction"],d) for r in end["property"]}
    assert cuts=={50:10,51:48+Fraction(52,50),52:Fraction(48,50)} and end["basisReduction"]==60*d
    capped = dict(profile,liabilitiesAfterDischarge=170)
    end,d = late(tax,ledger,capped)
    assert end["property"] is None and end["propertyReview"]["code"]=="courtSecuredBasis"
    assert end["basisReduction"]==30*d and end["permanentlyExcludedExcess"]==30*d
    end,d = late(tax,ledger,dict(capped,ordinaryBasisByClaim=[[1,8],[9,22]]))
    assert [Fraction(r["reduction"],d) for r in end["property"]]==[8,22,0]
    # A separate machine is retained in the exchange. Removing the $8/$22
    # attribute allocation may change the monetary unit, so compare fractions.
    for retained,expected in ((399,299),(400,0)):
        for account in [capped,dict(capped,ordinaryBasisByClaim=[[1,8],[9,22]])]:
            z = deepcopy(tax)
            debtor, = z["parties"]
            debtor["lots"].append(dict(debtor["lots"][0],id=70,value=retained,basis=100))
            debtor["stockValue"] += retained
            debtor["issuedClasses"][0].update(shares=100+retained,value=100+retained)
            z["holdings"].append(holding(debtor["id"],retained))
            out = run(dict(z,courtTaxYears=[dict(ledger,ordinaryBasisRegister=account)]))
            unit = out["amountDenominator"]
            credit, = out["creditorPayments"]
            assert Fraction(credit["stockValue"],unit)==100 and Fraction(credit["assets"][0]["recognized"],unit)==60
            rem = out["remainingExchange"]
            assert rem["status"]==("qualified" if retained==400 else "taxable")
            party, = rem["postings"]
            parcel_result, = party["lots"] if retained==400 else party["assetResults"]
            assert parcel_result["lot"]==70 and Fraction(parcel_result["recognized"],unit)==expected
    # Independently distribute a feasible $30 cap between the two claims.
    # The public uncertainty result must contain every completion; if neither
    # claim can spill, each reported endpoint is attained.
    def oracle_opening(rows, allocations, additional_liens=()):
        opening = {row["lot"]:Fraction(row["basis"]) for row in rows}
        remaining = opening.copy()
        def apply(ids, funds):
            pool = sum(remaining[i] for i in ids)
            used = min(pool, funds)
            if pool:
                for i in ids:
                    remaining[i] *= (pool-used)/pool
            return funds-used
        rest = 0
        for claim,amount in allocations:
            for category in ("securedReal","securedPersonal"):
                ids = [row["lot"] for row in rows if row["category"]==category and
                       (row.get("securedClaim")==claim or (row["lot"],claim) in additional_liens)]
                amount = apply(ids,amount)
            rest += amount
        for categories in (("securedReal","securedPersonal","otherBusinessOrInvestment"),
                           ("inventoryOrReceivables",),("personalUse",)):
            rest = apply([row["lot"] for row in rows if row["category"] in categories],rest)
        return remaining
    for own_real,own_personal,other_security,reverse in product((3,6),(0,20),(8,45),(False,True)):
        props = [parcel(60,"securedReal",own_real,1),parcel(61,"securedReal",6,1),
                 parcel(62,"securedPersonal",own_personal,1),parcel(63,"securedReal",other_security,9),
                 parcel(64,"otherBusinessOrInvestment",48),parcel(65,"inventoryOrReceivables",10)]
        if reverse: props.reverse()
        reg = dict(capped,property=props)
        end,d = late(tax,ledger,reg)
        bounds = {row["lot"]:(Fraction(row["remaining"]["minimum"],d),
                              Fraction(row["remaining"]["maximum"],d)) for row in end["parcelBounds"]}
        assert len(bounds)==len(props)
        values = [oracle_opening(props,[(1,Fraction(k,2)),(9,30-Fraction(k,2))]) for k in range(25)]
        for lot,(lo,hi) in bounds.items():
            amounts = [v[lot] for v in values]
            assert 0 <= lo <= min(amounts) <= max(amounts) <= hi, (reg,lot,lo,hi,amounts)
            assert (lo,hi) == (min(amounts),max(amounts))
        fixed = {a["lot"]:Fraction(a["remaining"],d) for a in end["determinedWhenPartial"]}
        assert fixed=={i:lo for i,(lo,hi) in bounds.items() if lo==hi}
        actual,da = late(tax,ledger,dict(reg,ordinaryBasisByClaim=[[1,7],[9,23]]))
        assert {t["lot"]:Fraction(t["remaining"],da) for t in actual["property"]} == values[14]
    # A third claim also competes for the cap. Its zero-basis collateral
    # leaves an independent common-pool spill that must remain in the bounds.
    triple = dict(ledger,additionalDischarges=[[9,50],[10,30]])
    reg = dict(capped,property=[parcel(60,"securedReal",6,1),parcel(61,"securedPersonal",4,1),
        parcel(62,"securedReal",50,9),parcel(63,"securedReal",0,10),parcel(64,"otherBusinessOrInvestment",55)])
    end,d = late(tax,triple,reg)
    bounds = {row["lot"]:(Fraction(row["remaining"]["minimum"],d),Fraction(row["remaining"]["maximum"],d))
              for row in end["parcelBounds"]}
    for assignment in ([[1,12],[9,18]],[[9,30]],[[1,3],[9,9],[10,18]]):
        actual,da = late(tax,triple,dict(reg,ordinaryBasisByClaim=assignment))
        for row in actual["property"]:
            lo,hi = bounds[row["lot"]]
            assert lo <= Fraction(row["remaining"],da) <= hi
    # Enumerate all whole-dollar allocations independently. Every breakpoint
    # here has whole-dollar coordinates, so the grid includes the true extrema.
    possible = {lot:[] for lot in bounds}
    for a in range(13):
        for c in range(min(18,30-a)+1):
            b = 30-a-c
            initial = {60:6,61:4,62:50,63:0,64:55}
            initial[60] -= min(a,6)
            initial[61] -= min(max(a-6,0),4)
            initial[62] -= b
            pool = sum(initial.values())
            factor = Fraction(pool-c-max(a-10,0),pool)
            for lot,value in initial.items():
                possible[lot].append(value*factor)
    assert bounds == {lot:(min(values),max(values)) for lot,values in possible.items()}
    # Each generated schedule has integer priority breakpoints. Enumerating
    # feasible whole-unit allocations therefore includes all its vertices.
    for shared,seed,trials in ((False,3511017,80),(True,1017351,65)):
        rng = Random(seed)
        allocation_count = 0
        for trial in range(trials):
            count = 2+trial%5
            ids = [1,*range(9,8+count)]
            debts = [rng.randrange(1,6) for _ in ids]
            cap = rng.randrange(1,sum(debts))
            z = deepcopy(tax)
            z["courtPayments"][0]["claim"]["adjustedIssuePrice"] = 100+debts[0]
            year = dict(empty,electedBasisFirst=0,eligibleDepreciableBasis=0,additionalDischarges=list(zip(ids[1:],debts[1:])))
            props = []
            groups = [[claim] for claim in ids]
            liens = []
            if shared:
                count_groups = rng.randrange(1,max(2,count))
                groups = [ids[j::count_groups] for j in range(count_groups)]
            for group in groups:
                for category in ("securedReal","securedPersonal"):
                    lot_count = rng.randrange(1,3) if shared else rng.randrange(3)
                    for _ in range(lot_count):
                        basis = rng.randrange(1,6) if shared else rng.randrange(5)
                        lot = 100+len(props)
                        props.append(parcel(lot,category,basis,group[0]))
                        liens.extend((lot,claim) for claim in group[1:])
            for category in ("otherBusinessOrInvestment","inventoryOrReceivables","personalUse"):
                props.append(parcel(100+len(props),category,rng.randrange(1,8)))
            actual,d = late(z,year,dict(capped,liabilitiesAfterDischarge=200-cap,property=props,additionalLiens=liens))
            if actual["property"] is None:
                reported = {r["lot"]:(Fraction(r["remaining"]["minimum"],d),Fraction(r["remaining"]["maximum"],d))
                            for r in actual["parcelBounds"]}
            else:
                reported = {r["lot"]:(Fraction(r["remaining"],d),)*2 for r in actual["property"]}
            total = min(cap,sum(r["basis"] for r in props))
            expected = {}
            for assignment in product(*(range(debt+1) for debt in debts)):
                if sum(assignment) != total:
                    continue
                allocation_count += 1
                for lot,value in oracle_opening(props,zip(ids,assignment),liens).items():
                    low,high = expected.get(lot,(value,value))
                    expected[lot] = (min(low,value),max(high,value))
            assert reported==expected, (trial,debts,cap,reported,expected)
        print(f"{trials} discharge cases (shared liens={shared}) matched all parcel endpoints over {allocation_count} allocations")
    same_parcel = dict(capped,property=[parcel(71,"securedReal",100,1),parcel(72,"inventoryOrReceivables",9)])
    same,d = late(tax,ledger,same_parcel)
    assert same["propertyReview"] is None and same["determinedWhenPartial"]==[]
    assert same["property"] == [dict(lot=71,reduction=30*d,remaining=70*d),dict(lot=72,reduction=0,remaining=9*d)]
    # A building secures both debts. Pooling their budgets must never add
    # a second copy of its basis; a known split can give neither or either debt
    # enough by itself. Partial overlap has a different legal question.
    for building,limit,primary in product((12,40),(10,30),(1,9)):
        other = 9 if primary==1 else 1
        shared = dict(capped,liabilitiesAfterDischarge=200-limit,
                      property=[parcel(70,"securedReal",building,primary),parcel(71,"otherBusinessOrInvestment",60)],
                      additionalLiens=[[70,other]])
        expected = {70:max(0,building-limit),71:60-max(0,limit-building)}
        for portions in (None,[[1,min(12,limit)],[9,max(0,limit-12)]],[[9,limit]]):
            result,unit = late(tax,ledger,dict(shared,ordinaryBasisByClaim=portions))
            assert result["propertyReview"] is None
            assert {r["lot"]:Fraction(r["remaining"],unit) for r in result["property"]}==expected
    common = [parcel(70,"securedReal",12,1),parcel(71,"securedReal",28,1),
              parcel(72,"securedPersonal",10,1),parcel(73,"otherBusinessOrInvestment",50)]
    shared = dict(capped,property=common,additionalLiens=[[70,9],[71,9],[72,9]])
    result,unit = late(tax,ledger,shared)
    assert [Fraction(r["remaining"],unit) for r in result["property"]]==[3,7,10,50]
    # Keep the original ledger IDs. A third debt has a different, disjoint
    # security; allocations to the first two debts can be combined exactly once.
    three = dict(shared,property=common+[parcel(74,"securedReal",40,10)],ordinaryBasisByClaim=[[1,7],[9,12],[10,11]])
    result,unit = late(tax,triple,three)
    assert [Fraction(r["remaining"],unit) for r in result["property"]]==[Fraction(63,10),Fraction(147,10),10,50,29]
    # Differences in personal-property liens are immaterial when even the
    # entire cap fits in the realty that every active debt shares.
    real_only = dict(shared,additionalLiens=[[70,9],[71,9]])
    result,unit = late(tax,ledger,real_only)
    assert [Fraction(r["remaining"],unit) for r in result["property"]]==[3,7,10,50]
    # The first debt has at most $12 and exclusively secured realty of $12.
    # Neither the $30 cap nor the other debt can make it reach shared machinery.
    rows = [parcel(90,"securedReal",12,1),parcel(91,"securedPersonal",22,1),
            parcel(92,"otherBusinessOrInvestment",60)]
    book = dict(capped,property=rows,additionalLiens=[[91,9]])
    out,d = late(tax,ledger,book)
    expected = [oracle_opening(rows,[(1,k),(9,30-k)],[(91,9)]) for k in range(13)]
    assert {r["lot"]:(Fraction(r["remaining"]["minimum"],d),Fraction(r["remaining"]["maximum"],d))
            for r in out["parcelBounds"]}=={i:(min(v[i] for v in expected),max(v[i] for v in expected)) for i in expected[0]}
    for k in range(13):
        out,d = late(tax,ledger,dict(book,ordinaryBasisByClaim=[[1,k],[9,30-k]]))
        assert remaining(out,d)==expected[k]
    mixed = dict(shared,property=common+[parcel(74,"inventoryOrReceivables",5)],additionalLiens=[[70,9]])
    result,unit = late(tax,ledger,mixed)
    assert result["property"] is None and result["propertyReview"]["code"]=="courtSecuredBasis"
    assert result["basisReduction"]==30*unit and result["determinedWhenPartial"]==[dict(lot=74,reduction=0,remaining=5*unit)]
    assert result["parcelBounds"]==[]
    joint = result["jointBasis"]
    assert (joint["totalBasisRemaining"],joint["businessBasisRemaining"],
            joint["securedReductionAtLeast"],joint["generalBusinessReductionAtMost"]) == (75*unit,70*unit,12*unit,18*unit)
    constraints = {b["lot"]:(Fraction(b["remaining"]["minimum"],unit),Fraction(b["remaining"]["maximum"],unit))
                   for b in joint["necessaryParcelBounds"]}
    assert constraints[73] == (32,50) and constraints[74] == (5,5)
    # Both distinct, overlapping real-property pools can cover all
    # admissible assigned cuts, so the unpledged business parcel stays intact.
    funded = dict(mixed,property=[parcel(70,"securedReal",20,1),
                  parcel(71,"securedReal",30,1),parcel(72,"securedReal",30,9),
                  parcel(73,"otherBusinessOrInvestment",50),parcel(74,"inventoryOrReceivables",5)])
    robust,units = late(tax,ledger,funded)
    assert robust["propertyReview"]["code"] == "courtSecuredBasis"
    assert robust["jointBasis"]["securedReductionAtLeast"] == 30*units
    assert robust["jointBasis"]["generalBusinessReductionAtMost"] == 0
    assert {r["lot"]:Fraction(r["remaining"],units) for r in robust["determinedWhenPartial"]} == {73:50,74:5}

    # Check the necessary envelope in both candidate sequences on an
    # independent quarter-dollar grid, without asserting a federal election.
    for unresolved in (mixed,funded):
        pending,den = late(tax,ledger,unresolved)
        evidence = pending["jointBasis"]
        bounds = {b["lot"]:(Fraction(b["remaining"]["minimum"],den),Fraction(b["remaining"]["maximum"],den))
                  for b in evidence["necessaryParcelBounds"]}
        for quarter in range(49):
            a = Fraction(quarter,4)
            for budgets in ([(1,a),(9,30-a)],[(9,30-a),(1,a)]):
                state = oracle_opening(unresolved["property"],budgets,unresolved["additionalLiens"])
                assert sum(state.values()) == Fraction(evidence["totalBasisRemaining"],den)
                assert sum(value for lot,value in state.items() if lot != 74) == Fraction(evidence["businessBasisRemaining"],den)
                assert all(bounds[lot][0] <= value <= bounds[lot][1] for lot,value in state.items())
    # With all of the cut charged to the second claim, only its collateral
    # takes priority. The remaining business parcels then share the spill.
    result,unit = late(tax,ledger,dict(mixed,ordinaryBasisByClaim=[[9,30]]))
    assert [Fraction(r["remaining"],unit) for r in result["property"]]==[
        0,Fraction(28*70,88),Fraction(10*70,88),Fraction(50*70,88),5]
    # The cap attribution and the governing order are independent
    # facts. Order matters when both claims can reach one real parcel.
    documented = dict(mixed, ordinaryBasisByClaim=[[1,8],[9,22]])
    for claims, expected in (
            ([1,9], {70:0,71:Fraction(1960,103),72:Fraction(875,103),73:Fraction(4375,103),74:5}),
            ([9,1], {70:0,71:Fraction(35,2),72:Fraction(35,4),73:Fraction(175,4),74:5})):
        ordering = dict(claims=claims, federalAuthority=established, determinationReference="Court plan's independently reviewed shared-collateral basis schedule")
        ordered = dict(documented, securedBasisOrder=ordering)
        for physical in (mixed["property"], mixed["property"][::-1]):
            assessed, den = late(tax, ledger, dict(ordered,property=physical))
            assert assessed["propertyReview"] is None and assessed["basisReduction"] == 30*den, assessed
            assert remaining(assessed,den) == expected, assessed
            budgets = [(claim, dict(documented["ordinaryBasisByClaim"])[claim]) for claim in claims]
            assert remaining(assessed,den) == oracle_opening(physical,budgets,[(70,9)])
        without_cap = dict(ordered,ordinaryBasisByClaim=None)
        pending, den = late(tax,ledger,without_cap)
        assert pending["property"] is None and pending["basisReduction"] == 30*den
        assert pending["propertyReview"]["code"] == "courtSecuredBasis", pending
    unrecognized_order = dict(claims=[1,9],determinationReference="Taxpayer choice")
    approved_order = dict(unrecognized_order,federalAuthority=established,
                          determinationReference="Stipulated federal basis order")
    for unsafe in (dict(documented,ordinaryBasisAuthority=None,securedBasisOrder=approved_order),
                   dict(documented,securedBasisOrder=unrecognized_order)):
        pending, den = late(tax,ledger,unsafe)
        assert pending["property"] is None and pending["propertyReview"]["code"] == "courtSecuredBasis"
    supported_order = dict(documented, securedBasisOrder=dict(claims=[1,9],federalAuthority=established,
        determinationReference="Reviewed tax order after applying the anti-abuse lien rule"))
    alternatives = {}
    for purpose in (True,False,None):
        history = [lien(event(True,purpose),lot=70,claim=9)]
        assessed, den = late(tax,ledger,dict(supported_order,securityHistory=history))
        assert assessed["basisReduction"] == 30*den, assessed
        outcomes = {tuple(map(tuple,row["securedLiens"])): remaining(row,den)
                    for row in assessed["securityOutcomes"]}
        if purpose is None:
            assert outcomes == alternatives, assessed
        else:
            (values,) = outcomes.values()
            assert values[70] == (Fraction(168,23) if purpose else 0), assessed
            alternatives.update(outcomes)
    for wrong_order in ([1], [1,1], [1,8]):
        unsupported_order = dict(documented, securedBasisOrder=dict(
            claims=wrong_order, determinationReference="Order review"))
        assert run(dict(tax,courtTaxYears=[dict(ledger,ordinaryBasisRegister=unsupported_order)]))[
            "code"] == "courtSecuredBasisOrder"
    blank_order = dict(documented, securedBasisOrder=dict(claims=[1,9],determinationReference=" "))
    assert run(dict(tax,courtTaxYears=[dict(ledger,ordinaryBasisRegister=blank_order)]))[
        "code"] == "courtSecuredBasisOrder"

    for wrong in ([[70,1]],[[70,9],[70,9]],[[999,9]],[[73,9]],[[70,999]]):
        bad = dict(shared,additionalLiens=wrong)
        assert run(dict(tax,courtTaxYears=[dict(ledger,ordinaryBasisRegister=bad)]))["code"]=="courtBasisRegister"
    invalid = dict(capped,ordinaryBasisByClaim=[[1,30]])
    assert run(dict(tax,courtTaxYears=[dict(ledger,ordinaryBasisRegister=invalid)]))["code"]=="courtBasisByClaim"
    # When a mix of passive losses and credits exceeds the available balance,
    # test all admissible splits. After that tier only a credit/3 can be cut.
    for remaining,loss,credit in product((1,5,10,20),(0,3),(0,2)):
        z = deepcopy(tax)
        z["courtPayments"][0]["claim"]["adjustedIssuePrice"]=100+remaining
        reg = dict(schedule,property=[],passiveLoss=loss,passiveCredit=credit,foreignCredits=[[2,5],[1,1]])
        post,d = late(z,dict(empty,electedBasisFirst=0),reg)
        used = min(remaining,loss+3*credit)
        lo,hi = max(0,used-3*credit),min(loss,used)
        def limits(row):
            return Fraction(row["minimum"],d),Fraction(row["maximum"],d)
        assert limits(post["passiveLossReduction"])==(lo,hi)
        assert limits(post["passiveCreditReduction"])==(Fraction(used-hi,3),Fraction(used-lo,3))
        after = remaining-used
        f,g = post["foreignCredits"]
        assert f["utilizationOrder"]==1 and Fraction(f["reduction"],d)==min(Fraction(after,3),1)
        assert Fraction(g["reduction"],d)==min(Fraction(max(0,after-3),3),5)
        assert Fraction(post["permanentlyExcludedExcess"],d)==max(0,after-18)
    fixed = dict(schedule,property=[],passiveLoss=20,passiveCredit=2,establishedPassiveLossReduction=15)
    end,d = late(tax,dict(empty,electedBasisFirst=0),fixed)
    assert end["passiveCreditReduction"]==dict(minimum=5*d//3,maximum=5*d//3)
    for reg,code in [(dict(fixed,establishedPassiveLossReduction=5),"courtPassiveAllocation"),
                     (dict(schedule,property=[parcel(1,"securedPersonal",5,91)]),"courtBasisRegister")]:
        assert run(dict(tax,courtTaxYears=[dict(empty,electedBasisFirst=0,ordinaryBasisRegister=reg)]))["code"]==code
    # A binding cap still determines lower-priority parcels. If it exhausts
    # all business property, it also fixes the amount charged to inventory.
    end,d = late(tax,ledger,dict(capped,property=capped["property"]+[parcel(53,"inventoryOrReceivables",10)]))
    assert end["determinedWhenPartial"]==[dict(lot=53,reduction=0,remaining=10*d)]
    short = [parcel(50,"securedReal",10,1),parcel(51,"securedReal",10,9),parcel(53,"inventoryOrReceivables",100)]
    end,d = late(tax,ledger,dict(capped,property=short))
    assert [Fraction(r["reduction"],d) for r in end["property"]]==[10,10,10]

    opening = dict(schedule,property=[],liabilitiesAfterDischarge=0)
    def successor(adjustment,elected=0):
        return dict(acquirer=9,parcels=[dict(lot=0,category="otherBusinessOrInvestment",adjustment=adjustment,electedReduction=elected)])
    year = dict(empty,electedBasisFirst=0,ordinaryBasisRegister=opening,successorRegister=successor(-4))
    for adjustment in (-4,0,5):
        reg = dict(year,successorRegister=successor(adjustment))
        out = run(dict(mixed_g,courtTaxYears=[reg]))
        row, = out["attributeReductions"]
        link, = row["successorBases"]
        assert link==dict(lot=0,acquirer=9,exchangeBasis=60,netAdjustment=adjustment,electedReduction=0,
                          ordinaryOpeningBasis=60+adjustment,afterOrdinaryReduction=50+adjustment)
    reg = dict(year,ordinaryBasisRegister=dict(opening,property=[parcel(90,"otherBusinessOrInvestment",1)]))
    out = run(dict(mixed_g,courtTaxYears=[reg]))
    link, = out["attributeReductions"][0]["successorBases"]
    d = out["amountDenominator"]
    assert Fraction(link["netAdjustment"],d)==-4 and Fraction(link["afterOrdinaryReduction"],d)==56-Fraction(560,57)
    # Successor property can secure both an actual court claim and another
    # discharge for the same debtor. The pledge refers to the conveyed lot ID.
    pledged = successor(0)
    pledged["parcels"][0].update(category="securedReal",securedClaim=mixed_g["courtPayments"][0]["claimId"])
    shared_year = dict(year,additionalDischarges=[[42,40]],successorRegister=pledged,
                       ordinaryBasisRegister=dict(opening,adjustedBasisAndMoneyAfterDischarge=30,
                           property=[parcel(91,"otherBusinessOrInvestment",60)],additionalLiens=[[0,42]]))
    out = run(dict(mixed_g,courtTaxYears=[shared_year]))
    row, = out["attributeReductions"]
    d = out["amountDenominator"]
    assert row["laterAttributes"]["propertyReview"] is None
    assert [Fraction(r["remaining"],d) for r in sorted(row["laterAttributes"]["property"],key=lambda x:x["lot"])]==[30,60]
    assert row["successorBases"][0]["afterOrdinaryReduction"]==30*d
    claim_id = mixed_g["courtPayments"][0]["claimId"]
    for purpose,expected_basis in ((False,50),(True,55),(None,None)):
        changes = [lien(event(True,purpose),lot=0,claim=claim_id,discharge=mixed_g["date"])]
        book = dict(opening,property=[parcel(91,"otherBusinessOrInvestment",60)],securityHistory=changes)
        out = run(dict(mixed_g,courtTaxYears=[dict(year,successorRegister=pledged,ordinaryBasisRegister=book)]))
        row, = out["attributeReductions"]
        d = out["amountDenominator"]
        assert row["successorBases"][0]["afterOrdinaryReduction"]==(expected_basis*d if expected_basis else None)
        assert row["laterAttributes"]["basisReduction"]==10*d
    for bad in [dict(year,successorRegister=dict(successor(-4),acquirer=8)),
                dict(year,successorRegister=successor(-61)),
                dict(year,successorRegister=successor(0,1)),
                dict(year,successorRegister=dict(acquirer=9,parcels=[])),
                dict(year,successorRegister=dict(acquirer=9,parcels=2*successor(0)["parcels"])),
                dict(year,ordinaryBasisRegister=dict(opening,property=[parcel(0,"personalUse",1)])),
                dict(year,ordinaryBasisRegister=None)]:
        assert run(dict(mixed_g,courtTaxYears=[bad]))["code"]=="courtSuccessorRegister"
    for delivered in (81,82):
        fake = successor(0)
        fake["parcels"].append(dict(lot=delivered,category="personalUse",adjustment=0))
        assert run(dict(mixed_g,courtTaxYears=[dict(year,successorRegister=fake)]))["code"]=="courtSuccessorRegister"
    unresolved = run(dict(mixed_g,courtG=dict(mixed_g["courtG"],substantiallyAllAssets=False),courtTaxYears=[year]))
    assert unresolved["attributeReviews"][0]["review"]["code"]=="courtSuccessionFinding"
    assert unresolved["creditorPayments"][0]["grossDischarge"]==10
    assert run(dict(full,courtTaxYears=[year]))["code"]=="courtSuccessorRegister"

    # Reg. §1.108-7(e), Examples 3 and 4. Figures are in thousands.
    official = deepcopy(full)
    official.update(reorganizationPlan=True,courtG=cash_plan["courtG"])
    official["courtPayments"][0]["claim"]["adjustedIssuePrice"]=200
    official["parties"][0]["lots"][0]["basis"]=75
    official["courtPayments"][0]["assets"][0]["basis"]=75
    for election,remaining_loss,successor_basis in [(0,0,45),(65,45,0)]:
        reg = dict(year,electedBasisFirst=election,eligibleDepreciableBasis=65,
                   attributes=[attr(1,"operatingLoss",2024,80)],successorRegister=successor(-10,election),
                   ordinaryBasisRegister=dict(opening,adjustedBasisAndMoneyAfterDischarge=65))
        out = run(dict(official,courtTaxYears=[reg]))
        row, = out["attributeReductions"]
        assert row["reductions"][0]["remaining"]==remaining_loss
        link, = row["successorBases"]
        assert link["exchangeBasis"]==75 and link["ordinaryOpeningBasis"]==65-election
        assert link["afterOrdinaryReduction"]==successor_basis
    print("G successor basis reconciles both sides of the mixed plan and Treasury’s two succession examples")
    print("Court tax-year reductions match Treasury's two-debt example and exact one-third credit reductions")

    for invalid in [[42],[51,51]]:
        creditor["propertyLots"] = invalid
        assert run(plan)["code"] == "courtPropertyTrace"
    cash_plan["parties"][0]["cash"] = 19
    assert run(cash_plan)["code"] == "courtCashTrace"

    # A separate property contributor remains outside the identified debtor's G plan.
    # The creditor itself transfers property and controls all shares after both transfers.
    independent = deepcopy(second)
    independent["id"] = 2
    separate = dict(full, parties=[first,independent], holdings=[holding(2,120)], reorganizationPlan=True,
                    courtG=dict(debtor=0,corporatePartiesAndContinuity=True,courtApprovedPlan=True,
                               substantiallyAllAssets=True,distributesAllProperties=True))
    out = run(separate)
    assert out["creditorPayments"][0]["typeG"] is True
    p, = out["remainingExchange"]["postings"]
    assert (out["remainingExchange"]["status"], p["owner"], p["aggregateStockBasis"]) == ("qualified",2,15)
    separate["courtG"]["courtApprovedPlan"] = False
    pending = run(separate)
    assert pending["typeG"] is None and pending["remainingExchange"] == out["remainingExchange"]

    no_trace = dict(full, courtPayments=None, bankruptcyStockUsed=100)
    assert run(no_trace)["code"] == "courtPaymentTrace"
    empty = dict(base, holdings=[holding(0,100),holding(1,20)], courtPayments=[])
    assert run(empty)["status"] == "qualified"

    for change, code in [
        (lambda z: z.update(bankruptcyStockUsed=25), "courtPaymentTotal"),
        (lambda z: z["courtPayments"][1].update(claimId=1), "courtPaymentTotal"),
        (lambda z: z["courtPayments"][0].update(debtor=7), "courtDebtor"),
        (lambda z: z["courtPayments"][0]["assets"][0].update(lot=1), "courtAssetTrace"),
        (lambda z: z["courtPayments"][0].update(shares=11), "courtShareValue"),
        (lambda z: z["courtPayments"][0]["assets"][0].update(basis=39), "courtSliceBasis"),
        (lambda z: z["holdings"][-1].update(shares=23), "courtFinalOwner"),
        (lambda z: z["courtPayments"][0]["claim"].update(otherExcluded=1), "courtDischargeExclusion"),
        (lambda z: z.update(bankruptcyStockForDebt=False), "courtPlanContext"),
        (lambda z: z["courtPayments"][0].update(proRataLot=0), "courtProRataTerms"),
    ]:
        z = deepcopy(x)
        change(z)
        assert run(z)["code"] == code
    print("Court-plan partial, complete and zero payments, two debtors, type G priority, exact fractions and inconsistent evidence passed")


def check_investment_instruments(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    prototype, = template["parties"]

    def run(lots, facts=None, contracts=None, **fields):
        parties = [dict(prototype, id=i, cash=0, stockValue=v, lots=[dict(
            prototype["lots"][0], id=i, value=v, basis=v if e=="money" else 1, exposure=e)]) for i, (e,v) in enumerate(lots)]
        if contracts is not None:
            for owner, record in contracts.items():
                parties[owner]["investmentContract"] = record
        table = [dict(owner=i,stockClass=0,shares=p["stockValue"],votesPerShare=1) for i,p in enumerate(parties)]
        x = dict(template, parties=parties, holdings=table, investment=dict(template["investment"], **(facts or {})))
        x.update(fields)
        return cli_json([executable], input=json.dumps(x), text=True)

    def ordinary(i):
        return {"operating": {"identity": i}}

    def equity(i, issue=0):
        return {"security": {"issuer": i, "issue": issue}}

    def instrument(k, use="investment", i=4):
        return {"instrument": dict(kind=k,issuer=i,issue=0,use=use)}

    def interest(i, kind):
        return {"interest": dict(entity=i,issue=0,kind=kind)}

    instruments = ["corporateStock","otherCorporateEquity","debt","cashItemReceivable","otherIndebtedness",
                   "option","forwardContract","futuresContract","notionalPrincipalContract","derivative"]
    rows = [(instrument(k,u), u == "investment") for k,u in product(
        instruments, ("investment","ordinaryCustomerSale","bankingInsuranceBrokerage"))]
    rows.extend((interest(4,k), True) for k in ("ric","reit","commonTrustFund","publiclyTradedPartnership",
                "diversifiedInvestmentCompanyStock"))
    rows.extend((interest(4,{"readilyConvertible": {"target": t}}),True) for t in
                ("money","instrument","foreignCurrency","listedFund","eligibleMetal"))
    undisclosed_designation = interest(4, {"readilyConvertible": {"target": "designatedAsset"}})
    rows.append((undisclosed_designation, None))
    rows.append(({"currency": {"identity":978}}, True))
    for active in (True,False,None):
        rows.append(({"preciousMetal": dict(identity=79,activeBusinessAfter=active)},
                     None if active is None else not active))
        rows.append((interest(4,{"otherEntity":{"substantiallyAllListed":active}}), True if active else None))
    for (asset, listed), v in product(rows, (79,80,81)):
        out = run([(asset,v),(ordinary(1),100-v)])
        if listed is None and v == 81:
            assert out["code"] == "investmentAssetUse"
        else:
            taxable = bool(listed and v > 80)
            assert out["status"] == ("taxable" if taxable else "qualified"), (asset,v,out)
            line = out["postings"][0]
            if taxable:
                assert line["assetResults"][0]["recognized"] == v-1
            else:
                assert line["aggregateStockBasis"] == 1
    # Section 351(e)(1)(B)(i) includes money in company composition.
    # Cash has no built-in gain even when the investment-company exception applies.
    for cash in (79,80,81):
        out = run([("money",cash),(ordinary(1),100-cash)])
        assert out["status"] == ("taxable" if cash>80 else "qualified")
        if cash>80:
            assert out["postings"][0]["assetResults"][0]["recognized"] == 0
            assert out["postings"][1]["assetResults"][0]["recognized"] == 99-cash

    # Pub. L. 105-34 §1002(b)(2) protects each documented transfer separately.
    # With $81 cash and $19 equipment, the old asset denominator is only $19.
    contract = dict(bindingSince=19970608, written=True, continuouslyBinding=True,
                    fixesPropertyAmount=True, pursuant=True)
    cash_and_plant = [("money",81),(ordinary(4),19)]
    for old_cash,old_plant in product((False,True),repeat=2):
        docs = {i:contract for i,active in enumerate((old_cash,old_plant)) if active}
        result = run(cash_and_plant, contracts=docs)
        expected = ("qualified" if old_cash else "mixed") if old_plant else ("mixed" if old_cash else "taxable")
        assert result["status"] == expected, result
        if expected == "mixed":
            assert [q["owner"] for q in result["qualifiedPostings"]] == [0 if old_cash else 1]
            assert result["taxablePostings"][0]["assetResults"][0]["recognized"] == (18 if old_cash else 0)
    for changed in (dict(bindingSince=19970609),dict(written=False),dict(continuouslyBinding=False),
                    dict(fixesPropertyAmount=False),dict(pursuant=False)):
        assert run(cash_and_plant,contracts={1:dict(contract,**changed)})["status"] == "taxable"
    for date in (19970229,20270101):
        assert run(cash_and_plant,contracts={1:dict(contract,bindingSince=date)})["code"] == "investmentContractDate"
    docs = {0:contract,1:contract}
    # Excluding a nonconvertible debt removes its value from both sides of the ratio.
    # $81 listed shares, $19 equipment and $100 debt yield 81/100 under the old rule.
    # With privately held convertible debt the same denominator is $200.
    share, bond = equity(12), instrument("debt",i=24)
    def historical(e, listed, debt=False, held=True):
        return dict(exposure=e,nonconvertibleDebt=debt,marketableStockOrSecurity=listed,heldForInvestment=held)
    for v,nonconvertible,listed in product((80,81),(False,True),(False,True)):
        lots = [(share,v),(ordinary(5),100-v),(bond,100)]
        records = [historical(share,listed),historical(bond,False,nonconvertible)]
        out = run(lots,dict(historicalSecurities=records,laterDiversification=True),{**docs,2:contract})
        assert out["status"] == ("taxable" if v>80 and nonconvertible and listed else "qualified"),out
    assert run([(share,81),(ordinary(5),19)],dict(laterDiversification=True),docs)["code"] == "historicalMarketability"
    assert run([(share,80),(ordinary(5),20)],dict(laterDiversification=True),docs)["status"] == "qualified"
    assert run(cash_and_plant,dict(ricOrReit=True),docs)["status"] == "taxable"
    assert run(cash_and_plant,dict(historicalSecurities=[historical(share,True,True)]),docs)["code"] == "historicalSecurityFacts"
    def split_contract(lots, contract_ids, company=None, attach=True, party=None, **exchange):
        contributor = dict(prototype,id=0,cash=0,stockValue=sum(v for e,v in lots),lots=[
            dict(prototype["lots"][0],id=i,exposure=e,value=v,basis=v if e=="money" else 1)
            for i,(e,v) in enumerate(lots)],investmentContract=contract if attach else None,
            investmentContractLots=contract_ids)
        contributor.update(party or {})
        x = dict(template,parties=[contributor],holdings=[dict(owner=0,stockClass=0,shares=100,votesPerShare=1)],
                 investment=dict(template["investment"],laterDiversification=True,**(company or {})))
        x.update(exchange)
        return cli_json([executable],input=json.dumps(x),text=True)

    assert split_contract(cash_and_plant,[0,1])["status"] == "qualified"
    assert split_contract(cash_and_plant,[1],dict(ricOrReit=True))["status"] == "taxable"
    assert split_contract([("money",80),(ordinary(3),20)],[1])["status"] == "qualified"
    for bad,attach in (([],True),([1,1],True),([2],True),([0],False)):
        assert split_contract(cash_and_plant,bad,attach=attach)["code"] == "investmentContractLots"

    # Each arm has its own stock basis and asset basis, even when one share
    # supplies both portions. Filing property follows the §351 arm alone.
    metal = {"preciousMetal":dict(identity=79,activeBusinessAfter=False)}
    metals = [(metal,81),(ordinary(4),19)]
    # The metal is covered by the old written contract. The other transfer
    # uses current law. A warrant in the price still needs a contract allocation.
    warrant = dict(stockValue=99,otherBoot=0,issuerPurchaseRights=dict(stockRights=0,warrants=1))
    assert split_contract(metals,[0],party=warrant)["code"]=="contractPriceTrace"
    # Current-law preferred terms give boot even when separately priced on
    # the property covered by the §351(e) transition agreement.
    preferred = dict(stockValue=99,nonqualifiedPreferred=1)
    assert split_contract(metals,[0],party=preferred)["code"]=="contractPriceTrace"
    for covered in (0,1):
        direct = split_contract(metals,[0],party=dict(preferred,investmentContractPrice=dict(
            coveredNonqualifiedPreferred=covered)))
        assert direct["status"] == "mixed",direct
        q, = direct["qualifiedPostings"]
        t, = direct["taxablePostings"]
        assert q["lots"][0]["recognized"] == covered,direct
        assert q["lots"][0]["corporateBasis"] == 1+covered,direct
        assert t["stockCost"] == 19 and t["assetResults"][0]["lot"] == 1,direct
    for invalid in (dict(coveredNonqualifiedPreferred=2),
                    dict(coveredNonqualifiedPreferred=1,independentPreferred=True)):
        assert split_contract(metals,[0],party=dict(preferred,investmentContractPrice=invalid))["code"] == "contractPrice"
    obligation = dict(id=41,price=1,expense=1,previouslyDeducted=0,sellerPrice="closing",
                      sellerMethod={"cash":dict(paidThroughPrice=False)},buyerMethod="cashPayment",
                      payment="afterReport",expresslyAssumed=True,businessExpense=True)
    expense = dict(stockValue=99,deductibleDebt=1,expenseSchedule=dict(throughDate=template["date"],
        tradeOrBusiness=False,avoidanceDetermination=False,allocation="relativeValues",obligations=[obligation]))
    assert split_contract(metals,[0],party=expense)["code"] == "contractPriceTrace"
    for ids in ([],[41]):
        with_expenses = split_contract(metals,[0],party=dict(expense,investmentContractPrice=dict(coveredExpenseIds=ids)))
        assert with_expenses["status"] == "mixed",with_expenses
        q, = with_expenses["qualifiedPostings"]
        t, = with_expenses["taxablePostings"]
        assert q["exchangeGain"]["total"] == 0 and q["lots"][0]["corporateBasis"] == 1,with_expenses
        if ids:
            assert t["expensePostings"] is None,with_expenses
        else:
            scheduled, = t["expensePostings"]
            assert scheduled["id"] == 41,scheduled
    invalid_expense = dict(expense,investmentContractPrice=dict(coveredExpenseIds=[41,41]))
    assert split_contract(metals,[0],party=invalid_expense)["code"] == "contractPrice"

    # Unexercised warrants purchase property directly but do not give the
    # seller new stock. Existing seller shares cannot reach 80% for the group.
    warrant_buyer = dict(prototype,id=0,cash=0,stockValue=130,lots=[
        dict(prototype["lots"][0],id=0,value=130,basis=30,exposure=equity(16))])
    warrant_seller = dict(prototype,id=1,cash=0,stockValue=0,
        issuerPurchaseRights=dict(stockRights=0,warrants=30),lots=[
            dict(prototype["lots"][0],id=1,value=30,basis=10,exposure=ordinary(18))])
    for votes,finding in product((79,80),(None,False,True)):
        rows = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
                for i,n in enumerate((votes,1,99-votes))]
        x = dict(template,parties=[warrant_buyer,warrant_seller],holdings=rows,
                 investment=dict(template["investment"],existingPoolDiversifies=finding))
        out = cli_json([executable],input=json.dumps(x),text=True)
        if votes == 80 and finding is None:
            assert out["status"] == "cashSalesPendingFormation",out
        elif votes == 80 and finding is False:
            assert out["status"] == "mixed",out
            assert out["qualifiedPostings"][0]["aggregateStockBasis"] == 30,out
        else:
            assert out["status"] == "taxable",out
        sellers = out.get("cashSales",out.get("taxablePostings",out.get("postings",[])))
        sold, = [r for r in sellers if r["owner"] == 1]
        assert (sold["stockCost"],sold["assetResults"]) == (
            0,[dict(lot=1,recognized=20,corporateBasis=30)]),out
    for exposure in (equity(18), instrument("debt",i=18)):
        untraced = dict(warrant_seller,lots=[dict(warrant_seller["lots"][0],exposure=exposure)])
        x = dict(template,parties=[warrant_buyer,untraced],holdings=rows)
        result = cli_json([executable],input=json.dumps(x),text=True)
        assert result["status"] == "pendingStocklessDisposition",result
        assert result["transfers"] == [dict(owner=1,lots=[1])],result
    for allows in (None,False,True):
        loss = dict(warrant_seller,cash=10,issuerPurchaseRights=dict(stockRights=5,warrants=15),
            lots=[dict(warrant_seller["lots"][0],basis=40)],
            section267CashLossLots=[1] if allows is False else [],
            allowableLossLots=[1] if allows is True else [])
        x = dict(template,parties=[warrant_buyer,loss],holdings=rows,
            investment=dict(template["investment"],existingPoolDiversifies=False))
        result = cli_json([executable],input=json.dumps(x),text=True)
        seller, = result["taxablePostings"]
        posting, = seller["cashSaleLosses"]
        assert (posting["realized"],posting["corporateBasis"],posting["deductibleLoss"]) == (
            -10,30,None if allows is None else (10 if allows else 0)),result
        assert seller["corporateBootRealized"] == 0,result
    stockless_price = dict(stockValue=19,cash=81,investmentContractPrice=dict(cash=81))
    for diversifies in (False,True):
        documented = dict(template["investment"],existingPoolDiversifies=diversifies)
        result = split_contract(metals,[0],party=stockless_price,investment=documented)
        if diversifies:
            assert result["status"] == "taxable",result
            assert [(r["assetResults"][0]["lot"],r["stockCost"]) for r in result["postings"]] == [(0,0),(1,19)],result
        else:
            assert result["status"] == "mixed",result
            q, = result["qualifiedPostings"]
            t, = result["taxablePostings"]
            assert q["lots"][0]["lot"] == 1 and q["lots"][0]["recognized"] == 0,result
            assert t["assetResults"] == [dict(lot=0,recognized=80,corporateBasis=81)],result
    current_purchase = split_contract(metals,[0],party=dict(stockValue=81,cash=19,
        investmentContractPrice=dict(cash=0)),investment=template["investment"])
    assert current_purchase["status"] == "mixed",current_purchase
    q, = current_purchase["qualifiedPostings"]
    t, = current_purchase["taxablePostings"]
    assert q["lots"][0]["lot"] == 0 and q["lots"][0]["recognized"] == 0,current_purchase
    assert t["assetResults"] == [dict(lot=1,recognized=18,corporateBasis=19)],current_purchase
    unsupported_binding = split_contract(metals,[0],integration="bindingSale",agreementDate=20250601)
    assert (unsupported_binding["kind"],unsupported_binding["code"]) == (
        "missing","bindingContractDisposition"),unsupported_binding
    # A real disproportionate ownership transfer still needs to allocate
    # the two original issues before tracing the founder's split basis.
    a = dict(prototype,id=0,stockValue=99,cash=0,investmentContract=contract,investmentContractLots=[0],
             lots=[dict(prototype["lots"][0],id=i,value=v,basis=1,exposure=e)
                   for i,(e,v) in enumerate(metals)])
    b = dict(prototype,id=1,stockValue=2,cash=0,
             lots=[dict(prototype["lots"][0],id=2,value=1,basis=1,exposure=ordinary(6))])
    controls = [dict(owner=o,stockClass=0,shares=n,votesPerShare=1) for o,n in ((0,99),(1,2))]
    linked_contract = dict(template,parties=[a,b],holdings=controls,investment=dict(template["investment"],
        laterDiversification=True),founderTransfers=[dict(payer=0,recipient=1,shares=1,purpose="gift")])
    gift_reporting = dict(acquirer=dict(name="Issuer",ownReturn=9),
        transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1)],
        classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],completeAttachmentsOn=[],
        rulings=[],grandfatheredAgreement=False)
    linked_contract["reporting"] = gift_reporting
    gift = linked_contract["founderTransfers"][0]
    def gift_result(first_acquired=None,**changes):
        participants = [a,b]
        if first_acquired:
            participants = [dict(a,investmentContractPrice=dict(firstAcquiredStock=dict(
                first=first_acquired,closingReference="Same date closings; issue register timestamps"))),b]
        candidate = dict(linked_contract,parties=participants,founderTransfers=[dict(gift,**changes)])
        return cli_json([executable],input=json.dumps(candidate),text=True)
    unallocated = gift_result()
    assert unallocated["status"] == "pendingFounderGift",unallocated
    assert unallocated["basisReview"]["code"] == "founderContractGiftIdentification",unallocated
    units = unallocated["amountDenominator"]
    assert unallocated["gift"]["grossGift"] == units
    for column in ("gainBasis","lossBasis"):
        indicated = unallocated["gift"][column]
        assert Fraction(indicated["lower"],units) == Fraction(1,81) and indicated["upper"] == units
    assert unallocated["originalFormation"]["status"] == "mixed",unallocated
    gift_bases = []
    for origin,expected in (("historical",Fraction(1,81)),("current",Fraction(1))):
        evidence = dict(certificate=dict(delivered=f"Delivered {origin} share certificate"))
        if origin == "current":
            evidence = dict(brokerConfirmation=dict(writtenReference="Broker's timely confirmation of current lot"))
        opposite = "historical" if origin == "current" else "current"
        allocated = gift_result(first_acquired=opposite,sourceContract=origin,sourceIdentification=evidence)
        assert allocated["status"] == "mixed",allocated
        units = allocated["amountDenominator"]
        q, = allocated["qualifiedPostings"]
        event, = q["outgoingFounderTransfers"]
        assert event["sourceContract"] == origin and event["grossGift"] == units,event
        assert Fraction(event["payerBasis"],units) == Fraction(event["recipientGainBasis"],units) == expected,event
        assert Fraction(q["aggregateStockBasis"],units) == 20-expected,q
        gift_bases.append(int(Fraction(81*event["payerBasis"],units)))
        t, = [p for p in allocated["taxablePostings"] if p["owner"] == 1]
        assert Fraction(t["finalPropertyStockClasses"][0]["basis"],units) == 1+expected,t
        assert allocated["reporting"]["corporationStatement"]["property"]["other"] == dict(
            marketValue=81*allocated["reporting"]["amountDenominator"],adjustedBasis=allocated["reporting"]["amountDenominator"])
    observed_input_pairs["founderOriginalContractGift"] = gift_bases
    for first_acquired,expected in (("historical",Fraction(1,81)),("current",Fraction(1))):
        fifo = gift_result(first_acquired=first_acquired)
        assert fifo["status"] == "mixed",fifo
        entry, = fifo["qualifiedPostings"][0]["outgoingFounderTransfers"]
        assert Fraction(entry["payerBasis"],fifo["amountDenominator"]) == expected,fifo
    # A gift crossing the first acquisition exhausts that block before using
    # any shares from the later acquisition.
    participants = [dict(a,stockValue=80,investmentContractPrice=dict(firstAcquiredStock=dict(
        first="current",closingReference="Same-day share issue times, current first"))),dict(b,stockValue=21)]
    crossing = dict(linked_contract,parties=participants,holdings=[dict(h,shares=n) for h,n in zip(controls,(80,21))],
                    founderTransfers=[dict(gift,shares=20)])
    posted = cli_json([executable],input=json.dumps(crossing),text=True)
    entry, = posted["qualifiedPostings"][0]["outgoingFounderTransfers"]
    assert Fraction(entry["payerBasis"],posted["amountDenominator"]) == 19+Fraction(1,81),posted
    two_fifo = dict(crossing,parties=[dict(participants[0],stockValue=79),dict(participants[1],stockValue=22)],
                    holdings=[dict(h,shares=n) for h,n in zip(controls,(79,22))],
                    founderTransfers=[dict(gift,shares=20),gift])
    consumed = cli_json([executable],input=json.dumps(two_fifo),text=True)
    events = consumed["qualifiedPostings"][0]["outgoingFounderTransfers"]
    assert [Fraction(r["payerBasis"],consumed["amountDenominator"]) for r in events] == [
        19+Fraction(1,81),Fraction(1,81)],consumed
    # The opening register can contain earlier shares outside both
    # original price blocks. Their unreported basis precludes a finite range.
    existing_founder = dict(a,issuedClasses=[dict(stockClass=0,shares=99,value=99)])
    existing_donee = dict(b,issuedClasses=[dict(stockClass=0,shares=2,value=2)])
    prior_holdings = [dict(controls[0],shares=100),controls[1]]
    prior = dict(linked_contract,parties=[existing_founder,existing_donee],holdings=prior_holdings)
    unsettled = cli_json([executable],input=json.dumps(prior),text=True)
    assert unsettled["status"] == "pendingFounderGift" and unsettled["gift"]["gainBasis"] is None,unsettled
    assert unsettled["gift"]["grossGift"] == unsettled["amountDenominator"],unsettled
    identified_prior = dict(prior,founderTransfers=[dict(gift,sourceContract="current",
        sourceIdentification=dict(certificate=dict(delivered="Current certificate C-1")))])
    assert cli_json([executable],input=json.dumps(identified_prior),text=True)["status"] == "mixed"
    assert gift_result(sourceContract="current")["code"] == "founderContractSource"
    assert gift_result(sourceContract="historical",sourceTransfer=0)["code"] == "founderContractSource"
    # Identified original source blocks remain distinct through two gifts.
    revised = [dict(a,stockValue=98),dict(b,stockValue=3)]
    final_cap = [dict(h,shares=n) for h,n in zip(controls,(98,3))]
    two = dict(linked_contract,parties=revised,holdings=final_cap,founderTransfers=[
        dict(gift,sourceContract="historical",sourceIdentification=dict(certificate=dict(delivered="H-1"))),
        dict(gift,sourceContract="current",sourceIdentification=dict(certificate=dict(delivered="C-1")))])
    complete = cli_json([executable],input=json.dumps(two),text=True)
    assert complete["status"] == "mixed",complete
    units = complete["amountDenominator"]
    assert [Fraction(e["payerBasis"],units) for e in complete["qualifiedPostings"][0]["outgoingFounderTransfers"]] == [
        Fraction(1,81),Fraction(1)],complete
    # Two donees cannot independently draw the same scarce current shares.
    # Their historical-share draws lie in a common feasible stock register.
    c = dict(b,id=2,lots=[dict(b["lots"][0],id=3,exposure=metals[0][0])])
    grouped = dict(linked_contract,parties=[dict(a,stockValue=79),dict(b,stockValue=19),dict(c,stockValue=4)],
                   holdings=[dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
                             for i,n in ((0,79),(1,19),(2,4))],
                   founderTransfers=[dict(gift,shares=18),dict(gift,recipient=2,shares=3)])
    grouped["reporting"] = dict(gift_reporting,transferors=[dict(owner=i,taxpayer=dict(
        name=str(i),ownReturn=i)) for i in range(3)])
    sequence = cli_json([executable],input=json.dumps(grouped),text=True)
    assert sequence["status"] == "pendingFounderGiftPools",sequence
    assert sequence["basisReview"]["code"] == "founderGiftPoolIdentification",sequence
    pool, = sequence["giftPools"]
    assert (pool["historicalShares"],pool["currentShares"]) == (81,19),pool
    assert pool["historicalDraw"] == dict(lower=2,upper=21),pool
    assert [(d["recipient"],d["shares"]) for d in pool["draws"]] == [(1,18),(2,3)],pool
    assert sequence["originalFormation"]["status"] == "mixed",sequence
    assert sequence["reporting"]["corporationStatement"]["property"]["other"]["marketValue"] == (
        81*sequence["reporting"]["amountDenominator"]),sequence
    adjusted = dict(grouped,founderTransfers=[dict(grouped["founderTransfers"][0],giftTaxBasisIncrease=1),
                                              grouped["founderTransfers"][1]])
    qualified_gift = cli_json([executable],input=json.dumps(adjusted),text=True)
    assert qualified_gift["status"] == "pendingFounderGiftPools",qualified_gift
    assert qualified_gift["originalFormation"] == sequence["originalFormation"],qualified_gift
    q, = qualified_gift["giftPools"]
    unit = qualified_gift["amountDenominator"]
    assert q["draws"][0]["giftTaxBasisIncrease"] == unit
    assert q["draws"][0]["historicalShareBounds"] == dict(lower=2,upper=18),q
    assert q["historicalDraw"] == dict(lower=2,upper=21),q
    for multiplier in (2,100):
        scaled = dict(adjusted,
            parties=[dict(p,stockValue=p["stockValue"]*multiplier,
                          lots=[dict(l,value=l["value"]*multiplier,basis=l["basis"]*multiplier) for l in p["lots"]])
                     for p in adjusted["parties"]],
            founderTransfers=[dict(adjusted["founderTransfers"][0],giftTaxBasisIncrease=multiplier),
                              adjusted["founderTransfers"][1]],
            reporting=dict(adjusted["reporting"],classes=[
                dict(c,valuePerShare=c["valuePerShare"]*multiplier)
                for c in adjusted["reporting"]["classes"]]))
        scaled_result = cli_json([executable],input=json.dumps(scaled),text=True)
        scaled_pool, = scaled_result["giftPools"]
        assert scaled_pool["historicalDraw"] == q["historicalDraw"],scaled_pool
        assert [d["historicalShareBounds"] for d in scaled_pool["draws"]] == [
            d["historicalShareBounds"] for d in q["draws"]],scaled_pool
        assert scaled_pool["draws"][0]["giftTaxBasisIncrease"] == (
            multiplier*scaled_result["amountDenominator"]),scaled_pool
    # A traced onward gift consumes its earlier receipt and inherits its
    # unresolved original lot identity. The original pool is charged once.
    onward = dict(grouped,parties=[dict(grouped["parties"][0],stockValue=82),
        dict(grouped["parties"][1],stockValue=16),grouped["parties"][2]],
        holdings=[dict(h,shares=n) for h,n in zip(grouped["holdings"],(82,16,4))],
        founderTransfers=[adjusted["founderTransfers"][0],dict(gift,payer=1,recipient=2,shares=3,sourceTransfer=0)])
    known_onward = cli_json([executable],input=json.dumps(onward),text=True)
    assert known_onward["status"] == "pendingFounderGiftPools",known_onward
    assert known_onward["basisReview"]["code"] == "founderGiftPoolIdentification",known_onward
    assert known_onward["originalFormation"] == sequence["originalFormation"],known_onward
    onward_pool, = known_onward["giftPools"]
    onward_units = known_onward["amountDenominator"]
    assert onward_pool["historicalDraw"] == dict(lower=2,upper=18),onward_pool
    root_draw, = onward_pool["draws"]
    assert (root_draw["transferIndex"],root_draw["shares"],root_draw["giftTaxBasisIncrease"]) == (0,18,onward_units)
    child, = onward_pool["onwardGifts"]
    assert child == dict(transferIndex=1,sourceTransfer=0,payer=1,recipient=2,shares=3,grossGift=3*onward_units),child
    assert known_onward["reporting"]["corporationStatement"]["property"]["other"]["marketValue"] == (
        81*known_onward["reporting"]["amountDenominator"]),known_onward
    projected = cli_json([executable,"--v1"],input=json.dumps(onward),text=True)
    projected_pool, = projected["giftPools"]
    projected_units = projected["amountDenominator"]
    assert projected_pool["historicalDraw"] == onward_pool["historicalDraw"],projected
    assert projected_pool["draws"][0]["giftTaxBasisIncrease"] == projected_units,projected
    assert projected_pool["onwardGifts"] == [
        dict(child,grossGift=3*projected_units)],projected
    multi_hop = deepcopy(onward)
    multi_hop["parties"][2]["stockValue"] = 3
    multi_hop["holdings"][2]["shares"] = 3
    multi_hop["parties"].append(dict(grouped["parties"][2],id=3,lots=[],stockValue=1))
    multi_hop["holdings"].append(dict(multi_hop["holdings"][2],owner=3,shares=1))
    multi_hop["founderTransfers"].append(dict(gift,payer=2,recipient=3,shares=1,sourceTransfer=1))
    inherited = cli_json([executable],input=json.dumps(multi_hop),text=True)
    inherited_pool, = inherited["giftPools"]
    inherited_units = inherited["amountDenominator"]
    assert inherited_pool["historicalDraw"] == onward_pool["historicalDraw"],inherited_pool
    assert [(r["transferIndex"],r["sourceTransfer"],r["shares"],r["grossGift"]) for r in
            inherited_pool["onwardGifts"]] == [(1,0,3,3*inherited_units),(2,1,1,inherited_units)],inherited
    wrong_owner = deepcopy(onward)
    wrong_owner["parties"][0]["stockValue"] = 79
    wrong_owner["holdings"][0]["shares"] = 79
    wrong_owner["parties"][1]["stockValue"] = 19
    wrong_owner["holdings"][1]["shares"] = 19
    wrong_owner["founderTransfers"][1]["payer"] = 0
    invalid = cli_json([executable],input=json.dumps(wrong_owner),text=True)
    assert (invalid["kind"],invalid["code"]) == ("invalid","founderContractSource"),invalid
    wrong_class = deepcopy(onward)
    wrong_class["parties"][1]["stockValue"] = 18
    wrong_class["parties"][2]["stockValue"] = 2
    wrong_class["holdings"][1]["shares"] = 18
    wrong_class["holdings"][2]["shares"] = 1
    wrong_class["holdings"].append(dict(owner=2,stockClass=1,shares=3,votesPerShare=0))
    for owner,shares in ((0,82),(1,18),(2,1)):
        wrong_class["parties"][owner]["issuedClasses"] = [dict(stockClass=0,shares=shares,value=shares)]
    wrong_class["parties"][2]["issuedClasses"].append(dict(stockClass=1,shares=3,value=1))
    wrong_class["founderTransfers"][0]["stockClass"] = 0
    wrong_class["founderTransfers"][1]["stockClass"] = 1
    invalid = cli_json([executable],input=json.dumps(wrong_class),text=True)
    assert (invalid["kind"],invalid["code"]) == ("invalid","founderContractSource"),invalid
    child_tax = deepcopy(onward)
    child_tax["founderTransfers"][1]["giftTaxBasisIncrease"] = 1
    pending_child_tax = cli_json([executable],input=json.dumps(child_tax),text=True)
    assert (pending_child_tax["kind"],pending_child_tax["code"]) == (
        "gap","partialInvestmentContract"),pending_child_tax
    for root_adjustment,addition in product((0,1),(0,1)):
        exhausted = deepcopy(onward)
        for owner, shares in ((0,0),(1,1),(2,101)):
            exhausted["parties"][owner]["stockValue"] = shares
            exhausted["holdings"][owner]["shares"] = shares
        exhausted["holdings"] = [h for h in exhausted["holdings"] if h["shares"]]
        exhausted["founderTransfers"][0].update(shares=100,giftTaxBasisIncrease=root_adjustment)
        exhausted["founderTransfers"][1].update(shares=100,giftTaxBasisIncrease=addition)
        exact = cli_json([executable],input=json.dumps(exhausted),text=True)
        assert exact["status"] == "mixed",exact
        rows = exact["qualifiedPostings"]+exact["taxablePostings"]
        root_gift, = next(p["outgoingFounderTransfers"] for p in rows if p["owner"]==0)
        final_gift, = next(p["outgoingFounderTransfers"] for p in rows if p["owner"]==1)
        units = exact["amountDenominator"]
        assert root_gift["recipientGainBasis"] == root_gift["recipientLossBasis"] == (20+root_adjustment)*units,exact
        assert final_gift["recipientGainBasis"] == final_gift["recipientLossBasis"] == (20+root_adjustment+addition)*units,exact
    loss_chain = deepcopy(exhausted)
    loss_chain["parties"][0]["lots"][0]["basis"] = 90
    for step in loss_chain["founderTransfers"]:
        step["giftTaxBasisIncrease"] = 0
    dual = cli_json([executable],input=json.dumps(loss_chain),text=True)
    assert dual["status"] == "mixed",dual
    dual_rows = dual["qualifiedPostings"] + dual["taxablePostings"]
    for owner in (0,1):
        step, = next(p["outgoingFounderTransfers"] for p in dual_rows if p["owner"]==owner)
        assert step["recipientGainBasis"] == 109 * dual["amountDenominator"],dual
        assert step["recipientLossBasis"] == 100 * dual["amountDenominator"],dual
    untraced_child = deepcopy(exhausted)
    for owner,shares in ((1,98),(2,4)):
        untraced_child["parties"][owner]["stockValue"] = shares
        next(h for h in untraced_child["holdings"] if h["owner"]==owner)["shares"] = shares
    untraced_child["founderTransfers"][1].update(shares=3,giftTaxBasisIncrease=0)
    pending = cli_json([executable],input=json.dumps(untraced_child),text=True)
    assert pending["status"] == "pendingFounderGiftPools",pending
    root_pool, = pending["giftPools"]
    assert [(g["shares"],g["grossGift"]) for g in root_pool["onwardGifts"]] == [(3,3)],pending
    full_root, = root_pool["draws"]
    assert (full_root["recipientGainBasis"],full_root["recipientLossBasis"]) == (
        21*pending["amountDenominator"],21*pending["amountDenominator"]),pending
    for audit, basis, chain in product((False,True),(81,90),(loss_chain,untraced_child)):
        cold = deepcopy(chain)
        cold["parties"][0]["lots"][0]["basis"] = basis
        cold["founderTransfers"][0]["giftTaxBasisIncrease"] = 1
        invalid = cli_json([executable,*(["--v1"] if audit else [])],input=json.dumps(cold),text=True)
        assert invalid["kind"] == "invalid" and invalid["code"] in (
            "giftAdjustmentValue","founderContractSource"),invalid
    for audit, basis in product((False,True),(81,90)):
        alternative = deepcopy(untraced_child)
        alternative["parties"][0]["lots"][0]["basis"] = basis
        alternative["founderTransfers"][0]["giftTaxBasisIncrease"] = 0
        settled = cli_json([executable,*(["--v1"] if audit else [])],input=json.dumps(alternative),text=True)
        draw, = settled["giftPools"][0]["draws"]
        units = settled["amountDenominator"]
        assert (draw["recipientGainBasis"],draw["recipientLossBasis"]) == ((basis+19)*units,100*units),settled
    self_source = dict(onward,founderTransfers=[onward["founderTransfers"][0],
        dict(onward["founderTransfers"][1],sourceTransfer=1)])
    invalid = cli_json([executable],input=json.dumps(self_source),text=True)
    assert (invalid["kind"],invalid["code"]) == ("invalid","founderContractSource"),invalid
    for sibling_shares in (15,16):
        chain = deepcopy(onward)
        for owner,shares in ((1,16-sibling_shares),(2,4+sibling_shares)):
            chain["parties"][owner]["stockValue"] = shares
            chain["holdings"][owner]["shares"] = shares
        chain["holdings"] = [h for h in chain["holdings"] if h["shares"]]
        chain["founderTransfers"].append(dict(onward["founderTransfers"][1],shares=sibling_shares))
        settlement = cli_json([executable],input=json.dumps(chain),text=True)
        if sibling_shares == 15:
            assert settlement["status"] == "pendingFounderGiftPools",settlement
            result_pool, = settlement["giftPools"]
            assert [r["shares"] for r in result_pool["onwardGifts"]] == [3,15],settlement
            assert result_pool["historicalDraw"] == dict(lower=2,upper=18),settlement
        else:
            assert (settlement["kind"],settlement["code"]) == ("invalid","founderContractSource"),settlement
    linked_service = dict(onward,founderTransfers=[onward["founderTransfers"][0],
        dict(onward["founderTransfers"][1],purpose="compensation",
             serviceFacts=dict(serviceRecipient="payingFounder",expense="ordinaryCurrent"))])
    unresolved_service = cli_json([executable],input=json.dumps(linked_service),text=True)
    assert (unresolved_service["kind"],unresolved_service["code"]) == (
        "gap","partialInvestmentContract"),unresolved_service
    # Economic entitlements of 8.1 and 1.9 shares do not create
    # fractional voting shares. A single documented share combines the remainders.
    proportional_donee = dict(b,stockValue=20,lots=[dict(b["lots"][0],value=10,exposure=metals[0][0])])
    fractional = dict(linked_contract,parties=[dict(a,stockValue=90),proportional_donee],
        holdings=[dict(h,shares=n) for h,n in zip(controls,(9,2))],
        reporting=dict(gift_reporting,classes=[dict(stockClass=0,valuePerShare=10,venue="neither")]))
    missing_certificate = cli_json([executable],input=json.dumps(fractional),text=True)
    assert missing_certificate["status"] == "pendingFounderGift",missing_certificate
    assert missing_certificate["gift"]["gainBasis"] is None and (
        missing_certificate["basisReview"]["code"] == "founderContractFractionalRegister"),missing_certificate
    with_certificate = dict(fractional,parties=[dict(a,stockValue=90,issuedClasses=[
        dict(stockClass=0,shares=9,value=90)],investmentContractPrice=dict(
        shareCertificates=[dict(stockClass=0,consolidationReference="Register C-3 identifies the combined share")])),
        dict(proportional_donee,issuedClasses=[dict(stockClass=0,shares=2,value=20)])])
    mixed_pool = dict(with_certificate,parties=[
        dict(with_certificate["parties"][0],stockValue=80,issuedClasses=[dict(stockClass=0,shares=8,value=80)]),
        dict(proportional_donee,stockValue=30,issuedClasses=[dict(stockClass=0,shares=3,value=30)])],
        holdings=[dict(h,shares=n) for h,n in zip(controls,(8,3))],founderTransfers=[gift,gift])
    blended = cli_json([executable],input=json.dumps(mixed_pool),text=True)
    assert blended["status"] == "pendingFounderGiftPools",blended
    pool, = blended["giftPools"]
    assert (pool["historicalShares"],pool["currentShares"],pool["consolidatedShares"]) == (8,1,1),pool
    assert pool["earlierUnpricedShares"] == 0 and pool["historicalDraw"] == dict(lower=0,upper=2),pool
    assert Fraction(pool["consolidatedBasis"],blended["amountDenominator"]) == 9+Fraction(1,81),pool
    assert [d["earlierUnpricedDraw"] for d in pool["draws"]] == [0,0],pool
    extra_opening = dict(mixed_pool,parties=[dict(mixed_pool["parties"][0],issuedClasses=[
            dict(stockClass=0,shares=8,value=80)]),dict(mixed_pool["parties"][1],issuedClasses=[
            dict(stockClass=0,shares=3,value=30)])],
        holdings=[dict(h,shares=n) for h,n in zip(controls,(9,3))])
    holdings_without_date = cli_json([executable],input=json.dumps(extra_opening),text=True)
    pool, = holdings_without_date["giftPools"]
    assert pool["earlierUnpricedShares"] == 0 and pool["otherUnpricedShares"] == 1,pool
    assert [d["earlierUnpricedDraw"] for d in pool["draws"]] == [0,0],pool
    assert pool["historicalDraw"] == dict(lower=0,upper=2),pool
    dated = dict(extra_opening["parties"][0])
    dated["investmentContractPrice"] = dict(dated["investmentContractPrice"],priorUnpricedStock=[
        dict(stockClass=0,shares=1,closingReference="2024-01-10 grant register, before either property delivery")])
    earlier_opening = dict(extra_opening,parties=[dated,extra_opening["parties"][1]])
    with_earlier = cli_json([executable],input=json.dumps(earlier_opening),text=True)
    pool, = with_earlier["giftPools"]
    assert pool["earlierUnpricedShares"] == 1 and pool["otherUnpricedShares"] == 0,pool
    assert pool["consolidatedShares"] == 1,pool
    assert [d["earlierUnpricedDraw"] for d in pool["draws"]] == [1,0],pool
    assert pool["historicalDraw"] == dict(lower=0,upper=1),pool
    contemporary = dict(extra_opening,parties=[dict(extra_opening["parties"][0],services=10),
                                              extra_opening["parties"][1]])
    granted = cli_json([executable],input=json.dumps(contemporary),text=True)
    pool, = granted["giftPools"]
    assert pool["earlierUnpricedShares"] == 0 and pool["otherUnpricedShares"] == 1,pool
    assert [d["earlierUnpricedDraw"] for d in pool["draws"]] == [0,0],pool
    combined_history = dict(earlier_opening,holdings=[
        dict(earlier_opening["holdings"][0],shares=10),earlier_opening["holdings"][1]])
    unresolved_priority = cli_json([executable],input=json.dumps(combined_history),text=True)
    pool, = unresolved_priority["giftPools"]
    assert (pool["earlierUnpricedShares"],pool["otherUnpricedShares"]) == (1,1),pool
    assert [d["earlierUnpricedDraw"] for d in pool["draws"]] == [None,None],pool
    assert pool["historicalDraw"] == dict(lower=0,upper=1),pool
    for source,expected in (("historical",Fraction(10,81)),("current",Fraction(10)),
                            ("consolidated",9+Fraction(1,81))):
        candidate = dict(with_certificate,founderTransfers=[dict(gift,sourceContract=source,
            sourceIdentification=dict(certificate=dict(delivered=f"Delivered {source} certificate")))])
        result = cli_json([executable],input=json.dumps(candidate),text=True)
        assert result["status"] == "mixed",result
        e, = result["qualifiedPostings"][0]["outgoingFounderTransfers"]
        assert Fraction(e["payerBasis"],result["amountDenominator"]) == expected,e
    # A separately negotiated cash payment included in the property price
    # follows the contract's cash allocation and produces boot.
    boot = dict(linked_contract,parties=[
        dict(a,stockValue=98,cash=1,investmentContractPrice=dict(cash=1)),b],
        holdings=[dict(h,shares=n) for h,n in zip(controls,(98,2))],
        founderTransfers=[dict(gift,sourceContract="historical",
            sourceIdentification=dict(certificate=dict(delivered="Delivered historical certificate")))])
    settled_boot = cli_json([executable],input=json.dumps(boot),text=True)
    assert settled_boot["status"] == "mixed",settled_boot
    covered_posting, = settled_boot["qualifiedPostings"]
    assert covered_posting["exchangeGain"]["total"] == settled_boot["amountDenominator"],settled_boot
    # Rev. Rul. 2003-51 uses the first actual register and then a
    # distinct register for the stock tender alongside the new property.
    share_multiple = 79*80
    first_w = dict(a,stockValue=100,issuedClasses=[dict(stockClass=0,shares=100*share_multiple,value=100)])
    first_b = dict(b,stockValue=1,issuedClasses=[dict(stockClass=0,shares=share_multiple,value=1)])
    def holding(owner,shares):
        return dict(owner=owner,stockClass=0,shares=shares*share_multiple,votesPerShare=1)
    def outsider(owner,contributors,pct):
        return dict(holding(owner,0),shares=contributors*share_multiple*(100-pct)//pct)
    def second_stock(lot,value):
        return dict(prototype["lots"][0],id=lot,value=value,basis=0,exposure=equity(20),
                    acquired=template["date"])
    successor_parties = [dict(prototype,id=i,stockValue=value,cash=0,
        issuedClasses=[dict(stockClass=0,shares=value*share_multiple,value=value)],lots=lots)
        for i,value,lots in ((0,100,[second_stock(10,81),second_stock(11,19)]),
            (1,1,[second_stock(12,1)]),(2,50,[dict(prototype["lots"][0],id=13,
                value=50,basis=20,exposure=ordinary(7))]))]
    delivery = [dict(owner=0,stockClass=0,sourceContract="historical",lot=10,shares=81*share_multiple),
                dict(owner=0,stockClass=0,sourceContract="current",lot=11,shares=19*share_multiple),
                dict(owner=1,stockClass=0,lot=12,shares=share_multiple)]
    successor = dict(firstIssuer=20,secondIssuer=21,secondDate=template["date"],
        sequenceReference="Same-day successive issuer closing registers",
        stockDeliveries=delivery,parties=successor_parties,
        holdings=[holding(0,100),holding(1,1),holding(2,50),outsider(3,151,80)],
        investment=template["investment"],
        reporting=dict(gift_reporting,acquirer=dict(name="Successor",ownReturn=21),
            transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1,2)]),
        postLookThrough=[
            dict(owner=0,exposure=metals[0][0],value=81),
            dict(owner=0,exposure=metals[1][0],value=19),
            dict(owner=1,exposure=ordinary(6),value=1),
            dict(owner=2,exposure=ordinary(7),value=50)])
    linked_steps = dict(linked_contract,founderTransfers=[],parties=[first_w,first_b],
        holdings=[holding(0,100),holding(1,1),outsider(4,101,80)],
        agreementDate=20250601,integration="qualifiedSuccessive",successiveIssue=successor)
    link = cli_json([executable],input=json.dumps(linked_steps),text=True)
    assert link["status"] == "successiveIssue" and link["qualificationReview"] is None,link
    assert link["originalFormation"]["status"] == "mixed",link
    assert (link["firstIssuer"],link["secondIssuer"]) == (20,21),link
    assert link["successorFormation"]["status"] == "qualified",link
    successor_rows = {r["owner"]:r for r in link["successorFormation"]["postings"]}
    u = link["amountDenominator"]
    assert [(r["lot"],r["corporateBasis"]) for r in successor_rows[0]["lots"]] == [(10,u),(11,19*u)],link
    assert [r["stockAcquired"] for r in successor_rows[0]["lots"]] == [
        first_w["lots"][0]["acquired"],template["date"]],link
    assert [successor_rows[i]["aggregateStockBasis"] for i in (0,1,2)] == [20*u,u,20*u],link
    assert link["reporting"]["corporationStatement"]["property"]["other"]["marketValue"] == (
        81*link["reporting"]["amountDenominator"]),link
    later_filing = link["reporting"]["successorFiling"]
    assert later_filing["corporationStatement"]["subject"]["name"] == "Successor",later_filing
    assert {row["subject"]["name"] for row in later_filing["transferorStatements"]} == {"0","2"},later_filing
    def exact_successive_oracle(reply):
        report = reply["reporting"]
        later = report["successorFiling"]
        posted = {r["owner"]:r for r in reply["successorFormation"]["postings"]}
        result_units = reply["amountDenominator"]
        return [posted[i]["aggregateStockBasis"]//result_units for i in (0,1,2)] + [
            report["corporationStatement"]["property"]["other"]["marketValue"]//report["amountDenominator"],
            later["corporationStatement"]["property"]["other"]["marketValue"]//later["amountDenominator"],
            later["corporationStatement"]["property"]["other"]["adjustedBasis"]//later["amountDenominator"]]
    at_eighty = exact_successive_oracle(link)
    assert at_eighty == [20,1,20,81,151,41],link
    first_below = dict(linked_steps,holdings=linked_steps["holdings"][:-1]+[outsider(4,101,79)])
    second_below = dict(linked_steps,successiveIssue=dict(successor,
        holdings=successor["holdings"][:-1]+[outsider(3,151,79)]))
    def per_owner_values(issue,owner):
        q = issue.get("qualifiedPostings",issue.get("postings",[]) if issue["status"]=="qualified" else [])
        t = issue.get("taxablePostings",issue.get("postings",[]) if issue["status"]=="taxable" else [])
        taxable_gain = sum(a["recognized"] for r in t if r["owner"]==owner for a in r["assetResults"])
        qualified_gain = sum(r["exchangeGain"]["total"] for r in q if r["owner"]==owner)
        stock_basis = sum(r["aggregateStockBasis"] for r in q if r["owner"]==owner)
        stock_basis += sum(r["stockCost"] for r in t if r["owner"]==owner)
        return taxable_gain+qualified_gain,stock_basis
    for key,scenario,expected in (
            ("successiveMixedFirstControl",first_below,[98,0,0,0,100,1,20]),
            ("successiveMixedSecondControl",second_below,[18,80,0,30,100,1,50])):
        result = cli_json([executable],input=json.dumps(scenario),text=True)
        assert (result["status"],result.get("treatment")) == ("successiveIssue","ifSeparateSteps"),result
        assert result["qualificationReview"]["code"] == "successiveIssueInteraction",result
        first_gain,_ = per_owner_values(result["originalFormation"],0)
        later = [per_owner_values(result["successorFormation"],i) for i in (0,1,2)]
        raw = [first_gain]+[g for g,_ in later]+[b for _,b in later]
        amounts = [Fraction(v,result["amountDenominator"]) for v in raw]
        assert amounts == expected,result
        assert result["reporting"]["actualReview"]["code"] == "successiveIssueInteraction",result
        assert result["reporting"]["corporationStatement"] is None and "successorFiling" not in result["reporting"]
        controls = result["controlFindings"]
        first_fails = key == "successiveMixedFirstControl"
        assert controls == dict(originalContributors=not first_fails,successorContributors=first_fails,
                                successorDirectTargetControl=not first_fails),result
        condition = result["reporting"]["ifSeparateSteps"]
        if first_fails:
            assert "directly to the successor" in result["qualificationReview"]["reason"],result
            assert condition["originalFiling"]["corporationStatement"] is None,result
            successor_report = condition["successorFiling"]
            assert successor_report["corporationStatement"]["property"]["other"] == dict(
                marketValue=151*successor_report["amountDenominator"],
                adjustedBasis=121*successor_report["amountDenominator"]),result
        else:
            assert "historic target business" in result["qualificationReview"]["reason"],result
            original_report = condition["originalFiling"]
            assert original_report["corporationStatement"]["property"]["other"] == dict(
                marketValue=81*original_report["amountDenominator"],
                adjustedBasis=original_report["amountDenominator"]),result
            assert condition["successorFiling"]["corporationStatement"] is None,result
        observed_input_pairs[key] = [[int(v) for v in amounts],at_eighty]
    def position(owner,stock_class,count,votes=1):
        return dict(owner=owner,stockClass=stock_class,shares=int(count*share_multiple),votesPerShare=votes)

    def issued(stock_class,count):
        return dict(stockClass=stock_class,shares=count*share_multiple,value=count)

    def two_class_filing(facts):
        return dict(facts,classes=[*facts["classes"],dict(facts["classes"][0],stockClass=1)])

    fractional_second = deepcopy(first_below)
    later = fractional_second["successiveIssue"]
    later["parties"][2]["issuedClasses"] = [issued(0,19),issued(1,31)]
    later["holdings"] = [position(0,0,100),position(1,0,1),position(2,0,19),position(3,0,30),
                         position(2,1,31,2),position(3,1,Fraction(31,4),2)]
    later["reporting"] = two_class_filing(later["reporting"])

    fractional_first = deepcopy(second_below)
    founder = fractional_first["parties"][0]
    founder["issuedClasses"] = [issued(0,50),issued(1,50)]
    founder["investmentContractPrice"] = dict(classValues=[[0,40],[1,41]])
    fractional_first["holdings"] = [
        position(0,0,50),position(1,0,1),position(4,0,Fraction(27,2)),
        position(0,1,50,3),position(4,1,Fraction(49,4),3)]
    fractional_first["reporting"] = two_class_filing(fractional_first["reporting"])
    later = fractional_first["successiveIssue"]
    stock = later["parties"][0]["lots"][0]
    blocks = [(0,"historical",10,40),(0,"current",11,10),(1,"historical",14,41),(1,"current",15,9)]
    later["parties"][0]["lots"] = [dict(stock,id=lot,value=value,exposure=dict(security=dict(issuer=20,issue=c)))
                                   for c,_,lot,value in blocks]
    later["stockDeliveries"] = [dict(owner=0,stockClass=c,sourceContract=source,lot=lot,shares=value*share_multiple)
                                 for c,source,lot,value in blocks]+[delivery[-1]]

    for scenario,denominator,leg,name,return_id,owners,value,basis in (
            (fractional_second,5,"successorFiling","Successor",21,{0,2},151,121),
            (fractional_first,81,"originalFiling","Issuer",9,{0},81,1)):
        for mode in ((),("--v1",)):
            out = cli_json([executable,*mode],input=json.dumps(scenario),text=True)
            assert out["amountDenominator"] == denominator and out["treatment"] == "ifSeparateSteps",out
            original_controls = leg == "originalFiling"
            assert out["controlFindings"] == dict(originalContributors=original_controls,
                successorContributors=not original_controls,successorDirectTargetControl=original_controls),out
            report = out["reporting"]
            assert report["corporationStatement"] is None and report["actualReview"]["code"] == "successiveIssueInteraction",out
            assert "successorFiling" not in report,out
            terms = report["ifSeparateSteps"][leg]
            assert terms["amountDenominator"] == denominator,out
            corp = terms["corporationStatement"]
            assert (corp["subject"]["name"],corp["attachToReturns"]) == (name,[return_id]),out
            assert corp["property"]["other"] == dict(marketValue=value*denominator,adjustedBasis=basis*denominator),out
            assert {(r["subject"]["name"],tuple(r["attachToReturns"])) for r in terms["transferorStatements"]} == {
                (str(owner),(owner,)) for owner in owners},out
            bare = dict(scenario,reporting=None,successiveIssue=dict(scenario["successiveIssue"],reporting=None))
            assert cli_json([executable,*mode],input=json.dumps(bare),text=True) == {
                k:v for k,v in out.items() if k != "reporting"},out

    issuer_block = [*first_below["holdings"][:-1], dict(first_below["holdings"][-1],owner=21)]
    acquired_control = cli_json([executable],input=json.dumps(dict(first_below,holdings=issuer_block)),text=True)
    assert acquired_control["controlFindings"] == dict(originalContributors=False,successorContributors=True,
                                                       successorDirectTargetControl=True),acquired_control
    for invalid,issue in (
            (dict(linked_steps,successiveIssue=None),"successiveContractControl"),
            (dict(linked_steps,integration="unresolved",successiveIssue=None),"integratedOwnership"),
            (dict(linked_steps,successiveIssue=dict(successor,stockDeliveries=delivery[:-1])),"successiveIssueRecordMissing"),
            (dict(linked_steps,successiveIssue=dict(successor,stockDeliveries=[
                dict(delivery[0],shares=80*share_multiple),*delivery[1:]])),"successiveIssueRecord")):
        result = cli_json([executable],input=json.dumps(invalid),text=True)
        assert result["code"] == issue,result
    reordered = dict(linked_steps,parties=list(reversed(linked_steps["parties"])),
        successiveIssue=dict(successor,parties=list(reversed(successor_parties)),stockDeliveries=list(reversed(delivery))))
    swapped = cli_json([executable],input=json.dumps(reordered),text=True)
    assert swapped["status"] == "successiveIssue",swapped
    from_records = cli_json([executable],input=json.dumps(dict(linked_steps,integration="unresolved")),text=True)
    assert from_records == link,(from_records,link)
    swapped_rows = {r["owner"]:r for r in swapped["successorFormation"]["postings"]}
    assert successor_rows == swapped_rows,(successor_rows,swapped_rows)
    missing_stockless_portfolio = split_contract(metals,[0],party=stockless_price,investment=template["investment"])
    assert missing_stockless_portfolio["code"] == "poolExposureChange",missing_stockless_portfolio

    # An outside sale of identified old or new shares changes the one
    # corporate control register. Its separately paid price stays at holder level.
    def vote(owner,shares):
        return dict(owner=owner,stockClass=0,shares=shares,votesPerShare=1)
    for legacy, other_holders in product((False,True),(19,20)):
        outside = vote(2,other_holders)
        at_issue = [vote(0,81),outside]
        final = [vote(0,80),outside,vote(3,1)]
        sale = dict(seller=0,buyer=3,stockClass=0,shares=1,cashPaidToSeller=1,
                    settledOn=template["date"],preIssueHoldings=[vote(0,1),outside] if legacy else [outside])
        fact = dict(bindingOldShareSale=sale) if legacy else dict(bindingNewShareSale=dict(
            sale=sale,originalIssueHoldings=at_issue,priceEvidence=dict(separatePrices=dict(
                issueClassValue=100,propertyPriceReference="property closing",
                stockSaleReference="independent stock disposition price"))))
        assessed = split_contract(metals,[0],party=dict(issuedClasses=[
            dict(stockClass=0,shares=80 if legacy else 81,value=100)]),holdings=final,
            integration="bindingSale",agreementDate=20250601,**fact)
        assert assessed["status"] == ("mixed" if other_holders==19 else "taxable"),assessed
        if other_holders==19:
            assert [(r["lot"],r["recognized"]) for r in assessed["qualifiedPostings"][0]["lots"]] == [(0,0)],assessed

    # Whole-closing §351 control still governs the tangible lots. The
    # §367(a) posting belongs to the protected lot when the issuer is foreign.
    for foreign in (False,True):
        international = dict(foreignAcquirer=foreign,additionalRegime=False,owners=[dict(
            owner=0,usPerson=True,outsideLossException=False,lots=[
                dict(lot=i,subjectBefore=True,subjectAfter=True,rule="tangible" if foreign else "noOutboundTransfer")
                for i in (0,1)])])
        with_international = split_contract(metals,[0],international=international)
        assert with_international["status"] == "mixed",with_international
        assert with_international["qualifiedPostings"][0]["lots"][0]["recognized"] == (80 if foreign else 0)
        assert with_international["taxablePostings"][0]["assetResults"][0]["recognized"] == 18

    # The whole-closing 100% interest requires the stock GRA. The
    # related later sale recognizes its deferred gain on the protected stock.
    interest_fraction = dict(owned=100,outstanding=100)
    stock_rule = {"stock":dict(facts=dict(investorAfter=dict(votes=interest_fraction,value=interest_fraction),
                                         effectiveFiveYearAgreement=True))}
    for gra in (True,False):
        details = dict(stock_rule["stock"]["facts"],effectiveFiveYearAgreement=gra)
        schedule = dict(lot=1,subjectBefore=True,subjectAfter=True,rule={"stock":dict(facts=details)})
        if gra:
            schedule["completeGRASale"] = dict(date=20260630,electEventYear=True)
        facts = dict(foreignAcquirer=True,additionalRegime=False,owners=[dict(
            owner=0,usPerson=True,outsideLossException=False,lots=[
                dict(lot=0,subjectBefore=True,subjectAfter=True,rule="tangible"),schedule])])
        cross_border = split_contract([(metal,81),(share,19)],[1],
            dict(historicalSecurities=[historical(share,True)]),international=facts)
        assert cross_border["status"] == "mixed",cross_border
        q, = cross_border["qualifiedPostings"]
        assert q["lots"][0]["recognized"] == (0 if gra else 18),cross_border
        if gra:
            outbound, = q["internationalLots"]
            assert outbound["graSale"]["gainRecognized"] == 18,outbound

    # A single owner's branch spans the taxable metal and historically
    # protected IP. Section 91 uses gains on both parcels, and a separate
    # founder keeps its known §1.351-3 statement.
    foreign_charges = [dict(year=2025,revenue=100,rateBp=700,unrelatedRoyalty=0)]
    for basis in (0,1):
        metal_lot, ip_lot = [dict(prototype["lots"][0],id=i,exposure=e,value=v,basis=b)
                             for i,(e,v,b) in enumerate([(metal,81,1),(ordinary(4),19,basis)])]
        founder = dict(prototype,id=0,lots=[metal_lot,ip_lot],stockValue=100,cash=0,
                       issuedClasses=[dict(stockClass=0,shares=100,value=100)],
                       investmentContract=contract,investmentContractLots=[1])
        separate = dict(prototype,id=1,lots=[dict(ip_lot,id=2,value=1,basis=1)],
                        stockValue=1,cash=0,investmentContract=contract,
                        issuedClasses=[dict(stockClass=0,shares=1,value=1)])
        owner_fraction = dict(owned=80,outstanding=100)
        branch = dict(owner=0,branch=7,lots=[0,1],domesticCorporation=True,substantiallyAll=True,
            ownershipAfter=dict(votes=owner_fraction,value=owner_fraction),otherDomesticUSShareholder=False,
            shareholderPFIC=False,controlledForeignCorporation=True,recapture904=0,overlap904=0,
            legacyRecapture=0,legacyComputation="No prior losses",
            years=[dict(startDate=20200101,endDate=20201231,taxableIncome=0,losses=[
                dict(incurred=20200401,loss=100,deductionAllowed=100)])],
            branchDescription="Existing branch",lotDescriptions=[[0,"Metal"],[1,"Patent"]])
        foreign_owners = [dict(owner=o,usPerson=True,outsideLossException=False,lots=assets)
            for o,assets in [(0,[
                dict(lot=0,subjectBefore=True,subjectAfter=False,rule="tangible"),
                dict(lot=1,subjectBefore=True,subjectAfter=False,rule={"intangible":dict(annualCharges=foreign_charges)})]),
                (1,[dict(lot=2,subjectBefore=True,subjectAfter=False,rule="tangible")])]]
        reporting = dict(acquirer=dict(name="Foreign issuer",ownReturn=9),transferors=[
            dict(owner=o,taxpayer=dict(name=name,ownReturn=o)) for o,name in [(0,"Branch owner"),(1,"Independent founder")]],
            classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],completeAttachmentsOn=[],
            rulings=[],grandfatheredAgreement=False)
        exchange = dict(template,parties=[founder,separate],holdings=[vote(0,100),vote(1,25)],
            investment=dict(template["investment"],laterDiversification=True),reporting=reporting,
            international=dict(foreignAcquirer=True,additionalRegime=False,owners=foreign_owners,branchTransfers=[branch]))
        response = cli_json([executable],input=json.dumps(exchange),text=True)
        assert response["status"] == "foreignBranchTransfer",response
        branch_row, = response["branchPostings"]
        assert branch_row["lotGains"] == [[0,80],[1,0]],branch_row
        assert (branch_row["usSourceIncome91"],branch_row["maximumLegacyGain"]) == (20,19-basis),branch_row
        assert {p["lot"] for p in branch_row["form926IfRequired"]["property"]} == {0,1},branch_row
        assessment = response["formationBeforeBranchAdjustments"]
        assert assessment["status"] == ("qualifiedPendingOutboundBasis" if basis else "mixed"),assessment
        cash_sale, = assessment["taxablePostings"]
        assert cash_sale["assetResults"] == [dict(lot=0,recognized=80,corporateBasis=81)],cash_sale
        if basis:
            ip, = assessment["pendingOwners"][0]["lots"]
            royalties = ip["annualRoyalties"]
        else:
            ip, = [row for row in assessment["qualifiedPostings"] if row["owner"] == 0]
            royalties = ip["internationalLots"][0]["deemedRoyalties"]
        assert royalties[0]["ordinaryIncome"] == 7,royalties
        own, = response["reporting"]["transferorStatements"]
        assert own["subject"]["name"] == "Independent founder" and response["reporting"]["corporationStatement"] is None,response

    def financed(lot,face=0,recapture=0,cost=0):
        return dict(lot=lot,principal=face,qualifyingDebt=0,otherDebt=0,sellingCosts=cost,recapture=recapture,
                    method="electedOut",receipts=[])
    for limited in (False,True,None):
        note = dict(due=20271231,useProposed351=False,carryoverRecaptureLimit=limited,lots=[
            financed(0,face=10),financed(1,recapture=6)])
        traced = split_contract(metals,[1],party=dict(stockValue=90,otherBoot=10,purchaseNote=note))
        if limited is None:
            pending, = traced["pendingPostings"]
            assert pending["settlementReview"]["code"] == "recaptureLimit",traced
        else:
            q, = traced["qualifiedPostings"]
            t, = traced["taxablePostings"]
            assert q["lots"][0]["ordinaryRecapture"] == (0 if limited else 6) and q["installment"] == [],traced
            assert t["installment"][0]["issueNoteBasis"] == 10,traced
    for method, label, note_basis in (("electedOut","electedOut",Fraction(10)),
                                           ("eligible","taxableInstallment",Fraction(10,81))):
        priced_note = dict(due=20271231,useProposed351=False,carryoverRecaptureLimit=True,lots=[
            dict(financed(0,face=10),method=method),financed(1,recapture=6)])
        traced = split_contract(metals,[1],party=dict(stockValue=90,otherBoot=10,purchaseNote=priced_note))
        a, = traced["qualifiedPostings"]
        assert a["installment"] == [],traced
        actual, = traced["taxablePostings"][0]["installment"]
        assert actual["method"] == label,traced
        assert Fraction(actual["issueNoteBasis"],traced["amountDenominator"]) == note_basis,traced
    note = dict(due=20271231,useProposed351=False,lots=[financed(0,cost=3),financed(1,face=10)])
    priced_cost = split_contract(metals,[1],party=dict(stockValue=90,otherBoot=10,purchaseNote=note))
    t, = priced_cost["taxablePostings"]
    assert t["assetResults"][0]["recognized"] == 77 and t["preInstallmentRealized"] == [dict(lot=0,realized=77)],priced_cost
    assert t["installment"][0]["issueNoteBasis"] == 0,priced_cost

    q_assumption = dict(expense,stockValue=89,otherBoot=10,
        purchaseNote=dict(due=20271231,useProposed351=False,carryoverRecaptureLimit=False,lots=[
            financed(0,face=10),dict(financed(1,recapture=6),otherDebt=1)]),investmentContractPrice=dict(coveredExpenseIds=[41]))
    combined_q = split_contract(metals,[1],party=q_assumption)
    receiving, = combined_q["qualifiedPostings"]
    assert receiving["lots"][0]["ordinaryRecapture"] == 6 and receiving["installment"] == [],combined_q

    taxable_assumption = dict(expense,stockValue=89,otherBoot=10,
        purchaseNote=dict(due=20271231,useProposed351=False,lots=[
            financed(0,face=10),dict(financed(1,recapture=6,cost=3),otherDebt=1)]),investmentContractPrice=dict(coveredExpenseIds=[]))
    combined_t = split_contract(metals,[0],party=taxable_assumption)
    sale, = combined_t["taxablePostings"]
    assert sale["assetResults"] == [dict(lot=1,recognized=15,corporateBasis=18)],combined_t
    terms, = sale["installment"]
    assert (terms["method"],terms["immediateRecapture"],terms["issueNoteBasis"]) == ("current",6,0),terms
    uncertain_note = dict(taxable_assumption["purchaseNote"],lots=[
        financed(0,face=10),dict(financed(1,recapture=15,cost=3),otherDebt=1)])
    uncertain = dict(taxable_assumption,purchaseNote=uncertain_note,expenseSchedule=dict(expense["expenseSchedule"],
        obligations=[dict(obligation,sellerPrice={"contingentWhenFixed":dict(resolution="unknown")})]))
    sale, = split_contract(metals,[0],party=uncertain)["taxablePostings"]
    assert sale["conditionalNoteReviews"][0]["review"]["code"] == "closingExpenseRecapturePrice",sale
    assert sale["expenseAssets"][0]["closing"]["realizedLower"] == 14,sale
    assert sale["expenseAssets"][0]["closing"]["realizedUpper"] == 15,sale

    # Both contracts deliver a single owner's indexed preferred class. Only
    # the shares promised in the continuous June 8 agreement escape §351(g).
    def preference(n, total=2, *, indexed=True, owner=0, price_override=None):
        price = dict(classShares=[[0,81-n]] + ([[1,n]] if n else []))
        if price_override is not None:
            price = price_override
        issue = dict(stockClass=1, shares=total, value=total, limitedPreferred=True,
                     noMeaningfulGrowth=True, indexedRate=indexed, acquiredOrRelinquishedIssuerTradable=False,
                     plannedTradability=False, rights=[], bindingContractShares=n)
        common = dict(stockClass=0, shares=100-total, value=100-total)
        return split_contract(metals,[0],party=dict(stockValue=100-total, issuedClasses=[common],
            preferredIssues=[issue], investmentContractPrice=price), holdings=[
                dict(owner=0,stockClass=0,shares=100-total,votesPerShare=1),
                dict(owner=owner,stockClass=1,shares=total,votesPerShare=0)])
    aggregate = split_contract(metals,[0],party=dict(preferred,
        investmentContractPrice=dict(independentPreferred=True)))
    assert aggregate["status"]=="mixed" and aggregate["taxablePostings"][0]["stockCost"]==19
    pref_pair = []
    for total in (1,2,3):
        for n,indexed in product(range(total+1),(True,False)):
            out = preference(n,total,indexed=indexed)
            assert out["status"] == "mixed",out
            q, = out["qualifiedPostings"]
            t, = out["taxablePostings"]
            unit = out["amountDenominator"]
            def by_class(row):
                return {b["stockClass"]: (Fraction(b["value"],unit),Fraction(b["basis"],unit))
                        for b in row["contractStockBlocks"]}
            qclass = by_class(q)
            tclass = by_class(t)
            assert qclass[0] == (81-n,Fraction(81-n,81))
            assert qclass.get(1,(0,0)) == (n,Fraction(n,81))
            taxable_common = 19-total+n
            assert tclass[0] == (taxable_common,taxable_common)
            expected_pref = 0 if indexed else total-n
            assert tclass.get(1,(0,0)) == (expected_pref,expected_pref)
            assert q["lots"][0]["recognized"] == 0 and q["bootPropertyBasis"] == 0
            assert t["assetResults"][0]["recognized"] == 18*unit and t["stockCost"] == 19*unit
            if total == 1 and indexed:
                pref_pair.append(int(qclass.get(1,(0,0))[0]))
    observed_input_pairs["grandfatheredPreferred"] = pref_pair
    assert preference(3,2)["code"]=="contractPrice"
    assert preference(1,price_override=dict(classShares=[[0,81]]))["code"]=="contractPrice"
    assert preference(1,price_override={})["code"]=="contractPriceTrace"
    assert preference(1,owner=5)["code"]=="preferredIssueHoldings"
    for field, covered_lot, n, covered_fraction in product(("stockRights","warrants"),(0,1),(1,3),(0,1)):
        total = dict(stockRights=0,warrants=0)
        total[field] = n
        assigned = dict(total)
        assigned[field] = covered_fraction*n
        party = dict(stockValue=100-n,issuerPurchaseRights=total,investmentContractPrice=dict(coveredRights=assigned))
        out = split_contract(metals,[covered_lot],party=party)
        assert out["status"]=="mixed",out
        q, = out["qualifiedPostings"]
        t, = out["taxablePostings"]
        amount = assigned[field]
        assert q["lots"][0]["recognized"]==amount and q["lots"][0]["corporateBasis"]==1+amount
        assert q["bootPropertyBasis"]==amount and t["bootPropertyBasis"]==n-amount
        assert (q["corporateBootGain"],t["corporateBootRealized"])==(0,0)
        assert t["stockCost"]==metals[1-covered_lot][1]-(n-amount)
        if (field,covered_lot,n)==("warrants",0,1):
            observed_input_pairs.setdefault("grandfatheredWarrant",[]).append(q["lots"][0]["recognized"])
    invalid = dict(warrant,investmentContractPrice=dict(coveredRights=dict(stockRights=1,warrants=0)))
    assert split_contract(metals,[0],party=invalid)["code"]=="contractPrice"
    # Force the exact evaluator to rescale both covered rights and the total warrant.
    out = split_contract(metals,[0],party=dict(stockValue=98,cash=1,issuerPurchaseRights=warrant["issuerPurchaseRights"],
        investmentContractPrice=dict(coveredRights=dict(stockRights=0,warrants=1),ratableCash=True)))
    unit = out["amountDenominator"]
    assert unit>1 and out["qualifiedPostings"][0]["lots"][0]["recognized"]*100==181*unit,out
    for cash,covered_id,portion,old_statement in product((0,6),(0,1),(0,1,2),(False,True)):
        total_stock = 100-cash
        price = {} if cash == 0 else dict(cash=portion)
        party = dict(cash=cash,stockValue=total_stock,investmentContractPrice=price,
                     issuedClasses=[dict(stockClass=0,shares=1,value=total_stock)])
        filing = dict(acquirer=dict(name="Issuer",ownReturn=3),classes=[dict(stockClass=0,venue="neither",valuePerShare=1)],
                      transferors=[dict(owner=0,taxpayer=dict(name="Owner",ownReturn=4))],
                      completeAttachmentsOn=[],rulings=[],grandfatheredAgreement=old_statement)
        ans = split_contract(metals,[covered_id],party=party,reporting=filing)
        assert ans["status"] == "mixed",ans
        qualified, = ans["qualifiedPostings"]
        sold, = ans["taxablePostings"]
        value = metals[covered_id][1]
        boot = portion if cash else 0
        recognized = min(value-1,boot)
        qstock = value-boot
        qbasis = 1+recognized-boot
        assert qualified["owner"] == sold["owner"] == 0
        assert [(b["lot"],b["recognized"],b["corporateBasis"]) for b in qualified["lots"]] == [
            (covered_id,recognized,1+recognized)]
        assert sold["assetResults"] == [dict(lot=1-covered_id,recognized=99-value,corporateBasis=100-value)]
        assert (qualified["aggregateStockBasis"],sold["stockCost"]) == (qbasis,total_stock-qstock)
        for posting,market,basis in ((qualified,qstock,qbasis),(sold,total_stock-qstock,total_stock-qstock)):
            block, = posting["contractStockBlocks"]
            assert (block["stockClass"],block["value"],block["basis"]) == (0,market,basis)
            assert Fraction(block["shareNumerator"],block["shareDenominator"]) == Fraction(market,total_stock)
        filing = ans["reporting"]
        for st in [filing["corporationStatement"],*filing["transferorStatements"]]:
            amount = st["grandfatheredProperty"] if old_statement else st["property"]["recognized" if recognized else "other"]
            assert amount == dict(marketValue=value,adjustedBasis=1)
    # Old denominator excludes unconvertible dealer debt. The opposite arm now
    # qualifies even though the historical contract still covers the same lot.
    dealer = instrument("debt",use="ordinaryCustomerSale",i=24)
    result = split_contract([(share,81),(ordinary(5),19),(dealer,100)],[0],dict(
        historicalSecurities=[historical(share,True),historical(dealer,False,True,False)]))
    assert [b["lot"] for b in result["qualifiedPostings"][0]["lots"]] == [1,2],result
    assert result["taxablePostings"][0]["assetResults"] == [dict(lot=0,recognized=80,corporateBasis=81)]
    services = split_contract(metals,[0],party=dict(services=5,nonsecurityClaim=3,accruedInterest=2,
        issuerDebtFacts=dict(adjustedIssuePrice=4,creditorBasis=1,excludedCancellation=0,interestPreviouslyIncluded=1)))
    q, = services["qualifiedPostings"]
    t, = services["taxablePostings"]
    assert q["issuerDebt"] is None and q["serviceIncome"] == 0 and q["aggregateStockBasis"] == 1
    assert t["serviceIncome"] == 5 and t["stockCost"] == 29 and t["issuerDebt"]["issuerTaxableCancellation"] == 1
    # Source the transferring corporation's boot asset and assumed liabilities to each arm.
    assets = [dict(lot=50,value=5,basis=2),dict(lot=51,value=10,basis=15)]
    result = split_contract(metals,[0],party=dict(stockValue=74,otherBoot=15,debt=11,
        debtAllocation=[[0,8],[1,3]],distributedAssets=assets,
        investmentContractPrice=dict(distributedLots=[50])))
    q, = result["qualifiedPostings"]
    t, = result["taxablePostings"]
    assert (q["corporateBootGain"],q["bootPropertyBasis"],q["aggregateStockBasis"]) == (3,5,0)
    assert q["lots"][0]["recognized"] == 12 and q["lots"][0]["corporateBasis"] == 13
    assert (t["corporateBootRealized"],t["bootPropertyBasis"],t["stockCost"]) == (-5,10,6)
    # $1 of ratable cash on a 3:1 mix. Confirm exact refinement preserves class
    # identity and shares and scales a supplied class value exactly once.
    thirds = [(metal,3),(ordinary(2),1)]
    later = dict(plannedCompany=dict(ricOrReit=False,assets=[
        dict(exposure=metal,value=81),dict(exposure=ordinary(2),value=19)]))
    result = split_contract(thirds,[0],later,party=dict(stockValue=3,cash=1,
        investmentContractPrice=dict(ratableCash=True),issuedClasses=[dict(stockClass=0,shares=2,value=3)]))
    d = result["amountDenominator"]
    q, = result["qualifiedPostings"]
    t, = result["taxablePostings"]
    assert d == 4 and q["lots"][0]["recognized"] == 3 and t["stockCost"] == 3
    assert Fraction(q["contractStockBlocks"][0]["shareNumerator"],q["contractStockBlocks"][0]["shareDenominator"]) == Fraction(3,2)
    classes = [dict(stockClass=1,shares=2,value=60),dict(stockClass=2,shares=1,value=40)]
    cap = [dict(owner=0,stockClass=c["stockClass"],shares=c["shares"],votesPerShare=1) for c in classes]
    for values in ([[1,41],[2,40]],[[2,40],[1,41]]):
        result = split_contract(metals,[0],party=dict(issuedClasses=classes,investmentContractPrice=dict(classValues=values)),holdings=cap)
        q, = result["qualifiedPostings"]
        d = result["amountDenominator"]
        assert [(b["stockClass"],Fraction(b["value"],d),Fraction(b["basis"],d),
                 Fraction(b["shareNumerator"],b["shareDenominator"])) for b in q["contractStockBlocks"]] == [
            (1,41,Fraction(41,81),Fraction(41,30)),(2,40,Fraction(40,81),1)]
    for party,code in [
        (dict(cash=1,stockValue=99),"contractPriceTrace"),
        (dict(cash=1,stockValue=99,investmentContractPrice=dict(cash=1,ratableCash=True)),"contractPrice"),
        (dict(issuedClasses=classes),"contractPriceTrace"),
        (dict(issuedClasses=classes,investmentContractPrice=dict(classValues=[[1,50]])),"contractPrice"),
        (dict(issuedClasses=classes,investmentContractPrice=dict(classShares=[[2,2]])),"contractPrice"),
        (dict(stockValue=99,debt=1),"contractPriceTrace")]:
        assert split_contract(metals,[0],party=party,holdings=cap if "issuedClasses" in party else [
            dict(owner=0,stockClass=0,shares=100,votesPerShare=1)])["code"] == code
    all_taxed = split_contract(metals,[0],party=dict(stockValue=19,cash=81,investmentContractPrice=dict(cash=81)))
    assert all_taxed["status"] == "taxable"
    assert [b["recognized"] for r in all_taxed["postings"] for b in r["assetResults"]] == [80,18]
    stock_and_purchase = split_contract(metals,[0],party=dict(stockValue=81,cash=19,investmentContractPrice=dict(cash=0)))
    assert stock_and_purchase["qualifiedPostings"][0]["aggregateStockBasis"] == 1
    assert stock_and_purchase["taxablePostings"][0]["stockCost"] == 0
    assert stock_and_purchase["taxablePostings"][0]["assetResults"][0]["recognized"] == 18
    # Contradictory evidence remains invalid even if the RIC makes both stock arms taxable.
    invalid_cash = dict(stockValue=80,cash=20,investmentContractPrice=dict(cash=20))
    assert split_contract(metals,[1],dict(ricOrReit=True),party=invalid_cash)["code"] == "contractPrice"
    # Preferred-stock transition records never grandfather an investment-company transfer.
    assert run(cash_and_plant,preferredTransition={"rulingRequest":{"filedOn":19970608}})["status"] == "taxable"

    # Planned post-transfer asset composition is independent of planned diversification.
    lots = [(ordinary(0),50),(ordinary(1),50)]
    for v in (80,81):
        after = dict(ricOrReit=False,assets=[dict(exposure=equity(4),value=v),dict(exposure=ordinary(0),value=100-v)])
        assert run(lots,dict(plannedCompany=after))["status"] == ("taxable" if v>80 else "qualified")

    pool_lots = [(interest(4,"ric"),100),(interest(5,"reit"),100)]
    def profile(i, holdings):
        return dict(exposure=pool_lots[i][0],referenceValue=100,
                    parts=[dict(asset={"issuer":{"id":j}},value=n) for j,n in holdings])
    standard = [profile(i,[(20*i+j,10) for j in range(10)]) for i in range(2)]
    assert run(pool_lots)["code"] == "portfolioConstituents"
    assert run(pool_lots,dict(portfolioProfiles=standard))["status"] == "qualified"
    # An established investment-company stock profile identifies the same issue
    # whether a transferor records it as stock or as an interest in a qualifying fund.
    fund_profile = dict(standard[0], exposure=interest(4,"diversifiedInvestmentCompanyStock"))
    for label in (equity(4), instrument("corporateStock"), fund_profile["exposure"]):
        assert run([(label,100),pool_lots[1]],dict(portfolioProfiles=[fund_profile,standard[1]]))["status"] == "qualified"
    assert run(pool_lots,dict(portfolioProfiles=[dict(fund_profile, exposure=equity(4))]))["code"] == "portfolioProfile"
    assert run(pool_lots,dict(portfolioProfiles=standard,issuerGroups=[[0,7],[1,7]]))["status"] == "taxable"
    assert run(pool_lots,dict(portfolioProfiles=standard,issuerGroups=[[0,7],[0,8]]))["code"] == "portfolioIssuerGroup"
    assert run(pool_lots,dict(portfolioProfiles=[standard[0],standard[0]]))["code"] == "portfolioProfile"
    # Exactly 25% in the largest issuer and 50% in the top five.
    for a,b in ((25,6),(26,6),(25,7)):
        weights = [a,b+1,b,b,b] + [1]*(100-a-4*b-1)
        parts = [profile(i,[(100*i+j,n) for j,n in enumerate(weights)]) for i in range(2)]
        expected = a<=25 and sum(sorted(weights,reverse=True)[:5])<=50
        assert run(pool_lots,dict(portfolioProfiles=parts))["status"] == ("qualified" if expected else "taxable")

    def fraction(n,d=100):
        return dict(owned=n,total=d)
    def stake(parent,child,vote,value,share=None):
        return dict(parent=parent,corporation=child,votes=fraction(vote),value=fraction(value),
                    assetShare=fraction(value if share is None else share))
    def books(company, assets):
        return dict(entity=company, assets=[dict(exposure=e,value=v) for e,v in assets])
    opaque = lambda i, finding=None: interest(i,{"otherEntity":{"substantiallyAllListed":finding}})
    def excluded(entity):
        return dict(entity=entity,treatment="noApplicablePartialLookThrough2025",reference="Tax opinion Exhibit A")
    via_llc = [(opaque(8),81),(ordinary(0),19)]
    cash_entity = books(9,[("money",100)])
    table = [books(8,[(opaque(9),90),("money",10)]),cash_entity]
    assert run(via_llc,dict(underlyingEntities=table))["status"] == "taxable"
    assert run([(opaque(8,False),81),via_llc[1]],dict(underlyingEntities=table))["code"] == "conflictingEntityComposition"
    table[1] = books(9,[(ordinary(4),100)])
    assert run(via_llc,dict(underlyingEntities=table))["code"] == "investmentAssetUse"
    assert run([(opaque(8,False),81),via_llc[1]],dict(underlyingEntities=table))["status"] == "qualified"
    table[0] = books(8,[(opaque(9),90)])
    assert run(via_llc,dict(underlyingEntities=table))["status"] == "qualified"
    # Multiple paths to the same entity resolve once. A cycle has no conclusive endpoint.
    network = [books(i,[(opaque(i+1),60),(opaque(i+2),40)]) for i in range(8,48)]
    endpoints = [books(i,[("money",100)]) for i in (48,49)]
    assert run(via_llc,dict(underlyingEntities=network+endpoints))["status"] == "taxable"
    endpoints[0] = books(48,[(opaque(8),100)])
    assert run(via_llc,dict(underlyingEntities=network+endpoints))["code"] == "investmentAssetUse"
    group_lots = [(equity(2),82),(ordinary(0),18)]
    for vote,value,inv in product((49,50),(40,50),(80,100)):
        group = dict(root=1,stakes=[stake(1,2,vote,value)],
                     companies=[books(2,[(ordinary(2),100-inv),(equity(10),inv)])])
        taxed = Fraction(82,100)>Fraction(4,5) if vote<50 and value<50 else (
            Fraction(inv*value,100) > Fraction(4,5)*(18+value))
        assert run(group_lots,dict(subsidiaryStructure=group))["status"] == ("taxable" if taxed else "qualified")
    # Each $2 holding is varied independently. The adjacent total-asset
    # values locate the numerator to the dollar through the strict 80% test.
    units = [
        (equity(2), dict(subsidiaryStructure=dict(root=1, stakes=[stake(1,2,50,50)],
             companies=[books(2, [(ordinary(2),4)])])), 79),
        (equity(2), dict(subsidiaryStructure=dict(root=1, stakes=[stake(1,2,49,49)],
             companies=[books(2, [(ordinary(2),4)])])), 81),
        (opaque(8,False), dict(noncorporatePoolOpinions=[excluded(8)]), 79),
        (ordinary(3), {}, 79),
        ("money", {}, 81),
    ]
    for disputed, facts, numerator in units:
        lower_total, upper_total = (98,99) if numerator == 79 else (101,102)
        for total in (lower_total, 100, upper_total):
            result = run([(equity(12),79),(disputed,2),(ordinary(1),total-81)], facts)
            assert result["status"] == ("taxable" if numerator*5 > total*4 else "qualified"), result
    # S. Rep. 105-33 p. 131 n.69 and JCS-23-97 pp. 183–184 n.204
    # discuss interim analogy to §1.731-2(c)(3)(i) and (ii).
    opinion = dict(entity=8, treatment="interimLegislativeHistory2025", reference="Tax opinion Exhibit B")
    for listed, classified in ((0,Fraction(0)), (19,Fraction(0)), (20,Fraction(2,5)),
                               (50,Fraction(1)), (60,Fraction(6,5)), (89,Fraction(89,50)),
                               (90,Fraction(2)), (100,Fraction(2))):
        # Amounts are in tenths of dollars, allowing the exact 80.20 threshold.
        balances = dict(underlyingEntities=[books(8,[(equity(13),listed),(ordinary(4),100-listed)])])
        explicit = dict(balances, noncorporatePoolOpinions=[opinion],
            noncorporatePoolInterestTerms=[dict(owner=1,lot=1,entity=8,ratable=True,
                                                  reference="Operating agreement §4")])
        for total in (990, 992, 993, 1000, 1002, 1003, 1010, 1020):
            lots = [(equity(12),790),(opaque(8),20),(ordinary(1),total-810)]
            out = run(lots, explicit)
            expected = "taxable" if 790 + 10*classified > Fraction(4,5)*total else "qualified"
            assert out["status"] == expected, (listed, total, out)
            if total == 1000:
                pool = out["postings"][1]
                if expected == "taxable":
                    assert pool["assetResults"][0]["recognized"] == 19
                else:
                    assert pool["aggregateStockBasis"] == 1
                if listed in (50, 60):
                    row = pool.get("assetResults", pool.get("lots"))[0]
                    observed_input_pairs.setdefault("mixedNoncorporatePool", []).append(row["recognized"])
            if listed < 100:
                ratable_balances = dict(balances, noncorporatePoolInterestTerms=[
                    dict(owner=1,lot=1,entity=8,ratable=True,reference="Operating agreement §4")])
                unresolved = run([(equity(12),790),(opaque(8,False),20),(ordinary(1),total-810)], ratable_balances)
                default_taxable = 790 > Fraction(4,5)*total
                if default_taxable != (expected == "taxable"):
                    assert unresolved["code"] == "investmentAssetUse", (listed, total, unresolved)
                else:
                    assert unresolved["status"] == expected, (listed, total, unresolved)
    lots = [(equity(12),79),(opaque(8,False),2),(ordinary(1),19)]
    # Only the legal treatment varies at the decisive boundary. Use
    # actual dollars so the hypothetical $80.20 numerator remains exact.
    ratable = dict(owner=1,lot=2,entity=8,ratable=True,reference="Operating agreement §4")

    def pool_exchange(listed, exact=False):
        lender = dict(prototype,id=0,cash=0,stockValue=98,lots=[
            dict(prototype["lots"][0],id=0,exposure=equity(12),value=79,basis=40),
            dict(prototype["lots"][0],id=1,exposure=ordinary(1),value=19,basis=10)])
        other = dict(prototype,id=1,cash=0,stockValue=2,lots=[
            dict(prototype["lots"][0],id=2,exposure=opaque(8,False),value=2,basis=1)])
        table = [dict(owner=i,stockClass=0,shares=v,votesPerShare=1) for i,v in ((0,98),(1,2))]
        if exact:
            lender["issuedClasses"] = [
                dict(stockClass=0,shares=98,value=1),dict(stockClass=1,shares=1,value=97)]
            table.append(dict(owner=0,stockClass=1,shares=1,votesPerShare=1))
        facts = dict(template["investment"],underlyingEntities=[
            books(8,[(equity(13),listed),(ordinary(4),100-listed)])],
            noncorporatePoolInterestTerms=[ratable])
        return dict(template,parties=[lender,other],holdings=table,investment=facts)

    def assessed(transaction, audit=True):
        args = [executable,"--v1"] if audit else [executable]
        return cli_json(args,input=json.dumps(transaction),text=True)

    from check_v1_stability import formation_view
    for exact, reverse in product((False,True),(False,True)):
        boundary = pool_exchange(50,exact)
        answer = assessed(boundary)
        assert answer["status"] == "qualified",answer
        ordinary_result = assessed(boundary, audit=False)
        expected_ordinary = dict(answer, postings=[
            {key: value for key, value in row.items() if key != "section351Trace"}
            for row in answer["postings"]])
        assert ordinary_result == expected_ordinary, (ordinary_result, expected_ordinary)
        assert {row["owner"]:sum(r["recognized"] for r in row["lots"]) for row in answer["postings"]} == {0:0,1:0},answer
        decisive = pool_exchange(60,exact)
        if reverse:
            decisive["parties"].reverse()
            decisive["holdings"].reverse()
        assert assessed(decisive,audit=False)["code"] == "investmentAssetUse"
        answer = assessed(decisive)
        assert answer["status"]=="noncorporatePoolAlternatives" and answer["entity"]==8,answer
        units = answer["amountDenominator"]
        assert units == (49 if exact else 1),answer
        assert answer["totalAssetValue"]==100*units,answer
        for field, expected in (("withoutPartialInvestmentValue",Fraction(79)),
                                ("interimPartialInvestmentValue",Fraction(401,5))):
            ratio=answer[field]
            assert Fraction(ratio["numerator"],units*ratio["denominator"])==expected,answer
        for field, assumed, expected in (
                ("ifNoPartialLookThrough",excluded(8),{0:0,1:0}),
                ("ifInterimLookThrough",opinion,{0:48,1:1})):
            absolute = assessed(dict(decisive,investment=dict(decisive["investment"],
                noncorporatePoolOpinions=[assumed])))
            conditional = answer[field]
            assert formation_view(conditional,units)==formation_view(absolute),answer
            assert {row["owner"]:sum(Fraction(l["recognized"],units) for l in
                row.get("lots",row.get("assetResults",[]))) for row in conditional["postings"]}==expected

    filing = dict(acquirer=dict(name="Issuer",ownReturn=9),
        transferors=[dict(owner=i,taxpayer=dict(name=f"Owner {i}",ownReturn=i+1)) for i in (0,1)],
        classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    decisive = pool_exchange(60)
    filed = assessed(dict(decisive,reporting=filing))
    assert filed.pop("reporting")["code"]=="compoundReporting",filed
    assert filed==assessed(decisive)

    for terms in ([], [dict(ratable,ratable=False)], [dict(ratable,reference="  ")],
                  [dict(ratable,lot=1)], [ratable,ratable]):
        unsupported = pool_exchange(60)
        unsupported["investment"]["noncorporatePoolInterestTerms"] = terms
        assert assessed(unsupported)["code"]=="investmentAssetUse"
    for audit in (False, True):
        preferred = pool_exchange(60)
        terms = [dict(ratable,ratable=False,reference="Preferential distribution terms")]
        def explicit(legal):
            facts = dict(preferred["investment"], noncorporatePoolOpinions=[legal],
                         noncorporatePoolInterestTerms=terms)
            return assessed(dict(preferred,investment=facts),audit=audit)
        unresolved = explicit(opinion)
        assert (unresolved["kind"],unresolved["code"]) == ("missing","investmentAssetUse"), unresolved
        assert explicit(excluded(8))["status"] == "qualified"
        terms = [ratable]
        assert explicit(opinion)["status"] == "taxable"
    boundary_unsubstantiated = pool_exchange(50)
    boundary_unsubstantiated["investment"]["noncorporatePoolInterestTerms"] = []
    for audit in (False,True):
        assert assessed(boundary_unsubstantiated,audit=audit)["code"]=="investmentAssetUse"
    immaterial = pool_exchange(50)
    immaterial["investment"]["noncorporatePoolInterestTerms"] = []
    immaterial["parties"][0]["lots"][0]["value"] = 78
    immaterial["parties"][0]["lots"][1]["value"] = 20
    for audit in (False,True):
        assert assessed(immaterial,audit=audit)["status"]=="qualified"
    two_classes = pool_exchange(60)
    interests = two_classes["parties"][1]["lots"]
    interests[0]["value"] = 1
    second_class = opaque(8,False)
    second_class["interest"]["issue"] = 1
    interests.append(dict(interests[0],id=3,basis=0,exposure=second_class))
    partial_rights = assessed(two_classes)
    assert partial_rights["code"]=="investmentAssetUse"
    two_classes["investment"]["noncorporatePoolInterestTerms"] = [ratable,dict(ratable,lot=3)]
    full_rights = assessed(two_classes)
    assert full_rights["status"]=="noncorporatePoolAlternatives"
    observed_input_pairs["poolInterestEconomics"] = [partial_rights["code"],full_rights["status"]]

    # A common entity percentage bounds a class only if the records
    # establish that class's economic rights. Apply this even with boot,
    # multiple pools, multiple owners, or an otherwise identical existing lot.
    for listed, expected in ((78,"qualified"), (79,"investmentAssetUse"), (81,"taxable")):
        with_boot = pool_exchange(50)
        p, _ = with_boot["parties"]
        p.update(stockValue=97,cash=1)
        p["lots"][0]["value"] = listed
        p["lots"][1]["value"] = 98-listed
        with_boot["investment"]["noncorporatePoolInterestTerms"] = []
        for audit in (False,True):
            answer = assessed(with_boot,audit=audit)
            assert answer.get("code",answer["status"]) == expected, answer
        if listed == 79:
            with_boot["investment"]["noncorporatePoolInterestTerms"] = [ratable]
            for audit in (False,True):
                answer = assessed(with_boot,audit=audit)
                assert answer["status"] == "qualified", answer
                p, _ = answer["postings"]
                assert sum(r["recognized"] for r in p["lots"]) == answer["amountDenominator"], answer

    for separate_pools, separate_owners in product((False,True),(False,True)):
        record = pool_exchange(50)
        p, other = record["parties"]
        first_lot, = other["lots"]
        first_lot["value"] = 1
        entity = 9 if separate_pools else 8
        second_lot = dict(first_lot,id=3,basis=0,exposure=opaque(entity,False))
        second_term = dict(ratable,owner=2 if separate_owners else 1,lot=3,entity=entity)
        if separate_pools:
            record["investment"]["underlyingEntities"][0] = books(8,[(equity(13),35),(ordinary(4),65)])
            record["investment"]["underlyingEntities"].append(
                books(9,[(equity(13),65),(ordinary(4),35)]))
        if separate_owners:
            other["stockValue"] = 1
            record["holdings"][1]["shares"] = 1
            record["parties"].append(dict(other,id=2,stockValue=1,lots=[second_lot]))
            record["holdings"].append(dict(owner=2,stockClass=0,shares=1,votesPerShare=1))
        else:
            other["lots"].append(second_lot)
        for terms, expected in (([],"investmentAssetUse"),([ratable],"investmentAssetUse"),
                                ([second_term],"investmentAssetUse"),([ratable,second_term],"qualified"),
                                ([dict(ratable,entity=97),second_term],"investmentAssetUse"),
                                ([ratable,dict(ratable,ratable=False),second_term],"investmentAssetUse")):
            record["investment"]["noncorporatePoolInterestTerms"] = terms
            for opinions in ([], [opinion,dict(opinion,entity=9)] if separate_pools else [opinion]):
                record["investment"]["noncorporatePoolOpinions"] = opinions
                for audit in (False,True):
                    answer = assessed(record,audit=audit)
                    assert answer.get("code",answer["status"]) == expected, (separate_pools,separate_owners,terms,answer)

    # Large monetary bases preserve the exact same threshold and separate
    # verified rights in different entities, even just below the boundary.
    unit = 1_000_003
    large = pool_exchange(50)
    for person in large["parties"]:
        person["stockValue"] *= unit
        for lot in person["lots"]:
            lot["value"] *= unit
            lot["basis"] *= unit
    other = large["parties"][1]
    first = other["lots"][0]
    first["value"] = unit
    other["lots"].append(dict(first,id=3,basis=0,exposure=opaque(9,False)))
    large["investment"]["underlyingEntities"] = [
        books(8,[(equity(13),35*unit),(ordinary(4),65*unit)]),
        books(9,[(equity(13),65*unit),(ordinary(4),35*unit)])]
    large["investment"]["noncorporatePoolInterestTerms"] = [ratable,dict(ratable,lot=3,entity=9)]
    assert assessed(large)["status"] == "qualified"
    large["investment"]["noncorporatePoolInterestTerms"].pop()
    assert assessed(large)["code"] == "investmentAssetUse"
    first_owner = large["parties"][0]
    first_owner["lots"][0]["value"] -= unit
    first_owner["lots"][1]["value"] += unit
    assert assessed(large)["status"] == "qualified"

    # A certificate cannot narrow the adjoining existing position, even
    # if owner, issue, and value all match the directly contributed class.
    existing_right = pool_exchange(50)
    other = existing_right["parties"][1]
    other["stockValue"] = 1
    other["lots"][0]["value"] = 1
    existing_right["holdings"][1]["shares"] = 1
    existing_right["existingAssets"] = [dict(owner=1,exposure=opaque(8,False),value=1)]
    existing_right["investment"]["existingPoolDiversifies"] = True
    for opinions in ([], [opinion]):
        existing_right["investment"]["noncorporatePoolOpinions"] = opinions
        for audit in (False,True):
            assert assessed(existing_right,audit=audit)["code"] == "investmentAssetUse"
    existing_right["parties"][0]["lots"][0]["value"] = 78
    existing_right["parties"][0]["lots"][1]["value"] = 20
    for audit in (False,True):
        assert assessed(existing_right,audit=audit)["status"] == "qualified"

    metal_unknown = {"preciousMetal":dict(identity=31,activeBusinessAfter=None)}
    for balances, code in (
            ([], "investmentAssetUse"),
            ([books(8,[(equity(13),50),(metal_unknown,10),(ordinary(4),40)])], "investmentAssetUse"),
            ([books(8,[(equity(13),60),(ordinary(4),40)])]*2, "duplicateEntityBalance")):
        uncertain = pool_exchange(60)
        uncertain["investment"]["underlyingEntities"] = balances
        assert assessed(uncertain)["code"]==code,uncertain
    unspecified = pool_exchange(60)
    unspecified["parties"][1]["lots"][0]["exposure"] = opaque(8)
    assert assessed(unspecified)["code"]=="investmentAssetUse"
    incomplete = pool_exchange(60)
    incomplete["parties"][0]["lots"][1]["exposure"] = metal_unknown
    assert assessed(incomplete)==assessed(incomplete,audit=False)
    assert "code" in assessed(incomplete)
    conflicting = pool_exchange(90)
    conflicting["investment"]["noncorporatePoolOpinions"] = [opinion]
    assert assessed(conflicting)["code"]=="conflictingNoncorporatePoolOpinion"
    existing = pool_exchange(60)
    for p in existing["parties"]:
        p["stockValue"] *= 10
        for row in p["lots"]:
            row["value"] *= 10
    existing["existingAssets"] = [dict(owner=4,exposure=ordinary(6),value=1)]
    existing["investment"]["existingPoolDiversifies"] = True
    assert assessed(existing)==assessed(existing,audit=False)
    assert "code" in assessed(existing)

    no_balance = dict(noncorporatePoolOpinions=[opinion],
                      noncorporatePoolInterestTerms=[dict(ratable,lot=1)])
    for known, expected in ((78,"qualified"), (79,"noncorporatePoolBalance"), (81,"taxable")):
        out = run([(equity(12),known),(opaque(8,False),2),(ordinary(1),98-known)],no_balance)
        assert out.get("code",out["status"]) == expected, (known, out)
    # A ratable subsidiary percentage does not establish rights in a
    # distinct noncorporate class owned by that subsidiary.
    for known, expected in ((78,"qualified"), (79,"investmentAssetUse"), (81,"taxable")):
        group = dict(root=1,stakes=[stake(1,2,50,50)],
                     companies=[books(2,[(opaque(8,False),4)])])
        out = run([(equity(12),known),(equity(2),2),(ordinary(1),98-known)],
                  dict(no_balance,subsidiaryStructure=group))
        assert out.get("code",out["status"]) == expected, (known, out)
    # Unknown constituent use supplies an exact interval for the elected share.
    metal_use_unknown = {"preciousMetal":dict(identity=31,activeBusinessAfter=None)}
    for lower, upper, expected in ((40,50,"qualified"), (40,60,"noncorporatePoolBalance"),
                                  (60,65,"taxable")):
        balances = [books(8,[(equity(13),lower),(metal_use_unknown,upper-lower),(ordinary(4),100-upper)])]
        out = run(lots,dict(no_balance,underlyingEntities=balances))
        assert out.get("code",out["status"]) == expected, (lower, upper, out)
    assert run(lots)["code"] == "investmentAssetUse"
    assert run(lots,dict(noncorporatePoolOpinions=[excluded(8)]))["status"] == "qualified"
    assert run([(equity(12),79),(opaque(8),2),(ordinary(1),19)],
               dict(noncorporatePoolOpinions=[excluded(8)]))["code"] == "investmentAssetUse"
    assert run(lots,dict(noncorporatePoolOpinions=[opinion,opinion]))["code"] == "noncorporatePoolOpinion"
    assert run(lots,dict(noncorporatePoolOpinions=[dict(excluded(8),reference="  ")]))[
        "code"] == "noncorporatePoolOpinion"
    assert run(lots,dict(noncorporatePoolOpinions=[opinion],
                         underlyingEntities=[books(8,[(equity(13),90),(ordinary(4),10)])]))[
        "code"] == "conflictingNoncorporatePoolOpinion"
    current = dict(noncorporatePoolOpinions=[opinion], laterDiversification=True,
                   noncorporatePoolInterestTerms=[dict(ratable,lot=1)],
                   underlyingEntities=[books(8,[(equity(13),60),(ordinary(4),40)])],
                   historicalSecurities=[historical(equity(12),True),historical(opaque(8,False),False)])
    no_partial = dict(current,noncorporatePoolOpinions=[excluded(8)])
    assert run(lots,no_partial)["status"] == "qualified"
    assert run(lots,current)["status"] == "taxable"
    grandfathered = run(lots,current,contracts={i:contract for i in range(len(lots))})
    assert grandfathered["status"] == "qualified", grandfathered
    result = run([(equity(12),79),(undisclosed_designation,2),(ordinary(1),19)])
    assert result["code"] == "investmentAssetUse", result
    # The parent has $1 of independently held operating assets. It also
    # owns exactly one third of $30 of subsidiary assets. The $1 unknown
    # holding in the subsidiary can move the parent by exactly one third.
    for known, finding in product((25,26,27),(False,True,None)):
        ownership=dict(stake(1,2,50,33),assetShare=fraction(1,3))
        group=dict(root=1,stakes=[ownership],companies=[books(2,[
            (equity(10),known),(opaque(11,finding),1),(ordinary(2),29-known)])])
        result=run([(equity(2),82),(ordinary(0),1)],dict(subsidiaryStructure=group,
                   noncorporatePoolOpinions=[excluded(11)] if finding is False else []))
        outcomes={Fraction(known+int(b),3)>Fraction(4,5)*11
                  for b in ((False,True) if finding is None else (finding,))}
        if len(outcomes)==2:
            assert result["code"]=="investmentAssetUse"
        else:
            assert result["status"]==("taxable" if outcomes=={True} else "qualified")
    # Gross assets $300, stock position worth $82. Remove all parent-held subsidiary
    # debt as well as equity, then include the economic share of gross assets once.
    group = dict(root=1,stakes=[stake(1,2,50,40)],companies=[books(2,[(ordinary(2),300)])])
    group_lots = [(equity(2),82),(instrument("debt",i=2),90),(equity(8),16)]
    assert run(group_lots,dict(subsidiaryStructure=group))["status"] == "qualified"
    group["companies"] = []
    assert run(group_lots,dict(subsidiaryStructure=group))["code"] == "subsidiaryAssets"
    # Root owns 50% of child. Child owns half the root. For investment numerator
    # and total assets independently, R = direct + .5*(child_direct + .5*R).
    for child_cash in (0,100):
        group = dict(root=1,stakes=[stake(1,2,50,50),stake(2,1,50,50)],
                     companies=[books(2,[(equity(1),70),(equity(9),child_cash),(ordinary(2),100-child_cash)])])
        direct = [(equity(2),40),(equity(8),60)]
        true_ratio = (60+Fraction(1,2)*child_cash)/(60+Fraction(1,2)*100)
        assert run(direct,dict(subsidiaryStructure=group))["status"] == ("taxable" if true_ratio>Fraction(4,5) else "qualified")
    group["stakes"] = [stake(1,2,100,100),stake(2,1,100,100)]
    assert run(direct,dict(subsidiaryStructure=group))["code"] == "subsidiaryValuation"
    # At the strict threshold a half-unit class basis forces the exact evaluator
    # to rerun. Revaluing the parent without the subsidiary would change qualification.
    sub = dict(root=1,stakes=[stake(1,2,50,40)],companies=[books(2,[(ordinary(2),50)])])
    parties = [dict(prototype, id=i,cash=0,stockValue=v,lots=[dict(prototype["lots"][0],
                    id=i,value=v,basis=b,exposure=e)]) for i,v,b,e in [(0,82,35,equity(2)),(1,80,1,equity(7))]]
    parties[0]["issuedClasses"] = [dict(stockClass=i,shares=41,value=41) for i in (0,1)]
    cap = [dict(owner=o,stockClass=c,shares=n,votesPerShare=v) for o,c,n,v in [(0,0,41,1),(0,1,41,0),(1,0,80,1)]]
    exact = run([],dict(subsidiaryStructure=sub),parties=parties,holdings=cap)
    assert (exact["status"],exact["amountDenominator"]) == ("qualified",2)
    assert [b["basis"] for b in exact["postings"][0]["stockClasses"]] == [35,35]
    sub["companies"] = []
    assert run([(equity(2),100)],dict(subsidiaryStructure=sub))["status"] == "qualified"
    assert run([(equity(2),80),(ordinary(1),20)],dict(ricOrReit=True,subsidiaryStructure=sub))["status"] == "taxable"
    check_successive_allocation_budget(executable)
    print(f"{len(rows)*3} instrument/threshold cases, controlled-group concentration, fund portfolios and subsidiary balances passed")


def check_assumed_expenses(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    prototype, = template["parties"]
    close, later, report = template["date"], 20250930, 20251231
    def day(d):
        return {"dated":{"date":d}}
    def accrual(f, p):
        return {"accrual":dict(allEvents=f,performance=p)}
    def obligation(i=4, **changes):
        row = dict(id=i,price=20,expense=20,previouslyDeducted=0,sellerPrice="closing",
                   sellerMethod=accrual(day(close),day(later)),buyerMethod=accrual(day(close),day(later)),
                   payment=day(later),expresslyAssumed=True,businessExpense=True)
        return dict(row,**changes)
    def run(rows, *, owned=79, assets=None, allocation="relativeValues", trade=True, avoidance=False,
            counted=0, deducted=20, companion=False, cash=0, **party_fields):
        assets = assets or [(0,100,40)]
        lots = [dict(prototype["lots"][0],id=i,value=v,basis=b) for i,v,b in assets]
        schedule = dict(throughDate=report,tradeOrBusiness=trade,avoidanceDetermination=avoidance,
                        allocation=allocation,obligations=rows)
        party = dict(prototype,lots=lots,stockValue=sum(v for _,v,_ in assets)-counted-deducted-cash,cash=cash,
                     debt=counted,deductibleDebt=deducted,expenseSchedule=schedule if rows is not None else None,
                     **party_fields)
        table = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in enumerate((owned,100-owned))]
        parties = [party]
        if companion:
            parties.append(dict(prototype,id=2,lots=[dict(lots[0],id=12,value=10,basis=3)],stockValue=10,cash=0))
            table[0]["shares"] -= 1
            table.append(dict(table[0],owner=2,shares=1))
        return cli_json([executable],input=json.dumps(dict(template,parties=parties,holdings=table)),text=True)
    def bounds(lo, hi=None):
        return dict(lower=lo,upper=lo if hi is None else hi)
    cases = 0
    for trade,express,avoid,scope,buyer,payment in product((False,True),(False,True),(False,True),(False,True),
                                                          ("cashPayment","financedPurchaseDebt","accrual"),(close,later)):
        method = accrual(day(close),day(later)) if buyer == "accrual" else buyer
        r = obligation(buyerMethod=method,payment=day(payment),expresslyAssumed=express,businessExpense=scope)
        q, = run([r],trade=trade,avoidance=avoid)["postings"]
        t = q["expensePostings"][0]
        assert (t["closingDate"],t["throughDate"]) == (close,report)
        seller = 20 if trade and express and scope and not avoid else 0
        buyer_cost = 20 if buyer == "financedPurchaseDebt" or (buyer == "cashPayment" and payment == close) else 0
        assert t["closing"] == dict(sellerConsideration=bounds(20),sellerDeduction=bounds(seller),buyerCapitalized=bounds(buyer_cost))
        assert t["throughReport"] == dict(sellerConsideration=bounds(20),sellerDeduction=bounds(20),buyerCapitalized=bounds(20))
        assert q["assetResults"] == [dict(lot=0,recognized=60,corporateBasis=80+buyer_cost)]
        cases += 1
    # Reg. §1.1001-2(a)(4), (c), examples 1 and 2. Ordinary property sale
    # to a third party, including property taken subject to a nonrecourse loan.
    for cash, recourse in product((0,1600,9200),(False,True)):
        loan = 9200-cash
        terms = dict(recourseAssumed=loan if recourse else 0,nonrecourseSubjectTo=0 if recourse else loan)
        out = run(None,assets=[(0,9200,6900)],cash=cash,counted=loan,deducted=0,operatingPurchaseDebt=terms)
        assert out["postings"][0]["assetResults"] == [dict(lot=0,recognized=2300,corporateBasis=9200)],out
    no_evidence = run(None,assets=[(0,9200,6900)],cash=0,counted=9200,deducted=0)
    assert no_evidence["status"]=="stocklessOperatingTransfer",no_evidence
    assert no_evidence["transfers"]==[dict(owner=0,lots=[0],debt=9200)]
    assert no_evidence["review"]["code"]=="stocklessOperatingDebt"
    assert no_evidence["companion"]["status"]=="otherTreatment"
    controller = run(None,owned=80,assets=[(0,9200,6900)],cash=0,counted=9200,deducted=0)
    assert controller["review"]["code"]=="stocklessOperatingEquity",controller
    assert controller["companion"]["status"]=="otherTreatment"

    solo_filing = dict(acquirer=dict(name="P",ownReturn=3),
        transferors=[dict(owner=0,taxpayer=dict(name="B",ownReturn=4))],
        classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    solo_debt = dict(prototype,stockValue=0,cash=0,debt=9200,
        lots=[dict(prototype["lots"][0],value=9200,basis=6900)])
    filed_solo = cli_json([executable,"--v1"],input=json.dumps(dict(template,parties=[solo_debt],
        reporting=solo_filing)),text=True)
    solo_statement = filed_solo["reporting"]
    assert solo_statement["corporationStatement"] is None and solo_statement["transferorStatements"] == []
    assert solo_statement["actualReview"]["code"] == filed_solo["review"]["code"]
    # Related-corporation and other financial-asset rules require more facts
    # than the generic stockless consideration register provides.
    instrument = dict(template["parties"][0]["lots"][0],exposure=dict(security=dict(issuer=91,issue=10)),value=100)
    financial = dict(prototype,lots=[instrument],stockValue=0,cash=100)
    untraced_stock = cli_json([executable,"--v1"],input=json.dumps(dict(template,parties=[financial])),text=True)
    assert untraced_stock["status"] == "stockPurchaseWithFormation", untraced_stock
    assert untraced_stock["stockPurchase"]["code"] == "stockPurchaseOwnership"
    assert untraced_stock["formation"]["status"] == "otherTreatment"
    debt_instrument = dict(instrument,exposure=dict(instrument=dict(kind="debt",issuer=91,issue=10,use="investment")))
    debt_seller = dict(financial,lots=[debt_instrument])
    untraced_debt = cli_json([executable,"--v1"],input=json.dumps(dict(template,parties=[debt_seller])),text=True)
    assert untraced_debt["status"] == "cashDebtInstrumentPurchase", untraced_debt
    assert untraced_debt["review"]["code"] == "cashDebtPurchaseTerms" and untraced_debt["sale"] is None
    assert untraced_debt["formation"]["status"] == "otherTreatment"
    assert untraced_debt["formation"]["authority"] == "§351(a): no separate stock exchange"

    # A cash purchase of an opaque noncorporate ownership interest does
    # not have the documented obligor and principal of the debt purchase.
    opaque_equity = dict(instrument,basis=40,exposure={"interest": dict(
        entity=91,issue=10,kind={"otherEntity":{"substantiallyAllListed":None}})})
    equity_sale = dict(financial,lots=[opaque_equity])
    residual = cli_json([executable,"--v1"],input=json.dumps(dict(template,parties=[equity_sale])),text=True)
    assert residual["status"] == "pendingStocklessDisposition", residual
    assert residual["transfers"] == [dict(owner=0,lots=[opaque_equity["id"]])]
    assert (residual["review"]["kind"],residual["review"]["code"]) == ("gap","stocklessDisposition")
    assert residual["determinedCompanion"] is None

    def check_cash_noncorporate_purchase():
        founder_lot = dict(prototype["lots"][0],id=1,value=100,basis=40)
        founder = dict(prototype,id=1,lots=[founder_lot],stockValue=100,cash=0,
                       issuedClasses=[dict(stockClass=0,shares=20,value=100)])
        record = dict(seller=0,lot=opaque_equity["id"],buyer=92,entity=91,closing=template["date"],
                      closingReference="separate cash purchase settlement and title record",
                      domesticNoncorporateInterest=True,separateCashOnlyNoStock=True,buyerForOwnAccount=True)
        filing = dict(solo_filing,transferors=[
            dict(owner=0,taxpayer=dict(name="Interest seller",ownReturn=4)),
            dict(owner=1,taxpayer=dict(name="Founder",ownReturn=5))],
            classes=[dict(stockClass=0,valuePerShare=5,venue="neither")])
        diversification = dict(template["investment"],existingPoolDiversifies=True)

        # Without any separate formation, a documented cash buyer may keep
        # the interest or dispose of it. Neither finding creates a §351 exchange.
        for retained, mode in product((True,False,None),((),("--v1",))):
            solo = dict(template,parties=[equity_sale],reporting=solo_filing,
                        cashNoncorporateInterestPurchase=dict(record,retainedByFormation=retained))
            out = cli_json([executable,*mode],input=json.dumps(solo),text=True)
            assert out["status"] == "cashNoncorporateInterestPurchase", out
            assert out["seller"]["section351"] == "outsideSection351", out
            assert out["seller"]["review"]["code"] == "cashNoncorporateDisposition", out
            assert out["formation"] == {"status":"otherTreatment",
                                        "authority":"§351(a): no separate stock exchange"}, out
            assert "portfolioReview" not in out and "ifInterestExcluded" not in out, out
            assert out["reporting"]["transferorStatements"] == [], out
            assert out["reporting"]["corporationStatement"] is None, out
            assert out["reporting"]["actualReview"] is None, out

        def purchase(owned, price=100, listed=None, reverse=False, terms=None, **facts):
            cap = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
                   for i,n in ((1,owned),(2,100-owned))]
            exposure = {"interest":dict(entity=91,issue=10,
                kind={"otherEntity":{"substantiallyAllListed":listed}})}
            sale = dict(equity_sale,cash=price,lots=[dict(opaque_equity,value=price,exposure=exposure)])
            people = [sale,founder]
            if reverse:
                cap.reverse()
                people.reverse()
            subject = dict(template,parties=people,holdings=cap,
                           cashNoncorporateInterestPurchase=record if terms is None else terms) | facts
            result = cli_json([executable,"--v1"],input=json.dumps(subject),text=True)
            return result

        def founder_amount(r, result, expected):
            assert r["status"] == ("taxable" if expected else "qualified"), r
            row, = r["postings"]
            units = result["amountDenominator"]
            parcel, = row["assetResults" if expected else "lots"]
            assert row["owner"] == 1 and (parcel["lot"],parcel["recognized"],parcel["corporateBasis"]) == (
                1,expected*units,(100 if expected else 40)*units), row
            assert row["section351Trace"]["control"]["countedOwners"] == [1], row

        for owned, reverse in product((79,80),(False,True)):
            cap = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in ((1,owned),(2,100-owned))]
            unclear = dict(equity_sale,cash=401,lots=[dict(opaque_equity,value=401)])
            people = [founder,unclear]
            bad_lot = dict(unclear,lots=[dict(unclear["lots"][0],acquired=20260101)])
            subject = dict(template,parties=people[::-1] if reverse else people,
                           holdings=cap[::-1] if reverse else cap,investment=diversification)
            actual = cli_json([executable,"--v1"],input=json.dumps(subject),text=True)
            assert actual["status"] == "pendingStocklessDisposition", actual
            assert actual["transfers"] == [dict(owner=0,lots=[opaque_equity["id"]])]
            assert actual["review"]["code"] == "stocklessDisposition"
            if owned == 79:
                founder_amount(actual["determinedCompanion"],actual,60)
                assert actual["ifSeparateCashSaleAssetsExcluded"] is None
                assert actual["ifSeparateCashSaleAssetsIncluded"] is None
            else:
                assert actual["determinedCompanion"] is None
                founder_amount(actual["ifSeparateCashSaleAssetsExcluded"],actual,0)
                assert actual["ifSeparateCashSaleAssetsIncluded"]["code"] == "investmentAssetUse", actual
                listed = dict(unclear["lots"][0],exposure={"interest":dict(entity=91,issue=10,
                    kind={"otherEntity":{"substantiallyAllListed":True}})})
                fully_valued = cli_json([executable,"--v1"],input=json.dumps(dict(subject,
                    parties=[founder,dict(unclear,lots=[listed])],reporting=filing)),text=True)
                founder_amount(fully_valued["ifSeparateCashSaleAssetsExcluded"],fully_valued,0)
                founder_amount(fully_valued["ifSeparateCashSaleAssetsIncluded"],fully_valued,60)
                assert fully_valued["determinedCompanion"] is None
                report = fully_valued["reporting"]
                assert report["actualReview"]["code"] == "stocklessDisposition"
                assert report["corporationStatement"] is None and report["transferorStatements"] == []
            invalid = cli_json([executable,"--v1"],
                input=json.dumps(dict(subject,parties=[founder,bad_lot])),text=True)
            assert invalid["code"] == "lotValueOrDate", invalid

            second_seller = dict(unclear,id=3,lots=[dict(unclear["lots"][0],id=3)])
            several = cli_json([executable,"--v1"],input=json.dumps(dict(subject,
                parties=[second_seller]+subject["parties"])),text=True)
            assert several["status"] == "pendingStocklessDisposition", several
            assert several["transfers"] == [dict(owner=0,lots=[opaque_equity["id"]]),
                                            dict(owner=3,lots=[3])], several
            if owned == 79:
                founder_amount(several["determinedCompanion"],several,60)
            else:
                assert several["determinedCompanion"] is None
                assert several["ifSeparateCashSaleAssetsExcluded"] is None
                assert several["ifSeparateCashSaleAssetsIncluded"] is None

        # Identified buyers for the two-seller archive use the same issuer
        # portfolio. A $400 retained interest alone reaches exactly 80%.
        for price,retain,owned,reverse in product(
                (400,401),product((True,False,None),repeat=2),(79,80),(False,True)):
            register = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
                        for i,n in ((1,owned),(2,100-owned))]
            definite = dict(entity=91,issue=10,kind={"otherEntity":{"substantiallyAllListed":True}})
            sources = [dict(equity_sale,id=owner,cash=price,lots=[dict(opaque_equity,id=lot,value=price,
                       exposure={"interest":definite})]) for owner,lot in ((0,opaque_equity["id"]),(3,3))]
            records = [dict(record,seller=sale["id"],lot=sale["lots"][0]["id"],retainedByFormation=keep)
                       for sale,keep in zip(sources,retain)]
            people = [*sources,founder]
            initial_pool = diversification if True in retain else template["investment"]
            both_filing = dict(filing,transferors=filing["transferors"]+[
                dict(owner=3,taxpayer=dict(name="Second interest seller",ownReturn=6))])
            proposal = dict(template,parties=people[::-1] if reverse else people,
                            holdings=register[::-1] if reverse else register,investment=initial_pool,
                            reporting=both_filing,
                            cashNoncorporateInterestPurchases=records[::-1] if reverse else records)
            out = cli_json([executable,"--v1"],input=json.dumps(proposal),text=True)
            assert out["status"] == "cashNoncorporateInterestPurchase",out
            first = out["seller"]
            second = out["formation"]["seller"]
            assert (first["owner"],second["owner"]) == (0,3),out
            assert all(p["review"]["code"] == "cashNoncorporateDisposition" for p in (first,second)),out
            formation = out["formation"]["formation"]
            if owned==80 and None in retain and price*retain.count(True)<=400<price*sum(v is not False for v in retain):
                assert formation["code"] == "cashNoncorporatePortfolio",out
                assert out["reporting"]["actualReview"]["code"] == "cashNoncorporatePortfolio",out
            else:
                qualifies = owned == 80 and price*retain.count(True) <= 400
                founder_amount(formation,out,0 if qualifies else 60)
                statements = out["reporting"]["transferorStatements"]
                assert [s["subject"]["name"] for s in statements] == (["Founder"] if qualifies else []),out
        pure_purchases = dict(proposal,parties=sources,reporting=dict(both_filing,
            transferors=[f for f in both_filing["transferors"] if f["owner"]!=1]))
        empty = cli_json([executable,"--v1"],input=json.dumps(pure_purchases),text=True)
        assert empty["formation"]["formation"] == dict(
            status="otherTreatment",authority="§351(a): no separate stock exchange"),empty
        assert empty["reporting"]["corporationStatement"] is None,empty
        dominant = dict(founder,stockValue=1000,lots=[dict(founder_lot,value=1000)],
                        issuedClasses=[dict(stockClass=0,shares=20,value=1000)])
        invariant_filing = dict(both_filing,classes=[dict(stockClass=0,valuePerShare=50,venue="neither")])
        no_retention = [dict(r,retainedByFormation=None) for r in records]
        invariant = cli_json([executable,"--v1"],input=json.dumps(dict(proposal,
            parties=[*sources,dominant],holdings=register,reporting=invariant_filing,
            cashNoncorporateInterestPurchases=no_retention)),text=True)
        original = invariant["formation"]["formation"]
        assert original["status"] == "qualified",invariant
        assert original["postings"][0]["lots"][0]["corporateBasis"] == 40*invariant["amountDenominator"],invariant
        assert [s["subject"]["name"] for s in invariant["reporting"]["transferorStatements"]] == ["Founder"],invariant
        assert invariant["reporting"]["actualReview"] is None,invariant
        operating_sale = dict(prototype,id=4,lots=[dict(founder_lot,id=14,value=1500)],cash=1500,stockValue=0)
        cash_companion_filing = dict(both_filing,transferors=both_filing["transferors"]+[
            dict(owner=4,taxpayer=dict(name="Equipment seller",ownReturn=7))])
        cash_companion = cli_json([executable,"--v1"],input=json.dumps(dict(proposal,
            parties=[*sources,founder,operating_sale],holdings=register,reporting=cash_companion_filing,
            cashNoncorporateInterestPurchases=no_retention)),text=True)
        result = cash_companion["formation"]["formation"]
        assert result["status"] in ("mixed","qualifiedWithCashSales"),cash_companion
        assert [s["subject"]["name"] for s in cash_companion["reporting"]["transferorStatements"]] == ["Founder"],cash_companion
        for investment in (dict(template["investment"],ricOrReit=True),
                           dict(template["investment"],plannedCompany=dict(ricOrReit=False,
                               assets=[dict(exposure={"security":dict(issuer=90,issue=0)},value=100)]))):
            def assessed_portfolio(portfolio):
                inp = dict(proposal,parties=[*sources,dominant],holdings=register,reporting=invariant_filing,
                           investment=investment,cashNoncorporateInterestPurchases=portfolio)
                return cli_json([executable,"--v1"],input=json.dumps(inp),text=True)
            actual = assessed_portfolio(no_retention)
            distinct = [assessed_portfolio([dict(r,retainedByFormation=k) for r,k in zip(records,kept)])
                        for kept in product((False,True),repeat=2)]
            resolved = [r["formation"]["formation"] for r in distinct]
            companion = actual["formation"]["formation"]
            if all(found == resolved[0] for found in resolved):
                assert companion == resolved[0],actual
                assert actual["reporting"] == distinct[0]["reporting"],actual
            else:
                assert companion["code"] == "cashNoncorporatePortfolio",actual
        mixed_seller = dict(sources[1],stockValue=100,lots=[*sources[1]["lots"],dict(founder_lot,id=12)],
                            issuedClasses=[dict(stockClass=0,shares=20,value=100)])
        mixed = cli_json([executable,"--v1"],input=json.dumps(dict(pure_purchases,
            parties=[sources[0],mixed_seller],holdings=[dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
                for i,n in ((3,20),(2,80))])),text=True)
        assert mixed["formation"]["seller"]["lot"] == 3,mixed
        assert mixed["formation"]["formation"]["code"] == "stocklessDisposition",mixed
        assert mixed["reporting"]["actualReview"]["code"] == "stocklessDisposition",mixed
        assert mixed["reporting"]["corporationStatement"] is None,mixed
        for bad in ([records[0],records[0]], [records[0],dict(records[1],lot=55)],
                    [records[0],dict(records[1],closing=20250701)],
                    [dict(records[0],retainedByFormation=True),
                     dict(records[1],retainedByFormation=True,buyer=99)]):
            invalid = cli_json([executable,"--v1"],input=json.dumps(dict(proposal,
                cashNoncorporateInterestPurchases=bad)),text=True)
            assert (invalid["kind"],invalid["code"]) == ("invalid","cashNoncorporatePurchaseLedger"),invalid
        impossible_date = deepcopy(proposal)
        invalid_asset = next(p for p in impossible_date["parties"] if p["id"] == 3)
        invalid_asset["lots"][0]["acquired"] = 20250701
        invalid = cli_json([executable,"--v1"],input=json.dumps(impossible_date),text=True)
        assert (invalid["kind"],invalid["code"]) == ("invalid","cashNoncorporatePurchaseLedger"),invalid
        successor = dict(firstIssuer=92,secondIssuer=93,secondDate=20250701,
                         sequenceReference="Contemporaneous binding transfer to successor",
                         stockDeliveries=[],parties=[],holdings=[],investment=template["investment"])
        unsupported = cli_json([executable, "--v1"],input=json.dumps(dict(proposal,
            integration="qualifiedSuccessive",agreementDate=template["date"],successiveIssue=successor)),text=True)
        assert (unsupported["kind"],unsupported["code"]) == ("gap","successiveIssueInteraction"),unsupported
        unclassified_plan = cli_json([executable,"--v1"],input=json.dumps(dict(proposal,
            reorganizationPlan=True)),text=True)
        assert unclassified_plan["formation"]["formation"]["code"] == "stocklessDisposition",unclassified_plan

        for owned, price, reverse in product((79,80),(100,400),(False,True)):
            out = purchase(owned,price,reverse=reverse,reporting=filing)
            assert out["status"] == "cashNoncorporateInterestPurchase", out
            seller = out["seller"]
            assert (seller["owner"],seller["buyer"],seller["entity"],seller["closing"]) == (
                0,92,91,template["date"]), seller
            assert seller["section351"] == "outsideSection351", seller
            assert (seller["review"]["kind"],seller["review"]["code"]) == ("scope","cashNoncorporateDisposition")
            assert not {"recognizedGain","buyerBasis"} & seller.keys(), seller
            founder_amount(out["formation"],out,60 if owned == 79 else 0)
            report = out["reporting"]
            assert report["actualReview"] is None and report["deemedContribution"] is None, report
            if owned == 79:
                assert report["corporationStatement"] is None and report["transferorStatements"] == []
            else:
                stmt, = report["transferorStatements"]
                assert stmt["subject"]["name"] == "Founder", report
                actual = report["corporationStatement"]["property"]["other"]
                assert actual == dict(marketValue=100,adjustedBasis=40), report

        boundary = purchase(80,400,True,investment=diversification)
        founder_amount(boundary["formation"],boundary,0)
        failed = purchase(79,401,True,investment=diversification)
        founder_amount(failed["formation"],failed,60)
        unknown = purchase(80,401,True,investment=diversification,reporting=filing)
        assert unknown["portfolioReview"]["code"] == "cashNoncorporatePortfolio", unknown
        founder_amount(unknown["ifInterestIncluded"],unknown,60)
        observed_input_pairs["cashNoncorporatePoolThreshold"] = [
            boundary["formation"]["status"], unknown["ifInterestIncluded"]["status"]]
        founder_amount(unknown["ifInterestExcluded"],unknown,0)
        assert unknown["reporting"]["actualReview"]["code"] == "cashNoncorporatePortfolio", unknown
        assert unknown["reporting"]["corporationStatement"] is None and unknown["reporting"]["transferorStatements"] == []

        included = purchase(80,401,True,terms=dict(record,retainedByFormation=True),investment=diversification)
        founder_amount(included["formation"],included,60)
        excluded = purchase(80,401,True,terms=dict(record,retainedByFormation=False))
        founder_amount(excluded["formation"],excluded,0)
        opaque = purchase(80,401,investment=diversification)
        assert opaque["ifInterestIncluded"]["code"] == "investmentAssetUse", opaque
        founder_amount(opaque["ifInterestExcluded"],opaque,0)

        for terms in (dict(record,entity=90),dict(record,lot=9),dict(record,buyer=91),
                      dict(record,closingReference=""),dict(record,closing=20250701),
                      dict(record,separateCashOnlyNoStock=False),dict(record,buyerForOwnAccount=False)):
            invalid = purchase(80,terms=terms)
            assert (invalid["kind"],invalid["code"]) == ("invalid","cashNoncorporatePurchaseLedger"), invalid
        fraction = dict(owned=80,outstanding=100)
        ownership = dict(votes=fraction,value=fraction)
        stock_only = dict(owner=0,lot=opaque_equity["id"],issuer=91,acquirer=92,debts=[],
                          issuerInAcquirer=ownership,sellersInIssuer=ownership,sellersInAcquirer=ownership)
        wrong_regime = purchase(80,relatedAcquisition=stock_only)
        assert (wrong_regime["kind"],wrong_regime["code"]) == ("invalid","cashNoncorporatePurchaseLedger"), wrong_regime
        section304 = purchase(80,terms=None,relatedAcquisition=stock_only,cashNoncorporateInterestPurchase=None)
        assert (section304["kind"],section304["code"]) == ("invalid","relatedIssuer"), section304

    check_cash_noncorporate_purchase()

    def check_cash_debt_purchase():
        debt_terms = dict(seller=0,lot=debt_instrument["id"],buyer=92,obligor=91,issuedOn=20191231,
                          closing=template["date"],closingReference="separate 2025 debt transfer settlement",
                          domesticDollarDebt=True,independentTaxableParties=True,
                          buyerUnrelatedToObligor=True,buyerForOwnAccount=True,
                          buyerIsFormationCorporation=True,continuesOutstanding=True,excludesInterestAndArrears=True)
        def debt_case(seller, owner, holdings, terms=None, **fields):
            transaction = dict(template,parties=[seller]+([] if owner is None else [owner]),
                               holdings=holdings,cashDebtPurchase=terms,**fields)
            return cli_json([executable,"--v1"],input=json.dumps(transaction),text=True)

        fixed_debt = dict(debt_seller,lots=[dict(debt_instrument,basis=40)])
        founder_lot = dict(prototype["lots"][0],id=1,value=100,basis=40)
        founder = dict(prototype,id=1,lots=[founder_lot],stockValue=100,cash=0,
                       issuedClasses=[dict(stockClass=0,shares=20,value=100)])
        def cap(owned):
            return [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in ((1,owned),(2,100-owned))]
        for owned, market_discount in product((79,80),(None,0,11,100)):
            assessed = debt_case(fixed_debt,founder,cap(owned),dict(debt_terms,remainingMarketDiscount=market_discount))
            sale = assessed["sale"]
            assert assessed["status"] == "cashDebtInstrumentPurchase" and assessed["review"] is None, assessed
            assert (sale["buyer"],sale["obligor"],sale["recognizedGain"],sale["buyerBasis"]) == (92,91,60,100)
            assert sale["marketDiscountOrdinary"] == (None if market_discount is None else min(market_discount,60))
            if market_discount is None:
                assert sale["marketDiscountReview"]["code"] == "cashDebtMarketDiscount", sale
            else:
                assert sale["marketDiscountReview"] is None
            posting, = assessed["formation"]["postings"]
            assert assessed["formation"]["status"] == ("taxable" if owned == 79 else "qualified")
            parcel, = posting["assetResults" if owned == 79 else "lots"]
            assert (parcel["lot"],parcel["recognized"],parcel["corporateBasis"]) == (
                1,60 if owned == 79 else 0,100 if owned == 79 else 40), parcel
            assert posting["section351Trace"]["control"]["countedOwners"] == [1]

        # The purchased investment is exactly 80% at $400. At $401 the
        # inclusion question changes the founder's gain, even on the same register.
        for price in (400,401):
            expensive = dict(fixed_debt,cash=price,lots=[dict(fixed_debt["lots"][0],value=price)])
            finding = dict(template["investment"],existingPoolDiversifies=True)
            documented = debt_case(expensive,founder,cap(80),debt_terms,investment=finding)
            assert documented["formation"]["status"] == ("qualified" if price == 400 else "taxable"), documented
            assert documented["sale"]["recognizedGain"] == price-40, documented
            pending = debt_case(expensive,founder,cap(80),investment=finding)
            assert pending["sale"] is None and pending["review"]["code"] == "cashDebtPurchaseTerms"
            if price == 400:
                assert pending["formation"]["status"] == "qualified", pending
                observed_input_pairs.setdefault("cashDebtPoolThreshold", []).append(pending["formation"]["status"])
            else:
                assert pending["portfolioReview"]["code"] == "cashDebtPurchasePortfolio", pending
                assert pending["ifDebtIncluded"]["status"] == "taxable", pending
                assert pending["ifDebtIncluded"]["postings"][0]["assetResults"] == [
                    dict(lot=1,recognized=60,corporateBasis=100)]
                assert pending["ifDebtExcluded"]["status"] == "qualified", pending
                observed_input_pairs.setdefault("cashDebtPoolThreshold", []).append(pending["ifDebtIncluded"]["status"])

        nominal_buyer = dict(debt_terms,buyerIsFormationCorporation=False,buyerForOwnAccount=False)
        agency = debt_case(expensive,founder,cap(80),nominal_buyer,investment=finding)
        assert agency["sale"] is None and agency["review"]["code"] == "cashDebtPurchaseScope"
        assert agency["ifDebtIncluded"]["status"] == "taxable", agency
        assert agency["ifDebtExcluded"]["status"] == "qualified", agency

        report = dict(solo_filing,transferors=[
            dict(owner=0,taxpayer=dict(name="Debt seller",ownReturn=4)),
            dict(owner=1,taxpayer=dict(name="Founder",ownReturn=5))],
            classes=[dict(stockClass=0,valuePerShare=5,venue="neither")])
        complete = debt_case(fixed_debt,founder,cap(80),debt_terms,reporting=report)["reporting"]
        assert {row["subject"]["name"] for row in complete["transferorStatements"]} == {"Founder"}, complete
        assert complete["corporationStatement"]["property"]["other"] == dict(marketValue=100,adjustedBasis=40)
        assert complete["deemedContribution"] is None and complete["actualReview"] is None, complete
        incomplete = debt_case(expensive,founder,cap(80),investment=finding,reporting=report)["reporting"]
        assert incomplete["actualReview"]["code"] == "cashDebtPurchasePortfolio", incomplete
        assert incomplete["corporationStatement"] is None and incomplete["transferorStatements"] == [], incomplete

        retirement = dict(debt_terms,buyer=91,continuesOutstanding=False,buyerUnrelatedToObligor=False)
        separate_buyer = dict(debt_terms,buyerIsFormationCorporation=False)
        for terms in (retirement, separate_buyer, dict(debt_terms,buyerIsFormationCorporation=None),
                      dict(debt_terms,buyerUnrelatedToObligor=False),
                      dict(debt_terms,excludesInterestAndArrears=False),dict(debt_terms,domesticDollarDebt=False)):
            assessed = debt_case(fixed_debt,founder,cap(80),terms)
            assert assessed["formation"]["status"] == "qualified", assessed
            if terms == separate_buyer or terms["buyerIsFormationCorporation"] is None:
                assert assessed["sale"]["recognizedGain"] == 60, assessed
            else:
                assert assessed["sale"] is None and assessed["review"]["code"] == "cashDebtPurchaseScope", assessed

        for malformed in (dict(debt_terms,obligor=90),dict(debt_terms,buyer=91),
                          dict(debt_terms,issuedOn=20200231),dict(debt_terms,closing=20250701)):
            invalid = debt_case(fixed_debt,founder,cap(80),malformed)
            assert (invalid["kind"],invalid["code"]) == ("invalid","cashDebtPurchaseLedger"), invalid
        ownership_fraction = dict(owned=80,outstanding=100)
        ownership = dict(votes=ownership_fraction,value=ownership_fraction)
        stock_only = dict(owner=0,lot=debt_instrument["id"],issuer=91,acquirer=92,debts=[],
                          issuerInAcquirer=ownership,sellersInIssuer=ownership,sellersInAcquirer=ownership)
        mismatched_304 = debt_case(fixed_debt,founder,cap(80),relatedAcquisition=stock_only)
        assert (mismatched_304["kind"],mismatched_304["code"]) == ("invalid","relatedIssuer"), mismatched_304
        for priority in (dict(relatedAcquisition=stock_only),dict(reorganizationPlan=True)):
            incompatible = debt_case(fixed_debt,founder,cap(80),debt_terms,**priority)
            assert (incompatible["kind"],incompatible["code"]) == ("invalid","cashDebtPurchaseLedger"), incompatible

        par_seller = dict(fixed_debt,lots=[dict(fixed_debt["lots"][0],basis=100)])
        at_basis = debt_case(par_seller,founder,cap(80),debt_terms)
        assert at_basis["sale"]["recognizedGain"] == 0 and at_basis["sale"]["buyerBasis"] == 100, at_basis
        assert at_basis["sale"]["marketDiscountOrdinary"] == 0 and at_basis["sale"]["marketDiscountReview"] is None
        loss_seller = dict(fixed_debt,lots=[dict(fixed_debt["lots"][0],basis=110)])
        loss = debt_case(loss_seller,founder,cap(80),debt_terms)
        assert loss["formation"]["status"] == "qualified"
        assert loss["sale"] is None and loss["review"]["code"] == "cashDebtPurchaseScope"

        split_founder = dict(founder,issuedClasses=[dict(stockClass=0,shares=20,value=51),
                                                   dict(stockClass=1,shares=1,value=49)])
        split_register = cap(80)+[dict(owner=1,stockClass=1,shares=1,votesPerShare=0)]
        scaled = debt_case(fixed_debt,split_founder,split_register,dict(debt_terms,remainingMarketDiscount=11))
        units = scaled["amountDenominator"]
        assert units > 1 and scaled["sale"]["recognizedGain"] == 60*units
        assert scaled["sale"]["buyerBasis"] == 100*units and scaled["sale"]["marketDiscountOrdinary"] == 11*units

    check_cash_debt_purchase()
    filed_stock = cli_json([executable,"--v1"],input=json.dumps(dict(template,parties=[financial],
        reporting=solo_filing)),text=True)
    assert filed_stock["reporting"]["actualReview"] is None, filed_stock
    assert filed_stock["reporting"]["corporationStatement"] is None, filed_stock
    assert filed_stock["reporting"]["deemedReview"]["code"] == "stockPurchaseOwnership", filed_stock
    empty_evidence = dict(financial,restrictedServiceAwards=[],distributedAssets=[],zeroValueFacts=[])
    empty_record = dict(template,parties=[empty_evidence])
    assert cli_json([executable,"--v1"],input=json.dumps(empty_record),text=True) == untraced_stock
    empty_earnout = dict(template,parties=[dict(financial,earnouts=[])])
    invalid = cli_json([executable,"--v1"],input=json.dumps(empty_earnout),text=True)
    assert (invalid["kind"],invalid["code"]) == ("invalid","earnoutTrace"), invalid
    for owned, reverse in product((79,80),(False,True)):
        cap = [dict(owner=0,stockClass=0,shares=1,votesPerShare=1),
               dict(owner=1,stockClass=0,shares=owned,votesPerShare=1),
               dict(owner=2,stockClass=0,shares=99-owned,votesPerShare=1)]
        operating_lot = dict(prototype["lots"][0],id=1,value=80,basis=40)
        owner = dict(prototype,id=1,cash=0,stockValue=80,lots=[operating_lot],
                     issuedClasses=[dict(stockClass=0,shares=40,value=80)])
        parties = [financial,owner]
        documented = dict(template,parties=parties[::-1] if reverse else parties,holdings=cap)
        result = cli_json([executable,"--v1"],input=json.dumps(documented),text=True)
        assert result["stockPurchase"]["code"] == "stockPurchaseOwnership", result
        companion = result["formation"]
        assert companion["status"] == ("qualified" if owned == 80 else "taxable"), result
        entry, = companion["postings"]
        assert entry["owner"] == 1, entry
        trace = entry["section351Trace"]
        assert trace["control"] == dict(countedOwners=[1], holdings=cap, passes=owned == 80, section351c2=False), trace
        assert trace["propertyLots"] == [1]
        # Include the ordinary operating acquisition once in the same asset
        # pool. $400 in stock and $100 in operating property is exactly 80%.
        cash_operator = dict(prototype,id=3,cash=20,stockValue=0,
                             lots=[dict(operating_lot,id=3,value=20,basis=4)])
        cash_return = dict(owner=3,taxpayer=dict(name="Operating seller",ownReturn=7))
        dual_filing = dict(solo_filing,transferors=[dict(owner=1,taxpayer=dict(name="F",ownReturn=4)),cash_return],
                          classes=[dict(stockClass=0,valuePerShare=2,venue="neither")])
        for purchase_price in (100,400,401):
            stock_seller = dict(financial,cash=purchase_price,lots=[dict(instrument,value=purchase_price)])
            participants = [stock_seller,owner,cash_operator]
            joint = dict(documented,parties=participants[::-1] if reverse else participants,reporting=dual_filing)
            posted = cli_json([executable,"--v1"],input=json.dumps(joint),text=True)
            separate = posted["formation"]
            assert posted["stockPurchase"]["code"] == "stockPurchaseOwnership", posted
            if purchase_price == 401 and owned == 80:
                assert separate["status"] == "cashSalesPendingFormation", posted
                assert separate["review"]["code"] == "stockPurchaseInvestment", posted
                cash_row, = separate["taxablePostings"]
                assert cash_row["owner"] == 3, cash_row
                assert cash_row["assetResults"] == [dict(lot=3,recognized=16,corporateBasis=20)], cash_row
                assert posted["reporting"]["actualReview"]["code"] == "stockPurchaseInvestment", posted
                assert posted["reporting"]["deemedReview"]["code"] == "stockPurchaseOwnership", posted
                continue
            assert separate["status"] == ("mixed" if owned == 80 else "taxable"), posted
            cash_rows = separate["taxablePostings" if owned == 80 else "postings"]
            cash_row, = [row for row in cash_rows if row["owner"] == 3]
            assert cash_row["assetResults"] == [dict(lot=3,recognized=16,corporateBasis=20)], cash_row
            if owned == 80:
                assert separate["qualifiedPostings"] == [entry], separate
            else:
                assert next(row for row in cash_rows if row["owner"] == 1) == entry, separate
            returns = posted["reporting"]
            assert returns["actualReview"] is None and returns["deemedReview"]["code"] == "stockPurchaseOwnership", posted
            assert (returns["corporationStatement"] is not None) == (owned == 80), posted
            if owned == 80:
                assert returns["corporationStatement"]["property"]["other"] == dict(marketValue=80,adjustedBasis=40),posted
        parcel, = entry["lots" if owned == 80 else "assetResults"]
        assert (parcel["lot"],parcel["recognized"],parcel["corporateBasis"]) == (
            (1,0,40) if owned == 80 else (1,40,80)), parcel
        filing = dict(solo_filing,transferors=[dict(owner=1,taxpayer=dict(name="F",ownReturn=4))],
                      classes=[dict(stockClass=0,valuePerShare=2,venue="neither")])
        filed = cli_json([executable,"--v1"],input=json.dumps(dict(documented,reporting=filing)),text=True)
        assert filed["reporting"]["deemedReview"]["code"] == "stockPurchaseOwnership", filed
        assert filed["reporting"]["actualReview"] is None, filed
        assert (filed["reporting"]["corporationStatement"] is not None) == (owned == 80), filed
        if owned == 80:
            seller_metadata = dict(owner=0,taxpayer=dict(name="Seller",ownReturn=5))
            for extra, error in ((seller_metadata,None), (dict(seller_metadata,owner=999),"reportIdentity"),
                                 (filing["transferors"][0],"reportIdentity")):
                records = dict(filing,transferors=filing["transferors"]+[extra])
                result = cli_json([executable,"--v1"],input=json.dumps(dict(documented,reporting=records)),text=True)
                actual = result["reporting"]
                if error is None:
                    assert actual == filed["reporting"], result
                else:
                    assert actual["actualReview"]["code"] == error, result
                    assert actual["corporationStatement"] is None, result
                assert actual["deemedReview"]["code"] == "stockPurchaseOwnership", result
                assert result["formation"] == companion, result
        def stake(n):
            return dict(votes=dict(owned=n,outstanding=100),value=dict(owned=n,outstanding=100))
        for target_control, common_control, route in ((0,49,"taxable"),(0,50,"brotherSister"),(50,50,"subsidiary")):
            ownership = dict(owner=0,lot=instrument["id"],issuer=91,acquirer=92,debts=[],
                issuerInAcquirer=stake(target_control),sellersInIssuer=stake(50),
                sellersInAcquirer=stake(common_control))
            located = cli_json([executable,"--v1"],input=json.dumps(dict(documented,relatedAcquisition=ownership)),text=True)
            purchase = located["stockPurchase"]
            if route == "taxable":
                assert purchase["status"] == "taxable", located
            else:
                assert purchase["posting"]["priority"]["route"] == route, located
            assert located["formation"]["status"] == companion["status"], located
        # $320 of stock with $80 of operating property is exactly 80%.
        # Keep the sale pending at either price; only a controlling founder's
        # investment-company finding can depend on the unresolved asset.
        for price in (320,321):
            seller = dict(financial,cash=price,lots=[dict(instrument,value=price)])
            records = [seller,owner]
            bounded = dict(documented,parties=records[::-1] if reverse else records)
            out = cli_json([executable,"--v1"],input=json.dumps(bounded),text=True)
            assert out["stockPurchase"]["code"] == "stockPurchaseOwnership", out
            if price == 321 and owned == 80:
                assert out["formation"]["code"] == "stockPurchaseInvestment", out
            else:
                assert out["formation"] == companion, out
        planned = dict(ricOrReit=False,assets=[dict(exposure=instrument["exposure"],value=100)])
        for special in (dict(ricOrReit=True),dict(laterDiversification=True),dict(plannedCompany=planned)):
            combined = dict(documented,investment=dict(template["investment"],**special),reporting=filing)
            pending = cli_json([executable,"--v1"],input=json.dumps(combined),text=True)
            assert pending["stockPurchase"]["code"] == "stockPurchaseOwnership", pending
            if owned != 80 or special.get("laterDiversification"):
                assert pending["formation"] == companion, pending
            else:
                expected = "poolExposureChange" if "plannedCompany" in special else "stockPurchaseInvestment"
                assert pending["formation"]["code"] == expected, pending
                assert pending["reporting"]["actualReview"]["code"] == expected, pending
    # The seller can retain shares while both founders independently qualify.
    # A complete later balance under an existing plan governs even when
    # attribution for the cash purchase remains unresolved.
    second_equipment = dict(prototype["lots"][0],id=2,value=80,basis=40,exposure={"operating":{"identity":2}})
    second = dict(owner,id=2,lots=[second_equipment],issuedClasses=[dict(stockClass=0,shares=20,value=80)])
    first = dict(owner,issuedClasses=[dict(stockClass=0,shares=20,value=80)])
    two_founders_filing = dict(solo_filing,
        transferors=[dict(owner=i,taxpayer=dict(name=f"Founder {i}",ownReturn=i+3)) for i in (1,2)],
        classes=[dict(stockClass=0,valuePerShare=4,venue="neither")])
    for votes, high, reverse in product((79,80),(False,True),(False,True)):
        ledger = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1)
                  for i,n in enumerate((1,40,votes-40,99-votes))]
        holdings_after_plan = [dict(exposure=instrument["exposure"],value=81 if high else 1),
                               dict(exposure=second_equipment["exposure"],value=19 if high else 160)]
        records = [financial,first,second]
        planned_record = dict(template,parties=records[::-1] if reverse else records,holdings=ledger,
            investment=dict(template["investment"],laterDiversification=True,
                plannedCompany=dict(ricOrReit=False,assets=holdings_after_plan)),
            reporting=two_founders_filing)
        out = cli_json([executable,"--v1"],input=json.dumps(planned_record),text=True)
        assert out["stockPurchase"]["code"] == "stockPurchaseOwnership", out
        expected = votes == 80 and not high
        result = out["formation"]
        assert result["status"] == ("qualified" if expected else "taxable"), out
        assert {r["owner"] for r in result["postings"]} == {1,2}
        assert all((r["lots"] if expected else r["assetResults"])[0]["recognized"] == (0 if expected else 40)
                   for r in result["postings"])
        assert out["reporting"]["actualReview"] is None, out
        assert out["reporting"]["deemedReview"]["code"] == "stockPurchaseOwnership", out
        assert (out["reporting"]["corporationStatement"] is not None) == expected, out
    # A documented small investment position and the entire stock purchase
    # are insufficient to meet the asset test. The independent (c)(5)
    # finding does not itself replace the asset ledger under (c)(2).
    direct = dict(planned_record, holdings=[dict(holding,shares=(1,40,40,19)[holding["owner"]])
                  for holding in planned_record["holdings"]],
                  investment=dict(template["investment"],laterDiversification=True),
                  existingAssets=[dict(owner=7,exposure={"security":{"issuer":93,"issue":0}},value=1)])
    direct_result = cli_json([executable,"--v1"],input=json.dumps(direct),text=True)
    assert direct_result["stockPurchase"]["code"] == "stockPurchaseOwnership", direct_result
    assert direct_result["formation"]["status"] == "qualified", direct_result
    assert direct_result["reporting"]["corporationStatement"] is not None
    for common, purchase_kind in ((49,"taxable"),(50,"relatedRedemption")):
        ownership = dict(owner=0,lot=0,issuer=91,acquirer=92,debts=[],
                         issuerInAcquirer=stake(0),sellersInIssuer=stake(50),
                         sellersInAcquirer=stake(common))
        established = cli_json([executable,"--v1"],
            input=json.dumps(dict(direct,relatedAcquisition=ownership)),text=True)
        assert established["stockPurchase"]["status"] == purchase_kind
        assert established["formation"] == direct_result["formation"], established
        assert established["reporting"]["corporationStatement"] == direct_result["reporting"]["corporationStatement"]
    founder_lot = dict(template["parties"][0]["lots"][0], id=1, acquired=20251231)
    invalid_founder = dict(prototype,id=1,lots=[founder_lot],cash=0,stockValue=founder_lot["value"])
    owners = [dict(owner=0,stockClass=0,shares=1,votesPerShare=1),
              dict(owner=1,stockClass=0,shares=99,votesPerShare=1)]
    for parties in ([financial,invalid_founder],[invalid_founder,financial]):
        bad_date = cli_json([executable,"--v1"],
            input=json.dumps(dict(template, parties=parties, holdings=owners)),text=True)
        assert bad_date["code"] == "lotValueOrDate", bad_date

    # A portfolio of unresolved stockless transfers cannot affect these
    # founders if even admitting every owner fails one §368(c) test.
    seed = template["parties"][0]
    def parcel(i,v,b):
        return dict(seed["lots"][0],id=i,value=v,basis=b,exposure={"operating":{"identity":i}})
    first = dict(seed,id=0,cash=0,stockValue=100,lots=[parcel(0,100,40)])
    second = dict(seed,id=1,cash=20,stockValue=60,lots=[parcel(1,80,50)])
    barter = dict(seed,id=2,cash=0,stockValue=0,otherBoot=80,lots=[parcel(2,50,15),parcel(3,30,10)])
    mixed_price = dict(seed,id=3,cash=10,stockValue=0,debt=20,otherBoot=60,lots=[parcel(4,90,70)])
    for voting, nonvoting, reverse in product((79,80),(79,80),(False,True)):
        hold = [dict(owner=i,stockClass=cls,shares=count,votesPerShare=1-cls)
                for cls,bound in enumerate((voting,nonvoting))
                for i,count in enumerate((40,20,10,bound-70,100-bound))]
        parties = [first,second,barter,mixed_price]
        record = dict(template,parties=parties[::-1] if reverse else parties,
            holdings=hold[::-1] if reverse else hold,
            investment=dict(template["investment"],plannedCompany=dict(ricOrReit=False,
                assets=[dict(exposure={"security":dict(issuer=90,issue=0)},value=100)])))
        result = cli_json([executable,"--v1"],input=json.dumps(record),text=True)
        if voting == nonvoting == 80:
            assert result["status"] == "propertyBarters", result
            assert result["companion"]["status"] == "pendingStocklessDisposition", result
            continue
        assert result["status"] == "stocklessOperatingTransfer", result
        assert result["review"]["code"] == "stocklessOperatingConsideration", result
        assert {row["owner"]:row["lots"] for row in result["transfers"]} == {2:[2,3],3:[4]}, result
        companion = result["companion"]
        assert companion["status"] == "taxable", companion
        assert {r["owner"]:r["assetResults"] for r in companion["postings"]} == {
            0:[dict(lot=0,recognized=60,corporateBasis=100)],
            1:[dict(lot=1,recognized=30,corporateBasis=80)]}, companion
        for row in companion["postings"]:
            control = row["section351Trace"]["control"]
            assert not control["passes"] and set(control["countedOwners"]) == {0,1}, row

    # A documented cash seller has no issue, even with a large existing stake.
    # Its shares cannot inflate the bound, and its known sale remains visible.
    cash_sale = dict(seed,id=4,stockValue=0,cash=70,lots=[parcel(5,70,20)])
    below = [dict(h,shares={3:9,4:21}.get(h["owner"],h["shares"])) for h in hold]
    sale = cli_json([executable,"--v1"],input=json.dumps(
        dict(record,parties=[first,second,barter,mixed_price,cash_sale],holdings=below)),text=True)
    assert sale["status"] == "stocklessOperatingTransfer", sale
    assert {r["owner"]:r["assetResults"][0]["recognized"] for r in sale["companion"]["postings"]} == {
        0:60,1:30,4:50}, sale

    # Malformed acquisition dates must not disappear when an owner is referred.
    invalid = dict(barter,lots=[dict(barter["lots"][0],acquired=20251231),barter["lots"][1]])
    fixed = dict(record,parties=[first,second,invalid,mixed_price],
                 holdings=[dict(h,shares={3:9,4:21}.get(h["owner"],h["shares"])) for h in hold])
    assert cli_json([executable],input=json.dumps(fixed),text=True)["code"] == "stocklessOperatingDates"

    # A separate old shareholder transfers equipment at the stated amount of
    # the associated loan and receives no stock. Loan terms determine that
    # owner's disposition, while the other owner's stock issuance is fixed.
    for owned, reverse in product((79,80),(False,True)):
        lot = template["parties"][0]["lots"][0]
        proto = template["parties"][0]
        seller = dict(proto,id=1,cash=0,stockValue=0,debt=9200,
            lots=[dict(lot,id=1,value=9200,basis=6900)])
        founder = dict(proto,id=0,cash=0,stockValue=100,
            lots=[dict(lot,id=0,value=100,basis=40)],
            issuedClasses=[] if reverse else [dict(stockClass=0,shares=owned,value=100)])
        table = [dict(owner=0,shares=owned,stockClass=0,votesPerShare=1),
            dict(owner=1,shares=1,stockClass=0,votesPerShare=1),
            dict(owner=2,shares=99-owned,stockClass=0,votesPerShare=1)]

        def evaluate(seller_facts, **facts):
            parties = [founder, seller | seller_facts]
            record = dict(template,parties=parties[::-1] if reverse else parties,holdings=table) | facts
            return cli_json([executable,"--v1"],input=json.dumps(record),text=True)

        pending = evaluate({})
        assert pending["status"]=="stocklessOperatingTransfer",pending
        assert pending["transfers"]==[dict(owner=1,lots=[1],debt=9200)]
        assert pending["review"]["code"]=="stocklessOperatingDebt"
        changed_basis = dict(seller["lots"][0],basis=9300)
        assert evaluate(dict(lots=[changed_basis])) == pending
        future_lot = dict(seller["lots"][0],acquired=20251231)
        assert evaluate(dict(lots=[future_lot]))["code"] == "stocklessOperatingDates"
        controller_table = [dict(table[0],shares=20),dict(table[1],shares=80)]
        controller_founder = dict(founder,issuedClasses=[dict(stockClass=0,shares=20,value=100)])
        controller_parties = [controller_founder,seller]
        controller_record = dict(template,parties=controller_parties[::-1] if reverse else controller_parties,
                                 holdings=controller_table)
        unresolved_equity = cli_json([executable,"--v1"],input=json.dumps(controller_record),text=True)
        assert unresolved_equity["transfers"]==pending["transfers"],unresolved_equity
        assert unresolved_equity["review"]["code"]=="stocklessOperatingEquity"
        assert unresolved_equity["companion"]["code"]=="stocklessOperatingEquity"
        sale_party = dict(founder,stockValue=0,issuedClasses=[],cash=100)
        sale_record = dict(template,parties=[sale_party,seller],holdings=table)
        separate_sale = cli_json([executable,"--v1"],input=json.dumps(sale_record),text=True)
        assert separate_sale["status"]=="stocklessOperatingTransfer",separate_sale
        assert separate_sale["transfers"]==pending["transfers"]
        purchase, = separate_sale["companion"]["postings"]
        assert purchase["owner"]==0
        assert purchase["assetResults"]==[dict(lot=0,recognized=60,corporateBasis=100)]
        leveraged = evaluate(dict(debt=9000,otherBoot=200))
        assert leveraged["status"]=="stocklessOperatingTransfer",leveraged
        assert leveraged["transfers"]==[dict(owner=1,lots=[1],debt=9000)]
        assert leveraged["review"]["code"]=="stocklessLeveragedBarter"
        assert leveraged["companion"]==pending["companion"]
        settled = pending["companion"]
        expected_status = "qualified" if owned == 80 else "taxable"
        expected_gain = 0 if owned == 80 else 60
        assert settled["status"]==expected_status
        posting, = settled["postings"]
        assert posting["owner"]==0 and posting["section351Trace"]["control"]["countedOwners"]==[0]
        rows = posting["lots" if owned == 80 else "assetResults"]
        assert [(r["lot"],r["recognized"]) for r in rows]==[(0,expected_gain)]
        for recourse in (True,False):
            terms = dict(recourseAssumed=9200 if recourse else 0,nonrecourseSubjectTo=0 if recourse else 9200)
            direct = evaluate(dict(operatingPurchaseDebt=terms))
            assert direct["status"]==("mixed" if owned==80 else "taxable"),direct
            if owned == 80:
                settled_again, = direct["qualifiedPostings"]
                sale, = direct["taxablePostings"]
            else:
                settled_again, = [r for r in direct["postings"] if r["owner"]==0]
                sale, = [r for r in direct["postings"] if r["owner"]==1]
            assert posting == settled_again
            assert sale["owner"]==1 and sale["assetResults"]==[dict(lot=1,recognized=2300,corporateBasis=9200)]
        conflicting_loan = dict(recourseAssumed=9199,nonrecourseSubjectTo=0)
        assert evaluate(dict(operatingPurchaseDebt=conflicting_loan))["code"] == "operatingPurchaseTerms"

        filing = dict(acquirer=dict(name="P",ownReturn=3),
            transferors=[dict(owner=0,taxpayer=dict(name="C",ownReturn=4)),
                dict(owner=1,taxpayer=dict(name="B",ownReturn=None))],
            classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],
            rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
        filed = evaluate({}, reporting=filing)
        output = filed.pop("reporting")
        assert filed==pending
        assert bool(output["corporationStatement"])==(owned==80)
        if owned == 80:
            assert len(output["transferorStatements"]) == 1
            filing["transferors"][0]["taxpayer"]["ownReturn"] = None
            incomplete = evaluate({}, reporting=filing)
            assert incomplete.pop("reporting")["code"] == "reportIdentity"
            assert incomplete==pending

    for owned, cash, selected, reverse in product((79,80),(0,20,100),(0,1),(False,True)):
        lots = [(0,100,30),(1,100,90)]
        loan = 100-cash
        terms = dict(recourseAssumed=0,nonrecourseSubjectTo=loan,purchasedLots=[selected])
        out = run(None,owned=owned,assets=lots[::-1] if reverse else lots,counted=loan,deducted=0,
                  cash=cash,operatingPurchaseDebt=terms)
        assert out["status"]=="operatingAssetPurchase",out
        bought, = out["purchases"]
        expected = 100-lots[selected][2]
        assert bought["assetResults"]==[dict(lot=selected,recognized=expected,corporateBasis=100)],out
        issue = out["companion"]
        qualified = owned==80
        assert issue["status"] == ("qualified" if qualified else "taxable"),out
        other, = issue["postings"][0]["lots" if qualified else "assetResults"]
        gain = 0 if qualified else 100-lots[1-selected][2]
        assert (other["lot"],other["recognized"],other["corporateBasis"])==(1-selected,gain,lots[1-selected][2]+gain)
        if (owned,cash,reverse)==(80,20,False):
            observed_input_pairs.setdefault("operatingPurchaseParcel",[]).append(bought["assetResults"][0]["recognized"])
    for invalid in ([1,1],[],[2],[0,1]):
        out = run(None,assets=lots,counted=100,deducted=0,
                  operatingPurchaseDebt=dict(recourseAssumed=100,nonrecourseSubjectTo=0,purchasedLots=invalid))
        assert out["code"]=="operatingPurchaseTerms",out
    out = run([obligation()],cash=80)
    assert out["status"]=="taxable" and out["postings"][0]["assetResults"]==[dict(lot=0,recognized=60,corporateBasis=80)],out
    delayed_price = obligation(sellerPrice={"contingentWhenFixed":{"resolution":day(later)}},
                               buyerMethod=accrual(day(close),"unknown"))
    row, = run([delayed_price],assets=[(0,100,90)],cash=80,section267CashLossLots=[0])["postings"]
    loss, = row["cashSaleLosses"]
    assert (loss["realized"],loss["deductibleLoss"],loss["corporateBasis"])==(-10,0,None),row
    terms = dict(recourseAssumed=0,nonrecourseSubjectTo=0,purchasedLots=[1],expenseIds=[4])
    out = run([obligation()],assets=lots,cash=80,owned=80,operatingPurchaseDebt=terms)
    assert out["purchases"][0]["assetResults"]==[dict(lot=1,recognized=10,corporateBasis=80)],out
    assert out["companion"]["postings"][0]["lots"][0]["corporateBasis"]==30
    invalid = run([obligation()],assets=lots,cash=80,owned=80,operatingPurchaseDebt=terms,
                  allocation={"residual":{"classes":[[0,5],[9,5],[1,5]]}})
    assert invalid["code"]=="purchaseAssetClasses",invalid
    qualified, = run([obligation()],owned=80)["postings"]
    assert qualified["lots"][0]["recognized"] == 0 and qualified["lots"][0]["corporateBasis"] == 40
    for net_price, expected in ((True,bounds(20)),(False,bounds(0)),(None,bounds(0,20))):
        q, = run([obligation(sellerMethod={"cash":{"paidThroughPrice":net_price}})])["postings"]
        assert q["expensePostings"][0]["closing"]["sellerDeduction"] == expected
    # Hoops: inclusion of the assumed price is independent of §404(a)(5).
    deferred = obligation(expense=24,sellerMethod={"deferredCompensation":{"inclusionYearEnd":"afterReport"}})
    q, = run([deferred])["postings"]
    assert q["expensePostings"][0]["throughReport"]["sellerDeduction"] == bounds(0)
    assert q["expensePostings"][0]["closing"]["sellerConsideration"] == bounds(20)
    paid = dict(deferred,sellerMethod={"deferredCompensation":{"inclusionYearEnd":day(report)}})
    assert run([paid])["postings"][0]["expensePostings"][0]["throughReport"]["sellerDeduction"] == bounds(24)
    unpaid = dict(paid,payment="afterReport")
    assert run([unpaid])["postings"][0]["expensePostings"][0]["throughReport"]["sellerDeduction"] == bounds(0)
    # Replay the disputed expense using the Seventh Circuit's rounded amounts.
    # The rest of this formation and its calendar year are synthetic.
    hoops = dict(deferred,price=10_700_000,expense=12_600_000,payment="afterReport")
    q, = run([hoops],assets=[(0,419_000_000,100_000_000)],deducted=10_700_000)["postings"]
    assert q["expensePostings"][0]["closing"]["sellerConsideration"] == bounds(10_700_000)
    assert q["expensePostings"][0]["throughReport"]["sellerDeduction"] == bounds(0)
    sold, = run([hoops],assets=[(0,419_000_000,100_000_000)],deducted=10_700_000,cash=408_300_000)["postings"]
    assert sold["assetResults"]==[dict(lot=0,recognized=319_000_000,corporateBasis=408_300_000)]
    assert sold["expensePostings"][0]["throughReport"]["sellerDeduction"]==bounds(0)
    limited = obligation(expense=24)
    q, = run([limited])["postings"]
    assert q["expensePostings"][0]["closing"]["sellerDeduction"] == bounds(20)
    assert q["expensePostings"][0]["throughReport"]["sellerDeduction"] == bounds(24)
    delayed = obligation(payeeInclusion267=day(later),sellerMethod=accrual(day(close),"afterReport"))
    q, = run([delayed])["postings"]
    assert q["expensePostings"][0]["throughReport"]["sellerDeduction"] == bounds(0)
    # Both taxpayers can have ordinary performance before the payee includes the amount.
    q, = run([dict(delayed,sellerMethod=accrual(day(close),day(close)))])["postings"]
    assert [q["expensePostings"][0][k]["sellerDeduction"] for k in ("closing","throughReport")] == [bounds(0),bounds(20)]
    # Unknown buyer performance leaves an exact seller gain, and tight buyer bounds.
    q, = run([obligation(buyerMethod=accrual(day(close),"unknown"))])["postings"]
    assert q["assetResults"] == [] and q["expenseAssets"][0]["closing"]["realizedLower"] == 60
    assert q["expenseAssets"][0]["closing"]["corporateBasis"] == bounds(80,100)
    # A later resolution changes both sides' allocations. Classes I through VII absorb
    # price in order and amounts within a class use exact relative fair market values.
    classes = {"residual":{"classes":[[0,1],[1,5],[2,5],[3,7]]}}
    assets = [(0,20,20),(1,30,5),(2,60,10),(3,10,0)]
    tranche = obligation(price=50,expense=50,sellerPrice={"contingentWhenFixed":{"resolution":day(later)}})
    q = run([tranche],assets=assets,allocation=classes,deducted=50)
    unit = q["amountDenominator"]
    ordered = q["postings"][0]["expenseAssets"]
    for row, expected in zip(ordered,(20,Fraction(50,3),Fraction(100,3),0)):
        assert row["closing"]["proceeds"] == bounds(unit*expected)
        assert row["closing"]["corporateBasis"] == bounds(unit*expected)
    assert [t["throughReport"]["corporateBasis"] for t in ordered] == [bounds(v*unit) for _,v,_ in assets]
    assert run([tranche],assets=assets,deducted=50)["code"] == "businessPurchaseClasses"
    former = obligation(previouslyDeducted=6)
    q, = run([former],counted=6,deducted=14)["postings"]
    assert q["expensePostings"][0]["closing"]["sellerDeduction"] == bounds(14)
    assert run([former],owned=80,counted=6,deducted=14)["postings"][0]["aggregateStockBasis"] == 34
    for rows,code in [([obligation(),obligation()],"assumedExpenseSchedule"),
                      ([obligation(payment=day(close-1))],"assumedExpensePaid"),
                      ([obligation(previouslyDeducted=21)],"assumedExpenseSchedule"),
                      ([obligation(payment=day(20250230))],"assumedExpenseFacts")]:
        assert run(rows)["code"] == code
    for rows,code in [(None,"assumedExpenseRecords"),([obligation(sellerPrice="installment")],"purchaseNoteRecords")]:
        uncertain, known = run(rows,companion=True)["postings"]
        assert uncertain["expenseReview"]["code"] == code and uncertain["assetResults"] == []
        assert uncertain["stockCost"] == 80 and known["expenseReview"] is None
        assert known["assetResults"] == [dict(lot=12,recognized=7,corporateBasis=10)]
    print(f"{cases} taxable business-liability timing combinations, distinct sale and buyer basis, deferred compensation and residual allocations passed")


def check_purchase_notes(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    base, = template["parties"]
    date = template["date"]

    def receipt(year, principal, interest=0):
        return dict(date=year*10000+630, principal=principal, interestIncome=interest)

    def lot_terms(principal, qualifying, costs=0, recapture=0, other=0, **fields):
        row = dict(lot=0, principal=principal, qualifyingDebt=qualifying, otherDebt=other,
                   sellingCosts=costs, recapture=recapture, method="eligible", receipts=[])
        return dict(row, **fields)

    def run(value, basis, terms, *, stock=0, owned=79, proposal=False, carryover=None, reporting=None, **changes):
        lot = dict(base["lots"][0], value=value, basis=basis)
        debt = terms["qualifyingDebt"]+terms["otherDebt"]
        seller = dict(base, lots=[lot], stockValue=stock, debt=debt, otherBoot=terms["principal"],
                      cash=value-stock-debt-terms["principal"],
                      purchaseNote=dict(due=20300630, useProposed351=proposal, lots=[terms],carryoverRecaptureLimit=carryover))
        seller.update(changes)
        table = [dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in enumerate([owned,100-owned])]
        return cli_json([executable],input=json.dumps(dict(template,parties=[seller],holdings=table,reporting=reporting)),text=True)

    # IRS Publication 537 (2025), Buyer Assumes Mortgage, both examples.
    first = lot_terms(8000,15000,1000,receipts=[receipt(y,2000) for y in range(2026,2030)])
    second = lot_terms(3000,6000,600,receipts=[receipt(y,1000) for y in range(2026,2029)])
    for value,basis,terms,contract,profit,deemed in [(25000,19000,first,10000,5000,0),(9000,4400,second,4000,4000,1000)]:
        out = run(value,basis,terms)
        p, = out["postings"]
        n, = p["installment"]
        assert (n["contractPrice"],n["installmentProfit"],n["deemedDebtPayment"]) == (contract,profit,deemed)
        assert [y["gain"] for y in n["years"]] == [1000]*(len(terms["receipts"])+1)
        assert n["years"][-1]["remainingNoteBasis"] == 0
        assert p["assetResults"] == [dict(lot=0,recognized=1000,corporateBasis=value)]
        assert p["corporateBootRealized"] == 0

    # Variation in current taxation, recapture, financing, and sale-year receipts.
    cases = 0
    for basis,qualifying,other,recapture,method in product((20,40,76),(5,30),(0,7),(0,3),("eligible","electedOut","mandatoryCurrent")):
        price,face = 100,40
        received = [receipt(2027,29,2),receipt(2025,3),dict(date=20251231,principal=8,interestIncome=1)]
        terms = lot_terms(face,qualifying,2,recapture,other,method=method,receipts=received)
        out = run(price,basis,terms,stock=5)
        p, = out["postings"]
        n, = p["installment"]
        k = out["amountDenominator"]
        adjusted = basis+2+recapture
        denominator = price-min(qualifying,adjusted)
        opening = price-face-min(qualifying,adjusted)
        pct = Fraction(price-adjusted,denominator) if method=="eligible" else 0
        immediate = recapture if method=="eligible" else price-basis-2
        assert n["closingGain"] == k*(immediate+(opening+3)*pct)
        assert p["bootPropertyBasis"] == k*face*(1-pct)
        assert [r["gain"] for r in n["years"]] == [k*(immediate+(opening+11)*pct),k*29*pct]
        assert [r["interestIncome"] for r in n["years"]] == [k,2*k]
        assert sum(r["gain"] for r in n["years"]) == k*(price-basis-2)
        assert p["assetResults"][0]["recognized"] == n["closingGain"]
        cases += 1

    # The note on a built-in loss asset generates no installment income.
    for elect in (False,True):
        no_gain_note = lot_terms(10,0,receipts=[receipt(2027,10)])
        no_gain = run(100,120,no_gain_note,stock=90,owned=80,reduceStock=elect)
        posting, = no_gain["postings"]
        schedule, = posting["installment"]
        assert posting["exchangeGain"]["total"] == 0 and schedule["issueNoteBasis"] == 10, no_gain
        assert [y["gain"] for y in schedule["years"]] == [0,0], schedule
        assert posting["aggregateStockBasis"] == (90 if elect else 110), posting
        assert posting["lots"][0]["corporateBasis"] == (120 if elect else 100), posting

    # Proposed §1.453-1(f), Examples 1 and 2, tested using the proposal's facts.
    for value,basis,stock,debt,delay,stock_basis,profit in [(700000,300000,400000,200000,3,100000,100000),
                                                           (300000,250000,200000,0,2,200000,50000)]:
        note = lot_terms(100000,debt,receipts=[receipt(2025+delay,100000)])
        without_proposal = run(value,basis,note,stock=stock,owned=80)
        assert without_proposal["status"] == "qualifiedGainPending"
        gain_only, = without_proposal["pendingPostings"]
        assert gain_only["settlementReview"]["code"] == "qualifiedInstallment"
        assert gain_only["exchangeGain"]["total"] == profit*without_proposal["amountDenominator"]
        out = run(value,basis,note,stock=stock,owned=80,proposal=True)
        q, = out["postings"]
        n, = q["installment"]
        assert out["status"] == "qualified" and n["method"] == "proposed351_1984"
        assert (q["lots"][0]["recognized"],q["lots"][0]["corporateBasis"],q["aggregateStockBasis"]) == (0,basis,stock_basis)
        assert n["issueNoteBasis"] == q["bootPropertyBasis"] == 100000-profit
        assert [y["gain"] for y in n["years"]] == [0,profit]
        assert [y["corporateBasisBeforeRecovery"] for y in n["years"]] == [basis,basis+profit]
        elected = run(value,basis,dict(note,method="electedOut"),stock=stock,owned=80)["postings"][0]
        assert elected["installment"][0]["method"] == "qualifiedElectedOut"
        assert [y["gain"] for y in elected["installment"][0]["years"]] == [profit,0]
        assert elected["lots"][0]["recognized"] == profit and elected["lots"][0]["corporateBasis"] == basis+profit
        taxable = run(value,basis,note,stock=stock,owned=79)
        assert taxable["status"] == "taxable" and taxable["postings"][0]["installment"][0]["method"] == "taxableInstallment"

    # A pending §351 installment rule does not change the known note receipts.
    receipts = [receipt(2027,29,2), receipt(2025,3,1), dict(date=20251231,principal=8,interestIncome=4)]
    pending_note = lot_terms(40,25,receipts=receipts)
    pending = run(100,20,pending_note,stock=35,owned=80)
    result, = pending["pendingPostings"]
    u = pending["amountDenominator"]
    assert result["exchangeGain"]["section357c"] == 5*u, pending
    assert result["settlementReview"]["code"] == "qualifiedInstallment", pending
    assert result["noteCollections"] == [dict(lot=0,principalAtIssue=40*u,years=[
        dict(year=2025,principal=11*u,interestIncome=5*u,remainingPrincipal=29*u),
        dict(year=2027,principal=29*u,interestIncome=2*u,remainingPrincipal=0),
    ])], pending
    # Ratable closing cash across $50/$100 property requires thirds. The
    # independent receipt amounts use the same scaled monetary unit exactly.
    lot = base["lots"][0]
    financed = lot_terms(40,0,receipts=receipts)
    second = dict(lot_terms(0,0),lot=1)
    priced_note = dict(due=20300630,useProposed351=False,lots=[financed,second])
    scaled = run(150,60,financed,stock=90,owned=80,
                 lots=[dict(lot,value=50,basis=20),dict(lot,id=1,value=100,basis=40)],
                 purchaseNote=priced_note)
    u = scaled["amountDenominator"]
    assert u == 3, scaled
    scaled_row, = scaled["pendingPostings"]
    assert scaled_row["noteCollections"] == [dict(lot=0,principalAtIssue=40*u,years=[
        dict(year=2025,principal=11*u,interestIncome=5*u,remainingPrincipal=29*u),
        dict(year=2027,principal=29*u,interestIncome=2*u,remainingPrincipal=0),
    ])], scaled
    invalid_note = dict(pending_note,receipts=[receipt(2027,41)])
    invalid = run(100,20,invalid_note,stock=35,owned=80)
    assert invalid["code"] == "purchaseNoteAmounts" and "noteCollections" not in invalid, invalid

    # §351 property and cash boot share the profit percentage with the note.
    row = lot_terms(30,0,receipts=[receipt(2026,30)])
    qualified, = run(100,75,row,stock=50,owned=80,proposal=True)["postings"]
    n, = qualified["installment"]
    assert qualified["aggregateStockBasis"] == 50 and qualified["corporateBootGain"] == 0
    assert [(y["gain"],y["corporateBasisBeforeRecovery"]) for y in n["years"]] == [(10,85),(15,100)]
    # Smith's §1.1245-4(c) equipment, substituting fixed purchaser debt
    # for some or all of the cash. Payments at closing and after closing in
    # the same calendar year must not cause a second recapture recognition.
    report = dict(acquirer=dict(name="Corporation",ownReturn=4),transferors=[dict(owner=0,taxpayer=dict(name="Smith",ownReturn=3))],
                  classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],
                  completeAttachmentsOn=[],grandfatheredAgreement=False)
    for boot, potential, half, limit, elected in product((1000,5000),(1000,4000,6000),(False,True),(False,True),(False,True)):
        face = boot//2 if half else boot
        terms = lot_terms(face,0,recapture=potential,method="electedOut" if elected else "eligible",
                          receipts=[receipt(2025,1),dict(date=20251201,principal=2,interestIncome=1),receipt(2027,face-3)])
        out = run(10000,4000,terms,stock=10000-boot,owned=80,proposal=True,carryover=limit,reporting=report)
        q, = out["postings"]
        n, = q["installment"]
        recaptured = min(boot,potential) if limit else potential
        total = max(boot,recaptured)
        ratio = Fraction(0 if elected else total-recaptured,boot)
        cash = boot-face
        closing = total if elected else recaptured+(cash+1)*ratio
        first_year = total if elected else recaptured+(cash+3)*ratio
        u = out["amountDenominator"]
        assert n["immediateRecapture"] == q["lots"][0]["ordinaryRecapture"] == recaptured*u
        assert n["issueNoteBasis"] == (face-face*ratio)*u
        assert n["closingGain"] == q["lots"][0]["recognized"] == closing*u
        assert q["aggregateStockBasis"] == (4000+total-boot)*u
        assert q["lots"][0]["corporateBasis"] == (4000+closing)*u
        assert [v["gain"] for v in n["years"]] == [first_year*u,(total-first_year)*u]
        assert out["reporting"]["corporationStatement"]["property"]["recognized"] == dict(marketValue=10000,adjustedBasis=4000)
    r = lot_terms(1000,0,recapture=4000,receipts=[receipt(2027,1000)])
    unknown_cap = run(10000,4000,r,stock=9000,owned=80)
    assert unknown_cap["status"] == "qualifiedGainPending"
    assert unknown_cap["pendingPostings"][0]["settlementReview"]["code"] == "recaptureLimit"
    assert unknown_cap["pendingPostings"][0]["exchangeGain"]["total"] == 1000
    q, = run(10000,4000,r,stock=9000,owned=80,carryover=True)["postings"]
    assert q["installment"][0]["immediateRecapture"] == q["installment"][0]["closingGain"] == 1000
    r = lot_terms(5000,0,recapture=4000,receipts=[receipt(2027,5000)])
    q, = run(10000,4000,r,stock=5000,owned=80,proposal=True)["postings"]
    assert [v["gain"] for v in q["installment"][0]["years"]] == [4000,1000]
    r["recapture"] = 0
    for hist in (True,False):
        stmt = run(10000,4000,r,stock=5000,owned=80,proposal=True,reporting=dict(report,grandfatheredAgreement=hist))["reporting"]
        if hist:
            assert stmt["corporationStatement"]["grandfatheredProperty"] == dict(marketValue=10000,adjustedBasis=4000)
        else:
            property_amount = dict(marketValue=10000,adjustedBasis=4000)
            corporation = stmt["corporationStatement"]
            transferor, = stmt["transferorStatements"]
            for row in (corporation,transferor):
                props = row["property"]
                assert row["transferDates"] == [20250630], row
                assert props["recognitionReview"]["code"] == "reportRecognitionTiming", props
                assert props["recognitionAlternatives"] == dict(deferredInstallment=dict(
                    recognizedIfIncluded=property_amount,otherIfExcluded=property_amount)), props
                assert props["recognized"] == props["other"] == dict(marketValue=0,adjustedBasis=0), props
            props = corporation["property"]
            observed_input_pairs["deferredRecognitionCategory"] = [
                props["recognized"]["marketValue"],
                props["recognized"]["marketValue"] +
                props["recognitionAlternatives"]["deferredInstallment"]["recognizedIfIncluded"]["marketValue"]]
    print("48 qualified purchaser-note recapture combinations, Smith variants and reporting timing passed")
    # The purchase note and the buyer's assumption of the seller's expenses are independent.
    exp = dict(id=4,price=20,expense=20,previouslyDeducted=0,sellerPrice="installment",
               sellerMethod={"accrual":{"allEvents":{"dated":{"date":date}},"performance":"afterReport"}},
               buyerMethod="cashPayment",payment="afterReport",expresslyAssumed=True,businessExpense=True)
    schedule = dict(throughDate=20251231,tradeOrBusiness=True,avoidanceDetermination=False,
                    allocation="relativeValues",obligations=[exp])
    out = run(100,40,lot_terms(40,20),stock=40,debt=0,deductibleDebt=20,expenseSchedule=schedule)
    p, = out["postings"]
    assert p["expensePostings"][0]["closing"]["sellerDeduction"]["lower"] == 20
    assert p["assetResults"] == [dict(lot=0,recognized=30,corporateBasis=80)]
    assert p["bootPropertyBasis"] == 10
    assert run(100,40,lot_terms(40,20,receipts=[receipt(2026,41)]),stock=40)["code"] == "purchaseNoteAmounts"
    # A fixed purchaser note and a capped conditional price owed through an
    # expense assumption. The expense is nonqualifying debt under §453.
    def dated(d):
        return {"dated":{"date":d}}

    def condition(event, fixed, paid):
        return dict(exp, sellerPrice={"contingentWhenFixed":{"resolution":fixed}},
                    installmentPriceEvent=event, payment=paid, buyerMethod="cashPayment",
                    sellerMethod={"cash":{"paidThroughPrice":False}})

    def conditional(rows, *, basis=40, horizon=20281231, note=None, owned=79, stock=0):
        total = sum(r["price"] for r in rows)
        terms = note or lot_terms(40,0,other=total,receipts=[receipt(2026,20,3),receipt(2027,20,2)])
        return run(100,basis,terms,stock=stock,owned=owned,debt=0,deductibleDebt=total,
                   transferredBusinessException=True,expenseSchedule=dict(schedule,throughDate=horizon,obligations=rows))

    paid = condition({"received":{"date":20270801}},dated(20260701),dated(20280901))
    q, = conditional([paid])["postings"]
    c, = q["contingentSales"]
    assert q["installment"] == [] and q["conditionalNoteReviews"] == []
    assert c["fixedNoteBasisAtIssue"] == q["bootPropertyBasis"] == 16
    assert q["assetResults"] == [dict(lot=0,recognized=24,corporateBasis=80)]
    assert [r["gain"] for r in c["years"]] == [24,12,24,0]
    assert [r["interestIncome"] for r in c["years"]] == [0,3,2,0]
    e, = q["expensePostings"]
    assert e["throughReport"]["sellerDeduction"]["lower"] == 20
    assert q["expenseAssets"][0]["throughReport"]["corporateBasis"] == {"lower":100,"upper":100}

    # Roll the reporting cutoff before constructive receipt, then before the
    # buyer's cash payment. Fixation and collection have different timetables.
    for horizon, event, recognized, purchaser_cost in [(20261231,"outstanding",36,80),
                                                        (20271231,paid["installmentPriceEvent"],60,80)]:
        q, = conditional([dict(paid,installmentPriceEvent=event)],horizon=horizon)["postings"]
        c, = q["contingentSales"]
        assert sum(r["gain"] for r in c["years"]) == recognized
        assert q["expensePostings"][0]["throughReport"]["sellerConsideration"]["lower"] == 20
        assert q["expenseAssets"][0]["throughReport"]["corporateBasis"]["lower"] == purchaser_cost

    # Later cancellation revises only the remaining recovery ratio. When the
    # final price is below basis, the loss belongs in the termination year.
    lapsed = condition({"lapsed":{"date":20260201}},"afterReport","afterReport")
    for basis in (39,40,95):
        out = conditional([lapsed],basis=basis)
        k = out["amountDenominator"]
        c, = out["postings"][0]["contingentSales"]
        first = Fraction(40*basis,100)
        next_recovery = min(Fraction(20), (basis-first)/2)
        assert [Fraction(r["basisRecovered"],k) for r in c["years"]] == [first,next_recovery,next_recovery,0]
        assert [Fraction(r["terminalLossBeforeLimits"],k) for r in c["years"]] == [
            0,0,basis-first-2*next_recovery,0]
    # A lapse in the sale year belongs in that year's initial maximum.
    q, = conditional([dict(lapsed,installmentPriceEvent={"lapsed":{"date":20250901}})])["postings"]
    assert [r["gain"] for r in q["contingentSales"][0]["years"]] == [20,10,10,0]
    # Same-day collection changes closing gain. Subsequent receipts in the sale
    # year change the annual total and leave the closing posting unchanged.
    for event_date, closing in [(date,36),(20250901,24)]:
        collected = condition({"received":{"date":event_date}},dated(date),dated(20280901))
        q, = conditional([collected])["postings"]
        c, = q["contingentSales"]
        assert (c["closingGain"], c["years"][0]["gain"]) == (closing,36)
    # Compare all annual gains and note basis with an independent rational
    # calculation across qualifying mortgages, recapture, expenses, and lapses.
    variations = 0
    for basis,mortgage,cost,recapture,dies in product((12,37,64),(0,18,35),(0,3),(0,4),(False,True)):
        row = lapsed if dies else paid
        term = lot_terms(40,mortgage,cost,recapture,other=20,receipts=[receipt(2026,20,3),receipt(2027,20,2)])
        q = run(100,basis,term,debt=mortgage,deductibleDebt=20,
                expenseSchedule=dict(schedule,throughDate=20281231,obligations=[row]))
        den = q["amountDenominator"]
        p, = q["postings"]
        sale, = p["contingentSales"]
        adjusted = basis+cost+recapture
        excluded = min(mortgage,adjusted)
        ratio = Fraction(adjusted-excluded,100-excluded)
        opening = 40-excluded
        first_recovery = opening*ratio
        remaining = adjusted-excluded-first_recovery
        residual_price = 100-excluded-opening-(20 if dies else 0)
        later_ratio = min(Fraction(1), remaining/residual_price)
        assert sale["fixedNoteBasisAtIssue"] == 40*ratio*den
        assert sale["deemedDebtPayment"] == (mortgage-excluded)*den
        assert [Fraction(y["gain"],den) for y in sale["years"]] == [
            recapture+opening-first_recovery,20*(1-later_ratio),(20 if dies else 40)*(1-later_ratio),0]
        assert p["assetResults"] == [dict(lot=0,recognized=sale["years"][0]["gain"],corporateBasis=80*den)]
        variations += 1
    # Two tranches, one later paid and one canceled; row order has no tax effect.
    small = dict(paid,id=6,price=8,expense=8)
    bad = dict(lapsed,id=7,price=12,expense=12)
    a = conditional([small,bad])
    b = conditional([bad,small])
    assert a["postings"][0]["contingentSales"] == b["postings"][0]["contingentSales"]
    assert sum(r["gain"] for r in a["postings"][0]["contingentSales"][0]["years"]) == 48*a["amountDenominator"]
    # §1060 residual classes. Minimum consideration of 60 fills the $35
    # class and $25 of the $45 class. The final $20 class is entirely contingent.
    assets = [dict(base["lots"][0],id=i,value=v,basis=b) for i,v,b in [(0,35,7),(1,45,18),(2,20,5)]]
    lots = [lot_terms(p,0,lot=i,other=c,receipts=[receipt(2026,p)] if p else [])
            for i,p,c in [(0,15,0),(1,10,20),(2,0,20)]]
    parts = [dict(paid,id=6,price=15,expense=15),dict(lapsed,id=7,price=25,expense=25)]
    def package(rows, ls=lots):
        s = dict(schedule,throughDate=20281231,obligations=rows,
                 allocation={"residual":{"classes":[[0,1],[1,5],[2,7]]}})
        return run(100,30,lot_terms(25,0,other=40),lots=assets,debt=0,deductibleDebt=40,
                   purchaseNote=dict(due=20300630,useProposed351=False,lots=ls),expenseSchedule=s)
    out = package(parts)
    k = out["amountDenominator"]
    q, = out["postings"]
    assert [l["lot"] for l in q["installment"]] == [0]
    b,c = q["contingentSales"]
    assert [Fraction(y["gain"],k) for y in b["years"]] == [9,Fraction(26,5),Fraction(39,5),0]
    assert [Fraction(y["terminalLossBeforeLimits"],k) for y in c["years"]] == [0,5,0,0]
    assert [r["throughReport"]["corporateBasis"]["lower"] for r in q["expenseAssets"]] == [35*k,40*k,0]
    assert q["conditionalNoteReviews"] == []
    # Missing payment facts for the top two lots leave the first lot determined.
    q, = package([dict(parts[0],installmentPriceEvent=None),parts[1]])["postings"]
    assert [r["lot"] for r in q["assetResults"]] == [0]
    assert {r["lot"] for r in q["conditionalNoteReviews"]} == {1,2}

    # Two tranches fix on the same day but are collected in different years.
    # Their aggregate increase crosses classes. A documented allocation assigns
    # the first $15 to lot 1, the second $25 to lots 1 ($5) and 2 ($20).
    later = dict(parts[0],id=7,price=25,expense=25,installmentPriceEvent={"received":{"date":20280801}})
    q, = package([parts[0],later])["postings"]
    assert {r["review"]["code"] for r in q["conditionalNoteReviews"]} == {"conditionalTrancheAllocation"}
    first = dict(parts[0],installmentAllocation=[[1,15]])
    last = dict(later,installmentAllocation=[[1,5],[2,20]])
    out = package([first,last])
    q, = out["postings"]
    k = out["amountDenominator"]
    assert q["conditionalNoteReviews"] == []
    b,c = q["contingentSales"]
    assert [Fraction(y["gain"],k) for y in b["years"]] == [9,6,9,3]
    assert [Fraction(y["gain"],k) for y in c["years"]] == [0,0,0,15]
    assert package([first,dict(last,installmentAllocation=[[0,5],[2,20]])])["code"] == "conditionalAssetAllocation"

    # A missing receipt finding preserves the expense and corporate cost ledger.
    q, = conditional([dict(paid,installmentPriceEvent=None)])["postings"]
    assert q["conditionalNoteReviews"][0]["review"]["code"] == "conditionalReceipt" and q["contingentSales"] == []
    assert q["assetResults"] == [] and q["expenseAssets"][0]["closing"]["corporateBasis"]["lower"] == 80
    assert conditional([dict(paid,installmentPriceEvent={"received":{"date":20251201}})])["code"] == "conditionalReceiptDate"
    assert conditional([dict(paid,installmentPriceEvent=lapsed["installmentPriceEvent"])])["code"] == "conditionalLapse"
    q, = conditional([paid],horizon=20280801)["postings"]
    assert q["conditionalNoteReviews"][0]["review"]["code"] == "conditionalYearEnd"
    assert conditional([paid],note=lot_terms(40,20))["code"] == "conditionalDebtTrace"
    assert conditional([dict(paid,sellerPrice="closing")])["code"] == "orphanConditionalReceipt"
    qualified_conditional = conditional([paid],owned=80,stock=10)
    assert qualified_conditional["status"] == "qualifiedGainPending"
    assert qualified_conditional["pendingPostings"][0]["settlementReview"]["code"] == "qualifiedInstallment"
    print(f"{variations} conditional-note permutations plus receipt, lapse, multiasset and partial-record cases passed")
    # Corporate stock value under §1239 is strictly greater than half. The
    # §453(g)(2) exception changes timing and preserves §1239 ordinary character.
    for weight,other,dep,exception in product((49,50,51),(False,True),(False,True),(False,True)):
        facts = dict(ownedValue=weight,totalValue=100,otherwiseRelated1239=other,
                     depreciableToBuyer=dep,avoidanceExceptionEstablished=exception)
        terms = lot_terms(40,20,relatedBuyer=facts,receipts=[receipt(2026,40)])
        q = run(100,40,terms,stock=40)
        years = q["postings"][0]["installment"][0]["years"]
        ordinary = dep and (weight>50 or other)
        expected = [60,0] if ordinary and not exception else [30,30]
        assert [r["gain"] for r in years] == expected
        assert [r["ordinaryGain1239"] for r in years] == (expected if ordinary else [0,0])
    controlled = lot_terms(40,20,relatedBuyer=dict(facts,ownedValue=80,depreciableToBuyer=True,
                          avoidanceExceptionEstablished=False),receipts=[receipt(2026,40)])
    q, = run(100,40,controlled,stock=40,owned=80)["postings"]
    assert q["installment"][0]["method"] == "qualifiedRelatedDepreciable453g"
    assert q["lots"][0]["recognized"] == 40 and q["aggregateStockBasis"] == 20
    assert q["installment"][0]["years"][0]["ordinaryGain1239"] == 40
    # Per-lot character and terms survive reordering the asset and receipt schedules.
    assets = [dict(base["lots"][0],id=i,value=v,basis=b) for i,v,b in [(0,100,40),(1,50,60)]]
    gain_lot = lot_terms(30,20,receipts=[receipt(2028,30)])
    loss_lot = lot_terms(10,0,lot=1,receipts=[receipt(2026,10)])
    for ls,ns in [(assets,[gain_lot,loss_lot]),(assets[::-1],[loss_lot,gain_lot])]:
        q = run(150,100,lot_terms(40,20),stock=20,lots=ls,allowableLossLots=[1],
                purchaseNote=dict(due=20280630,useProposed351=False,lots=ns))
        k = q["amountDenominator"]
        p, = q["postings"]
        assert {r["lot"]:r["recognized"] for r in p["assetResults"]} == {0:Fraction(75,2)*k,1:-10*k}
        outcomes = {row["lot"]:row for row in p["installment"]}
        assert sum(y["gain"] for y in outcomes[0]["years"]) == 60*k
        assert outcomes[1]["method"] == "current" and outcomes[1]["issueNoteBasis"] == 10*k
    accelerated = lot_terms(40,20,receipts=[dict(date=20251201,principal=40,interestIncome=1)])
    assert run(100,40,accelerated,stock=40)["postings"][0]["installment"][0]["method"] == "current"
    print(f"{cases} fixed-price installment permutations, two IRS mortgage examples and two proposed §351 basis examples passed")


def check_earnouts(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    base, = template["parties"]
    asset, = base["lots"]

    def years(*payments):
        return [dict(year=2025+i, principal=p, interest=0) for i,p in enumerate(payments)]

    def run(terms, receipts, *, basis, cash=0, debt=0, right=1000000, stock=0, owned=79,
            ended=False, sale_facts=None, **evidence):
        earnout = dict(lot=0, rightValue=right, qualifyingDebt=debt, sellingCosts=0, recapture=0,
                       years=receipts, terms=terms, ended=ended, **evidence)
        p = dict(base, lots=[dict(asset, value=cash+debt+right+stock, basis=basis)], cash=cash,
                 stockValue=stock, debt=debt, otherBoot=right, earnouts=[earnout])
        p.update(sale_facts or {})
        holdings = [dict(owner=i, stockClass=0, shares=n, votesPerShare=1)
                    for i,n in enumerate([owned,100-owned])]
        return cli_json([executable], input=json.dumps(dict(
            template, parties=[p], holdings=holdings)), text=True)

    capped_loss = {"maximum":{"grossPrice":70}}
    missing = run(capped_loss,years(0,40),basis=70,cash=20,right=30,ended=True)
    assert missing["code"] == "contingentInstallment" and "nondebt property" in missing["reason"], missing
    basis_record = dict(recordReference="Executed nondebt contract and dated final surrender",
        nondebtClosedTransaction=True,closingLossAllowed=True,closingCharacter="ordinary",settlementDate=20260630,
        settlementCharacter="ordinary",buyerCashCostOnly=True)
    for basis, allowable in product((70,80),(True,False)):
        result = run(capped_loss,years(0,40),basis=basis,cash=20,right=30,ended=True,
                     buyerRightCost=30,closedLoss=dict(basis_record,closingLossAllowed=allowable))
        assert result["status"] == "taxable", result
        holder, = result["postings"]
        row, = holder["closedContingentLosses"]
        assert holder["contingentSales"] == [] and holder["bootPropertyBasis"] == 30, holder
        assert row["closingAmountRealized"] == 50 and row["closingRealized"] == 50-basis, row
        assert row["closingRecognized"] == (50-basis if allowable else 0) and row["closingCharacter"] == "ordinary", row
        assert (row["rightBasis"],row["settlementPrincipal"],row["settlementRealized"],row["settlementRecognized"]) == (30,40,10,10), row
        assert (row["settlementDate"],row["settlementCharacter"],row["buyerInitialBasis"],row["buyerFinalBasis"]) == (
            20260630,"ordinary",50,60), row
        assert holder["assetResults"] == [dict(lot=0,recognized=row["closingRecognized"],corporateBasis=50)], holder
    for allowance in (True,False,None):
        receipts = [dict(year=2025,principal=0,interest=0),dict(year=2026,principal=25,interest=2)]
        result = run(capped_loss,receipts,basis=80,cash=20,right=30,ended=True,
                     closedLoss=dict(basis_record,settlementCharacter="capitalShortTerm",
                                     settlementLossAllowed=allowance,buyerCashCostOnly=False))
        row, = result["postings"][0]["closedContingentLosses"]
        assert row["settlementRealized"] == -5 and row["settlementRecognized"] == (
            None if allowance is None else -5 if allowance else 0), row
        assert row["interestByYear"] == [[2025,0],[2026,2]], row
        assert row["buyerInitialBasis"] is None and row["buyerFinalBasis"] is None, row
    lower_cost = run(capped_loss,years(0,25),basis=80,cash=20,right=30,ended=True,closedLoss=basis_record)
    row, = lower_cost["postings"][0]["closedContingentLosses"]
    assert row["buyerFinalBasis"] == 45 and row["settlementRecognized"] is None, row
    for facts in (dict(nondebtClosedTransaction=False),dict(settlementDate=20270630),dict(recordReference=" ")):
        negative = run(capped_loss,years(0,40),basis=80,cash=20,right=30,ended=True,
                       closedLoss=dict(basis_record,**facts))
        assert negative["code"] == "closedContingentLossFacts", negative
    receipts = years(0,40)
    for allowable, party_facts, matches in (
        (False,dict(allowableLossLots=[0]),False),
        (True,dict(section267CashLossLots=[0]),False),
        (False,dict(section267CashLossLots=[0]),True),
        (False,dict(section267CashLossLots=[1]),False),
        (True,dict(allowableLossLots=[0]),True),
    ):
        result = run(capped_loss,receipts,basis=80,cash=20,right=30,ended=True,sale_facts=party_facts,
                     closedLoss=dict(basis_record,closingLossAllowed=allowable))
        if matches:
            row, = result["postings"][0]["closedContingentLosses"]
            assert row["closingRecognized"] == (-30 if allowable else 0), row
        else:
            assert result["kind"] == "invalid" and result["code"] == "cashSaleLossFacts", result
    for conflict in (dict(relatedBuyer=dict(ownedValue=1,totalValue=10,otherwiseRelated1239=False,
                                           depreciableToBuyer=False,avoidanceExceptionEstablished=False)),
                     dict(controlledContingentFacts=dict(whollyContingent=True,paymentAfterSaleYear=True,
                                                        closingFMVAscertainable=True))):
        result = run(capped_loss,receipts,basis=80,cash=20,right=30,ended=True,closedLoss=basis_record,**conflict)
        assert result["code"] == "closedContingentLossFacts", result
    for conflict in (dict(fixedCashAtClosing=20),):
        result = run(capped_loss,receipts,basis=80,cash=20,right=30,ended=True,closedLoss=basis_record,**conflict)
        assert result["code"] == "contingentInstallment", result
    unsupported_term = {"fixedTerm":{"firstYear":2026,"weights":[1]}}
    invalid_term = run(unsupported_term,receipts,basis=80,cash=20,right=30,ended=True,closedLoss=basis_record)
    assert invalid_term["code"] == "closedContingentLossFacts", invalid_term
    fixed_note = dict(due=20270630,useProposed351=False,lots=[dict(lot=0,principal=5,
        qualifyingDebt=0,otherDebt=0,sellingCosts=0,recapture=0,method="eligible",receipts=[])])
    joined = run(capped_loss,receipts,basis=80,cash=20,right=30,ended=True,
                 closedLoss=basis_record,sale_facts=dict(purchaseNote=fixed_note))
    assert joined["code"] == "contingentInstallment", joined
    partial = run(capped_loss,years(0,25,15),basis=80,cash=20,right=30,ended=True,
                  closedLoss=dict(basis_record,settlementDate=20270630))
    assert partial["code"] == "closedContingentLossFacts", partial

    cap = {"maximum":{"grossPrice":2100000}}
    out = run(cap, years(0), basis=300000, cash=100000, debt=100000)
    p, = out["postings"]
    c, = p["contingentSales"]
    assert c["closingGain"] == 90000 and c["years"][0]["basisRecovered"] == 10000
    assert c["buyerCostAtClosing"] is None and p["assetResults"] == [] and p["bootPropertyBasis"] is None
    p, = run(cap, years(0), basis=300000, cash=100000, debt=100000, buyerRightCost=875000)["postings"]
    assert p["assetResults"] == [dict(lot=0,recognized=90000,corporateBasis=1075000)]

    # Treasury's capped-price recomputation, (c)(2)(iii), Example 2. Keep the first year closed.
    receipts = years(0,6000000)
    receipts[1]["revisedAmount"] = 50957700
    out = run({"maximum":{"grossPrice":60000000}}, receipts, basis=20000000, cash=3000000, right=30000000)
    a,b = out["postings"][0]["contingentSales"][0]["years"]
    den = out["amountDenominator"]
    assert a["gain"] == 2000000*den
    assert Fraction(b["gain"],den) == Fraction(6000000*28957700,47957700)

    fixed = {"fixedTerm":{"firstYear":2025,"weights":[1]*5}}
    for initial, recover, gains in [(1300000,1000000,[300000,500000]),(900000,1100000,[0,400000])]:
        receipts = years(initial,1500000,1400000,1800000,2100000)
        receipts[1]["interest"] = 123
        out = run(fixed, receipts, basis=5000000, right=6000000)
        rows = out["postings"][0]["contingentSales"][0]["years"]
        assert [r["gain"] for r in rows] == gains+[400000,800000,1100000]
        assert rows[1]["basisRecovered"] == recover and rows[1]["interestIncome"] == 123
        assert rows[-1]["remainingBasis"] == rows[-1]["terminalLossBeforeLimits"] == 0

    # Contract weights and termination. An insufficient payment only produces a
    # terminal amount in the final year, separate from positive recognized gain.
    r = run({"fixedTerm":{"firstYear":2025,"weights":[4,3,2,1]}}, years(100,100,0,2), basis=100)
    rows = r["postings"][0]["contingentSales"][0]["years"]
    assert [y["basisRecovered"] for y in rows] == [40,30,0,2]
    assert [y["terminalLossBeforeLimits"] for y in rows] == [0,0,0,28]
    r = run({"fixedTerm":{"firstYear":2025,"weights":[1]*4}}, years(100,100,0,2), basis=100)
    rows = r["postings"][0]["contingentSales"][0]["years"]
    assert [y["basisRecovered"] for y in rows] == [25,25,0,2]
    assert [y["terminalLossBeforeLimits"] for y in rows] == [0,0,0,48]

    # No initially possible gain means the evaluator does not give an
    # installment loss schedule for the sale at or below adjusted basis.
    for basis in (70,80):
        capped = run(dict(maximum=dict(grossPrice=70)), years(0,40), basis=basis,
                     cash=20, right=30, ended=True)
        assert capped["code"] == "contingentInstallment", capped

    # A later cap reduction can leave unrecovered basis under the original
    # eligible contract. Only the actual final payment releases the balance.
    for ended in (False,True):
        receipts = years(0,40)
        receipts[-1]["revisedAmount"] = 60
        reduced = run(dict(maximum=dict(grossPrice=120)), receipts, basis=80,
                      cash=20, right=30, ended=ended)
        flow, = reduced["postings"][0]["contingentSales"]
        units = reduced["amountDenominator"]
        rows = flow["years"]
        assert [Fraction(r["basisRecovered"],units) for r in rows] == [Fraction(40,3),40], reduced
        assert [Fraction(r["gain"],units) for r in rows] == [Fraction(20,3),0], reduced
        assert Fraction(rows[-1]["terminalLossBeforeLimits"],units) == (Fraction(80,3) if ended else 0), reduced
        assert Fraction(rows[-1]["remainingBasis"],units) == (0 if ended else Fraction(80,3)), reduced

    # Reallocate the first year's entire shortfall over the remaining 14 years.
    indefinite = {"indefinite":{"saleEstablished":True}}
    r = run(indefinite, years(0,100), basis=150)
    y = r["postings"][0]["contingentSales"][0]["years"][1]
    assert Fraction(y["basisRecovered"],r["amountDenominator"]) == Fraction(150,14)
    r = run(indefinite, years(*([0]*15+[120,5])), basis=150, ended=True)
    rows = r["postings"][0]["contingentSales"][0]["years"]
    assert all(y["terminalLossBeforeLimits"] == 0 for y in rows[:-1])
    assert rows[-1]["terminalLossBeforeLimits"] == 25*r["amountDenominator"]
    assert run({"indefinite":{"saleEstablished":None}},years(0),basis=5)["code"] == "earnoutSaleFinding"

    # Income-forecast election, (c)(6)(iv), Example 2. The third-year revision
    # changes the remaining recovery fraction to 300,000 / 400,000.
    receipts = years(600000,0,300000)
    receipts[2]["revisedAmount"] = 400000
    r = run({"incomeForecast":{"totalPayments":1200000}}, receipts, basis=100000)
    rows = r["postings"][0]["contingentSales"][0]["years"]
    assert [y["basisRecovered"] for y in rows] == [50000,0,37500]

    # Compare the same capped contract on either side of the §453(g)(2)
    # exception. Unascertainable FMV calls for the ratable seller schedule.
    related = dict(ownedValue=79,totalValue=100,otherwiseRelated1239=False,
                   depreciableToBuyer=True,avoidanceExceptionEstablished=False)
    facts = dict(whollyContingent=True,paymentAfterSaleYear=True,closingFMVAscertainable=False)
    for exception in (False,True):
        result = run(cap,years(0,200000),basis=300000,cash=100000,
                     controlledContingentFacts=facts,
                     relatedBuyer=dict(related,avoidanceExceptionEstablished=exception))
        sale, = result["postings"][0]["contingentSales"]
        units = result["amountDenominator"]
        assert [Fraction(y["basisRecovered"],units) for y in sale["years"]] == [
            Fraction(100000,7),Fraction(200000,7)]
        assert all(y["ordinaryGain1239"] == y["gain"] for y in sale["years"])

    assert run(cap, years(0,2200000), basis=300000)["code"] == "earnoutReceipts"
    assert run(cap, [dict(year=2026,principal=0,interest=0)], basis=300000)["code"] == "earnoutRecords"
    qualified_earnout = run(cap, years(0), basis=300000, stock=100, owned=80)
    assert qualified_earnout["status"] == "qualifiedGainPending"
    assert qualified_earnout["pendingPostings"][0]["settlementReview"]["code"] == "qualifiedInstallment"
    assert run(cap, years(0), basis=300000, stock=100, owned=79)["status"] == "taxable"
    print("Treasury's Blackacre, price revision, fixed-term shortfall, indefinite sale and film forecast fixtures passed")


def check_international(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    base, = template["parties"]
    proto, = base["lots"]

    def party(owner, assets, **fields):
        lots = [dict(proto,id=i,basis=b,value=v) for i,b,v in assets]
        return dict(dict(base,id=owner,lots=lots,stockValue=sum(x["value"] for x in lots),cash=0),**fields)

    def lot(i, before, after, rule="noOutboundTransfer", **extra):
        return dict(lot=i,subjectBefore=before,subjectAfter=after,rule=rule,**extra)

    def person(i, us, lots, ex=False):
        return dict(owner=i,usPerson=us,lots=lots,outsideLossException=ex)

    def run(parties, records, foreign=False, holdings=None, **extra):
        table = holdings or [(p["id"],50) for p in parties]
        terms = dict(foreignAcquirer=foreign,owners=records,additionalRegime=False)
        x = dict(dict(template,parties=parties,foreignParty=True,international=terms,
                 holdings=[dict(owner=i,stockClass=0,shares=n,votesPerShare=1) for i,n in table]),**extra)
        return cli_json([executable],input=json.dumps(x),text=True)

    def bases(q):
        return {l["lot"]:l["corporateBasis"] for l in q["lots"]}
    # A domestic founder's financed machine is not importation property.
    # Apply the transaction-wide importation test to the foreign founder's
    # separate asset, and §§351(b) and 453 to the machine on its own facts.
    for foreign_basis, method, received, reverse in product((15,35),("eligible","electedOut"),(0,5),(False,True)):
        collections = ([dict(date=20250630,principal=received,interestIncome=0)] if received else []) + [
            dict(date=20270630,principal=20-received,interestIncome=2)]
        terms = dict(lot=0,principal=20,qualifyingDebt=0,otherDebt=0,sellingCosts=0,recapture=0,method=method,receipts=collections)
        buyer_note = dict(due=20270630,useProposed351=True,lots=[terms])
        domestic = dict(party(0,[(0,40,100)]),stockValue=80,otherBoot=20,purchaseNote=buyer_note)
        inbound = party(1,[(1,foreign_basis,25)])
        parties = [domestic,inbound]
        owners = [person(0,True,[lot(0,True,True)]),person(1,False,[lot(1,False,True)])]
        if reverse:
            parties.reverse()
            owners.reverse()
        result = run(parties,owners,holdings=[(0,80),(1,25)])
        assert result["status"] == "qualified", result
        q = {p["owner"]:p for p in result["postings"]}
        closing = received if method=="eligible" else 20
        assert bases(q[0]) == {0:40+closing} and q[0]["aggregateStockBasis"] == 40
        n, = q[0]["installment"]
        assert n["closingGain"] == closing and sum(y["gain"] for y in n["years"]) == 20
        assert q[0]["internationalLots"][0]["resetToMarket"] is False
        assert bases(q[1]) == {1:min(25,foreign_basis)} and q[1]["aggregateStockBasis"] == foreign_basis
        assert q[1]["internationalLots"][0]["resetToMarket"] == (foreign_basis>25)
        filing = dict(acquirer=dict(name="US Buyer",ownReturn=3),
                      transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1)],
                      classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],
                      rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
        filed = run(parties,owners,holdings=[(0,80),(1,25)],reporting=filing)["reporting"]
        if closing:
            props = filed["corporationStatement"]["property"]
            assert props["importation"] == dict(marketValue=25 if foreign_basis>25 else 0,
                                               adjustedBasis=foreign_basis if foreign_basis>25 else 0)
            assert props["recognized"] == dict(marketValue=100,adjustedBasis=40)
        else:
            assert filed["actualReview"] is None, filed
            company = filed["corporationStatement"]
            by_owner = {statement["subject"]["name"]:statement for statement in filed["transferorStatements"]}
            assert set(by_owner) == {"0","1"}, filed
            category = "importation" if foreign_basis > 25 else "other"
            for props in (company["property"],by_owner["1"]["property"]):
                assert props[category] == dict(marketValue=25,adjustedBasis=foreign_basis)
            assert "recognitionAlternatives" not in by_owner["1"]["property"], by_owner["1"]
            for row in (company,by_owner["0"]):
                props = row["property"]
                assert props["recognized"] == dict(marketValue=0,adjustedBasis=0), props
                assert props["recognitionAlternatives"] == dict(deferredInstallment=dict(
                    recognizedIfIncluded=dict(marketValue=100,adjustedBasis=40),
                    otherIfExcluded=dict(marketValue=100,adjustedBasis=40))), props
            historic = run(parties,owners,holdings=[(0,80),(1,25)],
                           reporting=dict(filing,grandfatheredAgreement=True))["reporting"]
            assert historic["corporationStatement"]["grandfatheredProperty"] == dict(marketValue=125,adjustedBasis=40+foreign_basis)


    # The domestic calculation also applies its own loss-duplication rule.
    # An election can shift its reduction to shareholder stock basis.
    for election in (False,True):
        terms = dict(lot=0,principal=20,qualifyingDebt=0,otherDebt=0,sellingCosts=0,recapture=0,
                     method="electedOut",receipts=[dict(date=20270630,principal=20,interestIncome=0)])
        domestic = dict(party(0,[(0,110,100)],reduceStock=election),stockValue=80,otherBoot=20,
                        purchaseNote=dict(due=20270630,useProposed351=False,lots=[terms]))
        parties = [domestic,party(1,[(1,35,25)])]
        owners = [person(0,True,[lot(0,True,True)]),person(1,False,[lot(1,False,True)])]
        d,f = run(parties,owners,holdings=[(0,80),(1,25)])["postings"]
        assert (bases(d)[0],d["aggregateStockBasis"]) == ((110,80) if election else (100,90))
        assert (bases(f)[1],f["aggregateStockBasis"]) == (25,35)
        owners[0] = person(0,False,[lot(0,False,True)])
        assert run(parties,owners,holdings=[(0,80),(1,25)])["code"] == "foreignExchange"
    # Reg. §1.362-3(f), Example 6(iii) and (iv). Here the caller identifies the
    # two tentative portions of the same physical asset under paragraph (d)(4).
    for election, reverse in product((False,True),(False,True)):
        portions = [(0,40,30),(1,160,120)]
        classifications = [lot(0,True,True),lot(1,False,True)]
        if reverse:
            portions.reverse()
            classifications.reverse()
        q, = run([party(0,portions,reduceStock=election)],[person(0,True,classifications)],foreignParty=False)["postings"]
        assert bases(q) == {0:40 if election else 30,1:120}
        assert sum(bases(q).values()) == (160 if election else 150)
        assert q["aggregateStockBasis"] == (190 if election else 200)

    # Reg. §1.362-3(f), Examples 1–3. Split owners and change US taxability on A2.
    assets = [(0,40,150),(1,120,30),(2,140,20)]
    q, = run([party(0,assets)],[person(0,False,[lot(i,False,True) for i in range(3)])])["postings"]
    assert bases(q) == {0:150,1:30,2:20} and q["aggregateStockBasis"] == 300
    assert all(r["resetToMarket"] for r in q["internationalLots"])
    report = dict(acquirer=dict(name="US acquirer",ownReturn=1),
                  transferors=[dict(owner=0,taxpayer=dict(name="Foreign transferor",ownReturn=None,cfcShareholderReturns=[9]))],
                  classes=[dict(stockClass=0,valuePerShare=4,venue="neither")],
                  rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    filing = run([party(0,assets)],[person(0,False,[lot(i,False,True) for i in range(3)])],
                 reporting=report)["reporting"]
    assert filing["corporationStatement"]["property"]["importation"] == dict(marketValue=200,adjustedBasis=300)
    assert filing["transferorStatements"][0]["attachToReturns"] == [9]
    # Reg. §1.362-3(f), Ex. 6. One parcel qualifies in part. Independent
    # fractions also exercise strict group equality and reset of a gain asset.
    for first, last, debt, companion_basis, elect in product(
            (100,200), (200,), (0,40,199,200,250), (0,50,180), (False,True)):
        fraction = 1-min(Fraction(1),Fraction(2*debt,first+last))
        financing = dict(highestAcquisitionDebt=debt,firstDayBasis=first,lastDayBasis=last)
        parcel_assets = [(0,200,150),(1,companion_basis,50)]
        p = party(0,parcel_assets,reduceStock=elect)
        owner = person(0,True,[lot(0,fraction==0,True,debtFinancedBefore=financing),lot(1,False,True)])
        result = run([p],[owner],reporting=report)
        assert result["status"] == "qualified",result
        units = result["amountDenominator"]
        q, = result["postings"]
        reset = 50*fraction + companion_basis > 50
        preliminary = [200-50*fraction if reset else 200,50 if reset else companion_basis]
        excess = max(0,sum(preliminary)-200)
        losses = [max(0,b-v) for b,v in zip(preliminary,(150,50))]
        for r,b,loss in zip(q["lots"],preliminary,losses):
            cut = Fraction(excess*loss,sum(losses)) if sum(losses) and not elect else 0
            assert Fraction(r["corporateBasis"],units) == b-cut
        assert Fraction(q["aggregateStockBasis"],units) == 200+companion_basis-(excess if elect else 0)
        assert q["internationalLots"][0]["resetToMarket"] == (reset and fraction>0)
        filed = result["reporting"]
        stmt = filed["corporationStatement"]["property"]
        for field,amounts in (
                ("importation",(150*fraction+50,200*fraction+companion_basis) if reset else (0,0)),
                ("lossDuplication",tuple(sum(parcel_assets[i][j] for i in range(2) if excess and losses[i])
                                          for j in (2,1)))):
            assert tuple(Fraction(stmt[field][k],filed["amountDenominator"])
                         for k in ("marketValue","adjustedBasis")) == amounts
        if first==last==200 and debt==40 and companion_basis==50:
            for statement in (filed["transferorStatements"][0],filed["corporationStatement"]):
                assert statement["property"]["lossDuplication"] == dict(marketValue=150,adjustedBasis=200)
            historic = run([p],[owner],reporting=dict(report,grandfatheredAgreement=True))["reporting"]
            assert historic["corporationStatement"]["grandfatheredProperty"] == dict(marketValue=200,adjustedBasis=250)

    # An appreciated parcel is stepped UP on its imported share when a
    # different owner's larger imported loss triggers the group test.
    # Gain and category (iii) belong to the entire original transfer.
    for cash in (0,15):
        d = dict(highestAcquisitionDebt=10,firstDayBasis=50,lastDayBasis=50)
        a = party(0,[(0,60,100)],stockValue=100-cash,cash=cash)
        b = party(1,[(1,150,50)])
        records = [person(0,True,[lot(0,False,True,debtFinancedBefore=d)]),person(1,False,[lot(1,False,True)])]
        both = dict(report,transferors=report["transferors"]+[dict(owner=1,taxpayer=dict(name="Other",ownReturn=8))])
        for reverse in (False,True):
            result = run([b,a] if reverse else [a,b],records[::-1] if reverse else records,reporting=both)
            q = next(p for p in result["postings"] if p["owner"]==0)
            assert bases(q)[0] == 80+(60+cash)//5
            portion = q["internationalLots"][0]["importationAmounts"]
            assert portion == dict(transferorBasis=48,corporateBasis=(60+cash)*4//5,marketValue=80)
            amounts = result["reporting"]["corporationStatement"]["property"]
            assert amounts["importation"] == dict(marketValue=130,adjustedBasis=198)
            assert amounts["recognized"] == dict(marketValue=100 if cash else 0,adjustedBasis=60 if cash else 0)
            assert amounts["other"] == dict(marketValue=0 if cash else 20,adjustedBasis=0 if cash else 12)

    # When the exempt seller fails control, its US-taxable share can differ
    # from both the gross disposition amount and the US person's default.
    for first,last,debt,b in ((200,200,40,200),(111,200,40,108),(111,200,40,200)):
        financing = dict(highestAcquisitionDebt=debt,firstDayBasis=first,lastDayBasis=last)
        p = party(0,[(0,b,150)],allowableLossLots=[0] if b>150 else [])
        for actual in (False,True):
            row = lot(0,False,True,debtFinancedBefore=dict(financing,appliesToActualSale=actual))
            sale = run([p],[person(0,True,[row])],holdings=[(0,79),(9,21)])
            result, = sale["postings"][0]["internationalSales"]
            expected = Fraction((150-b)*2*debt,first+last)
            assert result["actualSaleSubject"] is None
            assert result["taxableUSGain"] == (expected*sale["amountDenominator"] if actual else None)
    for before,d,code in ((True,(40,200,200),"debtFinancedTaxability"),(False,(10,0,0),"zeroAverageBasis514")):
        row = lot(0,before,True,debtFinancedBefore=dict(zip(("highestAcquisitionDebt","firstDayBasis","lastDayBasis"),d)))
        assert run([party(0,[(0,200,150)])],[person(0,True,[row])])["code"] == code

    for ownership,election,eci,reverse in product((False,True),(False,True),(False,True),(False,True)):
        pa = [party(0,assets[:2],reduceStock=election),party(1,assets[2:])] if ownership else [party(0,assets,reduceStock=election)]
        os = [person(p["id"],False,[lot(l["id"],eci and l["id"]==1,True) for l in p["lots"]]) for p in pa]
        if reverse:
            pa.reverse()
            os.reverse()
            for p in pa:
                p["lots"].reverse()
        out = run(pa,os)
        postings = {p["owner"]:p for p in out["postings"]}
        b = {i:v for p in postings.values() for i,v in bases(p).items()}
        assert b == {0:150,1:120 if eci and election else 30,2:20}
        assert postings[0]["aggregateStockBasis"] == (160 if ownership else 300)-(90 if eci and election else 0)
        if ownership:
            assert postings[1]["aggregateStockBasis"] == 140
    # Reg. §1.362-4(h), Example 11(i). Two resets, then the separate $30 reduction.
    q, = run([party(0,[(0,80,50),(1,120,110),(2,32,40)])],
             [person(0,False,[lot(0,True,True),lot(1,False,True),lot(2,False,True)])])["postings"]
    assert bases(q) == {0:50,1:110,2:40} and q["aggregateStockBasis"] == 232
    # Equality at aggregate basis = FMV cannot revalue either the gain or loss lot.
    q, = run([party(0,[(0,40,60),(1,60,40)])],[person(0,False,[lot(0,False,True),lot(1,False,True)])])["postings"]
    assert bases(q) == {0:40,1:60} and not any(x["resetToMarket"] for x in q["internationalLots"])

    # Reg. §1.367(a)-1(b)(4)(ii). Separate recognized ordinary gain and both bases.
    q, = run([party(0,[(0,800000,1000000)])],[person(0,True,[lot(0,True,False,"inventory")])],True)["postings"]
    assert q["lots"][0]["recognized"] == q["internationalLots"][0]["inventoryOrdinaryGain"] == 200000
    assert bases(q) == {0:1000000} and q["aggregateStockBasis"] == 1000000
    # Boot already recognized under §351(b); neighboring loss cannot offset §367(a) gain.
    q, = run([party(0,[(0,40,100),(1,130,100)],cash=20,stockValue=180)],
             [person(0,True,[lot(0,True,False,"tangible"),lot(1,True,False,"tangible")])],True)["postings"]
    assert [l["recognized"] for l in q["lots"]] == [60,0]
    assert [r["additionalGain367a"] for r in q["internationalLots"]] == [50,0]
    assert q["aggregateStockBasis"] == 210 and bases(q) == {0:100,1:100}

    def control(v,m):
        return dict(votes=dict(owned=v,outstanding=100),value=dict(owned=m,outstanding=100))
    s = party(0,[(0,40,100)])
    s["lots"][0]["exposure"] = {"security":{"issuer":8,"issue":2}}
    # The two property transferors together meet 80%. Investor and US group stock
    # measurements supplied here use the specific §367 attribution rules.
    co = party(1,[(1,70,100)])
    cases = 0
    for votes,value,gra,group in product((4,5),(4,5),(False,True),(None,49,50,51)):
        terms = dict(investorAfter=control(votes,value),effectiveFiveYearAgreement=gra,
                     domesticTarget=None if group is None else dict(usReceived=control(group,50),
                       controlGroup=control(50,50),activeBusinessTest=True,reportingMet=True))
        rs = [person(0,True,[lot(0,True,False,{"stock":{"facts":terms}})]),person(1,False,[lot(1,False,False)])]
        out = run([s,co],rs,True,[(0,votes),(1,80-votes),(9,20)])
        q = out["postings"][0]
        exempt = (votes<5 and value<5 or gra) and (group is None or group<=50)
        assert q["lots"][0]["recognized"] == (0 if exempt else 60)
        assert q["aggregateStockBasis"] == (40 if exempt else 100)
        assert q["internationalLots"][0]["contingentGraGain"] == (60 if exempt and (votes==5 or value==5) else None)
        cases += 1
    # Reg. §1.367(a)-8. Track the complete sale of the stock that was
    # transferred to the foreign corporation, with the original calendar-year GRA.
    for sale_date, elect in product((20250101,20250630,20260630,20301231,20310101),(False,True)):
        terms = dict(investorAfter=control(5,5),effectiveFiveYearAgreement=True)
        event = dict(date=sale_date,electEventYear=elect)
        if sale_date == 20250101:
            event["afterInitialTransferOnSameDay"] = True
        row = lot(0,True,False,{"stock":{"facts":terms}},completeGRASale=event)
        rs = [person(0,True,[row]),person(1,False,[lot(1,False,False)])]
        out = run([s,co],rs,True,[(0,5),(1,75),(9,20)],date=20250101)
        q, companion = out["postings"]
        assert q["lots"][0]["recognized"] == 0 and q["aggregateStockBasis"] == 40
        assert bases(q) == {0:40} and bases(companion) == {1:70}
        cross, = q["internationalLots"]
        assert cross["contingentGraGain"] == 60
        triggered = sale_date < 20310000
        same_year = sale_date//10000 == 2025
        sale = cross["graSale"]
        assert cross["graSaleReview"] is None
        assert sale == dict(dispositionDate=sale_date,expirationYear=2030,
                            gainRecognized=60 if triggered else 0,
                            recognitionYear=(sale_date//10000 if elect else 2025) if triggered else None,
                            amendInitialReturn=triggered and not elect and not same_year,
                            describeInInitialAgreement=same_year,
                            basisAdjustmentDate=20250101 if triggered else None,
                            transferredStockBasisIncrease=60 if triggered else 0,
                            acquirerStockBasisIncrease=60 if triggered else 0)
    wrong = dict(row,completeGRASale=dict(event,date=20241130))
    os = [person(0,True,[wrong]),rs[1]]
    assert run([s,co],os,True,[(0,5),(1,75),(9,20)],date=20250101)["code"] == "graCompleteSaleFacts"
    unknown_order = dict(row,completeGRASale=dict(event,date=20250101))
    os = [person(0,True,[unknown_order]),rs[1]]
    q = run([s,co],os,True,[(0,5),(1,75),(9,20)],date=20250101)["postings"][0]
    cross, = q["internationalLots"]
    assert q["lots"][0]["recognized"] == 0 and q["aggregateStockBasis"] == 40
    assert cross["contingentGraGain"] == 60 and cross["graSale"] is None
    assert cross["graSaleReview"]["code"] == "graCompleteSaleSequence"
    unknown_order["completeGRASale"]["afterInitialTransferOnSameDay"] = False
    assert run([s,co],os,True,[(0,5),(1,75),(9,20)],date=20250101)["code"] == "graCompleteSaleFacts"
    # The $50 gain and two $50 increases in Reg. §1.367(a)-8(q)(2)(ii).
    regulatory = dict(s,lots=[dict(s["lots"][0],basis=50)])
    for elect in (False,True):
        event = dict(date=20280701,electEventYear=elect)
        sale_record = dict(row,completeGRASale=event)
        os = [person(0,True,[sale_record]),rs[1]]
        q = run([regulatory,co],os,True,[(0,5),(1,75),(9,20)],date=20250101)["postings"][0]
        sale = q["internationalLots"][0]["graSale"]
        assert sale["gainRecognized"] == sale["transferredStockBasisIncrease"] == sale["acquirerStockBasisIncrease"] == 50
        assert sale["recognitionYear"] == (2028 if elect else 2025)
    # Domestic target: voting and value limits are independent for both groups.
    # Even a valid agreement does not cure a failed group, business or reporting test.
    for receive,insiders,active,reported in product((49,50,51),(49,50,51),(False,True),(False,True)):
        facts = dict(investorAfter=control(5,4),effectiveFiveYearAgreement=True,domesticTarget=dict(
            usReceived=control(49,receive),controlGroup=control(insiders,50),activeBusinessTest=active,reportingMet=reported))
        os = [person(0,True,[lot(0,True,False,{"stock":{"facts":facts}})]),person(1,False,[lot(1,False,False)])]
        result = run([s,co],os,True,[(0,5),(1,75),(9,20)])["postings"][0]
        assert result["lots"][0]["recognized"] == (0 if receive<=50 and insiders<=50 and active and reported else 60)
        cases += 1
    # Wholly foreign Reg. §1.362-4(c)(2) exception requires its own factual determination.
    for exception in (False,True):
        q, = run([party(0,[(0,140,100)])],[person(0,False,[lot(0,False,False)],exception)],True)["postings"]
        assert bases(q) == {0:140 if exception else 100}
    assert run([co],[person(1,True,[lot(1,True,False,"tangible")],True)],True)["code"] == "internationalProperty"
    assert run([s],[person(0,True,[lot(0,True,False,"tangible")])],True)["code"] == "outboundAssetClass"
    assert run([s],[person(0,False,[lot(0,False,False,"tangible")])],True)["code"] == "outboundDirection"
    ip = party(0,[(0,0,100)])
    charges = [dict(year=2025,revenue=75,rateBp=500,unrelatedRoyalty=1),dict(year=2026,revenue=100,rateBp=500,unrelatedRoyalty=0)]
    out = run([ip],[person(0,True,[lot(0,True,False,{"intangible":{"annualCharges":charges}})])],True)
    k = out["amountDenominator"]
    q, = out["postings"]
    assert q["lots"][0]["recognized"] == 0 and q["aggregateStockBasis"] == 0
    roy = q["internationalLots"][0]["deemedRoyalties"]
    assert [r["ordinaryIncome"] for r in roy] == [Fraction(11,4)*k,5*k]
    assert [r["epReduction"] for r in roy] == [r["ordinaryIncome"] for r in roy]
    missing = run([ip],[person(0,True,[lot(0,True,False,{"intangible":{"annualCharges":[]}})])],True)
    pending = missing["postings"][0]["internationalLots"][0]
    assert pending["subjectTo367d"] and pending["deemedRoyalties"] is None
    assert run([ip],[person(0,True,[lot(0,True,False,{"intangible":{"annualCharges":charges+charges}})])],True)["code"] == "royaltyYears"
    royalty_report = dict(acquirer=dict(name="Foreign Acquirer",cfcShareholderReturns=[9]),
                          transferors=[dict(owner=0,taxpayer=dict(name="Patent Owner",ownReturn=2))],
                          classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],
                          rulings=[dict(date=20250102,controlNumber="test ruling")],
                          completeAttachmentsOn=[],grandfatheredAgreement=False)
    for annual in (charges,[]):
        rule = {"intangible":{"annualCharges":annual}}
        filed = run([ip],[person(0,True,[lot(0,True,False,rule)])],True,reporting=royalty_report)["reporting"]
        own, = filed["transferorStatements"]
        company = filed["corporationStatement"]
        assert company["attachToReturns"] == [9] and own["attachToReturns"] == [2], filed
        for statement in (own,company):
            assert statement["transferDates"] == [20250630] and statement["rulings"] == royalty_report["rulings"], statement
            property_amount = dict(marketValue=100,adjustedBasis=0)
            props = statement["property"]
            assert props["recognitionReview"]["code"] == "reportRecognitionTiming", props
            assert props["recognitionAlternatives"] == dict(deemedRoyalties=dict(
                recognizedIfIncluded=property_amount,otherIfExcluded=property_amount)), props
    # Treasury's five §1.367(d)-1(f)(6)(ii) examples. The regulation
    # specifies the disposition gains. The short-year revenue here exercises
    # the independent §482 payment and the shared exact monetary denominator.
    recipient = dict(id=8,kind="domesticCorporation",related=True)
    successor = dict(id=8,date=20260630)
    reports = dict(provided=True,promptNoticeAndExplanation=False,timelyAmendedReturns=False,
                   examinationCopiesIfApplicable=False)
    charge = dict(year=2027,revenue=75,rateBp=500,unrelatedRoyalty=1)
    evidence = dict(foreignOwner=6,recipient=recipient,withinUsefulLife=True,reporting=reports,
                    foreignUseCharge=charge,dispositionEP=100)
    def history(terms, facts, *, value=100, basis=0, ys=()):
        e = dict(date=20270630,value=value,foreignBasis=basis,terms=terms,facts=facts)
        rule = {"intangibleHistory":dict(priorCharges=list(ys),disposition=e)}
        return run([ip],[person(0,True,[lot(0,True,False,rule)])],True)
    examples = [
        ("liquidation332",dict(evidence,fullStockSuccessor=successor),0,0,0,True),
        ("taxableDistribution",dict(evidence,fullStockSuccessor=successor),100,100,100,True),
        ({"stockAndBoot":{"boot":50}},evidence,50,50,50,True),
        ("liquidation332",dict(evidence,fullStockSuccessor=successor,
             ultimate=dict(id=9,kind="foreignPerson",related=True)),0,0,None,False),
        ("taxableDistribution",dict(evidence,fullStockSuccessor=successor,
             ultimate=dict(id=0,kind="domesticCorporation",related=True)),100,100,100,True)]
    for terms,f,actual,us,domestic,ends in examples:
        out = history(terms,f,ys=charges[:1])
        d=out["amountDenominator"]
        trace=out["postings"][0]["internationalLots"][0]
        q=trace["ipDisposition"]
        assert q["route"]==("qualifiedDomestic" if ends else "relatedContinuation")
        assert q["usIncluder"]==(8 if "fullStockSuccessor" in f else 0)
        assert q["foreignDispositionGain"]==actual*d and q["usDispositionGain"]==us*d
        assert q["grossIncomeReduction"]==us*d and q["epReduction"]==us*d
        assert q["grossDispositionIncomeAfterReduction"]==(actual-us)*d
        assert q["domesticBasisBeforeLimits"]==(None if domestic is None else domestic*d)
        assert q["endsWithFinalPayment"] is ends
        assert (Fraction(q["finalPaymentIfRequired"]["ordinaryIncome"],d) if ends else q["finalPaymentIfRequired"])==(Fraction(11,4) if ends else None)
        assert trace["deemedRoyalties"][0]["year"]==2025
    # The same rule in the return-date exchange. Change both historical
    # bases independently, hold cash fixed, then cross the actual 80% test.
    prior = dict(originalUSOwner=0,transferredOn=20220101,formerBasis=0)
    state = dict(evidence,foreignUseCharge=dict(charge,year=2025),dispositionEP=5)
    def returned(former, foreign, cash, owned, facts=state, *, original=prior, others=()):
        p=party(6,[(3,foreign,100),*others],cash=cash,stockValue=100+sum(z[2] for z in others)-cash)
        rule={"returningIntangible":dict(outbound=dict(original,formerBasis=former),facts=facts)}
        ls=[lot(3,True,True,rule,actualSaleSubject=True)]+[lot(i,True,True) for i,_,_ in others]
        return run([p],[person(6,False,ls)],holdings=[(6,owned),(19,100-owned)])
    for former,foreign,cash,owned in product((0,10,90,110),(0,10,90),(0,20,50),(79,80)):
        out=returned(former,foreign,cash,owned)
        d=out["amountDenominator"]
        holder,=out["postings"]
        qualified=owned==80
        assert out["status"]==("qualified" if qualified else "taxable")
        row=holder["internationalLots" if qualified else "internationalSales"][0]["ipDisposition"]
        actual_gain=max(0,100-foreign)
        us_gain=max(0,100-former)
        if qualified: actual_gain,us_gain=min(cash,actual_gain),min(cash,us_gain)
        basis=min(former,foreign)+max(actual_gain,us_gain) if qualified else 100
        assert row["foreignDispositionGain"]==actual_gain*d and row["usDispositionGain"]==us_gain*d
        assert row["domesticBasisBeforeLimits"]==basis*d
        assert row["grossIncomeReduction"]==min(actual_gain,us_gain)*d
        assert row["epReduction"]==min(5,us_gain)*d and row["maximumDispositionReceivable"]==us_gain*d
        if qualified:
            assert holder["lots"][0]["corporateBasis"]==basis*d
            assert holder["aggregateStockBasis"]==(foreign+actual_gain-cash)*d
        else: assert holder["internationalSales"][0]["corporateCostBasis"]==100*d
    # With two operating lots only the boot allocated to the IP counts.
    out=returned(10,20,1,80,others=[(4,12,50)])
    q=out["postings"][0]
    d=out["amountDenominator"]
    assert Fraction(q["internationalLots"][0]["ipDisposition"]["usDispositionGain"],d)==Fraction(2,3)
    assert Fraction(q["lots"][0]["corporateBasis"],d)==10+Fraction(2,3)
    assert Fraction(q["lots"][1]["corporateBasis"],d)==12+Fraction(1,3)
    # A separate machine carries the entire loan. Section 357(c) uses the
    # transferor's aggregate basis and the former-basis counterfactual.
    def mortgaged_machine(former, foreign, debt, owned, reverse=False, reporting=None,
                          companion=None, equipment_tax=None, **changes):
        machine = (4, 30, 130)
        patent = (3, foreign, 100)
        rows = [lot(3,True,True,{"returningIntangible":dict(outbound=dict(prior,formerBasis=former),
                    facts=state)},actualSaleSubject=True),lot(4,True,True,actualSaleSubject=True)]
        if equipment_tax is not None:
            rows[1].update(equipment_tax)
        assets = [patent,machine]
        if reverse:
            assets.reverse()
            rows.reverse()
        p = party(6,assets,**dict(dict(debt=debt,stockValue=230-debt,
                                       debtAllocation=[[3,0],[4,debt]]),**changes))
        parties, owners = [p], [person(6,False,rows)]
        if companion is not None:
            peer, record = companion
            parties.append(peer)
            owners.append(record)
        return run(parties,owners,holdings=[(6,owned),(19,100-owned)],reporting=reporting)
    for former,foreign,owned,reverse in product((10,80),(10,80),(79,80),(False,True)):
        limit = 30+min(former,foreign)
        for debt in (limit-1,limit,limit+1):
            out = mortgaged_machine(former,foreign,debt,owned,reverse)
            if owned==80 and debt>limit:
                assert out["status"] == "qualifiedGainPending", out
                units = out["amountDenominator"]
                [posting] = out["pendingPostings"]
                assert posting["settlementReview"]["code"] == "foreignExchange", posting
                actual = max(0, debt-30-foreign)
                hypothetical = max(0, debt-30-former)
                assert posting["exchangeGain"]["section357c"] == actual*units, posting
                assert posting["aggregateStockBasis"] == (30+foreign+actual-debt)*units, posting
                assert posting["returningIPLiability"] == dict(
                    patentLot=3, assumedDebt=debt*units, actualAggregateBasis=(30+foreign)*units,
                    formerBasisAggregate=(30+former)*units, hypotheticalAggregateGain=hypothetical*units,
                    actualPatentGainUpperBound=actual*units, hypotheticalPatentGainUpperBound=hypothetical*units,
                    domesticPatentBasisLowerBeforeLimits=min(former,foreign)*units,
                    domesticPatentBasisUpperBeforeLimits=(min(former,foreign)+max(actual,hypothetical))*units), posting
                continue
            qualified=owned==80
            assert out["status"]==("qualified" if qualified else "taxable"), out
            d=out["amountDenominator"]
            q,=out["postings"]
            lines={row["lot"]:row for row in q["internationalLots" if qualified else "internationalSales"]}
            disposition=lines[3]["ipDisposition"]
            assert disposition["foreignDispositionGain"]==(0 if qualified else 100-foreign)*d
            assert disposition["usDispositionGain"]==(0 if qualified else 100-former)*d
            if qualified:
                assert bases(q)=={3:min(former,foreign)*d,4:30*d}
                assert q["aggregateStockBasis"]==(foreign+30-debt)*d
                assert all(z["recognized"]==0 for z in q["lots"])
            else:
                assert lines[3]["corporateCostBasis"]==100*d and lines[4]["corporateCostBasis"]==130*d
                assert lines[4]["taxableUSGain"]==100*d
    # The former-basis counterfactual does not change actual recognition or
    # the statement's original market values and adjusted bases.
    filing = dict(acquirer=dict(name="US Recipient",ownReturn=11),
                  transferors=[dict(owner=6,taxpayer=dict(name="Foreign Owner",ownReturn=6))],
                  classes=[dict(stockClass=0,valuePerShare=189,venue="neither")],
                  rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    report = mortgaged_machine(10,80,41,80,reporting=filing,
        issuedClasses=[dict(stockClass=0,shares=1,value=189)])["reporting"]
    assert report["actualReview"] is None, report
    assert report["corporationStatement"]["property"]["other"] == dict(marketValue=230,adjustedBasis=110), report
    for peer_basis in (40,80):
        peer = (party(19,[(5,peer_basis,50)]),person(19,False,[lot(5,False,True)]))
        combined = mortgaged_machine(10,80,41,80,companion=peer)
        assert combined["status"] == "qualifiedGainPending", combined
        [pending] = combined["pendingPostings"]
        assert pending["aggregateStockBasis"] == 69*combined["amountDenominator"], combined
        [importer] = combined["companion"]["postings"]
        assert importer["owner"] == 19 and bases(importer) == {5:min(50,peer_basis)*combined["amountDenominator"]}, importer
        [imported] = importer["internationalLots"]
        assert imported["resetToMarket"] is (peer_basis > 50), imported

    for highest, before in ((10,False),(30,True)):
        profile = dict(subjectBefore=before, debtFinancedBefore=dict(
            highestAcquisitionDebt=highest, firstDayBasis=30, lastDayBasis=30,
            appliesToActualSale=False))
        result = mortgaged_machine(10,80,41,80,equipment_tax=profile)
        if before:
            assert result["status"] == "qualifiedGainPending", result
        else:
            assert result["code"] == "foreignExchange", result

    malformed = [
        (dict(stockValue=188), "foreignExchange"),
        (dict(issuedClasses=[dict(stockClass=0,shares=1,value=188)]), "issuedClassValue"),
        (dict(issuedClasses=[dict(stockClass=0,shares=0,value=189)]), "issuedClassValue"),
        (dict(issuedClasses=[dict(stockClass=0,shares=1,value=90),
                            dict(stockClass=0,shares=1,value=99)]), "issuedClassValue"),
        (dict(nonexcepted358hAmount=1), "inconsistent358hAmount"),
        (dict(nonexcepted358hAmount=1,transferredBusinessException=True), "inconsistent358hAmount"),
        (dict(debtAllocation=[[3,0],[4,40]]), "liabilityAllocation"),
        (dict(debtAllocation=[[3,1],[3,40]]), "liabilityAllocation"),
        (dict(deductibleDebt=1,stockValue=188), "foreignExchange"),
    ]
    for changes, code in malformed:
        rejected = mortgaged_machine(10,80,41,80,**changes)
        assert rejected["code"] == code, rejected
    # An actual built-in loss can affect limitations independently of the
    # two aggregate computations. It stays outside the partial calculation.
    loss_attribution = mortgaged_machine(10,120,41,80)
    assert loss_attribution["code"] == "foreignExchange", loss_attribution
    # The situs of an ordinary assumed loan does not change either aggregate
    # test. Keep it within each parcel's value and identify both allocations.
    for loan_on_patent in (0,10,40):
        out = mortgaged_machine(10,80,40,80,debtAllocation=[[3,loan_on_patent],[4,40-loan_on_patent]])
        q, = out["postings"]
        d = out["amountDenominator"]
        assert q["aggregateStockBasis"]==70*d and bases(q)=={3:10*d,4:30*d}
    for changes in [dict(avoidance=True),
                    dict(cash=1,stockValue=189),dict(stockValue=191)]:
        assert mortgaged_machine(10,80,40,80,**changes)["code"]=="foreignExchange"
    for owned in (79,80):
        for allocation,code in [([],"ipCompanionDebtTrace"),([[4,40]],"liabilityAllocation"),
                                ([[4,20],[4,20]],"liabilityAllocation"),([[3,0],[4,41]],"liabilityAllocation")]:
            assert mortgaged_machine(10,80,40,owned,debtAllocation=allocation)["code"]==code
    def one_patent(former, foreign, loan, owned, explicit=False):
        p = party(6,[(3,foreign,100)],debt=loan,stockValue=100-loan,
                  debtAllocation=[[3,loan]] if explicit else [])
        rule = {"returningIntangible":dict(outbound=dict(prior,formerBasis=former),facts=state)}
        return run([p],[person(6,False,[lot(3,True,True,rule,actualSaleSubject=True)])],
                   holdings=[(6,owned),(19,100-owned)])
    for former, foreign in [(10,80),(80,10),(40,40),(0,10)]:
        for loan in sorted({0,9,10,11,39,40,41,79,80,81,99}):
            for owned in (79,80):
                result = one_patent(former,foreign,loan,owned,explicit=(loan%2==0))
                q, = result["postings"]
                d = result["amountDenominator"]
                qualified = owned==80
                assert result["status"]==("qualified" if qualified else "taxable")
                detail = q["internationalLots" if qualified else "internationalSales"][0]["ipDisposition"]
                amount = loan if qualified else 100
                actual, us = max(0,amount-foreign), max(0,amount-former)
                assert (detail["foreignDispositionGain"],detail["usDispositionGain"])==(actual*d,us*d)
                assert detail["grossIncomeReduction"]==min(actual,us)*d
                expected_cost = max(loan,min(former,foreign)) if qualified else 100
                assert detail["domesticBasisBeforeLimits"] == expected_cost*d
                if qualified:
                    assert q["aggregateStockBasis"]==max(0,foreign-loan)*d
                    assert q["lots"][0]["corporateBasis"]==expected_cost*d
                    assert q["lots"][0]["recognized"]==actual*d
                else:
                    assert q["internationalSales"][0]["corporateCostBasis"]==100*d
    pair = []
    for former in (10,80):
        result = one_patent(former,80,40,80)
        row = result["postings"][0]["internationalLots"][0]["ipDisposition"]
        pair.append(Fraction(row["usDispositionGain"],result["amountDenominator"]))
    observed_input_pairs["debtOnReturnedPatent"] = pair
    observed_input_pairs["returningPatentControl"] = []
    for owned,field in [(79,"internationalSales"),(80,"internationalLots")]:
        result = mortgaged_machine(10,80,40,owned)
        patent = next(r for r in result["postings"][0][field] if r["lot"]==3)
        gain = Fraction(patent["ipDisposition"]["usDispositionGain"],result["amountDenominator"])
        observed_input_pairs["returningPatentControl"].append(gain)
    print("48 returning-patent and mortgaged-equipment cases tested both aggregate bases, debt equality, order and control")
    # Reporting gates termination. It never conditions the disposition gain
    # or the domestic basis. Cure requires all three factual predicates.
    for proper,notice,amended,copies in product((True,False),repeat=4):
        r=dict(provided=proper,promptNoticeAndExplanation=notice,timelyAmendedReturns=amended,
               examinationCopiesIfApplicable=copies)
        out=returned(90,10,50,80,dict(state,reporting=r))
        q=out["postings"][0]["internationalLots"][0]["ipDisposition"]
        d=out["amountDenominator"]
        assert q["endsWithFinalPayment"]==(proper or (notice and amended and copies))
        assert q["usDispositionGain"]==10*d and q["domesticBasisBeforeLimits"]==60*d
    out=returned(90,10,50,80,dict(state,reporting=None))
    q=out["postings"][0]["internationalLots"][0]["ipDisposition"]
    assert q["endsWithFinalPayment"] is None and q["usDispositionGain"]==10*out["amountDenominator"]
    for kind,owner,related,route in [
        ("ric",8,True,"relatedContinuation"),("reit",8,True,"relatedContinuation"),
        ("disc",8,True,"relatedContinuation"),("sCorporation",8,True,"relatedContinuation"),
        ("taxExempt",8,True,"relatedContinuation"),("ric",0,False,"qualifiedDomestic"),
        ("domesticCorporation",8,False,"unrelatedDisposition"),("domesticIndividual",8,True,"qualifiedDomestic")]:
        f=dict(evidence,recipient=dict(id=owner,kind=kind,related=related))
        q=history("taxableDistribution",f)["postings"][0]["internationalLots"][0]["ipDisposition"]
        assert q["route"]==route
    assert history("taxableDistribution",evidence,ys=[charge])["code"]=="ipDispositionTerms"
    assert history({"stockAndBoot":dict(boot=100)},evidence)["code"]=="ipDispositionTerms"
    assert returned(0,20,10,80,dict(state,foreignOwner=7))["code"]=="ipReturnParties"
    assert returned(0,20,10,80,dict(state,recipient=dict(recipient,kind="domesticIndividual")))["code"]=="ipReturnCorporation"
    assert returned(0,20,10,80,dict(state,fullStockSuccessor=successor))["code"]=="ipDispositionHistory"
    assert returned(0,20,10,80,dict(state,foreignUseCharge=charge))["code"]=="ipDispositionHistory"
    def inbound_rule(facts):
        return {"returningIntangible":dict(outbound=prior,facts=facts)}

    inbound_lots = [lot(3,True,True,inbound_rule(state)),lot(4,True,True,
        inbound_rule(dict(state,recipient=dict(recipient,id=9))))]
    assert run([party(6,[(3,10,100),(4,20,100)])],[person(6,False,inbound_lots)])["code"] == "ipReturnAcquirer"
    for before,elect in product((True,False),repeat=2):
        p=party(6,[(3,125,100)],reduceStock=elect)
        rule={"returningIntangible":dict(outbound=dict(prior,formerBasis=140),facts=state)}
        out=run([p],[person(6,False,[lot(3,before,True,rule)])])
        q,=out["postings"]
        d=out["amountDenominator"]
        assert q["internationalLots"][0]["ipDisposition"]["domesticBasisBeforeLimits"]==125*d
        assert bases(q)[3]==(125 if before and elect else 100)*d
        assert q["aggregateStockBasis"]==(100 if before and elect else 125)*d

    records=dict(transferDescription="FC transferred the patent to DC",widerTransactionAndOnwardTransfers="No onward transfer",
        intangibleDescription="US patent",originalForm926Copy="original return, attachment 1",
        originalAttachments=["patent schedule"],allIdentifyingAttachmentsIncluded=True,
        persons=[dict(id=8,name="DC",address="1 Main Street",taxId="example-id",relationship="related corporation")],
        otherPrescribedInformation=[],allOtherPrescribedInformationIncluded=True)
    years=[dict(charge,year=2025,revenue=200),dict(charge,year=2026,revenue=100,unrelatedRoyalty=0)]
    for filed in (True,False,None):
        f=dict(state,reporting=None if filed is None else dict(reports,provided=filed),
               continuingYears=years,disclosureRecords=records)
        out=returned(90,10,50,80,f)
        d=out["amountDenominator"]
        r=out["postings"][0]["internationalLots"][0]["ipDisposition"]
        st=r["disclosure"]
        assert st["missingItems"]==[] and st["filer"]==0 and st["taxYear"]==2025
        assert st["dispositionTerms"]=={"stockAndBoot":{"boot":50*d}} and st["usRecognizedGain"]==10*d
        assert st["formerAdjustedBasis"]==90*d and st["foreignRecognizedGain"]==50*d
        assert r["endsWithFinalPayment"] is filed
        annual=r["annualPaymentsIfContinued"]
        assert (annual is None if filed is True else [y["ordinaryIncome"] for y in annual]==[9*d,5*d])
        payment=r["finalPaymentIfRequired"]
        assert (payment is None if filed is False else Fraction(payment["ordinaryIncome"],d)==Fraction(11,4))
    inc=dict(records,originalForm926Copy=None,allOtherPrescribedInformationIncluded=False)
    f=dict(state,disclosureRecords=inc,intermediates=[dict(id=13,kind="foreignPerson",related=True)],ultimate=recipient)
    out=returned(90,10,50,80,f)
    r=out["postings"][0]["internationalLots"][0]["ipDisposition"]
    assert r["endsWithFinalPayment"] and r["disclosure"]["personsNeedingIdentification"]==[13]
    assert [s[:3] for s in r["disclosure"]["missingItems"]]==["(D)","(E)","(F)"]
    expired=dict(state,withinUsefulLife=False,foreignUseCharge=None)
    r=returned(90,10,50,80,expired)["postings"][0]["internationalLots"][0]["ipDisposition"]
    assert r["route"]=="afterUsefulLife" and r["continuingPaymentsRequired"] is False

    # A documented subsequent disposition survives the original nonzero-basis review.
    # The other founder's basis is independently settled.
    rule={"intangibleHistory":dict(priorCharges=charges[:1],disposition=dict(
        date=20270630,value=100,foreignBasis=10,terms={"stockAndBoot":{"boot":50}},facts=evidence))}
    p=party(0,[(0,90,100)])
    others=party(1,[(1,25,30)])
    owners=[person(0,True,[lot(0,True,False,rule)]),person(1,False,[lot(1,False,False)])]
    out=run([p,others],owners,True)
    assert out["status"]=="qualifiedPendingOutboundBasis"
    pending,=out["pendingOwners"]
    row,=pending["lots"]
    d=out["amountDenominator"]
    assert pending["owner"]==0 and pending["basisIssue"]["code"]=="foreignExchange"
    assert row["formerBasis"]==90*d and row["recognizedAtExchange"]==0 and row["subjectTo367d"]
    assert row["subsequentDisposition"]["usDispositionGain"]==10*d
    assert row["subsequentDisposition"]["domesticBasisBeforeLimits"]==60*d
    assert Fraction(row["annualRoyalties"][0]["ordinaryIncome"],d)==Fraction(11,4)
    other,=out["qualifiedPostings"]
    assert other["owner"]==1 and other["aggregateStockBasis"]==25*d and out["taxablePostings"]==[]
    out=run([p],[owners[0]],True,[(0,79),(9,21)])
    assert out["status"]=="taxable" and out["postings"][0]["internationalSales"][0]["ipDisposition"] is None
    print("Five Treasury IP examples, 72 inbound basis/control cases, reporting and cure, two-basis disclosures and nonzero-basis outbound histories passed")
    # 79% is a taxable exchange. US source remains an independent question for a foreign seller.
    p = party(0,[(0,40,100)])
    for subject in (True,False,None):
        q, = run([p],[person(0,False,[lot(0,False,True,actualSaleSubject=subject)])],False,[(0,79),(9,21)])["postings"]
        actual, = q["internationalSales"]
        assert actual["gainBeforeJurisdiction"] == 60 and actual["corporateCostBasis"] == 100
        assert actual["taxableUSGain"] == (60 if subject else 0 if subject is False else None)
    print(f"Cross-border regulatory examples, §362 ordering and election, {cases} stock/GRA combinations, and annual intangible payments passed")


def check_branch_transfers(executable: Path) -> None:
    template = cli_json([executable, "--example"])
    prototype, = template["parties"]
    asset, = prototype["lots"]

    def owner(i, descriptions, **extra):
        lots=[dict(asset,id=n,basis=b,value=v) for n,b,v in descriptions]
        return dict(dict(prototype,id=i,lots=lots,stockValue=sum(l["value"] for l in lots),cash=0),**extra)

    def taxyear(y, loss=0, income=0, allowed=None):
        losses=[] if not loss else [dict(incurred=10000*y+401,loss=loss,
                                         deductionAllowed=loss if allowed is None else allowed)]
        return dict(startDate=10000*y+101,endDate=10000*y+1231,losses=losses,taxableIncome=income)

    def fraction(owned):
        return dict(owned=owned,outstanding=100)

    def stake(vote,value):
        return dict(votes=fraction(vote),value=fraction(value))

    record=dict(owner=0,branch=4,lots=[1],domesticCorporation=True,substantiallyAll=True,
                ownershipAfter=stake(10,10),otherDomesticUSShareholder=False,shareholderPFIC=False,
                controlledForeignCorporation=True,years=[taxyear(2020,100),taxyear(2023,income=20)],
                recapture904=10,overlap904=10,legacyRecapture=0,legacyComputation="No prior losses",
                branchDescription="Foreign manufacturing branch",lotDescriptions=[[1,"Equipment"]])
    issuer=owner(0,[(1,55,100)])
    other=owner(1,[(2,30,30)])
    def run(records, *, parties=None, owned=80, foreign=True, reporting=None, cash=False):
        parties=[deepcopy(issuer),other] if parties is None else parties
        if cash:
            parties[0].update(cash=100,stockValue=0)
        people=[dict(owner=p["id"],usPerson=p["id"]==0,outsideLossException=False,
                    lots=[dict(lot=l["id"],subjectBefore=p["id"]==0,subjectAfter=not foreign,
                              rule="tangible" if p["id"]==0 and foreign else "noOutboundTransfer")
                          for l in p["lots"]]) for p in parties]
        # Separate nonvoting stock allows attributed vote and value to differ.
        hs=[dict(owner=o,stockClass=c,shares=n,votesPerShare=v)
            for o,c,n,v in [(0,0,5,1),(1,0,owned-5,1),(2,0,100-owned,1),(1,1,100,0)] if n]
        exchange=dict(template,parties=parties,holdings=hs,foreignParty=foreign,reporting=reporting,
                      international=dict(foreignAcquirer=foreign,additionalRegime=False,owners=people,branchTransfers=records))
        return cli_json([executable],input=json.dumps(exchange),text=True)

    for legacy, control in product((0,15,45),(79,80)):
        if control==79 and legacy:
            assert run([dict(record,legacyRecapture=legacy)],owned=control)["code"]=="branchLegacyRecapture"
            continue
        out=run([dict(record,legacyRecapture=legacy)],owned=control)
        assert out["status"]=="foreignBranchTransfer"
        assert out["formationBeforeBranchAdjustments"]["status"]==("taxable" if control==79 else "qualified")
        r,=out["branchPostings"]
        expected=70-max(0,35-legacy)
        assert r["usSourceIncome91"]==r["lowerIncome91"]==r["upperIncome91"]==expected
        assert r["maximumLegacyGain"]==(45 if control==80 else 0)
        assert r["lotGains"]==[[1,45]] and r["gainAfterTransition"]==max(0,35-legacy)
        assert r["additionalStatementRequired"] and r["basisAdjustmentsRequired91e"]
        assert r["scheduleI"]==dict(line1=True,line2=True,line3=True,line4=expected)
        f=r["form926IfRequired"]
        assert f["line12d"]==expected and f["supplementRequired"] and f["missingItems"]==[]
        assert f["property"]==[dict(lot=1,formerBasis=55,marketValue=100,description="Equipment")]

    # Every completion of missing amounts lies within the published income
    # bounds. The endpoints below are achieved by a specific completion.
    for recapture,overlap,legacy in product((None,0,10,80),(None,0,5),(None,0,15,45)):
        if recapture is not None and overlap is not None and overlap>recapture:
            continue
        r,=run([dict(record,recapture904=recapture,overlap904=overlap,legacyRecapture=legacy)])["branchPostings"]
        possibilities={max(0,80-rr-max(0,45-oo-ll))
            for rr in ([recapture] if recapture is not None else range(101))
            for oo in ([overlap] if overlap is not None else range(min(rr,45)+1)) if oo<=min(rr,45)
            for ll in ([legacy] if legacy is not None else (0,45))}
        assert (r["lowerIncome91"],r["upperIncome91"])==(min(possibilities),max(possibilities))
        assert r["usSourceIncome91"]==(min(possibilities) if len(possibilities)==1 else None)
    for vote,value,all_assets,pfic,cfc in product((9,10),(9,10),(False,True),(False,True),(False,True)):
        f=dict(record,ownershipAfter=stake(vote,value),substantiallyAll=all_assets,shareholderPFIC=pfic,
               controlledForeignCorporation=cfc,otherDomesticUSShareholder=True)
        r,=run([f])["branchPostings"]
        line2=all_assets and (not pfic or cfc)
        line3=vote>=10 or value>=10
        assert r["applies"]==(line2 and line3)
        assert r["usSourceIncome91"]==(35 if line2 and line3 else 0)
        assert r["scheduleI"]==dict(line1=True,line2=line2,line3=line3 if line2 else None,
                                    line4=35 if line2 and line3 else None)
    domestic,=run([dict(record,recapture904=0,overlap904=0)],foreign=False)["branchPostings"]
    assert domestic["scheduleI"]==dict(line1=False,line2=None,line3=None,line4=None)
    individual,=run([dict(record,domesticCorporation=False)])["branchPostings"]
    assert not individual["applies"] and individual["scheduleI"] is None
    assert individual["form926IfRequired"]["line12b"] is False
    # A separate all-cash machinery seller can own existing shares. Its
    # property gain still enters §91 although only the other founder contributes.
    out=run([record],owned=90,cash=True)
    assert out["formationBeforeBranchAdjustments"]["status"]=="mixed"
    assert out["branchPostings"][0]["usSourceIncome91"]==35
    # Positive §91 income and zero §91 income have different 8858 attachment
    # requirements. Form 926 still calls for the 12b–d supplement at zero.
    f=dict(record,legacyComputation=None,lotDescriptions=None,years=[])
    r,=run([f])["branchPostings"]
    assert r["scheduleI"]["line4"]==0 and r["additionalStatementRequired"] is False
    assert r["form926IfRequired"]["supplementRequired"] and len(r["form926IfRequired"]["missingItems"])==2
    # Dates on both sides of the transition and the transfer date. Earlier
    # profitable years cannot absorb later losses. Only the allowed amount counts.
    hist=[taxyear(2017,90),taxyear(2018,income=200),taxyear(2020,100,allowed=60),
          taxyear(2022,income=80),taxyear(2023,110,allowed=70),taxyear(2025,income=10)]
    hist[-1]["losses"]=[dict(incurred=template["date"],loss=50,deductionAllowed=50)]
    for ledger in (hist,list(reversed(hist))):
        r,=run([dict(record,years=ledger,recapture904=0,overlap904=None,legacyRecapture=0)])["branchPostings"]
        assert [y["unrecoveredLoss"] for y in r["years"]]==[0,0,60,0,70,60]
        assert r["usSourceIncome91"]==15
    bad=dict(record,years=[taxyear(2020,2,allowed=3)])
    for rec,code in [([bad],"branchTaxYear"),([dict(record,years=hist+hist)],"branchTaxYear"),
                     ([dict(record,overlap904=11)],"branchGainOverlap"),([dict(record,legacyRecapture=46)],"branchLegacyRecapture"),
                     ([dict(record,lots=[92])],"branchProperty"),([record,record],"branchProperty"),
                     ([dict(record,ownershipAfter=stake(2,10))],"branchProperty")]:
        assert run(rec)["code"]==code
    # Two branches with disjoint contributed assets retain their own ledgers.
    ps=[owner(0,[(1,55,100),(3,65,100)]),other]
    b=dict(record,branch=5,lots=[3],lotDescriptions=[[3,"Machinery"]],legacyRecapture=15)
    for records in ([record,b],[b,record]):
        out=run(records,parties=ps)
        assert {v["branch"]:v["usSourceIncome91"] for v in out["branchPostings"]}=={4:35,5:60}
    assert run([record,dict(b,lots=[1])],parties=ps)["code"]=="branchProperty"
    assert run([dict(record,years=None)])["branchPostings"][0]["usSourceIncome91"] is None
    # Payment years, descriptions and percentage fractions survive a change
    # of currency units needed for another founder's two share classes.
    two_classes=[dict(stockClass=i,shares=1,value=15) for i in (0,1)]
    companion=owner(1,[(2,19,30)],issuedClasses=two_classes)
    out=run([record],parties=[issuer,companion])
    assert out["amountDenominator"]==2
    r,=out["branchPostings"]
    assert r["branch"]==4 and r["usSourceIncome91"]==70 and r["lotGains"]==[[1,90]]
    assert r["years"][0]["year"]["endDate"]==20201231 and r["years"][0]["allowedPost2017Loss"]==200
    assert r["form926IfRequired"]["property"][0]["formerBasis"]==110
    reports=dict(acquirer=dict(name="Foreign Buyer",ownReturn=3,cfcShareholderReturns=[10]),
                 transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1)],
                 classes=[dict(stockClass=i,valuePerShare=1,venue="neither") for i in (0,1)],
                 rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    branch_filing = run([record],reporting=reports)["reporting"]
    assert branch_filing["actualReview"]["code"] == "compoundReporting",branch_filing
    assert branch_filing["corporationStatement"] is None,branch_filing
    remaining, = branch_filing["transferorStatements"]
    assert remaining["subject"]["name"] == "1",branch_filing
    old=run([record],reporting=dict(reports,grandfatheredAgreement=True))["reporting"]
    assert old["corporationStatement"]["grandfatheredProperty"]==dict(marketValue=130,adjustedBasis=85)
    current=run([dict(record,years=[])],reporting=reports)["reporting"]
    assert current["corporationStatement"]["property"]["recognized"]==dict(marketValue=100,adjustedBasis=55)
    print("§91 branch recapture, statutory transition, ownership, exact uncertainty bounds and both IRS schedules passed")


def check_direct_merger(executable: Path) -> None:
    base = cli_json([executable, "--example"])
    old = base["parties"][0]
    lot = old["lots"][0]

    def party(owner, price, basis, stock, cash=0, assets=()):
        return dict(old, id=owner, lots=[dict(lot, id=owner, value=price, basis=basis)],
                    stockValue=stock, cash=cash, distributedAssets=list(assets),
                    otherBoot=sum(a["value"] for a in assets))

    def block(i, value, basis, specified=None):
        return dict(block=i, value=value, basis=basis, specifiedBoot=specified)

    def holder(owner, shares, cash, blocks, lots=(), own=(), effect=False, ep=None):
        return dict(owner=owner, sharesReceived=shares, cash=cash, blocks=blocks,
                    acquirerLots=list(lots), targetProperty=list(own), dividendEffect=effect, ratableEP=ep)

    def table(holdings):
        return [dict(owner=i, shares=n, stockClass=0, votesPerShare=1) for i, n in holdings]

    def run(parties, hs, holdings, *, mode=(), **extra):
        merger = dict(target=1, acquirer=9, stockClass=0, statutoryMerger=True,
                      commonRequirements=True, shareholders=hs)
        data = dict(base, parties=parties, holdings=table(holdings), assetPlan=merger, reorganizationPlan=True)
        data.update(extra)
        return cli_json([executable,*mode], input=json.dumps(data), text=True)

    boot = dict(lot=32, value=50, basis=25)
    target = party(1, 175, 40, 100, 25, [boot])
    for basis, effect, ep in product((85, 150, 200), (True, False, None), (0, 30, None)):
        h = holder(2, 10, 25, [block(1, 175, basis)], [32], effect=effect, ep=ep)
        r = run([target], [h], [(2, 10), (3, 90)])
        assert r["status"] == "assetReorganization", r
        m = r["merger"]
        a, = m["shareholders"]
        b, = a["blocks"]
        k = max(0, min(75, 175-basis))
        div = 0 if not k or ep == 0 or effect is False else min(k, ep) if effect and ep is not None else None
        assert (b["realized"], b["recognized"], b["replacementBasis"]) == (175-basis, k, basis+k-75)
        assert (a["recognized"], a["dividend"], a["exchangeGain"]) == (k, div, None if div is None else k-div)
        assert m["targetExchangeGain"] == m["targetDistributionGain"] == m["acquirerOwnShareGain"] == 0
        assert m["acquiredAssets"] == [dict(lot=1, basis=40)] and r["companion"] is None
        assert a["property"] == [dict(lot=32, sourceCorporation=9, shareholderBasis=50,
                                      acquirerRealized=25, targetDistributionGain=0)]
    # Same shareholder proceeds, boot came from the target's own property.
    h = holder(2, 10, 25, [block(1, 175, 85)], own=[boot], effect=True, ep=30)
    m = run([party(1, 125, 40, 100, 25)], [h], [(2, 10)])["merger"]
    assert m["targetDistributionGain"] == 25 and m["shareholders"][0]["dividend"] == 30
    assert m["shareholders"][0]["property"][0]["acquirerRealized"] == 0
    # Regulation §1.356-1(d), Examples 3 and 4, including reversed blocks.
    for specified, reverse in product((False, True), (False, True)):
        blocks = [block(1, 100, 30, 0 if specified else None), block(2, 100, 90, 100 if specified else None)]
        h = holder(2, 10, 100, blocks[::-1] if reverse else blocks)
        m = run([party(1, 200, 40, 100, 100)], [h], [(2, 10)])["merger"]
        a, = m["shareholders"]
        by_id = sorted(a["blocks"], key=lambda b: b["block"])
        assert [b["recognized"] for b in by_id] == ([0, 10] if specified else [50, 10])
        assert [b["replacementBasis"] for b in by_id] == ([30, 0] if specified else [30, 50])
    # An actual co-contribution qualifies with the disappearing target's pre-distribution shares.
    # Treasury Reg. §1.362-4(h), Example 3, plus the 79/80 boundary.
    a, y = party(0, 130, 120, 130), party(1, 210, 250, 210)
    h = holder(2, 21, 0, [block(0, 210, 150)])
    for outside in (0, 20, 21):
        holdings = [(2, 21), (0, 79-outside)] + ([(8, outside)] if outside else [])
        for parties in ([a, y], [y, a]):
            r = run(parties, [h], holdings)
            m, c = r["merger"], r["companion"]
            assert m["acquiredAssets"] == [dict(lot=1, basis=250)]
            assert m["shareholders"][0]["blocks"][0]["replacementBasis"] == 150
            assert c["status"] == ("qualified" if outside <= 20 else "taxable")
            if outside <= 20:
                assert c["postings"][0]["lots"][0]["corporateBasis"] == 120
            else:
                assert c["postings"][0]["assetResults"][0]["recognized"] == 10
    # Identical corporate asset exchange outside the merger plan: §351(b) and §311.
    direct = run([target], [], [(1, 80), (7, 20)], assetPlan=None, reorganizationPlan=False)
    q, = direct["postings"]
    assert q["lots"][0]["recognized"] == 75 and q["lots"][0]["corporateBasis"] == 115
    assert q["corporateBootGain"] == 25
    # Exact thirds and two recipients, each with a separate earnings limitation.
    ps = [party(1, 6, 1, 4, 2)]
    hs = [holder(2, 1, 1, [block(10, 1, 0), block(11, 2, 3)], effect=True, ep=1),
          holder(3, 1, 1, [block(12, 3, 0)], effect=True, ep=0)]
    r = run(ps, hs, [(2, 1), (3, 1)])
    den = r["amountDenominator"]
    a, b = r["merger"]["shareholders"]
    assert Fraction(a["recognized"], den) == Fraction(1, 3)
    assert (a["dividend"], b["dividend"], b["exchangeGain"]) == (a["recognized"], 0, den)
    # A wholly cashed-out holder needs separate characterization. Its unresolved
    # recognition cannot erase the sibling's result or the survivor's inside basis.
    h1 = holder(2, 10, 0, [block(5, 50, 75)])
    h2 = holder(3, 0, 50, [block(8, 50, 45)])
    r = run([party(1, 100, 40, 50, 50)], [h1, h2], [(2, 10)])
    m = r["merger"]
    a, b = m["shareholders"]
    assert m["acquiredAssets"] == [dict(lot=1, basis=40)]
    assert a["recognized"] == 0 and a["blocks"][0]["replacementBasis"] == 75
    assert b["recognized"] is None and b["blocks"] == []
    assert b["pendingBlocks"] == [dict(block=8, stockValue=0, boot=50, surrenderedBasis=45,
                                       realized=5, recognized356=None)]
    # Economically reasonable contract terms send all the cash to the loss block.
    # Gain recognition is known. No basis can be assigned to nonexistent shares.
    h = holder(2, 10, 100, [block(1, 100, 30, 0), block(2, 100, 110, 100)])
    a, = run([party(1, 200, 40, 100, 100)], [h], [(2, 10)])["merger"]["shareholders"]
    assert a["recognized"] == 0 and a["pendingBlocks"][0]["recognized356"] == 0
    assert a["pendingBlocks"][0]["realized"] == -10 and a["blocks"][0]["replacementBasis"] == 30
    # Missing qualification, misassigned property, impossible holdings and duplicate sources.
    hs[0]["blocks"][0]["specifiedBoot"] = 2
    assert run(ps, hs, [(2, 1), (3, 1)])["code"] == "mergerBlockTerms"
    h = holder(2, 10, 25, [block(1, 175, 85)], [32])
    assert run([target], [h], [(2, 9)])["code"] == "excessDistribution"
    h["acquirerLots"] = []
    assert run([target], [h], [(2, 10)])["code"] == "mergerDistribution"
    h["acquirerLots"] = [32]
    h["blocks"][0]["value"] += 1
    assert run([target], [h], [(2, 10)])["code"] == "mergerStockTrace"
    assert run([target], [h], [(2, 10)], reorganizationPlan=False)["code"] == "mergerParties"
    assert run([target], [h], [(2, 10)], assetPlan=dict(target=1, acquirer=9, stockClass=0,
               statutoryMerger=True, commonRequirements=None, shareholders=[h]))["code"] == "mergerFindings"
    # With no named target there is no merger asset transfer to assess.
    missing_target = run([target], [h], [(2,10),(3,90)],assetPlan=dict(
        target=77,acquirer=9,stockClass=0,statutoryMerger=True,commonRequirements=True,shareholders=[h]))
    assert missing_target["code"] == "mergerTarget",missing_target

    # The direct A plan is economically posted and the target has 80% at
    # its issue. The ordinary filing path still needs this overlapping
    # target's §351 statement, even with no separate companion issue.
    direct_target = party(1,100,40,80,20)
    direct_holder = holder(2,80,20,[block(1,100,50)])
    direct_plan = dict(target=1,acquirer=9,stockClass=0,statutoryMerger=True,commonRequirements=True,
        shareholders=[direct_holder],targetPreDistributionHoldings=table([(1,80),(8,20)]))
    direct_reporting = dict(acquirer=dict(name="Acquirer",ownReturn=9),transferors=[
        dict(owner=1,taxpayer=dict(name="Target",ownReturn=1))],classes=[
        dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],completeAttachmentsOn=[],
        grandfatheredAgreement=False)
    direct_filing = run([direct_target],[direct_holder],[(2,80),(8,20)],assetPlan=direct_plan,
                        reporting=direct_reporting)
    assert direct_filing["status"] == "assetReorganization",direct_filing
    assert direct_filing["merger"]["targetExchangeGain"] == 0 and direct_filing["companion"] is None,direct_filing
    assert direct_filing["merger"]["shareholders"][0]["recognized"] == 20,direct_filing
    assert direct_filing["reporting"]["code"] == "compoundReporting",direct_filing
    # In a direct acquisitive D reorganization the target group controls by vote OR value.
    # The same C-qualified purchase is treated as D at exactly 50%. With cash, C tests
    # voting consideration against the gross property denominator including assumed debt.
    def acquisition(parties, hs, holdings, votes, value, *, voting=True, substantial=True, complete=True, liquidation=None, pre_distribution=None, **extra):
        f = dict(substantiallyAll=substantial, completeDistribution=complete, votingStockFor368=voting,
                 targetGroupAfter=dict(votes=dict(owned=votes, outstanding=100), value=dict(owned=value, outstanding=100)))
        plan = dict(target=1, acquirer=9, stockClass=0, statutoryMerger=False, commonRequirements=True,
                    shareholders=hs, acquisitiveTransfer=f, failedAcquisitiveLiquidation=liquidation,
                    targetPreDistributionHoldings=pre_distribution)
        return run(parties, hs, holdings, assetPlan=plan, **extra)

    for stock, votes, val, voting in product((79, 80, 81), (49, 50, 51), (49, 50, 51), (False, True)):
        cash = 100-stock-10
        seller = dict(party(1, 100, 40, stock, cash), debt=10)
        hs = [holder(2, 1, cash, [block(5, 90, 35)])]
        cap = [(2, 1), (8, 99)]
        r = acquisition([seller], hs, cap, votes, val, voting=voting)
        route = "D" if max(votes, val) >= 50 else "C" if voting and stock >= 80 else None
        if route is None:
            assert r["code"] == "reorganization"
        else:
            m = r["merger"]
            assert m["reorganizationType"] == route and m["acquiredAssets"] == [dict(lot=1, basis=40)]
            assert m["targetExchangeGain"] == 0
            assert m["shareholders"][0]["recognized"] == cash
    # The 79% stock / 49% control case above fails both C and D. Actual
    # records permit the separately completed taxable sale and liquidation.
    failed_target = dict(party(1,100,40,79,11),debt=10)
    failed_holder = holder(2,1,11,[block(5,90,35)])
    records = dict(saleReference="Asset purchase register",
        liquidationReference="Complete cancellation and final distribution register",
        liquidationDate=base["date"], stockValueAtDistribution=79,
        soleIndividualShareholder=2, onlyRemainingAssetsAreSaleProceeds=True,
        targetSolventDomesticCCorporation=True, ordinaryTaxRegimesOnly=True,
        ownershipAfterSale=table([(1,1),(8,99)]),
        debtTreatedAsSaleProceeds=True)
    for factor, stock_at_distribution, shareholder_basis in product((1,3),(79,84),(35,95)):
        p = dict(failed_target,stockValue=79*factor,cash=11*factor,debt=10*factor,
                 lots=[dict(failed_target["lots"][0],value=100*factor,basis=40*factor)])
        h = dict(failed_holder,cash=11*factor,
                 blocks=[block(5,(11+stock_at_distribution)*factor,shareholder_basis*factor)])
        final = acquisition([p],[h],cap,49,49,
            liquidation=dict(records,stockValueAtDistribution=stock_at_distribution*factor),
            pre_distribution=records["ownershipAfterSale"][::-1])
        assert final["status"] == "taxableAcquisitiveLiquidation", final
        l = final["liquidation"]
        assert (l["target"],l["acquirer"],l["oldShareholder"],l["acquiredLot"],l["issuerSharesDistributed"]) == (1,9,2,1,1), l
        assert (l["saleDate"],l["liquidationDate"]) == (base["date"],base["date"]), l
        expected = dict(saleAmountRealized=100,targetSaleRecognized=60,targetDistributionRecognized=stock_at_distribution-79,
            acquirerCostBasis=100,acquirerOwnShareRecognized=0,cashDistributed=11,issuerStockDistributed=stock_at_distribution,
            shareholderRecognized=11+stock_at_distribution-shareholder_basis,shareholderStockBasis=stock_at_distribution)
        for field,value in expected.items():
            assert Fraction(l[field],final["amountDenominator"]) == factor*value, (field,l)
    for bad in (dict(liquidationDate=20240101),dict(saleReference=""),dict(soleIndividualShareholder=3),
                dict(ownershipAfterSale=table([(1,80),(8,20)]))):
        rejected = acquisition([failed_target],[failed_holder],cap,49,49,liquidation=records | bad)
        assert rejected["code"] == "failedAcquisitiveLiquidation",rejected
    for fact in ("onlyRemainingAssetsAreSaleProceeds","targetSolventDomesticCCorporation",
                 "ordinaryTaxRegimesOnly","debtTreatedAsSaleProceeds"):
        pending = acquisition([failed_target],[failed_holder],cap,49,49,liquidation=records | {fact:False})
        assert pending["code"] == "reorganization",pending
    for wrong_block in (block(5,89,35),block(5,90,35,specified=10)):
        denied = acquisition([failed_target],[dict(failed_holder,blocks=[wrong_block])],cap,49,49,liquidation=records)
        assert denied["code"] == "failedAcquisitiveLiquidation", denied
    wrong_snapshot = acquisition([failed_target],[failed_holder],cap,49,49,liquidation=records,
                                 pre_distribution=table([(1,2),(8,98)]))
    assert wrong_snapshot["code"] == "failedAcquisitiveLiquidation",wrong_snapshot
    for owner, shares in ((3,1),(2,2)):
        wrong = acquisition([failed_target],[failed_holder],[(owner,shares),(8,100-shares)],49,49,liquidation=records)
        assert wrong["code"] == "failedAcquisitiveLiquidation",wrong
    # The sold parcel and acquirer cost are measured on the sale date. The
    # surrendered owner's block and incoming stock use the liquidation date.
    later = acquisition([failed_target],[dict(failed_holder,blocks=[block(5,95,35)])],cap,49,49,
        liquidation=dict(records,liquidationDate=20251231,stockValueAtDistribution=84),date=20251130)
    assert (later["liquidation"]["saleDate"],later["liquidation"]["liquidationDate"]) == (20251130,20251231),later
    assert later["liquidation"]["targetDistributionRecognized"] == 5 and later["liquidation"]["shareholderStockBasis"] == 84,later
    filing = dict(acquirer=dict(name="Acquirer",ownReturn=9),transferors=[
        dict(owner=1,taxpayer=dict(name="Target",ownReturn=1))],classes=[
        dict(stockClass=0,valuePerShare=79,venue="neither")],rulings=[],completeAttachmentsOn=[],
        grandfatheredAgreement=False)
    filed = acquisition([failed_target],[failed_holder],cap,49,49,liquidation=records,reporting=filing)
    assert filed["reporting"]["corporationStatement"] is None and filed["reporting"]["transferorStatements"] == [], filed
    assert filed["reporting"].get("actualReview") is None, filed
    audited = acquisition([failed_target],[failed_holder],cap,49,49,liquidation=records,reporting=filing,mode=("--v1",))
    assert audited["liquidation"] == filed["liquidation"] and audited["reporting"] == filed["reporting"], audited
    for voting, message in ((True,"below the C threshold"),(False,"fails C voting consideration")):
        no_documents = acquisition([failed_target],[failed_holder],cap,49,49,voting=voting)
        assert no_documents["code"] == "reorganization" and "excludes direct A" in no_documents["reason"], no_documents
        assert message in no_documents["reason"] and "complete liquidation" in no_documents["reason"], no_documents
    failed_assets = acquisition([failed_target],[failed_holder],cap,49,49,substantial=False)
    assert "substantially-all" in failed_assets["reason"] and "stock cancellation" in failed_assets["reason"],failed_assets
    assert acquisition([failed_target],[failed_holder],cap,50,49)["merger"]["reorganizationType"] == "D"
    assert acquisition([failed_target],[failed_holder],cap,50,49,liquidation=records)["code"] == "liquidationWithReorganization"
    c_target = dict(failed_target,stockValue=80,cash=10)
    c_holder = dict(failed_holder,cash=10)
    assert acquisition([c_target],[c_holder],cap,49,49)["merger"]["reorganizationType"] == "C"
    reduced = dict(failed_holder,blocks=[block(5,89,35)])
    decline = dict(records,stockValueAtDistribution=78)
    for mode in ((),("--v1",)):
        response = acquisition([failed_target],[reduced],cap,49,49,liquidation=decline,reporting=filing,mode=mode)
        o = response["liquidation"]
        assert (o["targetSaleRecognized"],o["acquirerCostBasis"],o["shareholderRecognized"],
                o["shareholderStockBasis"],o["targetDistributionRecognized"]) == (60,100,54,78,-1), o
        assert response["reporting"] == filed["reporting"], response
    sold_lot = dict(failed_target["lots"][0],basis=130)
    sold_at_loss = dict(failed_target,lots=[sold_lot])
    acquisition_basis = dict(reference="Original lot ledger and signed liquidation plan",
        acquisitionBasis=130,acquisitionValue=110,planAdopted=20250630)
    recent = dict(acquisition_basis,kind="contribution",acquisitionDate=20230701,principalLossPurpose=False)
    exactly_two_years = dict(recent,acquisitionDate=20230630)
    taxable_purchase = dict(kind="taxableCost",reference="Original taxable purchase invoice",
                            acquisitionDate=sold_lot["acquired"])
    for history,expected in (
            (None,None),(taxable_purchase,-30),(recent,-10),(exactly_two_years,-30),
            (dict(exactly_two_years,principalLossPurpose=True),-10),
            (dict(recent,planAdopted=None,principalLossPurpose=True),-10),
            (dict(exactly_two_years,planAdopted=None,principalLossPurpose=True),-10),
            (dict(exactly_two_years,principalLossPurpose=None),None),
            (dict(exactly_two_years,planAdopted=None,principalLossPurpose=None,acquisitionValue=130),-30),
            (dict(exactly_two_years,planAdopted=None,principalLossPurpose=None,acquisitionValue=150),-30),
            (dict(recent,acquisitionValue=90),0),
            (dict(recent,planAdopted=20240229,acquisitionDate=20220228),-30),
            (dict(recent,planAdopted=20240229,acquisitionDate=20220301),-10)):
        terms = dict(decline,soldLotHistory=history)
        sold = acquisition([sold_at_loss],[reduced],cap,49,49,liquidation=terms,reporting=filing,mode=("--v1",))
        o = sold["liquidation"]
        assert (o["targetSaleRealized"],o["targetSaleRecognized"],o["targetDistributionRecognized"],
                o["shareholderRecognized"],o["acquirerCostBasis"],o["shareholderStockBasis"]) == (
                 -30,expected,-1,54,100,78), o
        if expected is None:
            assert o["saleLossReview"]["code"] == "liquidationSaleLossHistory",o
        else:
            assert o["saleLossReview"] is None,o
        assert sold["reporting"] == filed["reporting"],sold
    cash_only = acquisition([dict(sold_at_loss,section267CashLossLots=[1])],[reduced],cap,49,49,
        liquidation=dict(decline,soldLotHistory=taxable_purchase))
    assert cash_only["code"] == "cashSaleLossFacts", cash_only
    wrong_lot = acquisition([dict(sold_at_loss,allowableLossLots=[77])],[reduced],cap,49,49,
        liquidation=dict(decline,soldLotHistory=taxable_purchase))
    assert wrong_lot["code"] == "failedAcquisitiveLiquidation", wrong_lot
    cleared = dict(sold_at_loss,allowableLossLots=[1])
    assert acquisition([cleared],[reduced],cap,49,49,
        liquidation=dict(decline,soldLotHistory=taxable_purchase))["liquidation"]["targetSaleRecognized"] == -30
    assert acquisition([cleared],[reduced],cap,49,49,
        liquidation=dict(decline,soldLotHistory=recent))["liquidation"]["targetSaleRecognized"] == -10
    assert acquisition([cleared],[reduced],cap,49,49,
        liquidation=dict(decline,soldLotHistory=dict(recent,acquisitionValue=90)))["liquidation"]["targetSaleRecognized"] == 0
    bad_gain_list = acquisition([dict(failed_target,allowableLossLots=[1])],[reduced],cap,49,49,liquidation=decline)
    assert bad_gain_list["code"] == "failedAcquisitiveLiquidation",bad_gain_list
    assert acquisition([cleared],[reduced],cap,49,49,
        liquidation=decline)["liquidation"]["targetSaleRecognized"] is None
    for bad_date in (20260101,sold_lot["acquired"]-10000):
        invalid_history = acquisition([sold_at_loss],[reduced],cap,49,49,
            liquidation=dict(decline,soldLotHistory=dict(recent,acquisitionDate=bad_date)))
        assert invalid_history["code"] == "failedAcquisitiveLiquidation", invalid_history
    # If only voting shares and assumed liabilities are received, ordinary debt alone
    # does not activate the 80% cash-boot condition, even at 70% voting consideration.
    seller = dict(party(1, 100, 40, 70, 0), debt=30)
    hs = [holder(2, 1, 0, [block(5, 70, 35)])]
    assert acquisition([seller], hs, cap, 49, 49)["merger"]["reorganizationType"] == "C"
    assert acquisition([seller], hs, cap, 49, 49, complete=None)["code"] == "acquisitiveFindings"
    assert acquisition([seller], hs, cap, 49, 49, substantial=False)["code"] == "reorganization"
    assert acquisition([seller], hs, cap, 0, 49)["code"] == "acquisitiveVotes"
    assert acquisition([seller], hs, cap, 49, 0)["code"] == "acquisitiveVotes"
    assert acquisition([seller], hs, cap, 101, 49)["code"] == "acquisitiveControl"
    # Target property distributed rather than acquired still enters the gross C denominator.
    own = dict(lot=17, value=10, basis=8)
    seller = party(1, 90, 40, 75, 15)
    hs = [holder(2, 1, 15, [block(5, 100, 35)], own=[own])]
    assert acquisition([seller], hs, cap, 49, 49)["code"] == "reorganization"
    assert acquisition([seller], hs, cap, 50, 49)["merger"]["targetDistributionGain"] == 2
    print("Four §356 examples, combined §351 merger, shareholder boot and 54 direct C/D priority combinations passed")


def check_successive_allocation_budget(executable: Path) -> None:
    exchange = cli_json([executable, "--example"])
    prototype, = exchange["parties"]
    source, = prototype["lots"]
    date = exchange["date"]

    def classes(values):
        return [dict(stockClass=c, shares=1, value=v) for c, v in values]

    def holdings(owner, issued):
        return [dict(owner=owner, stockClass=row["stockClass"], shares=row["shares"],
                     votesPerShare=1) for row in issued]

    def party(owner, lot, issued):
        return dict(prototype, id=owner, lots=[lot], cash=0, issuedClasses=issued,
                    stockValue=sum(row["value"] for row in issued))

    # The original issue alone has a budget of 10. The second issue adds one
    # independent refinement per listed class, then one already integral class.
    primes = [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
              79, 83, 89, 97]
    for n in (10, 11, 20):
        divisor = prod(primes[:n])
        weights = [divisor // p for p in primes[:n]]
        weights.append(divisor - sum(weights))
        for units in (1, divisor):
            first = classes([(0, 10 * units)])
            extra = classes([(i, units * w) for i, w in enumerate(weights, 1)])
            first_property = dict(source, value=10 * units, basis=2 * units)
            carried_stock = dict(source, id=10, value=10 * units, basis=0, acquired=date,
                                 exposure={"security": {"issuer": 20, "issue": 0}})
            new_property = dict(source, id=11, value=divisor * units, basis=units)
            successor = dict(firstIssuer=20, secondIssuer=21, secondDate=date,
                             sequenceReference="First and second issuance registers in closing order",
                             stockDeliveries=[dict(owner=0, stockClass=0, lot=10, shares=1)],
                             parties=[party(0, carried_stock, first), party(1, new_property, extra)],
                             holdings=holdings(0, first) + holdings(1, extra),
                             investment=exchange["investment"])
            closing = dict(exchange, integration="qualifiedSuccessive", agreementDate=20250601,
                           parties=[party(0, first_property, first)], holdings=holdings(0, first),
                           successiveIssue=successor)
            result = cli_json([executable], input=json.dumps(closing), text=True)
            assert result["status"] == "successiveIssue" and result["qualificationReview"] is None, result
            assert result["amountDenominator"] == divisor // units, result
            second = result["successorFormation"]
            assert second["status"] == "qualified", second
            tender, contributor = second["postings"]
            assert tender["owner"] == 0 and contributor["owner"] == 1, second
            assert tender["aggregateStockBasis"] == 2 * divisor, tender
            assert contributor["aggregateStockBasis"] == divisor, contributor
            assert [row["basis"] for row in contributor["stockClasses"]] == weights, contributor


PUBLIC_SUITES = (
    main,
    check_property_barters,
    check_distributed_assets,
    check_father_and_son,
    check_founder_blocks,
    check_existing_pool,
    check_completeness,
    check_authorities,
    check_sole_owner,
    check_preferred_terms,
    check_related_and_liabilities,
    check_zero_value_and_issuer_debt,
    check_zero_owner_control,
    check_share_surrenders,
    check_reporting,
    check_court_plan,
    check_investment_instruments,
    check_assumed_expenses,
    check_purchase_notes,
    check_earnouts,
    check_international,
    check_branch_transfers,
    check_direct_merger,
    check_v1_compound,
    check_exchange_gain,
    check_controlled_contingent,
    check_v1_transfers,
)


if __name__ == "__main__":
    executable = Path(sys.argv[1]).resolve()
    for suite in PUBLIC_SUITES:
        suite(executable)
