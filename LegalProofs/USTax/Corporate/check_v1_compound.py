"""Public CLI regressions for the V1 merger, foreign boundary and court split."""

from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys


def check_v1_compound(executable: Path) -> None:
    from check_cli import cli_json, observed_input_pairs

    def run(transaction=None):
        if transaction is None:
            return cli_json([executable, "--example"])
        return cli_json([executable], input=json.dumps(transaction), text=True)

    def holding(owner, shares):
        return dict(owner=owner, stockClass=0, shares=shares, votesPerShare=1)

    def issue(shares, value):
        return dict(stockClass=0, shares=shares, value=value)

    def amounts(result, expected, lot=0, amount_denominator=1):
        assert result["status"] == ("qualified" if expected == 0 else "taxable"), result
        posting, = result["postings"]
        assert posting["owner"] == 0, posting
        rows = posting["lots" if expected == 0 else "assetResults"]
        row, = rows
        assert (row["lot"], row["recognized"]) == (lot, expected * amount_denominator), result

    example = run()
    party = example["parties"][0]
    machine = party["lots"][0]

    # A debtor first uses 20 identified shares to pay a court creditor.
    # Only the remaining property-issue block supplies the later gift or debt payment.
    for outsider, boot_cash, purpose, reverse in product((0,1),(0,20),("gift","debtPayment"),(False,True)):
        equipment = dict(machine,id=41,value=60+boot_cash,basis=42)
        paid_asset = dict(machine,id=40,value=20,basis=8)
        debtor = dict(party,id=0,cash=boot_cash,stockValue=80,
                      lots=[paid_asset,equipment],issuedClasses=[issue(80,80)])
        companion = dict(party,id=1,cash=0,stockValue=10,
                         lots=[dict(machine,id=42,value=10,basis=4)],issuedClasses=[issue(10,10)])
        unrelated = dict(party,id=3,cash=0,stockValue=10,
                         lots=[dict(machine,id=43,value=10,basis=6)],issuedClasses=[issue(10,10)])
        credit = dict(debtor=0,creditor=2,claimId=77,stockClass=0,shares=20,
                      assets=[dict(lot=40,value=20,basis=8)],
                      claim=dict(adjustedIssuePrice=20,holderBasis=20,security=False,title11Discharge=True))
        later = dict(payer=0,recipient=1,shares=10,purpose=purpose)
        if purpose=="debtPayment":
            later.update(principalDischarged=10,creditorBasis=7)
        people = [debtor,companion,unrelated]
        holders = [holding(0,50),holding(1,20),holding(2,20),holding(3,10)]
        if outsider:
            holders.append(holding(9,1))
        if reverse:
            people.reverse()
            holders.reverse()
        tx = dict(example,parties=people,holdings=holders,
                  bankruptcyStockForDebt=True,bankruptcyStockUsed=20,courtPayments=[credit],
                  courtRetainedConsideration=[0],founderTransfers=[later])
        result = cli_json([executable,"--v1"],input=json.dumps(tx),text=True)
        assert result["status"]=="courtPlan" and result["typeG"] is False,result
        units = result["amountDenominator"]
        payment, = result["creditorPayments"]
        assert payment["assets"][0]["recognized"]==12*units,result
        assert payment["creditorRecognized"]==0 and payment["creditorStockBasis"]==20*units,result
        retained = result["remainingExchange"]
        assert retained["status"]==("taxable" if outsider else "qualified"),result
        by_owner = {row["owner"]:row for row in retained["postings"]}
        expected = {0:(41,18+boot_cash if outsider else boot_cash),
                    1:(42,6 if outsider else 0),3:(43,4 if outsider else 0)}
        for owner,(lot_id,gain) in expected.items():
            row = by_owner[owner]
            lot, = row["assetResults" if outsider else "lots"]
            assert (lot["lot"],lot["recognized"])==(lot_id,gain*units),result
            trace = row["section351Trace"]
            register = {h["owner"]:h["shares"] for h in trace["control"]["holdings"]}
            assert register==({0:60,1:10,2:20,3:10,9:1} if outsider else {0:60,1:10,2:20,3:10}),result
            assert set(trace["control"]["countedOwners"])=={0,1,3},result
        event, = by_owner[0]["outgoingFounderTransfers"]
        assert event["payerBasis"]==(10 if outsider else 7)*units,result
        assert event["payerRealizedGain"]==(3 if purpose=="debtPayment" and not outsider else 0)*units,result
        assert event["grossGift"]==(10 if purpose=="gift" else 0)*units,result
        if purpose=="debtPayment":
            assert event["creditorRealizedGain"]==3*units,result
        if not outsider and boot_cash and purpose=="gift" and not reverse:
            reporting = dict(acquirer=dict(name="Issuer",ownReturn=9),
                transferors=[dict(owner=o,taxpayer=dict(name=str(o),ownReturn=o)) for o in (0,1,3)],
                classes=[dict(stockClass=0,venue="neither",valuePerShare=1)],
                completeAttachmentsOn=[],rulings=[],grandfatheredAgreement=False)
            filed = run(dict(tx,reporting=reporting))
            corporation = filed["reporting"]["corporationStatement"]["property"]
            assert corporation["recognized"]==dict(marketValue=80,adjustedBasis=42),filed
            assert corporation["other"]==dict(marketValue=20,adjustedBasis=10),filed
            # At-cost in-kind award price: the original court remainder is
            # reportable even though the independent price exchange is unresolved.
            family = dict(owned=70,outstanding=100)
            ownership = dict(votesBefore=family,votesAfter=family,commonBefore=family,
                             commonAfter=family,ownsAnyStockAfter=True,
                             disqualifyingSeries=False,otherExchangeGround=False)
            award = dict(validElection=True,
                         priceProperties=[dict(asset=17,marketValue=5,employeeBasis=5)],
                         payerCashFacts=dict(ownership=ownership,availableEP=5))
            compensation = dict(later,purpose="compensation",
                                serviceFacts=dict(serviceRecipient="issuer",expense="ordinaryCurrent",
                                                  restrictedIssuerAward=award))
            annual = dict(debtor=0,electedBasisFirst=0,eligibleDepreciableBasis=0,
                          attributes=[],additionalDischarges=[])
            for extra in ({},dict(courtTaxYears=[annual])):
                case = dict(tx,founderTransfers=[compensation],**extra)
                with_filing = dict(case,reporting=reporting)
                awarded = run(with_filing)
                assert {key: value for key, value in awarded.items() if key != "reporting"} == run(case), awarded
                v1 = cli_json([executable, "--v1"], input=json.dumps(with_filing), text=True)
                assert v1["reporting"] == awarded["reporting"], v1["reporting"]
                assert awarded["status"]=="courtPlan",awarded
                payer = next(p for p in awarded["remainingExchange"]["postings"] if p["owner"]==0)
                service, = payer["founderServices"]
                review = service["restrictedAward"]["priceHoldingPeriodReview"]
                assert review["code"]=="awardPriceExchangeEvidence",awarded
                filing = awarded["reporting"]
                assert filing["awardPropertyReview"]==review,awarded
                assert filing["corporationStatement"]==filed["reporting"]["corporationStatement"],awarded
                if extra:
                    assert "attributeReductions" in awarded,awarded
            creditor_short = [dict(h,shares=19) if h["owner"]==2 else h for h in holders]
            assert run(dict(tx,holdings=creditor_short))["code"]=="courtFinalOwner"
            if_creditor_is_founder = dict(later,recipient=2)
            assert run(dict(tx,founderTransfers=[if_creditor_is_founder]))["code"]=="partialBankruptcy"
            unknown_later = dict(later,purpose="unresolved")
            partial = run(dict(tx,founderTransfers=[unknown_later]))
            assert partial["status"]=="courtPlan",partial
            assert partial["creditorPayments"]==result["creditorPayments"],partial
            pending_issuance = partial["remainingExchange"]
            assert pending_issuance["status"]=="qualifiedPendingCharacterization",partial
            assert {p["owner"]:p["exchangeGain"]["total"] for p in
                    pending_issuance["formationPostings"]}=={0:20,1:0,3:0},partial
            wrong_source = dict(later,sourceTransfer=0)
            pending = run(dict(tx,founderTransfers=[wrong_source]))
            assert pending["kind"]=="invalid" and pending["code"]=="founderSourceBlock",pending
            conflicting_issue_price = [
                dict(p, stockValue=11, issuedClasses=[issue(10, 11)])
                if p["id"] == 1 else p for p in tx["parties"]
            ]
            assert run(dict(tx, parties=conflicting_issue_price))["code"]=="courtClassPrice"
            relayed = dict(later, payer=1, recipient=3, shares=5, sourceTransfer=0)
            relay_holdings = [
                dict(h, shares=h["shares"] + ({1:-5,3:5}.get(h["owner"],0))) for h in holders
            ]
            assert run(dict(tx, holdings=relay_holdings, founderTransfers=[later, relayed]))["status"]=="courtPlan"
            future_source = dict(later, sourceTransfer=1)
            invalid = run(dict(tx, holdings=relay_holdings, founderTransfers=[future_source, relayed]))
            assert invalid["kind"]=="invalid" and invalid["code"]=="founderSourceBlock",invalid
            assert run(dict(tx,reorganizationPlan=True))["code"]=="partialBankruptcy"

    for shares in (79, 80):
        contribution = dict(party, cash=0, stockValue=100, issuedClasses=[issue(20, 100)])
        transaction = dict(example, parties=[contribution],
                           holdings=[holding(0, shares), holding(9, 100 - shares)])

        # The merger agreement vests all of T's property in S and terminates
        # T's existence. P already holds all S voting stock. T receives only
        # P voting shares, distributed to its shareholder 9, and no S interest.
        # The independently negotiated P subscription closes a month later.
        merger = dict(target=11, survivor=12, parent=13, date=20250530,
                      domesticParties=True, targetGrossAssetValue=140,
                      targetLots=[dict(machine, id=10, value=140, basis=100)],
                      parentHoldingsInSurvivor=[holding(13, 100)], parentSharesIssued=20,
                      parentVotesPerShare=1, parentStockValue=140, statutorySuccession=True,
                      hypotheticalParentMerger=True, independentlyNegotiated=True)
        merger_transaction = dict(transaction, forwardTriangularMerger=merger)
        result = run(merger_transaction)
        assert result["status"] == "forwardTriangularMerger", result
        assert result["route"] == "§368(a)(1)(A), (a)(2)(D)" and result["targetExchangeGain"] == 0
        assert [result[key] for key in ("target", "survivor", "parent", "lots")] == [11, 12, 13, [10]]
        assert result["directSection351Exchange"] is False
        expected = 0 if shares == 80 else 60
        amounts(result["companion"], expected, amount_denominator=result["amountDenominator"])
        # A missing merger-specific finding leaves C's classification intact.
        pending = run(dict(merger_transaction,
                           forwardTriangularMerger=dict(merger, statutorySuccession=None)))
        assert pending["route"]["code"] == "triangularMergerRequirements"
        assert pending["targetExchangeGain"] is None
        assert pending["companion"] == result["companion"]
        lacking_control = run(dict(merger_transaction, forwardTriangularMerger=dict(
            merger, parentHoldingsInSurvivor=[holding(13, 79), holding(14, 21)])))
        assert lacking_control["route"]["code"] == "triangularMergerRouteUnavailable"
        assert lacking_control["companion"] == result["companion"]
        for terms in (dict(statutorySuccession=False), dict(hypotheticalParentMerger=False),
                      dict(domesticParties=False)):
            failed = run(dict(merger_transaction, forwardTriangularMerger=merger | terms))
            assert failed["route"]["code"] == "triangularMergerRouteUnavailable"
            assert failed["directSection351Exchange"] is False and failed["targetExchangeGain"] is None
            assert failed["companion"] == result["companion"]
        incomplete_inventory = run(dict(merger_transaction, forwardTriangularMerger=dict(
            merger, targetGrossAssetValue=200)))
        assert incomplete_inventory["route"]["code"] == "triangularMergerRequirements"
        assert incomplete_inventory["companion"] == result["companion"]
        for finding in (None, False, True):
            partial = run(dict(merger_transaction, forwardTriangularMerger=dict(
                merger, targetGrossAssetValue=141, substantiallyAllTargetProperties=finding)))
            assert partial["directSection351Exchange"] is False and partial["companion"] == result["companion"], partial
            if finding is True:
                assert partial["route"] == result["route"] and partial["targetExchangeGain"] == 0, partial
            else:
                assert partial["route"]["code"] == ("triangularMergerRequirements" if finding is None else
                                                    "triangularMergerRouteUnavailable"), partial
        for terms in (dict(substantiallyAllTargetProperties=False),
                      dict(substantiallyAllTargetProperties=True, targetGrossAssetValue=141, statutorySuccession=False)):
            excluded = run(dict(merger_transaction, forwardTriangularMerger=merger | terms))
            assert excluded["route"]["code"] == "triangularMergerRouteUnavailable", excluded
            assert excluded["companion"] == result["companion"], excluded
        overallocated = run(dict(merger_transaction, forwardTriangularMerger=dict(
            merger, targetGrossAssetValue=139, substantiallyAllTargetProperties=True)))
        assert overallocated["code"] == "triangularMergerTrace", overallocated
        if shares == 80:
            # Exact stock basis allocation exercises rescaling of both the
            # parent-price register and T's gross assets on a retry.
            two_classes = dict(contribution, issuedClasses=[
                issue(20, 51), dict(stockClass=1, shares=20, value=49)])
            classified = run(dict(merger_transaction, parties=[two_classes],
                                  holdings=transaction["holdings"] + [
                                      dict(holding(0, 80), stockClass=1, votesPerShare=0),
                                      dict(holding(9, 20), stockClass=1, votesPerShare=0)]))
            units = classified["amountDenominator"]
            assert units > 1 and classified["targetExchangeGain"] == 0, classified
            amounts(classified["companion"], 0, amount_denominator=units)
            stock_classes = classified["companion"]["postings"][0]["stockClasses"]
            assert [row["basis"] * 5 for row in stock_classes] == [102 * units, 98 * units]
        assert run(dict(merger_transaction, forwardTriangularMerger=dict(
            merger, independentlyNegotiated=None)))["code"] == "triangularExchangeIntegration"
        assert run(dict(merger_transaction, forwardTriangularMerger=dict(
            merger, parentVotesPerShare=0)))["code"] == "triangularMergerTrace"

        # The patent and its foreign recipient are distinct from the domestic
        # parcel and its issuer. A basis change abroad cannot affect C.
        foreign = dict(owner=5, recipient=20, domesticIssuer=13,
                       lot=dict(machine, id=30, basis=12, value=90))
        transaction["foreignAssetTransfer"] = foreign
        result = run(transaction)
        assert result["foreignTransfer"] == dict(
            status="outsideDomesticScope", authority="§367", owner=5, recipient=20, lot=30), result
        amounts(result["companion"], expected, amount_denominator=result["amountDenominator"])
        changed = deepcopy(transaction)
        changed["foreignAssetTransfer"]["lot"]["basis"] = 89
        assert run(changed) == result
        changed["foreignAssetTransfer"]["recipient"] = 13
        assert run(changed)["code"] == "foreignRecipientTrace"
        filing = dict(acquirer=dict(name="P", ownReturn=13),
                      transferors=[dict(owner=0, taxpayer=dict(name="C", ownReturn=7))],
                      classes=[dict(stockClass=0, valuePerShare=5, venue="neither")],
                      rulings=[], completeAttachmentsOn=[], grandfatheredAgreement=False)
        with_filing = run(dict(transaction, reporting=filing))
        report = with_filing.pop("reporting")
        assert with_filing == result
        assert (report["corporationStatement"] is not None) == (shares == 80)
        if shares == 80:
            missing_return = deepcopy(filing)
            missing_return["transferors"][0]["taxpayer"]["ownReturn"] = None
            with_missing_report = run(dict(transaction, reporting=missing_return))
            assert with_missing_report.pop("reporting")["code"] == "reportIdentity"
            assert with_missing_report == result

        # Evidence records a distinct potential domestic stock-for-property
        # issue, including the domestic parcel and one domestic share. Resolve
        # both admissible completions on the same domestic cap table.
        foreign["domesticCandidateLot"] = 31
        candidate = dict(party, id=5, cash=0, stockValue=5, issuedClasses=[issue(1, 5)],
                         lots=[dict(machine, id=31, value=5, basis=0)])
        transaction["holdings"] = [holding(0, shares), holding(5, 1), holding(9, 99 - shares)]
        transaction["parties"].append(candidate)
        for reverse in (False, True):
            result = run(dict(transaction, holdings=transaction["holdings"][::-1] if reverse else transaction["holdings"],
                              parties=transaction["parties"][::-1] if reverse else transaction["parties"]))
            assert result["foreignTransfer"]["status"] == "outsideDomesticScope", result
            amounts(result["ifNoDomesticPropertyExchange"], expected,
                    amount_denominator=result["amountDenominator"])
            amounts(result["ifDomesticPropertyExchange"], 0,
                    amount_denominator=result["amountDenominator"])
        filing["transferors"].append(dict(owner=5, taxpayer=dict(name="Founder", ownReturn=8)))
        missing_return = deepcopy(filing)
        missing_return["transferors"][0]["taxpayer"]["ownReturn"] = None
        for filing_record in (filing, missing_return):
            with_filing = run(dict(transaction, reporting=filing_record))
            partial = with_filing.pop("reporting")
            if shares == 80 and filing_record is filing:
                assert partial["actualReview"]["code"] == "foreignContributorFiling", partial
                assert partial["transferorStatements"] == report["transferorStatements"], partial
                assert partial["corporationStatement"] is None, partial
                assert not partial["corporationExceptionReturns"], partial
            else:
                code = "reportIdentity" if shares == 80 else "foreignContributorFiling"
                assert partial["code"] == code, partial
            assert with_filing == run(transaction)

    # The disputed domestic contributor supplies the decisive vote without
    # becoming a party to a separate unresolved founder award.
    father = dict(party,id=0,cash=0,stockValue=1800,issuedClasses=[issue(18,1800)],
                  lots=[dict(machine,id=40,value=7800,basis=4000)])
    son = dict(party,id=1,cash=0,stockValue=6100,issuedClasses=[issue(61,6100)],
               lots=[dict(machine,id=41,value=100,basis=75)])
    candidate = dict(party,id=5,cash=0,stockValue=100,issuedClasses=[issue(1,100)],
                     lots=[dict(machine,id=31,value=100,basis=0)])
    award = dict(payer=0,recipient=1,shares=60,purpose="compensation",
                 serviceFacts=dict(serviceRecipient="issuer",expense="ordinaryCurrent",
                     restrictedIssuerAward=dict(validElection=True,
                         priceProperties=[dict(asset=17,marketValue=1000,employeeBasis=300)])))
    foreign = dict(owner=5,recipient=20,domesticIssuer=13,domesticCandidateLot=31,
                   lot=dict(machine,id=30,value=90,basis=12))
    cap = [holding(0,18),holding(1,61),holding(5,1),holding(9,20)]
    for people in ([father,son,candidate],[candidate,son,father]):
        out = run(dict(example,parties=people,holdings=cap,founderTransfers=[award],foreignAssetTransfer=foreign))
        assert out["status"] == "foreignAssetTransfer", out
        for key, expected_gains in (("ifNoDomesticPropertyExchange", {0:3800,1:25}),
                                    ("ifDomesticPropertyExchange", {0:0,1:0})):
            pending = out[key]
            assert pending["status"] == "pendingIndependentAward" and pending["asset"] == 17, pending
            assert (pending["payer"],pending["owner"]) == (0,1), pending
            assert pending["awardReview"]["code"] == "awardPriceExchangeEvidence", pending
            issuance = pending["originalFormation"]
            rows = "lots" if key == "ifDomesticPropertyExchange" else "assetResults"
            units = out["amountDenominator"]
            assert {p["owner"]:sum(l["recognized"] for l in p[rows]) for p in issuance["postings"]} == {
                owner: gain * units for owner, gain in expected_gains.items()}, issuance

    # The domestic gain on aggregate liability relief is fixed before the
    # parcel allocation. Each conditional domestic result keeps only the
    # machine contributor's postings, even when the candidate triggers scaling.
    for shares, traced, reverse, scaled in product((79,80),(False,True),(False,True),(False,True)):
        money = dict(machine,id=40,value=40,basis=40,exposure="money")
        equipment = dict(machine,id=41,value=160,basis=0)
        contributor = dict(party,stockValue=120,cash=0,debt=80,lots=[money,equipment],
                           debtAllocation=[[40,0],[41,80]] if traced else [])
        foreign = dict(owner=5,recipient=20,domesticIssuer=13,domesticCandidateLot=31,
                       lot=dict(machine,id=30,value=90,basis=12))
        candidate = dict(party,id=5,stockValue=5,cash=0,
                         lots=[dict(machine,id=31,value=5,basis=2)],
                         issuedClasses=[issue(1,1),dict(issue(1,4),stockClass=1)] if scaled else [issue(1,5)])
        cap = [holding(0,shares),holding(5,1),holding(9,99-shares-int(scaled))]
        if scaled:
            cap.append(dict(holding(5,1),stockClass=1))
        people = [contributor,candidate]
        result = run(dict(example,parties=people[::-1] if reverse else people,holdings=cap,
                          foreignAssetTransfer=foreign))
        assert result["status"] == "foreignAssetTransfer",result
        assert result["foreignTransfer"] == dict(status="outsideDomesticScope",authority="§367",
                                                  owner=5,recipient=20,lot=30),result
        units = result["amountDenominator"]
        assert units == (5 if scaled else 1),result
        lower = result["ifNoDomesticPropertyExchange"]
        upper = result["ifDomesticPropertyExchange"]
        for completed in ([upper,lower] if shares == 80 else [upper]):
            assert completed["status"] == "qualifiedGainPending", completed
            posting, = completed["pendingPostings"]
            assert posting["settlementReview"]["code"] == "domesticExcessLiabilityBasis", posting
            assert posting["aggregateStockBasis"] == 0, posting
            assert posting["section357cByLot"] == [[40, 0], [41, 40 * units]], posting
            assert posting["corporateBasisRanges"] == [
                dict(lot=40, lower=40 * units, upper=40 * units),
                dict(lot=41, lower=0, upper=40 * units),
            ], posting
            assert completed["companion"]["postings"] == [], completed
            assert posting["owner"]==0 and posting["exchangeGain"]["section357c"]==40*units,posting
            assert posting["exchangeGain"]["total"]==40*units,posting
        if shares == 79:
            assert lower["status"]=="taxable",lower
            posting, = lower["postings"]
            assert posting["owner"]==0,posting
            assert sum(r["recognized"] for r in posting["assetResults"])==160*units,posting

    # A zero-FMV contingent right on the candidate's domestic parcel leaves
    # its own later settlement open. Keep the candidate in control, but do
    # not publish its pending tax posting as part of the domestic companion.
    candidate_right = dict(lot=31,rightValue=0,qualifyingDebt=0,sellingCosts=0,recapture=0,
                           years=[],terms=dict(maximum=dict(grossPrice=100)),ended=False)
    candidate = dict(party,id=5,stockValue=5,cash=0,earnouts=[candidate_right],
                     lots=[dict(machine,id=31,value=5,basis=0)],issuedClasses=[issue(1,5)])
    cap = [holding(0,79),holding(5,1),holding(9,20)]
    source = dict(example,parties=[dict(party,stockValue=100,cash=0),candidate],holdings=cap)
    full = run(source)
    assert full["status"]=="qualifiedGainPending",full
    posting, = full["pendingPostings"]
    assert posting["owner"]==5,posting
    combined = cli_json([executable,"--v1"],input=json.dumps(dict(source,foreignAssetTransfer=foreign)),text=True)
    assert combined["ifNoDomesticPropertyExchange"]["postings"][0]["assetResults"][0]["recognized"]==60
    admitted = combined["ifDomesticPropertyExchange"]
    assert admitted["status"]=="qualified" and "pendingPostings" not in admitted,admitted
    actual, = admitted["postings"]
    assert actual["owner"]==0 and actual["exchangeGain"]["total"]==0,actual
    assert actual["section351Trace"]["control"]["countedOwners"]==[0,5],actual

    # The disputed domestic vote also changes the result for an owner with
    # a positive parcel, noncash boot and two separately allotted zero-FMV rights.
    lots = [dict(machine,id=i,value=v,basis=b) for i,v,b in ((41,100,40),(42,0,50),(43,0,20))]
    rights = [dict(lot=i,title={"exchangedForStock":dict(stockClass=1,shares=1)}) for i in (42,43)]
    owner = dict(party,lots=lots,stockValue=80,cash=0,otherBoot=20,zeroValueFacts=rights,
                 distributedAssets=[dict(lot=44,value=20,basis=15)],allowableLossLots=[42,43],
                 issuedClasses=[dict(issue(1,80),stockClass=3)])
    candidate = dict(party,id=5,lots=[dict(machine,id=45,value=5,basis=2)],cash=0,stockValue=5,
                     issuedClasses=[issue(1,5)])
    cap = [holding(0,77),dict(holding(0,2),stockClass=1),holding(5,1),holding(9,20),
           dict(holding(0,1),stockClass=3,votesPerShare=0)]
    foreign = dict(owner=5,recipient=20,domesticIssuer=13,domesticCandidateLot=45,
                   lot=dict(machine,id=46,value=90,basis=12))
    result = run(dict(example,parties=[owner,candidate],holdings=cap,foreignAssetTransfer=foreign))
    assert result["amountDenominator"] == 7, result
    admitted, = result["ifDomesticPropertyExchange"]["postings"]
    excluded, = result["ifNoDomesticPropertyExchange"]["postings"]
    assert admitted["owner"] == excluded["owner"] == 0, result
    assert admitted["aggregateStockBasis"] == 770 and admitted["corporateBootGain"] == 35, admitted
    assert [(r["lot"],r["recognized"]) for r in admitted["lots"]] == [(41,140),(42,0),(43,0)], admitted
    assert [(r["lot"],r["recognized"]) for r in excluded["assetResults"]] == [(41,420),(42,-350),(43,-140)], excluded

    # Independently priced domestic equipment remains a §1001 sale in
    # either result for the separate stock issue, whose control is disputed.
    separate = dict(party,stockValue=100,cash=40,issuedClasses=[issue(20,100)],
        lots=[dict(machine,id=0,value=100,basis=40),
              dict(machine,id=1,value=40,basis=10,exposure={"operating":{"identity":1}})],
        operatingPurchaseDebt=dict(recourseAssumed=0,nonrecourseSubjectTo=0,purchasedLots=[1]))
    small = dict(party,id=5,stockValue=5,cash=0,issuedClasses=[issue(1,5)],
                 lots=[dict(machine,id=31,value=5,basis=2)])
    outbound = dict(owner=5,recipient=20,domesticIssuer=13,domesticCandidateLot=31,
                    lot=dict(machine,id=30,value=90,basis=12))
    for shares, reverse, ip_basis in product((79,80),(False,True),(12,89)):
        people = [separate,small]
        register = [holding(0,shares),holding(5,1),holding(9,99-shares)]
        if reverse:
            people.reverse()
            register.reverse()
        record = dict(outbound,lot=dict(outbound["lot"],basis=ip_basis))
        transaction = dict(example,parties=people,holdings=register,foreignAssetTransfer=record)
        assessed = cli_json([executable,"--v1"],input=json.dumps(transaction),text=True)
        assert assessed["status"] == "foreignAssetTransfer", assessed
        assert assessed["foreignTransfer"]["status"] == "outsideDomesticScope", assessed
        units = assessed["amountDenominator"]
        for outcome, recognized, counted in (
                (assessed["ifNoDomesticPropertyExchange"],60 if shares == 79 else 0,{0}),
                (assessed["ifDomesticPropertyExchange"],0,{0,5})):
            assert outcome["status"] == "operatingAssetPurchase", outcome
            sale, = outcome["purchases"]
            assert sale["owner"] == 0 and sale["assetResults"] == [
                dict(lot=1,recognized=30*units,corporateBasis=40*units)], sale
            issuance = outcome["companion"]
            assert issuance["status"] == ("taxable" if recognized else "qualified"), issuance
            posting, = issuance["postings"]
            assert posting["owner"] == 0, posting
            control = posting["section351Trace"]["control"]
            assert set(control["countedOwners"]) == counted and control["holdings"] == register, control
            lot_result, = posting.get("lots",posting.get("assetResults"))
            assert lot_result["lot"] == 0 and lot_result["recognized"] == recognized*units, posting
            assert lot_result["corporateBasis"] == (100 if recognized else 40)*units, posting

    # An unproved loss on the foreign candidate's domestic lot does not
    # determine its tax. Keep the unrelated seller and both control scenarios.
    loss_candidate = dict(small,lots=[dict(small["lots"][0],basis=8)])
    for companion in (dict(separate,cash=0,lots=separate["lots"][:1],operatingPurchaseDebt=None),
                      separate):
        for shares in (78,79,80):
            register = [holding(0,shares),holding(5,1),holding(9,99-shares)]
            for candidate in (loss_candidate,dict(loss_candidate,allowableLossLots=[31])):
                tx = dict(example,parties=[companion,candidate],holdings=register,foreignAssetTransfer=outbound)
                out = cli_json([executable,"--v1"],input=json.dumps(tx),text=True)
                for key, counted in (("ifNoDomesticPropertyExchange",0),("ifDomesticPropertyExchange",1)):
                    issue_result = out[key]
                    if companion["cash"]:
                        sale, = issue_result["purchases"]
                        assert sale["owner"] == 0 and sale["assetResults"] == [
                            dict(lot=1,recognized=30,corporateBasis=40)], sale
                        issue_result = issue_result["companion"]
                    qualifies = shares+counted >= 80
                    units = out["amountDenominator"]
                    amounts(issue_result,0 if qualifies else 60,amount_denominator=units)
                    posting, = issue_result["postings"]
                    lot_result, = posting["lots" if qualifies else "assetResults"]
                    assert lot_result["corporateBasis"] == (40 if qualifies else 100)*units, posting
            malformed = dict(loss_candidate,lots=[dict(loss_candidate["lots"][0],acquired=20250230)])
            bad = run(dict(tx,parties=[companion,malformed]))
            assert (bad["kind"],bad["code"]) == ("invalid","lotValueOrDate"), bad

    # A malformed share issue still fails validation. Missing title for a
    # separate zero-valued right leaves the independently priced sale known.
    bad_candidate = dict(small,issuedClasses=[issue(2,5)])
    cap = [holding(0,79),holding(5,1),holding(9,20)]
    invalid = run(dict(example,parties=[separate,bad_candidate],holdings=cap,foreignAssetTransfer=outbound))
    assert (invalid["kind"],invalid["code"]) == ("invalid","excessIssuedShares"), invalid
    untraced = dict(separate,
        lots=separate["lots"]+[dict(machine,id=2,value=0,basis=20),dict(machine,id=3,value=0,basis=10)],
        zeroValueFacts=[dict(lot=2,title={"exchangedForStock":dict(stockClass=1,shares=1)})])
    cap.append(dict(holding(0,1),stockClass=1,votesPerShare=0))
    incomplete = run(dict(example,parties=[untraced,small],holdings=cap,foreignAssetTransfer=outbound))
    for branch in ("ifDomesticPropertyExchange","ifNoDomesticPropertyExchange"):
        result = incomplete[branch]
        assert result["status"] == "operatingAssetPurchase", result
        assert result["purchases"][0]["assetResults"][0]["recognized"] == 30, result
        assert (result["companion"]["kind"],result["companion"]["code"]) == ("missing","zeroValueTitle"), result

    for shares, reverse in product((499, 500), (False, True)):
        payment = dict(debtor=0, creditor=2, claimId=1, stockClass=0, shares=20,
                       assets=[dict(lot=0, value=20, basis=8)],
                       claim=dict(adjustedIssuePrice=20, holderBasis=20,
                                  security=False, title11Discharge=True))
        debtor = dict(party, cash=0, stockValue=shares, issuedClasses=[issue(shares, shares)],
                      lots=[dict(machine, value=shares, basis=200)])
        transaction = dict(example, bankruptcyStockForDebt=True, bankruptcyStockUsed=20,
                           parties=[debtor], courtPayments=[payment],
                           holdings=[holding(0, shares - 20), holding(2, 20), holding(3, 100)])
        if reverse:
            transaction["holdings"].reverse()
        result = run(transaction)
        assert result["status"] == "courtPlan" and result["typeG"] is False, result
        credit, = result["creditorPayments"]
        stock_lot, = credit["assets"]
        assert (credit["debtor"], credit["creditor"], credit["stockValue"], credit["shares"]) == (0, 2, 20, 20)
        assert stock_lot["lot"] == 0 and stock_lot["recognized"] == 12, credit
        assert credit["creditorRecognized"] == credit["grossDischarge"] == 0
        expected = 0 if shares == 500 else 287
        amounts(result["remainingExchange"], expected, amount_denominator=result["amountDenominator"])

        # The acquirer note finances a distinct whole $30 parcel. The debtor
        # delivers it with the shares to the creditor under the same court plan.
        separate_note = dict(lot=22, value=30, basis=30)
        extra_parcel = dict(machine, id=21, value=30, basis=10)
        debtor["lots"].append(extra_parcel)
        debtor.update(otherBoot=30, distributedAssets=[separate_note])
        payment["assets"].append(dict(lot=21, value=30, basis=10))
        payment.update(propertyLots=[22], noteAssetSources=[[22, 21]])
        payment["claim"].update(adjustedIssuePrice=50, holderBasis=50)
        if reverse:
            debtor["lots"].reverse()
            payment["assets"].reverse()
        with_note = run(transaction)
        assert with_note["status"] == "courtPlan" and with_note["typeG"] is False, with_note
        credit, = with_note["creditorPayments"]
        assert (credit["stockValue"], credit["shares"], credit["noteAssetSources"]) == (20, 20, [[22, 21]])
        assert {a["lot"]: a["recognized"] for a in credit["assets"]} == {0: 12, 21: 20}
        assert credit["creditorRecognized"] == credit["grossDischarge"] == 0
        assert with_note["remainingExchange"] == result["remainingExchange"], with_note
        payment["noteAssetSources"] = [[22, 0]]
        assert run(transaction)["code"] == "courtNoteSource"
    # The court plan pays creditors out of one parcel. The corporation
    # separately distributes one of its retained shares to its own shareholder.
    for paid, reverse in product((20, 21), (False, True)):
        debtor = dict(party,cash=0,stockValue=100+paid,issuedClasses=[issue(100+paid,100+paid)],
                      lots=[dict(machine,id=0,value=paid,basis=8),dict(machine,id=1,value=100,basis=40)])
        payment = dict(debtor=0,creditor=2,claimId=1,stockClass=0,shares=paid,
                       assets=[dict(lot=0,value=paid,basis=8)],
                       claim=dict(adjustedIssuePrice=paid+10,holderBasis=paid,security=False,title11Discharge=True))
        delivery = dict(corporateTransferor=0,shareholder=3,stockClass=0,shares=1)
        physical = [holding(0,99),holding(2,paid),holding(3,1),holding(4,5)]
        transaction = dict(example,parties=[debtor],bankruptcyStockForDebt=True,bankruptcyStockUsed=paid,
                           courtPayments=[payment],holdings=physical[::-1] if reverse else physical,
                           distributions=[delivery])
        result = run(transaction)
        assert result["status"] == "courtPlan" and result["typeG"] is False, result
        credit, = result["creditorPayments"]
        assert credit["assets"][0]["recognized"] == paid-8 and credit["shares"] == paid
        amounts(result["remainingExchange"],0 if paid == 20 else 60,lot=1)
        post, = result["remainingExchange"]["postings"]
        row, = post["lots" if paid == 20 else "assetResults"]
        assert row["corporateBasis"] == (40 if paid == 20 else 100)
        # One recipient can receive both blocks, but the actual register
        # must contain enough shares to substantiate two distinct deliveries.
        joint = dict(transaction,distributions=[dict(delivery,shareholder=2)],
                     holdings=[holding(0,99),holding(2,paid+1),holding(4,5)])
        amounts(run(joint)["remainingExchange"],0 if paid == 20 else 60,lot=1)
        joint["holdings"][1]["shares"] = paid
        assert run(joint)["code"] == "courtFinalOwner"
        assert run(dict(transaction,distributions=[dict(delivery,shares=101)]))[
            "code"] == "courtRetainedDistribution"

    # The creditor share valuation has denominator 499. Applying the
    # parcel's basis ratio to that fractional value introduces a factor of 7.
    debtor = dict(party,cash=0,stockValue=1000,issuedClasses=[issue(499,1000)],
                  lots=[dict(machine,id=0,value=700,basis=1),dict(machine,id=1,value=300,basis=40)])
    payment = dict(debtor=0,creditor=2,claimId=1,stockClass=0,shares=20,assets=[],proRataLot=0,
                   claim=dict(adjustedIssuePrice=50,holderBasis=50,security=False,title11Discharge=True))
    for reverse in (False,True):
        holdings = [holding(0,479),holding(2,20),holding(3,99)]
        if reverse:
            holdings.reverse()
        result = run(dict(example,parties=[debtor],holdings=holdings,
                          bankruptcyStockForDebt=True,courtPayments=[payment]))
        assert result["status"] == "courtPlan" and result["typeG"] is False, result
        units = result["amountDenominator"]
        assert units == 3493, result
        creditor, = result["creditorPayments"]
        parcel, = creditor["assets"]
        assert (parcel["lot"],Fraction(parcel["value"],units),Fraction(parcel["basis"],units),
                Fraction(parcel["recognized"],units)) == (0,Fraction(20000,499),Fraction(200,3493),
                                                            Fraction(139800,3493)), parcel
        retained = result["remainingExchange"]
        assert retained["status"] == "qualified", retained
        holder, = retained["postings"]
        assert all(row["recognized"] == 0 for row in holder["lots"]), holder
        assert Fraction(holder["aggregateStockBasis"],units) == 41-Fraction(200,3493), holder

    # The creditor's shares stay outstanding in both control registers.
    # A later outsider issuance changes the ordinary test, while the
    # distributing debtor still uses the pre-§355-issuance register.
    ordinary_gains = {}
    for joint, extra, reverse in product((False, True),repeat=3):
        debtor_shares = 500-int(joint)
        debtor_retained = debtor_shares-20
        debtor = dict(party,cash=0,stockValue=debtor_shares,issuedClasses=[issue(debtor_shares,debtor_shares)],
                      lots=[dict(machine,id=0,value=debtor_shares,basis=200)])
        companion = dict(party,id=1,cash=0,stockValue=100,
                         issuedClasses=[dict(issue(1,100),stockClass=1)],
                         lots=[dict(machine,id=1,value=100,basis=40)])
        parties = [debtor,companion] if joint else [debtor]
        participant_shares = [dict(holding(1,1),stockClass=1)] if joint else []
        payment = dict(debtor=0,creditor=2,claimId=1,stockClass=0,shares=20,
                       assets=[dict(lot=0,value=20,basis=8)],
                       claim=dict(adjustedIssuePrice=20,holderBasis=20,
                                  security=False,title11Discharge=True))
        delivery = dict(corporateTransferor=0,shareholder=4,stockClass=0,shares=1)
        special = [holding(0,debtor_retained),holding(2,20),holding(3,100)]+participant_shares
        ordinary = [holding(0,debtor_retained),holding(2,20),holding(3,100+int(extra))]+participant_shares
        physical = [holding(0,debtor_retained-1),holding(2,20),holding(3,100+int(extra)),holding(4,1)]+participant_shares
        if reverse:
            parties.reverse()
            for register in (special,ordinary,physical):
                register.reverse()
        plan = dict(example,parties=parties,holdings=physical,bankruptcyStockForDebt=True,
                    bankruptcyStockUsed=20,courtPayments=[payment],distributions=[delivery],
                    distributor355=0,qualified355ControlTable=special,ordinary355ControlTable=ordinary)
        result = cli_json([executable,"--v1"],input=json.dumps(plan),text=True)
        assert result["status"] == "courtPlan" and result["typeG"] is False, result
        units = result["amountDenominator"]
        credit, = result["creditorPayments"]
        paid, = credit["assets"]
        assert (credit["debtor"],credit["creditor"],credit["shares"],credit["stockValue"]) == (0,2,20,20*units), credit
        assert (paid["lot"],paid["recognized"]) == (0,12*units), paid
        assert credit["creditorRecognized"] == credit["grossDischarge"] == 0, credit
        rem = result["remainingExchange"]
        assert rem["status"] == ("mixed" if joint and extra else "qualified"), rem
        qualified = rem["qualifiedPostings"] if joint and extra else rem["postings"]
        taxable = rem["taxablePostings"] if joint and extra else []
        by_owner = {row["owner"]:row for row in qualified+taxable}
        assert set(by_owner) == ({0,1} if joint else {0}), rem
        retained = by_owner[0]
        asset, = retained["lots"]
        assert (asset["lot"],asset["recognized"],asset["corporateBasis"]) == (0,0,192*units), retained
        assert retained["aggregateStockBasis"] == 192*units, retained
        cap_key = lambda h: (h["owner"],h["stockClass"])
        for owner,row in by_owner.items():
            trace = row["section351Trace"]
            control = trace["control"]
            table = special if owner == 0 else ordinary
            assert control["section351c2"] is (owner == 0), trace
            assert set(control["countedOwners"]) == set(by_owner), trace
            assert sorted(control["holdings"],key=cap_key) == sorted(table,key=cap_key), trace
            assert sum(h["shares"] for h in table if h["owner"] in by_owner) == 480, trace
            assert sum(h["shares"] for h in table) == (601 if owner == 1 and extra else 600), trace
            assert control["passes"] is (owner == 0 or not extra), trace
            assert trace["route"] == ("qualified" if owner == 0 or not extra else "controlFailed"), trace
            assert trace["propertyLots"] == [owner] and trace["cash"] == trace["otherBoot"] == 0, trace
            issued, = trace["issuedPropertyClasses"]
            assert issued == (issue(debtor_retained,debtor_retained*units) if owner == 0 else
                              dict(issue(1,100*units),stockClass=1)), trace
            assert trace["propertyStockValue"] == issued["value"], trace
        if joint:
            row = by_owner[1]
            asset, = row["assetResults" if extra else "lots"]
            assert (asset["lot"],asset["recognized"],asset["corporateBasis"]) == (
                1,60*units if extra else 0,(100 if extra else 40)*units), row
            if not reverse:
                ordinary_gains[extra] = Fraction(asset["recognized"],units)

        # The actual return attaches only the retained §351 property. The
        # creditor's $20 / $8 slice and any taxable founder are excluded.
        filing = dict(acquirer=dict(name="Issuer",ownReturn=9),
                      transferors=[dict(owner=i,taxpayer=dict(name=f"Founder {i}",ownReturn=i+10))
                                   for i in sorted(by_owner)],
                      classes=[dict(stockClass=i,valuePerShare=v,venue="neither")
                               for i,v in ([(0,1),(1,100)] if joint else [(0,1)])],
                      rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
        filed = run(dict(plan,reporting=filing))
        report = filed["reporting"]
        assert report["actualReview"] is None, filed
        corp = report["corporationStatement"]
        raw = report["amountDenominator"]
        assert corp["property"]["other"] == dict(
            marketValue=(debtor_retained+(100 if joint and not extra else 0))*raw,
            adjustedBasis=(192+(40 if joint and not extra else 0))*raw), filed
        assert {s["subject"]["name"] for s in report["transferorStatements"]} == (
            {"Founder 0","Founder 1"} if joint and not extra else {"Founder 0"}), filed

        if extra and not reverse and not joint:
            # Original table-only witness, with physical holdings identical
            # to the ordinary register and no recorded §351(c)(1) deliveries.
            original = cli_json([executable,"--v1"],input=json.dumps(
                dict(plan,holdings=ordinary,distributions=[])),text=True)
            assert original == result, original
            # Of the debtor's 500 shares here, 20 were already owned;
            # 480 are the retained issue and one was physically distributed.
            old_shares = dict(plan,distributions=[],ordinary355ControlTable=None,
                holdings=[holding(0,499),holding(2,20),holding(3,101),holding(4,1)],
                qualified355ControlTable=[holding(0,500),holding(2,20),holding(3,100)])
            restored = cli_json([executable,"--v1"],input=json.dumps(old_shares),text=True)
            assert restored["status"] == "courtPlan" and restored["creditorPayments"] == result["creditorPayments"], restored
            q, = restored["remainingExchange"]["postings"]
            trace = q["section351Trace"]
            assert q["owner"] == 0 and q["lots"][0]["recognized"] == 0, q
            assert q["aggregateStockBasis"] == 192*restored["amountDenominator"], q
            assert trace["issuedPropertyClasses"] == [issue(480,480*restored["amountDenominator"])], trace
            assert trace["control"] == dict(countedOwners=[0],holdings=old_shares["qualified355ControlTable"],
                                            passes=True,section351c2=True), trace
            shifted = [dict(h,shares=h["shares"]+(20 if h["owner"] == 0 else -20 if h["owner"] == 3 else 0))
                       for h in special]
            reassigned = run(dict(plan,holdings=ordinary,distributions=[],qualified355ControlTable=shifted))
            assert reassigned["code"] == "court355ControlView", reassigned
        if joint and extra and not reverse:
            derived = cli_json([executable,"--v1"],input=json.dumps(
                dict(plan,ordinary355ControlTable=None)),text=True)
            assert derived == result, derived
            no_ordinary = dict(plan,ordinary355ControlTable=None,distributions=[])
            # A missing owner identity can be supplied later. Contradictory
            # named registers are invalid evidence for the assessment.
            for updates, code, kind in (
                (dict(distributor355=None), "distributorIdentity", "missing"),
                (dict(distributor355=713), "unknownDistributor", "invalid"),
                (dict(qualified355ControlTable=None,distributions=[delivery]), "unmatchedDistributor", "invalid"),
                (dict(ordinary355ControlTable=ordinary+[ordinary[0]]), "invalidOrdinaryTable", "invalid"),
            ):
                incomplete = run(dict(no_ordinary,**updates))
                row = incomplete.get("remainingExchange",incomplete)
                assert (row["code"],row["kind"]) == (code,kind), row
            # An unresolved loss on the companion's equipment belongs to that
            # parcel. A retains the same exchange result and creditor payment.
            for known_table, allowed, reorder in product((False,True),repeat=3):
                loss_case = deepcopy(plan if known_table else no_ordinary)
                other = next(p for p in loss_case["parties"] if p["id"] == 1)
                other["lots"][0]["basis"] = 110
                other["allowableLossLots"] = [1] if allowed else []
                if reorder:
                    loss_case["parties"].reverse()
                    loss_case["holdings"].reverse()
                outcome = cli_json([executable,"--v1"],input=json.dumps(loss_case),text=True)
                assert outcome["creditorPayments"] == result["creditorPayments"], outcome
                rest = outcome["remainingExchange"]
                if known_table:
                    assert rest["status"] == "mixed", rest
                    fixed, = rest["qualifiedPostings"]
                    seller, = rest["taxablePostings"]
                else:
                    assert rest["status"] == "pendingOrdinary355Control", rest
                    fixed, = rest["distributorPosting"]["postings"]
                    seller, = rest["ifOrdinaryFails"]["postings"]
                    qualifying, = rest["ifOrdinaryPasses"]["postings"]
                    assert qualifying["owner"] == 1 and qualifying["exchangeGain"]["total"] == 0, qualifying
                assert fixed["owner"] == 0 and fixed["aggregateStockBasis"] == 192, fixed
                assert fixed["exchangeGain"]["total"] == 0 and seller["owner"] == 1, rest
                if allowed:
                    assert seller["assetResults"] == [dict(lot=1,recognized=-10,corporateBasis=100)], seller
                    assert not seller.get("assetLossReviews"), seller
                else:
                    assert seller["assetResults"] == [], seller
                    loss, = seller["assetLossReviews"]
                    assert (loss["lot"],loss["realized"],loss["corporateBasis"],loss["review"]["code"]) == (
                        1,-10,100,"allowableLoss"), loss
                if not allowed and not reorder:
                    with_filing = cli_json([executable,"--v1"],input=json.dumps(
                        dict(loss_case,reporting=filing)),text=True)
                    report = with_filing.pop("reporting")
                    assert with_filing == outcome, with_filing
                    statement, = report["transferorStatements"]
                    assert statement["subject"]["name"] == "Founder 0", statement
                    assert (report["corporationStatement"] is None) is (not known_table), report
            for pro_rata, reorder in product((False,True),repeat=2):
                pending_plan = deepcopy(no_ordinary)
                if pro_rata:
                    pending_plan["courtPayments"][0].update(assets=[],proRataLot=0)
                if reorder:
                    for field in ("parties","holdings","qualified355ControlTable"):
                        pending_plan[field].reverse()
                pending = cli_json([executable,"--v1"],input=json.dumps(pending_plan),text=True)
                assert pending["status"] == "courtPlan" and pending["typeG"] is False, pending
                scale = pending["amountDenominator"]
                assert (scale % 499 == 0) if pro_rata else (scale == 1), pending
                creditor, = pending["creditorPayments"]
                paid, = creditor["assets"]
                cut_basis = Fraction(20*200,499) if pro_rata else Fraction(8)
                assert paid["lot"] == 0 and Fraction(paid["recognized"],scale) == 20-cut_basis, creditor
                assert (creditor["creditor"],creditor["shares"]) == (2,20), creditor
                assert creditor["creditorRecognized"] == creditor["grossDischarge"] == 0, creditor
                rest = pending["remainingExchange"]
                assert rest["status"] == "pendingOrdinary355Control", rest
                assert (rest["distributor"],rest["ordinaryOwners"]) == (0,[1]), rest
                assert (rest["review"]["kind"],rest["review"]["code"]) == ("missing","ordinaryControlView"), rest
                fixed = rest["distributorPosting"]
                assert fixed["status"] == "qualified", fixed
                distributor, = fixed["postings"]
                assert distributor["owner"] == 0 and Fraction(distributor["aggregateStockBasis"],scale) == 200-cut_basis, distributor
                asset, = distributor["lots"]
                assert asset["lot"] == 0 and asset["recognized"] == 0, asset
                assert Fraction(asset["corporateBasis"],scale) == 200-cut_basis, asset
                trace = distributor["section351Trace"]
                assert trace["route"] == "qualified" and trace["propertyLots"] == [0], trace
                assert Fraction(trace["propertyStockValue"],scale) == debtor_retained, trace
                view = trace["control"]
                assert view["passes"] and view["section351c2"] and set(view["countedOwners"]) == {0,1}, view
                assert sorted(view["holdings"],key=cap_key) == sorted(special,key=cap_key), view
                for key,status,gain,basis in (("ifOrdinaryFails","taxable",60,100),
                                               ("ifOrdinaryPasses","qualified",0,40)):
                    conditional = rest[key]
                    assert conditional["status"] == status, conditional
                    other, = conditional["postings"]
                    assert other["owner"] == 1 and "section351Trace" not in other, other
                    row, = other["assetResults" if status == "taxable" else "lots"]
                    assert (row["lot"],Fraction(row["recognized"],scale),
                            Fraction(row["corporateBasis"],scale)) == (1,gain,basis), row
                if pro_rata and not reorder:
                    # Confirm the two conditional amounts against completed
                    # ordinary registers with the same fractional court cut.
                    passing = [dict(h,shares=h["shares"]+(1 if h["owner"] == 0 else -1 if h["owner"] == 3 else 0))
                               for h in ordinary]
                    for table,expected in ((ordinary,60),(passing,0)):
                        completed = run(dict(pending_plan,ordinary355ControlTable=table))
                        completion = completed["remainingExchange"]
                        rows = completion["taxablePostings"] if expected else completion["postings"]
                        other, = [row for row in rows if row["owner"] == 1]
                        asset, = other["assetResults" if expected else "lots"]
                        denominator = completed["amountDenominator"]
                        assert Fraction(asset["recognized"],denominator) == expected, completed
                        credit, = completed["creditorPayments"]
                        assert Fraction(credit["assets"][0]["recognized"],denominator) == 20-cut_basis, credit
                if not reorder:
                    filed = cli_json([executable,"--v1"],input=json.dumps(
                        dict(pending_plan,reporting=filing)),text=True)
                    report = filed.pop("reporting")
                    assert filed == pending, filed
                    assert report["actualReview"]["code"] == "ordinaryControlView", report
                    assert report["corporationStatement"] is None, report
                    statement, = report["transferorStatements"]
                    assert statement["subject"]["name"] == "Founder 0", statement
                    raw = report["amountDenominator"]
                    reported = statement["property"]["other"]
                    assert (Fraction(reported["marketValue"],raw),Fraction(reported["adjustedBasis"],raw)) == (
                        debtor_retained,200-cut_basis), statement
            # The fixed retained issues carry 480 votes in any admissible
            # 598-share ordinary register, even though physical ownership
            # after deliveries shows only 471 votes for the group.
            guaranteed_special = [dict(h,shares=98) if h["owner"] == 3 else h for h in special]
            guaranteed_physical = [
                dict(h,shares=debtor_retained-9) if h["owner"] == 0 else
                dict(h,shares=98) if h["owner"] == 3 else
                dict(h,shares=9) if h["owner"] == 4 else h for h in physical]
            for reorder in (False,True):
                guaranteed = dict(no_ordinary,parties=parties[::-1] if reorder else parties,
                    holdings=guaranteed_physical[::-1] if reorder else guaranteed_physical,
                    qualified355ControlTable=guaranteed_special[::-1] if reorder else guaranteed_special)
                bound = cli_json([executable,"--v1"],input=json.dumps(guaranteed),text=True)
                assert bound["status"] == "courtPlan", bound
                assert bound["creditorPayments"] == result["creditorPayments"], bound
                remainder = bound["remainingExchange"]
                assert remainder["status"] == "qualified", remainder
                posts = {row["owner"]:row for row in remainder["postings"]}
                assert set(posts) == {0,1}, remainder
                assert "section351Trace" not in posts[1] and posts[1]["lots"][0]["recognized"] == 0, posts[1]
                fixed_view = posts[0]["section351Trace"]["control"]
                assert fixed_view["passes"] and fixed_view["section351c2"], fixed_view
                assert sorted(fixed_view["holdings"],key=cap_key) == sorted(guaranteed_special,key=cap_key), fixed_view
            # Without a separate nondebtor issue register the physical
            # class holds 79/100 group shares, but the special view holds
            # 79/98. A supplied ordinary register can resolve to either side.
            nonvoting = lambda owner, shares: dict(holding(owner,shares),stockClass=1,votesPerShare=0)
            special_nonvoting = [holding(0,479),holding(2,20),holding(3,99),nonvoting(1,79),nonvoting(3,19)]
            omitted_issue = dict(no_ordinary,parties=[debtor,dict(companion,issuedClasses=[])],
                holdings=[holding(0,478),holding(2,20),holding(3,99),holding(4,1),nonvoting(1,79),nonvoting(3,21)],
                qualified355ControlTable=special_nonvoting)
            unresolved = cli_json([executable,"--v1"],input=json.dumps(omitted_issue),text=True)
            assert unresolved["status"] == "courtPlan", unresolved
            assert unresolved["creditorPayments"] == result["creditorPayments"], unresolved
            rest = unresolved["remainingExchange"]
            assert rest["status"] == "pendingOrdinary355Control" and rest["ordinaryOwners"] == [1], rest
            assert rest["review"]["code"] == "ordinaryControlView", rest
            fixed, = rest["distributorPosting"]["postings"]
            assert fixed["owner"] == 0 and fixed["lots"][0]["recognized"] == 0, fixed
            assert fixed["section351Trace"]["control"] == dict(
                countedOwners=[0,1],holdings=special_nonvoting,passes=True,section351c2=True), fixed
            for mode in ("ifOrdinaryFails","ifOrdinaryPasses"):
                outcome = rest[mode]
                row, = outcome["postings"]
                fails = mode == "ifOrdinaryFails"
                parcel, = row["assetResults" if fails else "lots"]
                assert row["owner"] == 1 and "section351Trace" not in row, row
                assert parcel["recognized"] == (60 if fails else 0)*unresolved["amountDenominator"], parcel
            for group_shares in (79,80):
                ordinary_nonvoting = special_nonvoting[:3]+[nonvoting(1,group_shares),nonvoting(3,100-group_shares)]
                completed = cli_json([executable,"--v1"],input=json.dumps(
                    dict(omitted_issue,ordinary355ControlTable=ordinary_nonvoting)),text=True)
                assert completed["status"] == "courtPlan", completed
                assert completed["creditorPayments"] == result["creditorPayments"], completed
                remainder = completed["remainingExchange"]
                enough = group_shares == 80
                assert remainder["status"] == ("qualified" if enough else "mixed"), remainder
                if enough:
                    distributor, other = remainder["postings"]
                else:
                    distributor, = remainder["qualifiedPostings"]
                    other, = remainder["taxablePostings"]
                assert distributor == fixed and other["owner"] == 1, remainder
                assert other["section351Trace"]["control"] == dict(
                    countedOwners=[0,1],holdings=ordinary_nonvoting,passes=enough,section351c2=False), other
                parcel, = other["lots" if enough else "assetResults"]
                assert parcel["recognized"] == (0 if enough else 60)*completed["amountDenominator"], parcel
            adjudicated = cli_json([executable,"--v1"],input=json.dumps(dict(plan,distributions=[])),text=True)
            assert adjudicated == result, adjudicated
            wrong_delivery = dict(delivery,corporateTransferor=1,stockClass=1)
            wrong_physical = [dict(h,owner=4) if h["owner"] == 1 else h for h in ordinary]
            absent_delivery = run(dict(plan,holdings=wrong_physical,distributions=[wrong_delivery]))
            assert absent_delivery["remainingExchange"]["code"] == "court355DistributionTrace", absent_delivery
            stale_ordinary = run(dict(plan,ordinary355ControlTable=special))
            assert stale_ordinary["code"] == "invalidOrdinaryTable", stale_ordinary
            duplicate_special = run(dict(plan,qualified355ControlTable=special+[special[0]]))
            assert duplicate_special["code"] == "court355ControlView", duplicate_special
            shorted = [dict(h,shares=19 if h["owner"] == 2 else h["shares"]) for h in special]
            shorted_creditor = run(dict(plan,qualified355ControlTable=shorted))
            assert shorted_creditor["code"] == "court355ControlView", shorted_creditor
            shifted = [dict(h,shares=h["shares"]+(1 if h["owner"] == 0 else -1 if h["owner"] == 3 else 0))
                       for h in special]
            reassigned = run(dict(plan,qualified355ControlTable=shifted))
            assert reassigned["code"] == "court355ControlView", reassigned

    dilution = [ordinary_gains[extra] for extra in (False,True)]
    assert dilution == [0,60], dilution
    observed_input_pairs["court355OrdinaryDilution"] = [int(gain) for gain in dilution]

    # The G debtor distributes every successor share it still owns to an
    # old shareholder after delivering distinct shares to its security creditor.
    # Only the debtor is the §355 distributor. The final register includes a
    # later outsider issue and does not control the debtor's adjudicated spin.
    debtor = dict(party,cash=0,stockValue=500,issuedClasses=[issue(500,500)],
                  lots=[dict(machine,id=0,value=500,basis=200)])
    creditor = dict(debtor=0,creditor=2,claimId=1,stockClass=0,shares=20,
                    assets=[dict(lot=0,value=20,basis=8)],
                    claim=dict(adjustedIssuePrice=20,holderBasis=8,security=True,title11Discharge=True))
    holder = dict(owner=4,sharesReceived=480,cash=0,acquirerLots=[],targetProperty=[],
                  blocks=[dict(block=3,value=480,basis=150)])
    g_plan = dict(target=0,acquirer=9,stockClass=0,statutoryMerger=None,commonRequirements=True,
                  shareholders=[holder])
    g_conditions = dict(debtor=0,corporatePartiesAndContinuity=True,courtApprovedPlan=True,
                        substantiallyAllAssets=True,distributesAllProperties=True)
    equipment = dict(machine,id=1,value=100,basis=40)
    cash_companion = dict(party,id=1,stockValue=0,cash=100,lots=[equipment])
    stock_companion = dict(party,id=1,stockValue=100,cash=0,lots=[equipment],
                           issuedClasses=[dict(issue(1,100),stockClass=1)])
    for companion, outsiders in product((None,cash_companion,stock_companion),(100,101)):
        cash_sale = companion == cash_companion
        companion_holding = [dict(holding(1,1),stockClass=1)] if companion == stock_companion else []
        ordinary = [holding(0,480),holding(2,20),holding(3,outsiders)] + companion_holding
        special = [holding(0,480),holding(2,20),holding(3,100-len(companion_holding))] + companion_holding
        final = [holding(4,480),holding(2,20),holding(3,outsiders)] + companion_holding
        tx = dict(example,parties=[debtor]+([companion] if companion else []),holdings=final,
                  bankruptcyStockForDebt=True,bankruptcyStockUsed=20,courtPayments=[creditor],
                  reorganizationPlan=True,courtG=g_conditions,assetPlan=g_plan,distributor355=0,
                  qualified355ControlTable=special,ordinary355ControlTable=ordinary)
        result = run(tx)
        assert result["status"] == "courtPlan" and result["typeG"] is True, result
        payment, = result["creditorPayments"]
        assert (payment["creditorRecognized"],payment["creditorStockBasis"]) == (0,8), payment
        assert payment["assets"] == [dict(lot=0,value=20,basis=8,recognized=0,corporateBasis=8)]
        remaining = result["remainingExchange"]
        merger = remaining["merger"]
        assert merger["targetExchangeGain"] == merger["targetDistributionGain"] == 0, merger
        assert merger["acquiredAssets"] == [dict(lot=0,basis=192)]
        distributee, = merger["shareholders"]
        assert distributee["recognized"] == 0 and distributee["blocks"][0]["replacementBasis"] == 150
        def companion_amount(other, qualifies):
            assert other["status"] == ("qualified" if qualifies else "taxable"), other
            other_post, = other["postings"]
            parcel, = other_post["lots" if qualifies else "assetResults"]
            assert (parcel["lot"],parcel["recognized"],parcel["corporateBasis"]) == (
                1,0 if qualifies else 60,40 if qualifies else 100), parcel

        if companion == stock_companion and outsiders == 100:
            other = remaining["companion"]
            assert other["status"] == "pendingCourtGControlGroup", other
            assert other["review"]["code"] == "courtGCompanionControl" and other["cashSales"] == []
            companion_gains = []
            for counts,key in ((False,"withoutTarget"),(True,"withTarget")):
                companion_amount(other[key],counts)
                adjudicated = dict(tx,assetPlan=dict(g_plan,courtGCompanionGroup=counts))
                filed = cli_json([executable,"--v1"],input=json.dumps(adjudicated),text=True)
                assert filed["remainingExchange"]["merger"] == merger
                result_row = filed["remainingExchange"]["companion"]
                companion_amount(result_row,counts)
                posting, = result_row["postings"]
                parcel, = posting["lots" if counts else "assetResults"]
                companion_gains.append(parcel["recognized"])
                trace = result_row["postings"][0]["section351Trace"]["control"]
                assert set(trace["countedOwners"]) == ({0,1} if counts else {1}), trace


            # Only the qualifying arm needs fractional class basis.
            second_class = dict(holding(1,1),stockClass=2)

            def replace_outsider_share(register):
                return [dict(h,shares=h["shares"]-1) if h["owner"] == 3 else h
                        for h in register] + [second_class]

            split = dict(companion,issuedClasses=[dict(issue(1,1),stockClass=1),
                                                 dict(issue(1,99),stockClass=2)])
            exact = run(dict(tx,parties=[debtor,split],holdings=replace_outsider_share(final),
                             qualified355ControlTable=replace_outsider_share(special),
                             ordinary355ControlTable=replace_outsider_share(ordinary)))
            units = exact["amountDenominator"]
            assert units == 5, exact
            arms = exact["remainingExchange"]["companion"]
            assert arms["status"] == "pendingCourtGControlGroup", arms
            taxable, = arms["withoutTarget"]["postings"]
            qualified, = arms["withTarget"]["postings"]
            assert taxable["owner"] == qualified["owner"] == 1, arms
            assert taxable["assetResults"][0]["recognized"] == 60*units, taxable
            assert qualified["lots"][0]["recognized"] == 0, qualified
            assert [(c["stockClass"],Fraction(c["basis"],units)) for c in qualified["stockClasses"]] == [
                (1,Fraction(2,5)),(2,Fraction(198,5))], qualified

            observed_input_pairs["courtGCompanionGroup"] = companion_gains
            audited = cli_json([executable,"--v1"],input=json.dumps(tx),text=True)
            alts = audited["remainingExchange"]["companion"]
            for counts,key in ((False,"withoutTarget"),(True,"withTarget")):
                trace = alts[key]["postings"][0]["section351Trace"]["control"]
                assert set(trace["countedOwners"]) == ({0,1} if counts else {1}), trace
            second_sale = dict(cash_companion,id=5,lots=[dict(equipment,id=2)])
            combined = run(dict(tx,parties=[debtor,companion,second_sale]))["remainingExchange"]["companion"]
            assert combined["status"] == "pendingCourtGControlGroup", combined
            fixed_sale, = combined["cashSales"]
            assert fixed_sale["owner"] == 5 and fixed_sale["assetResults"] == [
                dict(lot=2,recognized=60,corporateBasis=100)]
            assert combined["withoutTarget"]["postings"][0]["owner"] == 1
            assert combined["withTarget"]["qualifiedPostings"][0]["owner"] == 1

            # A nonoperating portfolio needs a separate diversification trace,
            # but the known cash seller still needs a valid source-lot record.
            portfolio = [dict(owner=9,exposure="money",value=10)]
            portfolio_tx = dict(tx,parties=[debtor,companion,second_sale],existingAssets=portfolio)
            fixed = cli_json([executable,"--v1"],input=json.dumps(portfolio_tx),text=True)
            assert fixed["typeG"] is True and fixed["creditorPayments"] == result["creditorPayments"]
            assert fixed["remainingExchange"]["merger"] == merger
            separate = fixed["remainingExchange"]["companion"]
            assert separate["status"] == "cashSalesPendingFormation", separate
            cash_row, = separate["taxablePostings"]
            assert cash_row.get("section351Trace") is None, cash_row
            assert cash_row["owner"] == 5 and cash_row["assetResults"] == [
                dict(lot=2,recognized=60,corporateBasis=100)], cash_row
            malformed = dict(second_sale,lots=[dict(second_sale["lots"][0],acquired=20250230)])
            bad = cli_json([executable,"--v1"],text=True,
                input=json.dumps(dict(portfolio_tx,parties=[debtor,companion,malformed])))
            assert (bad["kind"],bad["code"]) == ("invalid","lotValueOrDate"), bad
        else:
            if companion:
                companion_amount(remaining["companion"],False)
            same = run(dict(tx,qualified355ControlTable=None,ordinary355ControlTable=None,distributor355=None))
            assert same == result

    overcounted = [dict(h,shares=h["shares"]+(1 if h["owner"] == 0 else -1 if h["owner"] == 3 else 0))
                   for h in special]
    assert run(dict(tx,qualified355ControlTable=overcounted))["code"] == "courtG355Control"
    missing_creditor = [h for h in special if h["owner"] != 2]
    assert run(dict(tx,qualified355ControlTable=missing_creditor))["code"] == "courtG355Control"
    assert run(dict(tx,ordinary355ControlTable=final))["code"] == "invalidOrdinaryTable"

    orphan_finding = dict(tx,qualified355ControlTable=None,ordinary355ControlTable=None,
                          distributor355=None,assetPlan=dict(g_plan,courtGCompanionGroup=True))
    assert run(orphan_finding)["code"] == "courtGCompanionFinding"

    # A holder may receive both the old shareholder block and a distinct
    # creditor block. The physical register still has to cover both.
    joint_plan = dict(g_plan,shareholders=[dict(holder,owner=2)])
    joint_physical = [dict(h,shares=500) if h["owner"] == 2 else h for h in final if h["owner"] != 4]
    joint_tx = dict(tx,assetPlan=joint_plan,holdings=joint_physical)
    joint = run(joint_tx)
    assert joint["creditorPayments"][0]["creditorStockBasis"] == 8, joint
    assert joint["remainingExchange"]["merger"]["shareholders"][0]["sharesReceived"] == 480
    short = [dict(h,shares=499) if h["owner"] == 2 else h for h in joint_physical]
    assert run(dict(joint_tx,holdings=short))["code"] == "courtFinalOwner"

    # A known Type A merger does not make the companion's independently
    # priced noncash property consideration part of the target's §361 issue.
    boot = dict(lot=32,value=20,basis=6)
    target = dict(party,id=1,cash=0,stockValue=210,issuedClasses=[issue(21,210)],
                  lots=[dict(machine,id=1,value=210,basis=100)])
    subscriber = dict(party,id=0,cash=0,stockValue=80,otherBoot=20,distributedAssets=[boot],
                      issuedClasses=[issue(8,80)],lots=[dict(machine,id=0,value=100,basis=40)])
    shareholder = dict(owner=2,sharesReceived=21,cash=0,acquirerLots=[],targetProperty=[],
                       blocks=[dict(block=1,value=210,basis=150)],dividendEffect=False)
    plan = dict(target=1,acquirer=9,stockClass=0,statutoryMerger=True,commonRequirements=True,
                shareholders=[shareholder])
    observed_boot = {}
    for shares, reverse, outside in product((58,59),(False,True),(None,False,True)):
        parties = [target,subscriber] if reverse else [subscriber,target]
        tx = dict(example,parties=parties,holdings=[holding(0,shares),holding(2,21),holding(8,79-shares)],
                  assetPlan=plan if outside is None else dict(plan,companionBootOutsidePlan=[[0,outside]]),
                  reorganizationPlan=True)
        result = run(tx)
        assert result["status"] == "assetReorganization" and result["merger"]["reorganizationType"] == "A", result
        assert result["merger"]["acquiredAssets"] == [dict(lot=1,basis=100)]
        assert result["merger"]["targetExchangeGain"] == 0
        companion = result["companion"]
        post, = companion["postings"]
        if shares == 58:
            amounts(companion,60)
            assert post["corporateBootRealized"] == 14
        else:
            assert companion["status"] == "qualified"
            row, = post["lots"]
            assert (row["recognized"],row["corporateBasis"],post["aggregateStockBasis"]) == (20,60,40)
            boot_row, = post["distributedAssetPostings"]
            assert boot_row["corporateRealized"] == 14 and boot_row["recipientBasis"] == 20
            if outside is True:
                assert post["corporateBootGain"] == boot_row["recognized311"] == 14
            else:
                assert post["corporateBootGain"] is None and boot_row["recognized311"] is None
                assert post["corporateBootGainReview"]["code"] == "mergerCompanionBootRegime"

            if not reverse:
                observed_boot[outside] = post["corporateBootGain"]
    observed_input_pairs["mergerCompanionBootOutsidePlan"] = [observed_boot[None],observed_boot[True]]

    # The target's §361 assets do not enter a companion's separately priced
    # boot allocation. The two positive lots share the boot by relative FMV.
    separate_right = dict(machine,id=34,value=0,basis=25)
    pooled = dict(subscriber,lots=[dict(machine,id=0,value=60,basis=40),
                                  dict(machine,id=33,value=40,basis=35),separate_right],
                  pooledZeroValuePrice=dict(positiveLots=[0,33],closingReference="Companion separate closing price"),
                  zeroValueFacts=[dict(lot=34,title={"exchangedForStock":dict(stockClass=1,shares=1)})],
                  allowableLossLots=[34])
    for shares, reverse, outside in product((57,58),(False,True),(None,True)):
        parties = [pooled,target]
        cap = [holding(0,shares),holding(2,21),holding(8,78-shares),dict(holding(0,1),stockClass=1)]
        case = dict(example,parties=parties[::-1] if reverse else parties,holdings=cap[::-1] if reverse else cap,
                    reorganizationPlan=True,assetPlan=dict(plan,companionBootOutsidePlan=[] if outside is None else [[0,True]]))
        result = run(case)
        assert result["status"] == "assetReorganization" and result["merger"]["targetExchangeGain"] == 0, result
        companion = result["companion"]
        row, = companion["postings"]
        if shares == 57:
            assert companion["status"] == "taxable", companion
            assert {l["lot"]:l["recognized"] for l in row["assetResults"]} == {0:20,33:5,34:-25}, row
        else:
            assert companion["status"] == "qualified", companion
            assert row["exchangeGain"]["section351b"] == min(20,12)+min(5,8), row
            assert {l["lot"]:l["recognized"] for l in row["lots"]} == {0:12,33:5,34:0}, row
            assert row["corporateBootGain"] == (14 if outside else None), row

    # The operating target also owns stock issued by a separate corporation.
    # It keeps its carryover basis in that stock while the companion applies
    # the normal 80% control and §351(b) rules.
    third_party = dict(machine,id=31,value=103,basis=195,
                       exposure={"security":dict(issuer=14,issue=0)})
    portfolio_target = dict(target,lots=[dict(machine,id=1,value=107,basis=20),third_party])
    portfolio_plan = dict(plan,companionBootOutsidePlan=[[0,True]])
    for shares, reverse in product((58,59),(False,True)):
        parties = [subscriber,portfolio_target]
        portfolio_tx = dict(example,parties=parties[::-1] if reverse else parties,
                            holdings=[holding(0,shares),holding(2,21),holding(8,79-shares)],
                            assetPlan=portfolio_plan,reorganizationPlan=True)
        result = run(portfolio_tx)
        assert result["status"] == "assetReorganization", result
        assert result["merger"]["acquiredAssets"] == [dict(lot=1,basis=20),dict(lot=31,basis=195)], result
        assert result["merger"]["targetExchangeGain"] == 0, result
        companion = result["companion"]
        row, = companion["postings"]
        if shares == 58:
            amounts(companion,60)
        else:
            assert companion["status"] == "qualified", companion
            assert row["lots"][0]["recognized"] == 20 and row["corporateBootGain"] == 14, row

    # A holding issued by a reorganization party and a target at the direct
    # portfolio boundary still need their respective stock/plan analyses.
    for still_unresolved in (
            [dict(machine,id=1,value=107,basis=20),
             dict(third_party,exposure={"security":dict(issuer=9,issue=0)})],
            [dict(machine,id=1,value=105,basis=20),dict(third_party,value=105)]):
        unresolved = run(dict(portfolio_tx,parties=[subscriber,dict(target,lots=still_unresolved)]))
        assert (unresolved["kind"],unresolved["code"]) == ("gap","reorganization"), unresolved

    # The survivor's own at-par note is an independently priced founder
    # obligation. It is never in the target's distributed asset ledger.
    financed_target = dict(target,stockValue=400,issuedClasses=[issue(40,400)],
                           lots=[dict(machine,id=1,value=400,basis=100)])
    financed_holder = dict(shareholder,sharesReceived=40,blocks=[dict(block=1,value=400,basis=150)])
    outside_note = dict(plan,shareholders=[financed_holder],companionBootOutsidePlan=[[0,True]])
    note = dict(due=20270630,useProposed351=False,lots=[dict(
        lot=0,principal=20,qualifyingDebt=0,otherDebt=0,sellingCosts=0,recapture=0,method="electedOut",
        receipts=[dict(date=20270630,principal=20,interestIncome=0)])])
    for votes, reverse in product((39,40),(False,True)):
        founder = dict(subscriber,distributedAssets=None,purchaseNote=note)
        people = [founder,financed_target]
        register = [holding(0,votes),holding(2,40),holding(8,60-votes)]
        if reverse:
            people.reverse()
            register.reverse()
        financed = dict(example,parties=people,holdings=register,assetPlan=outside_note,reorganizationPlan=True)
        answer = cli_json([executable,"--v1"],input=json.dumps(financed),text=True)
        assert answer["status"]=="assetReorganization" and answer["merger"]["reorganizationType"]=="A",answer
        assert answer["merger"]["acquiredAssets"]==[dict(lot=1,basis=100)]
        assert answer["merger"]["shareholders"][0]["property"]==[]
        companion = answer["companion"]
        owner, = companion["postings"]
        assert owner["owner"]==0 and owner["bootPropertyBasis"]==20
        if votes==40:
            assert companion["status"]=="qualified"
            assert owner["exchangeGain"]["section351b"]==20
            assert owner["corporateBootGain"]==0 and owner["lots"][0]["corporateBasis"]==60
            assert owner["aggregateStockBasis"]==40 and owner["distributedAssetPostings"]==[]
        else:
            assert companion["status"]=="taxable"
            assert owner["assetResults"]==[dict(lot=0,recognized=60,corporateBasis=100)]
        no_scope = cli_json([executable,"--v1"],input=json.dumps(
            dict(financed,assetPlan=dict(outside_note,companionBootOutsidePlan=None))),text=True)
        assert no_scope == answer,no_scope
    # The same person can transfer property and surrender target shares.
    # The instrument must then be traced to the correct capacity.
    combined = dict(financed, holdings=[holding(0,80),holding(8,20)],
        assetPlan=dict(outside_note,shareholders=[dict(financed_holder,owner=0)],
                       companionBootOutsidePlan=None))
    unresolved = run(combined)
    assert (unresolved["kind"],unresolved["code"]) == (
        "missing","mergerCompanionFinancingTrace"),unresolved
    documented = run(dict(combined,assetPlan=dict(combined["assetPlan"],
                                                 companionBootOutsidePlan=[[0,True]])))
    assert documented["status"]=="assetReorganization",documented
    assert documented["merger"]["shareholders"][0]["recognized"]==0,documented
    own_posting, = documented["companion"]["postings"]
    assert own_posting["exchangeGain"]["section351b"]==20,documented
    bad_note = dict(note,lots=[dict(note["lots"][0],principal=21)])
    malformed = run(dict(financed,parties=[dict(founder,purchaseNote=bad_note),financed_target]))
    assert malformed["kind"]=="invalid" and malformed["code"]=="purchaseNoteTerms",malformed
    pending_note = dict(note,lots=[dict(note["lots"][0],method="eligible")])
    pending_founder = dict(subscriber,distributedAssets=None,purchaseNote=pending_note)
    pending_financed = dict(financed,parties=[pending_founder,financed_target])
    pending = cli_json([executable,"--v1"],input=json.dumps(pending_financed),text=True)
    known, = pending["companion"]["pendingPostings"]
    assert pending["merger"]["acquiredAssets"]==[dict(lot=1,basis=100)]
    assert known["exchangeGain"]["section351b"]==20
    assert known["settlementReview"]["code"]=="qualifiedInstallment"


    tx = dict(example,parties=[subscriber,target],
              holdings=[holding(0,59),holding(2,21),holding(8,20)],assetPlan=plan,reorganizationPlan=True)
    assert run(dict(tx,assetPlan=dict(plan,companionBootOutsidePlan=[[1,True]])))[
        "code"] == "mergerCompanionBootOwner"
    assert run(dict(tx,parties=[dict(subscriber,distributedAssets=None),target]))["code"] == "mergerBootSource"
    conflicting_target = dict(target,lots=[dict(machine,id=1,value=230,basis=100)],otherBoot=20,
                              distributedAssets=[boot])
    conflicting_plan = dict(plan,shareholders=[dict(shareholder,acquirerLots=[32],
                                                    blocks=[dict(block=1,value=230,basis=150)])])
    assert run(dict(tx,parties=[subscriber,conflicting_target],assetPlan=conflicting_plan))[
        "code"] == "distributedLotIdentity"
    reused_origin = dict(plan,shareholders=[dict(shareholder,targetProperty=[boot],
                                                 blocks=[dict(block=1,value=230,basis=150)])])
    assert run(dict(tx,assetPlan=reused_origin))["code"] == "mergerDistribution"
    # The target at the C consideration threshold can be C-only or also meet
    # D. Its ownership is distinct from the §351 group, which includes the
    # companion and restores the target's issued shares before distribution.
    for target_shares, expected_type in ((48,"C"), (50,"D")):
        stock = 4 * target_shares
        price = stock + target_shares
        acquiring = dict(
            substantiallyAll=True, completeDistribution=True, votingStockFor368=True,
            targetGroupAfter={kind:dict(owned=target_shares,outstanding=100)
                              for kind in ("votes","value")})
        target_sale = dict(target,cash=target_shares,stockValue=stock,
                           issuedClasses=[issue(target_shares,stock)],
                           lots=[dict(machine,id=1,value=price,basis=100)])
        distribution = dict(shareholder,sharesReceived=target_shares,cash=target_shares,
                            blocks=[dict(block=1,value=price,basis=150)])
        acquisitive = dict(plan,statutoryMerger=False,acquisitiveTransfer=acquiring,
                           shareholders=[distribution])
        contributor = dict(subscriber,issuedClasses=[issue(20,80)])
        for control, outside in product((79,80),(None,False,True)):
            owners = [holding(0,control-target_shares),holding(2,target_shares),holding(8,100-control)]
            closing = acquisitive if outside is None else dict(
                acquisitive,companionBootOutsidePlan=[[0,outside]])
            exchange = dict(example,parties=[target_sale,contributor],holdings=owners,
                            assetPlan=closing,reorganizationPlan=True)
            result = run(exchange)
            merger = result["merger"]
            assert merger["reorganizationType"] == expected_type, result
            with_note = dict(exchange,parties=[target_sale,
                dict(contributor,distributedAssets=None,purchaseNote=note)])
            financed = cli_json([executable,"--v1"],input=json.dumps(with_note),text=True)
            assert financed["merger"]==merger,financed
            note_posting, = financed["companion"]["postings"]
            if control==80:
                assert note_posting["exchangeGain"]["section351b"]==20
                assert note_posting["corporateBootGain"]==0
            else:
                assert note_posting["assetResults"]==[dict(lot=0,recognized=60,corporateBasis=100)]

            # A fully priced earnout remains the companion's own obligation,
            # including when the issuer-side plan finding is absent.
            earnout = dict(lot=0,rightValue=20,qualifyingDebt=0,sellingCosts=0,recapture=0,
                years=[dict(year=2025,principal=0,interest=0),
                       dict(year=2026,principal=5,interest=0)],
                terms=dict(maximum=dict(grossPrice=120)),ended=False)
            contingent = dict(exchange,parties=[target_sale,
                dict(contributor,distributedAssets=None,earnouts=[earnout])])
            result_right = cli_json([executable,"--v1"],input=json.dumps(contingent),text=True)
            units = result_right["amountDenominator"]
            assert result_right["status"]=="assetReorganization",result_right
            assert result_right["merger"]["reorganizationType"]==expected_type,result_right
            assert result_right["merger"]["targetExchangeGain"]==0,result_right
            companion_right = result_right["companion"]
            if control==80:
                assert companion_right["status"]=="qualifiedGainPending",result_right
                pending_right, = companion_right["pendingPostings"]
                assert pending_right["exchangeGain"]["section351b"]==20*units,result_right
            else:
                assert companion_right["status"]=="taxable",result_right
                taxable_right, = companion_right["postings"]
                assert taxable_right["preInstallmentRealized"]==[dict(lot=0,realized=60*units)],result_right
            assert merger["acquiredAssets"] == [dict(lot=1,basis=100)]
            assert merger["targetExchangeGain"] == 0
            assert merger["shareholders"][0]["recognized"] == target_shares
            companion = result["companion"]
            post, = companion["postings"]
            if control == 79:
                amounts(companion,60)
                assert post["corporateBootRealized"] == 14
            else:
                assert companion["status"] == "qualified", companion
                row, = post["lots"]
                assert (row["recognized"],row["corporateBasis"],post["aggregateStockBasis"]) == (20,60,40)
                boot_row, = post["distributedAssetPostings"]
                assert (boot_row["corporateRealized"],boot_row["recipientBasis"]) == (14,20)
                expected = 14 if outside else None
                assert post["corporateBootGain"] == boot_row["recognized311"] == expected
                if outside is not True:
                    assert post["corporateBootGainReview"]["code"] == "mergerCompanionBootRegime"

        unknown = dict(acquisitive,acquisitiveTransfer=dict(acquiring,completeDistribution=None))
        assert run(dict(exchange,assetPlan=unknown))["code"] == "acquisitiveFindings"
        overlap = dict(acquisitive,shareholders=[dict(distribution,targetProperty=[boot])])
        assert run(dict(exchange,assetPlan=overlap))["code"] == "mergerDistribution"

    issuance_finding = dict(target=1,acquirer=9,distributionDate=example["date"],
                            reference="Adjudicated plan and distribution record")
    # Assumed debt exceeds the target's adjusted basis. The underlying A,
    # C or acquisitive D route stays fixed as the restored §351 group moves
    # between 79 and 80 votes. D's shareholder control alone is insufficient.
    for route, control, parcels in product(("A","C","D"), (79,80), (1,2)):
        issued, per_share = {"A": (40,10), "C": (48,4), "D": (50,4)}[route]
        stock = issued * per_share
        gross = stock + 80
        acquired_lots = ([dict(machine,id=1,value=gross,basis=40)] if parcels==1 else
                         [dict(machine,id=1,value=gross-100,basis=15),
                          dict(machine,id=34,value=100,basis=25)])
        indebted = dict(target,debt=80,stockValue=stock,issuedClasses=[issue(issued,stock)],
                        lots=acquired_lots)
        owner = dict(shareholder,sharesReceived=issued,blocks=[dict(block=1,value=stock,basis=150)])
        traced_plan = dict(plan,statutoryMerger=(route=="A"),shareholders=[owner])
        if route=="A":
            traced_plan["targetDivisiveDistribution"] = dict(issuance_finding,jointlyQualifies=False)
        else:
            traced_plan["targetPreDistributionHoldings"] = [
                holding(1,issued),holding(0,control-issued),holding(8,100-control)]
            traced_plan["acquisitiveTransfer"] = dict(
                substantiallyAll=True, completeDistribution=True, votingStockFor368=True,
                targetGroupAfter={kind:dict(owned=issued,outstanding=100)
                                   for kind in ("votes","value")})
        other = dict(subscriber,otherBoot=0,distributedAssets=None,stockValue=100,
                     issuedClasses=[issue(100//per_share,100)])
        owners = [holding(0,control-issued),holding(2,issued),holding(8,100-control)]
        tx_debt = dict(example,parties=[indebted,other],holdings=owners,
                       assetPlan=traced_plan,reorganizationPlan=True)
        res = cli_json([executable,"--v1"],input=json.dumps(tx_debt),text=True)
        units = res["amountDenominator"]
        assert res["status"]=="assetReorganization",res
        debt_post = res["merger"]
        assert debt_post["reorganizationType"]==route,res
        assert debt_post["targetExchangeGain"] == 0 and debt_post["shareholders"][0]["recognized"] == 0, res
        assert debt_post["acquiredAssets"] == [dict(lot=l["id"],basis=l["basis"]*units) for l in acquired_lots], res
        assert "targetDebtReview" not in debt_post and "acquiredBasisRanges" not in debt_post, res
        amounts(res["companion"],0 if control==80 else 60,amount_denominator=units)

        # Hold the same basis, debt and issued shares fixed in an ordinary
        # stock contribution. Only the reorganization changes the excess rule.
        ordinary_target = dict(indebted, debtAllocation=[[l["id"],80 if i == 0 else 0]
                                                        for i,l in enumerate(acquired_lots)])
        ordinary = run(dict(tx_debt, parties=[ordinary_target,other],
            reorganizationPlan=False,assetPlan=None,
            distributions=[dict(corporateTransferor=1,shareholder=2,stockClass=0,shares=issued)]))
        ordinary_post = next(p for p in ordinary["postings"] if p["owner"] == 1)
        if control == 80:
            assert ordinary["status"] == "qualified", ordinary
            assert ordinary_post["exchangeGain"]["section357c"] == 40 * ordinary["amountDenominator"], ordinary
        else:
            assert ordinary["status"] == "taxable", ordinary
            assert sum(l["recognized"] for l in ordinary_post["assetResults"]) == (gross-40)*ordinary["amountDenominator"], ordinary

        if route == "A" and control == 80 and parcels == 1:
            # The target distributes every boot dollar under the plan. The
            # shareholder's §356 gain remains separate from target debt gain.
            cash_target = dict(indebted,cash=10,lots=[dict(acquired_lots[0],value=gross+10)])
            cash_holder = dict(owner,cash=10,blocks=[dict(owner["blocks"][0],value=stock+10)])
            with_boot = dict(tx_debt,parties=[cash_target,other],assetPlan=dict(traced_plan,shareholders=[cash_holder]))
            boot = run(with_boot)["merger"]
            assert boot["targetExchangeGain"] == 0 and boot["acquiredAssets"] == [dict(lot=1,basis=40)], boot
            assert boot["shareholders"][0]["recognized"] == 10, boot
            retained_cash = dict(traced_plan,shareholders=[dict(cash_holder,cash=0)])
            rejected = run(dict(with_boot,assetPlan=retained_cash))
            assert rejected["code"] == "mergerDistribution", rejected
            avoidance = run(dict(with_boot,parties=[dict(cash_target,avoidance=True),other]))
            assert avoidance["status"] == "assetReorganization", avoidance
            avoid_m = avoidance["merger"]
            assert (avoid_m["reorganizationType"], avoid_m["targetExchangeGain"]) == ("A", 80), avoidance
            assert avoid_m["acquiredAssets"] == [dict(lot=1,basis=120)], avoidance
            assert avoid_m["shareholders"][0]["recognized"] == 10, avoidance
            amounts(avoidance["companion"], 0)

        if route == "A" and parcels == 1:
            # The zero-value owner's pre-existing vote can be irrelevant,
            # or decisive if the other transferors hold exactly 79 votes.
            disputed = dict(party,id=7,stockValue=0,cash=0,otherBoot=0,
                            lots=[dict(machine,id=35,value=0,basis=5)],
                            zeroValueFacts=[dict(lot=35,title="conveyed")])
            for votes in (0,1):
                register = owners[:-1]+[holding(8,100-control-votes)]
                if votes:
                    register.append(holding(7,votes))
                conditional = run(dict(tx_debt,parties=[indebted,other,disputed],holdings=register))
                merged = conditional["merger"]
                assert merged == debt_post,conditional

        if parcels == 1:
            # A founder sells previously owned survivor stock at closing. The
            # target's delivery to its shareholders is restored separately.
            # Both cases have 81 shares in the group before the binding sale.
            sold = 81-control
            old_founder = 81-issued-(100//per_share)
            before_sale = [holding(0,old_founder),holding(8,19)]
            sale = dict(seller=0,buyer=7,stockClass=0,shares=sold,
                        cashPaidToSeller=13*sold,settledOn=example["date"],
                        preIssueHoldings=before_sale,closingReference="paid from buyer to founder")
            after_sale = [holding(0,control-issued),holding(2,issued),holding(7,sold),holding(8,19)]
            binding_plan = dict(traced_plan)
            if route!="A":
                binding_plan["targetPreDistributionHoldings"] = [
                    holding(0,control-issued),holding(1,issued),holding(7,sold),holding(8,19)]
            documented = dict(tx_debt,holdings=after_sale,integration="bindingSale",
                              agreementDate=example["date"],assetPlan=binding_plan,bindingOldShareSale=sale)
            for mode in ([],["--v1"]):
                def tied(closing):
                    return cli_json([executable,*mode],input=json.dumps(closing),text=True)
                answer = tied(documented)
                assert answer["status"]=="assetReorganization",answer
                scale = answer["amountDenominator"]
                assert answer["merger"]["reorganizationType"]==route,answer
                assert answer["merger"]["targetExchangeGain"]==0,answer
                amounts(answer["companion"],0 if control==80 else 60,amount_denominator=scale)
                if mode:
                    assert answer["bindingOldShareSale"]["cashPaidToSeller"]==13*sold*scale,answer
                with_tax = tied(dict(documented,bindingOldShareSale=dict(sale,taxFacts=dict(
                    separateTaxableSale=True,soldBlockBasis=5*sold,sellerCosts=1,buyerCosts=2))))
                disposition = with_tax.pop("bindingOldShareDisposition")
                assert disposition["sellerRecognized"] == (8*sold-1)*scale, disposition
                assert disposition["buyerBasis"] == (13*sold+2)*scale, disposition
                assert with_tax == answer, with_tax
                if route == "A" and control == 80 and not mode:
                    filing = dict(acquirer=dict(name="Issuer",ownReturn=90),
                        transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i+90)) for i in (0,1)],
                        classes=[dict(stockClass=0,valuePerShare=per_share,venue="neither")],
                        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
                    baseline_filing = tied(dict(documented,reporting=filing))["reporting"]
                    alternate = dict(separateTaxableSale=False,soldBlockBasis=5*sold,sellerCosts=1,buyerCosts=2)
                    with_alternate = tied(dict(documented,reporting=filing,
                        bindingOldShareSale=dict(sale,taxFacts=alternate)))
                    disposition = with_alternate["bindingOldShareDisposition"]
                    assert disposition["sellerRecognized"] is None and disposition["buyerBasis"] is None, disposition
                    assert disposition["saleReview"]["code"] == "bindingOldShareAlternativeTreatment", disposition
                    assert with_alternate["reporting"] == baseline_filing, with_alternate
                wrong = tied(dict(documented,bindingOldShareSale=dict(sale,shares=sold+1)))
                assert (wrong["kind"],wrong["code"])==("invalid","bindingOldShareSaleLedger"),wrong
                overlap = tied(dict(documented,assetPlan=None,bindingOldShareSale=dict(sale,buyer=2)))
                assert overlap["status"] == "stockPurchaseWithFormation", overlap
                assert overlap["formation"]["code"] == "bindingReorganizationIssue", overlap
                old_sale = overlap["stockPurchase"]
                assert old_sale["status"] == "bindingOldShareDisposition", old_sale
                assert old_sale["cashPaidToSeller"] == 13*sold and old_sale["shares"] == sold, old_sale
                assert old_sale["sellerAdjustedBasis"] is None and old_sale["buyerBasis"] is None, old_sale
                assert old_sale["saleReview"]["code"] == "bindingOldShareTaxFacts", old_sale
                same_buyer = dict(documented,bindingOldShareSale=dict(sale,buyer=2))
                misplaced = tied(same_buyer)
                assert (misplaced["kind"],misplaced["code"]) == ("invalid","bindingOldShareSaleLedger"),misplaced
                combined = [holding(0,control-issued),holding(2,issued+sold),holding(8,19)]
                updated_plan = dict(binding_plan)
                expected_route = route
                if route != "A":
                    updated_plan.update(targetPreDistributionHoldings=[
                        holding(0,control-issued),holding(1,issued),holding(2,sold),holding(8,19)],
                        acquisitiveTransfer=dict(binding_plan["acquisitiveTransfer"],
                            targetGroupAfter={k:dict(owned=issued+sold,outstanding=100)
                                              for k in ("votes","value")}))
                    expected_route = "D" if issued+sold >= 50 else "C"
                combined_answer = tied(dict(same_buyer,holdings=combined,assetPlan=updated_plan))
                assert combined_answer["merger"] == dict(answer["merger"],reorganizationType=expected_route),combined_answer
                amounts(combined_answer["companion"],0 if control==80 else 60,amount_denominator=scale)
                if mode:
                    assert combined_answer["bindingOldShareSale"] == dict(answer["bindingOldShareSale"],buyer=2)
                independent = tied(dict(tx_debt,holdings=combined,assetPlan=updated_plan))
                assert {k:v for k,v in combined_answer.items() if k != "bindingOldShareSale"} == independent
                if route != "A":
                    understated = dict(updated_plan,acquisitiveTransfer=binding_plan["acquisitiveTransfer"])
                    rejected = tied(dict(same_buyer,holdings=combined,assetPlan=understated))
                    assert (rejected["kind"],rejected["code"]) == ("invalid","acquisitiveVotes"),rejected

            # The survivor pays all $100 for stock of a third corporation.
            # Attribution applies at the §304 threshold; the seller's
            # deemed issuance and redemption do not change the §351 register.
            sale_lot = dict(machine,id=35,value=100,basis=40,
                            exposure={"security":dict(issuer=71,issue=0)})
            cash_seller = dict(other,id=7,lots=[sale_lot],stockValue=0,cash=100,issuedClasses=[])
            def measure(n):
                return dict(owned=n,outstanding=100)
            def ownership(n):
                return dict(votes=measure(n),value=measure(n))
            def redemption():
                return dict(votesBefore=measure(100),votesAfter=measure(85),
                            commonBefore=measure(100),commonAfter=measure(85),
                            ownsAnyIssuerStockAfter=True,disqualifyingSeries=False,otherExchangeGround=False)
            for common_control, character in ((49,None),(50,redemption()),(50,None)):
                purchase = dict(owner=7,lot=35,issuer=71,acquirer=9,issuerInAcquirer=ownership(0),
                                sellersInIssuer=ownership(100),sellersInAcquirer=ownership(common_control),
                                debts=[],redemption=character,acquiringAvailableEP=80,issuingAvailableEP=20,
                                individualSeller=True,distributionStockBasis=0)
                parties = [*tx_debt["parties"],cash_seller]
                if control==79:
                    parties.reverse()
                with_purchase = dict(tx_debt,parties=parties,relatedAcquisition=purchase)
                full = cli_json([executable,"--v1"],input=json.dumps(with_purchase),text=True)
                assert full["status"]=="stockPurchaseWithFormation" and full["amountDenominator"]==units,full
                actual = full["formation"]
                assert actual=={k:v for k,v in res.items() if k!="amountDenominator"},actual
                sold = full["stockPurchase"]
                if common_control == 49:
                    sale, = sold["postings"]
                    assert sale["owner"] == 7 and sale["assetResults"] == [
                        dict(lot=35,recognized=60*units,corporateBasis=100*units)], sale
                else:
                    post = sold["posting"]
                    assert post["priority"]["route"]=="brotherSister",post
                    assert post["exchangeTreatment"] is (False if character else None),post
                    if character:
                        assert (post["acquiringDividend"],post["issuingDividend"]) == (80*units,20*units),post
                        assert post["acquiredLotBasis"] == 40*units,post

                if control == 80 and (common_control == 49 or character):
                    # The dated deemed issuance follows the actual merger.
                    # Its statement includes the seller's acquired stock only.
                    classes = [dict(stockClass=0,valuePerShare=per_share,venue="neither")]
                    records = dict(acquirer=dict(name="Survivor",ownReturn=9),
                        transferors=[dict(owner=o,taxpayer=dict(name=n,ownReturn=o))
                                     for o,n in ((0,"Operating"),(1,"Merger target"),(7,"Stock seller"))],
                        classes=classes,rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
                    deemed = dict(issued=[holding(7,100//per_share)],classes=classes,
                                  valueDenominator=1,rulings=[],completeAttachmentsOn=[],
                                  grandfatheredAgreement=False)
                    for mode in ([],["--v1"]):
                        def filed(facts):
                            changed = dict(with_purchase,reporting=facts)
                            return cli_json([executable,*mode],input=json.dumps(changed),text=True)
                        unfiled = cli_json([executable,*mode],input=json.dumps(with_purchase),text=True)
                        result = filed(records)
                        report = result.pop("reporting")
                        assert result == unfiled, result
                        def check_actual(report):
                            forms = {t["subject"]["name"]:t for t in report["transferorStatements"]}
                            operator = forms["Operating"]
                            assert operator["attachToReturns"] == [0], operator
                            assert operator["property"]["other"] == dict(marketValue=100,adjustedBasis=40), operator
                            if route == "A":
                                assert set(forms) == {"Operating"}, forms
                                assert report["actualReview"]["code"] == "compoundReporting", report
                                assert report["corporationStatement"] is None,report
                            else:
                                assert report["actualReview"] is None,report
                                assert set(forms) == {"Operating","Merger target"},forms
                                assert forms["Merger target"]["property"]["other"] == dict(
                                    marketValue=gross,adjustedBasis=40), forms
                                assert report["corporationStatement"]["property"]["other"] == dict(
                                    marketValue=gross+100,adjustedBasis=80),report
                        check_actual(report)
                        if route == "C" and common_control == 49:
                            # Rev. Rul. 2007-8 Situation 2. B holds all 27 old survivor shares, receives 25
                            # additional shares, and owns 52% of final Y.
                            # The merger target transfers all its net assets
                            # for 48% of the same voting stock.
                            exact_plan = dict(traced_plan,targetPreDistributionHoldings=[
                                holding(1,issued),holding(0,100-issued)])
                            exact = dict(tx_debt,assetPlan=exact_plan,holdings=[
                                holding(0,100-issued),holding(2,issued)],
                                reporting=dict(records,transferors=records["transferors"][:2]))
                            reconstruction = cli_json([executable,*mode],input=json.dumps(exact),text=True)
                            assert reconstruction["merger"]["reorganizationType"] == "C", reconstruction
                            assert reconstruction["merger"]["targetExchangeGain"] == 0,reconstruction
                            check_actual(reconstruction["reporting"])
                        if route in ("C","D") and common_control == 49:
                            # Only the documented pre-distribution register
                            # controls an otherwise complete §351 filing.
                            target_shares = 40 if route == "C" else 50
                            target_value = target_shares*per_share
                            listed = dict(records,classes=[dict(classes[0],venue="registeredExchange")])
                            target_part = dict(indebted,stockValue=target_value,
                                issuedClasses=[issue(target_shares,target_value)],lots=[
                                    dict(acquired_lots[0],value=target_value+80)])
                            def operator_part(id_, count):
                                value = count*per_share
                                return dict(other,id=id_,stockValue=value,issuedClasses=[issue(count,value)],
                                    lots=[dict(other["lots"][0],id=0 if id_==0 else 44,value=value,basis=value//2)])
                            for original_shares in (4,5):
                                second = 100-target_shares-original_shares
                                finding = dict(traced_plan["acquisitiveTransfer"],
                                    targetGroupAfter=ownership(target_shares+original_shares))
                                charter = dict(traced_plan,acquisitiveTransfer=finding,shareholders=[
                                    dict(owner,owner=0,sharesReceived=36,blocks=[
                                        dict(block=1,value=36*per_share,basis=40)]),
                                    dict(owner,sharesReceived=target_shares-36,blocks=[
                                        dict(block=2,value=(target_shares-36)*per_share,basis=10)])],
                                    targetPreDistributionHoldings=[
                                        holding(1,target_shares),holding(0,original_shares),holding(4,second)])
                                # At four per cent, owner 0 needs no record
                                # even though it owns 40% after distribution.
                                owners = [f for f in listed["transferors"][:2] if f["owner"]!=0 or original_shares==5]
                                facts = dict(listed,transferors=owners+[dict(owner=4,
                                    taxpayer=dict(name="Companion",ownReturn=4))])
                                tx = dict(tx_debt,assetPlan=charter,reporting=facts,holdings=[
                                    holding(0,36+original_shares),holding(2,target_shares-36),holding(4,second)],
                                    parties=[target_part,operator_part(0,original_shares),operator_part(4,second)])
                                timed = cli_json([executable,*mode],input=json.dumps(tx),text=True)
                                assert timed["merger"]["reorganizationType"] == route,timed
                                reported = timed["reporting"]
                                assert reported["actualReview"] is None,reported
                                assert reported["corporationStatement"] is not None,reported
                                expected = {1,4} if original_shares==4 else {0,1,4}
                                assert {f["attachToReturns"][0] for f in reported["transferorStatements"]} == expected,reported
                        if common_control == 49:
                            bad = filed(dict(records,deemed304=deemed))["reporting"]
                            assert bad["code"]=="unexpectedDeemedReport",bad
                            if route == "A":
                                # Owner 0 receives merger stock as a shareholder
                                # as well as stock for its own operating property.
                                # Its Form 351 obligation must agree across both registers.
                                source_operator = next(p for p in parties if p["id"] == 0)
                                original_recipient, = with_purchase["assetPlan"]["shareholders"]
                                split_plan = dict(with_purchase["assetPlan"],shareholders=[
                                    dict(original_recipient,owner=0,sharesReceived=36,
                                         blocks=[dict(block=1,value=360,basis=135)]),
                                    dict(original_recipient,sharesReceived=4,
                                         blocks=[dict(block=2,value=40,basis=15)])])
                                listed = dict(records,classes=[dict(classes[0],venue="registeredExchange")],
                                    transferors=records["transferors"]+[dict(owner=4,
                                        taxpayer=dict(name="Companion",ownReturn=4))])
                                for shares in (4,5):
                                    def operating(owner,count):
                                        lot, = source_operator["lots"]
                                        return dict(source_operator,id=owner,stockValue=10*count,
                                            lots=[dict(lot,id=lot["id"] if owner==0 else 44,
                                                       value=10*count,basis=4*count)],
                                            issuedClasses=[dict(stockClass=0,shares=count,value=10*count)])
                                    changed = dict(with_purchase,assetPlan=split_plan,reporting=listed,
                                        holdings=[holding(0,36+shares),holding(2,4),holding(4,40-shares),holding(8,20)],
                                        parties=[p for p in parties if p["id"]!=0]+[operating(0,shares),operating(4,40-shares)])
                                    both = cli_json([executable,*mode],input=json.dumps(changed),text=True)["reporting"]
                                    expected = {4} if shares == 4 else {0,4}
                                    assert {t["attachToReturns"][0] for t in both["transferorStatements"]} == expected,both
                                    assert both["corporationStatement"] is None,both
                                    if shares == 5:
                                        def file_with(facts):
                                            tx = dict(changed,reporting=facts)
                                            return cli_json([executable,*mode],input=json.dumps(tx),text=True)["reporting"]
                                        for label in ("missing", "malformed", "mixed"):
                                            owners = list(listed["transferors"])
                                            if label == "missing":
                                                owners = [p for p in owners if p["owner"] != 0]
                                            elif label == "malformed":
                                                owners[0] = dict(owners[0],taxpayer=dict(name="  ",ownReturn=0))
                                            else:
                                                owners[0] = dict(owners[0],mixedListingRule="publicThreshold")
                                            checked = file_with(dict(listed,transferors=owners))
                                            assert checked["actualReview"]["code"] == (
                                                "reportMixedRule" if label == "mixed" else "reportIdentity"), checked
                                            assert [r["attachToReturns"] for r in checked["transferorStatements"]] == [[4]],checked
                                        for claimed in ([9,9],[0]):
                                            checked = file_with(dict(listed,completeAttachmentsOn=claimed))
                                            assert checked["actualReview"]["code"] == "reportAttachment",checked
                                            assert len(checked["transferorStatements"]) == 2,checked
                                            assert checked["corporationExceptionReturns"] == [],checked
                        else:
                            assert report["deemedReview"]["code"]=="deemedIssueRecords",report
                            formed = filed(dict(records,deemed304=deemed))["reporting"]
                            check_actual(formed)
                            assert formed["deemedReview"] is None,formed
                            stock_statement = formed["deemedContribution"]["corporationStatement"]
                            assert stock_statement["property"]["other"]==dict(marketValue=100,adjustedBasis=40),stock_statement
                            assert [t["name"] for t in stock_statement["counterparties"]]==["Stock seller"],stock_statement
                            no_owner = filed(dict(records,transferors=records["transferors"][:2],
                                                  deemed304=deemed))["reporting"]
                            assert no_owner["deemedReview"]["code"]=="reportIdentity",no_owner
                            wrong_shares = dict(deemed,issued=[holding(1,100//per_share)])
                            wrong_holder = filed(dict(records,deemed304=wrong_shares))["reporting"]
                            assert wrong_holder["deemedReview"]["code"]=="deemedReportShares",wrong_holder

                            before = [holding(0,control-issued-100//per_share),holding(8,100-control)]
                            early = filed(dict(records,deemed304=dict(deemed,beforeCompanion=before)))["reporting"]
                            assert early["deemedReview"] is None,early
                            earlier_stock = early["deemedContribution"]["corporationStatement"]
                            assert earlier_stock["property"]["other"] == dict(marketValue=100,adjustedBasis=40),earlier_stock
                            assert [t["name"] for t in earlier_stock["counterparties"]] == ["Stock seller"]
                            wrong = [dict(before[0],shares=before[0]["shares"]+1),*before[1:]]
                            invalid = filed(dict(records,deemed304=dict(deemed,beforeCompanion=wrong)))["reporting"]
                            assert invalid["deemedContribution"] is None, invalid
                            assert invalid["deemedReview"]["code"] == "deemedReportShares", invalid

            if route == "A" and control == 80:
                # $2,320/($2,320+$480+$100) is exactly 80%; the paid
                # stock adds another $100 to the survivor's securities.
                portfolio = [dict(owner=9,value=2320,exposure={"security":dict(issuer=77,issue=0)})]
                diversified = dict(example["investment"],existingPoolDiversifies=True)
                before = dict(tx_debt,existingAssets=portfolio,investment=diversified)
                qualifying = run(before)
                assert qualifying["merger"]["targetExchangeGain"]==0,qualifying
                amounts(qualifying["companion"],0)
                transaction = dict(before,parties=[*before["parties"],cash_seller])
                above = run(transaction)
                assert above["stockPurchase"]["code"]=="stockPurchaseOwnership",above
                assert above["formation"]["merger"]["targetExchangeGain"]==0,above
                amounts(above["formation"]["companion"],60)

    # An approved statutory merger remains outside §357(c) even when a
    # post-plan investment-company finding precludes ordinary §351.
    indebted = dict(target,debt=80,stockValue=800,issuedClasses=[issue(80,800)],
                    lots=[dict(machine,id=1,value=880,basis=40)])
    holder = dict(shareholder,sharesReceived=80,blocks=[dict(block=1,value=800,basis=150)])
    real_other = dict(subscriber,otherBoot=0,distributedAssets=None,stockValue=100,
                      issuedClasses=[issue(10,100)])
    unresolved_debt = dict(example,parties=[indebted,real_other],holdings=[holding(0,20),holding(2,80)],
                           assetPlan=dict(plan,shareholders=[holder]),reorganizationPlan=True,
                           existingAssets=[dict(owner=8,value=10_000,
                                exposure={"security":dict(issuer=50,issue=0)})],
                           investment=dict(example["investment"],laterDiversification=True))
    pending = cli_json([executable,"--v1"],input=json.dumps(unresolved_debt),text=True)
    assert pending["status"]=="assetReorganization",pending
    assert pending["merger"]["targetExchangeGain"] == 0,pending
    assert "targetDebtReview" not in pending["merger"],pending
    amounts(pending["companion"],60,amount_denominator=pending["amountDenominator"])

    # The current control register and the documentary pre-distribution
    # snapshot can diverge. The 79% companion outcome stays known without
    # an independently established exclusion of §355.
    missing_snapshot = dict(tx_debt, holdings=[holding(0,29),holding(2,50),holding(8,21)],
        assetPlan=dict(tx_debt["assetPlan"],targetPreDistributionHoldings=None))
    partial = run(missing_snapshot)
    assert partial["merger"]["targetExchangeGain"] is None,partial
    assert partial["merger"]["targetDebtReview"]["code"]=="mergerDebtSection355",partial
    amounts(partial["companion"],60,amount_denominator=partial["amountDenominator"])
    earlier_control = dict(missing_snapshot,assetPlan=dict(missing_snapshot["assetPlan"],
        targetPreDistributionHoldings=[holding(1,50),holding(8,10)]))
    confirmed_snapshot = run(earlier_control)
    assert confirmed_snapshot == partial,confirmed_snapshot
    # Two operating parcels have no room for a liability-gain basis increase.
    # Changing the joint D/355 finding can change the gain and the other
    # parcel's basis, but always preserves both identified carryover bases.
    capped = [dict(machine,id=34,value=10,basis=22),
              dict(machine,id=35,value=8,basis=8),
              dict(machine,id=1,value=262,basis=10)]
    for reverse, qualifies in product((False,True),(None,False,True)):
        parcels = list(reversed(capped)) if reverse else capped
        borrower = dict(earlier_control["parties"][0], lots=parcels, allowableLossLots=[34])
        plan_facts = dict(earlier_control["assetPlan"])
        if qualifies is not None:
            plan_facts["targetDivisiveDistribution"] = dict(issuance_finding,jointlyQualifies=qualifies)
        transaction = dict(earlier_control,parties=[borrower,earlier_control["parties"][1]],
                           assetPlan=plan_facts)
        for mode in ([],["--v1"]):
            result = cli_json([executable,*mode],input=json.dumps(transaction),text=True)
            units = result["amountDenominator"]
            assets = result["merger"]["acquiredAssets"]
            assert {a["lot"]:a["basis"] for a in assets} == {
                p["id"]:p["basis"]*units for p in parcels if qualifies is False or p["id"]!=1},result
            assert result["merger"]["targetExchangeGain"] == (
                None if qualifies is None else (40 if qualifies else 0)*units),result
            if qualifies is True:
                assert {r["lot"]: (r["lower"],r["upper"])
                        for r in result["merger"]["acquiredBasisRanges"]} == {
                            34:(22*units,22*units), 35:(8*units,8*units), 1:(10*units,50*units)}, result
                constraints = result["merger"]["acquiredBasisConstraints"]
                assert constraints["preCapGain"] == constraints["maximumTotalIncrease"] == 40 * units, constraints
                assert constraints["unusedGainRequiresParcelAtCeiling"] is True, constraints
                assert {r["lot"]: r["maximumIncrease"] for r in constraints["parcelCaps"]} == {
                    34:0,35:0,1:252*units}, constraints
            else:
                assert "acquiredBasisConstraints" not in result["merger"], result
            amounts(result["companion"],60,amount_denominator=units)

    # Unknown taxable loss on the underwater parcel cannot give the actual
    # property transferors their missing 80th vote. Only D/355 can impose the
    # $40 target gain here. Reuse the independently identified parcel bases.
    for qualifies,allowable in product((None,False,True),([], [34])):
        borrower = dict(earlier_control["parties"][0],lots=capped,allowableLossLots=allowable)
        facts = dict(earlier_control["assetPlan"])
        if qualifies is not None:
            facts["targetDivisiveDistribution"] = dict(issuance_finding,jointlyQualifies=qualifies)
        answer = run(dict(earlier_control,assetPlan=facts,parties=[borrower,earlier_control["parties"][1]]))
        assert answer["merger"]["targetExchangeGain"] == (None if qualifies is None else 40 if qualifies else 0),answer
        if qualifies is None:
            assert answer["merger"]["targetDebtReview"]["code"] == "mergerDebtSection355",answer
        amounts(answer["companion"],60,amount_denominator=answer["amountDenominator"])

    divisive = dict(issuance_finding,jointlyQualifies=True)
    target_gains = []
    for qualifies in (True,False):
        facts = dict(earlier_control["assetPlan"],
                     targetDivisiveDistribution=dict(divisive,jointlyQualifies=qualifies))
        known = run(dict(earlier_control,assetPlan=facts))
        assert known["merger"]["targetExchangeGain"]==(40 if qualifies else 0),known
        target_gains.append(known["merger"]["targetExchangeGain"])
        assert known["companion"]==partial["companion"],known
        if qualifies:
            assert known["merger"]["targetDebtReview"]["code"]=="mergerDebtBasisAllocation",known
        else:
            assert "targetDebtReview" not in known["merger"],known
    observed_input_pairs["targetDivisiveDebtGain"] = target_gains
    for impossible in (
            dict(earlier_control["assetPlan"],targetDivisiveDistribution=dict(divisive,reference=" ")),
            dict(earlier_control["assetPlan"],targetDivisiveDistribution=dict(divisive,distributionDate=20240101)),
            dict(earlier_control["assetPlan"],targetDivisiveDistribution=dict(divisive,acquirer=71)),
            dict(earlier_control["assetPlan"],targetDivisiveDistribution=divisive,
                 targetPreDistributionHoldings=[holding(1,50),holding(8,50)])):
        rejected = run(dict(earlier_control,assetPlan=impossible))
        assert rejected["kind"]=="invalid" and rejected["code"]=="mergerDivisiveDistributionFinding",rejected

    incomplete_acquisitive = dict(earlier_control["assetPlan"],targetDivisiveDistribution=divisive,
        acquisitiveTransfer=dict(earlier_control["assetPlan"]["acquisitiveTransfer"],substantiallyAll=False))
    assert run(dict(earlier_control,assetPlan=incomplete_acquisitive))["code"]=="reorganization"

    # The older C route can qualify alongside the independently established
    # earlier D and §355 distribution. For the common posting D has priority.
    c_target = dict(tx_debt["parties"][0],stockValue=192,issuedClasses=[issue(48,192)],
        lots=[dict(machine,id=1,value=272,basis=40)])
    c_party = tx_debt["parties"][1]
    c_holder = dict(shareholder,sharesReceived=48,blocks=[dict(block=1,value=192,basis=150)])
    prior_target_control = [holding(1,48),holding(8,10)]
    c_acquisitive = dict(tx_debt["assetPlan"]["acquisitiveTransfer"],
        targetGroupAfter={kind:dict(owned=48,outstanding=100) for kind in ("votes","value")})
    c_plan = dict(tx_debt["assetPlan"],shareholders=[c_holder],acquisitiveTransfer=c_acquisitive,
        targetPreDistributionHoldings=prior_target_control)
    c_and_d = dict(tx_debt,parties=[c_target,c_party],
        holdings=[holding(0,31),holding(2,48),holding(8,21)],assetPlan=c_plan)
    c_pending = run(c_and_d)
    assert c_pending["merger"]["reorganizationType"]=="C",c_pending
    priority = run(dict(c_and_d,assetPlan=dict(c_plan,targetDivisiveDistribution=divisive)))
    assert priority["merger"]["reorganizationType"]=="D",priority
    assert priority["merger"]["targetExchangeGain"]==40,priority
    assert priority["companion"]==c_pending["companion"],priority
    observed_input_pairs["divisivePriorityOverC"] = [c_pending["merger"]["reorganizationType"],
                                                    priority["merger"]["reorganizationType"]]

    # Same-date statutory cessation does not establish a distinct actual
    # controlled-company stock holding and distribution by the old target.
    contradictory_a = dict(earlier_control["assetPlan"],statutoryMerger=True,
        acquisitiveTransfer=None,targetDivisiveDistribution=divisive)
    assert run(dict(earlier_control,assetPlan=contradictory_a))["code"]=="reorganization"

    invalid_snapshot = dict(missing_snapshot,assetPlan=dict(missing_snapshot["assetPlan"],
        targetPreDistributionHoldings=[holding(1,49),holding(8,51)]))
    assert run(invalid_snapshot)["code"]=="mergerPreDistributionHoldings"
    # Without stock-purchase ownership, the pricing and actual group
    # still preserve the acquisitive D result and companion posting.
    selling_lot = dict(machine,id=35,value=100,basis=40,
                       exposure={"security":dict(issuer=71,issue=0)})
    cash_stock_seller = dict(party,id=7,stockValue=0,cash=100,lots=[selling_lot])
    mixed_debt = run(dict(tx_debt,parties=[*tx_debt["parties"],cash_stock_seller]))
    assert mixed_debt["status"]=="stockPurchaseWithFormation",mixed_debt
    assert mixed_debt["stockPurchase"]["code"]=="stockPurchaseOwnership",mixed_debt
    actual = mixed_debt["formation"]
    assert actual["merger"]["targetExchangeGain"]==0,actual
    assert "targetDebtReview" not in actual["merger"],actual
    amounts(actual["companion"],0)
    # A joint cash/stock price or an actual acquisition of merger-target
    # shares can affect the §368 plan itself and remains an integration issue.
    no_separate_price = dict(cash_stock_seller,stockValue=4,cash=96,issuedClasses=[issue(1,4)])
    joined_register = [*tx_debt["holdings"][:-1],holding(8,19),holding(7,1)]
    unresolved = run(dict(tx_debt,parties=[*tx_debt["parties"],no_separate_price],
                          holdings=joined_register,relatedAcquisition=purchase))
    assert (unresolved["kind"],unresolved["code"])==("gap","reorganization"),unresolved
    related_target = dict(cash_stock_seller,lots=[dict(selling_lot,exposure={"security":dict(issuer=1,issue=0)})])
    unresolved = run(dict(tx_debt,parties=[*tx_debt["parties"],related_target]))
    assert unresolved["code"]=="reorganization",unresolved

    # Selection of the merger leg cannot hide an invalid acquisition
    # price, duplicate identity, or a known overlap with the merger plan.
    complete_purchase = dict(purchase,redemption=redemption())
    source = dict(tx_debt,parties=[*tx_debt["parties"],cash_stock_seller],
                  relatedAcquisition=complete_purchase)
    complete = run(source)
    assert complete["status"] == "stockPurchaseWithFormation", complete
    separate_sale = complete["stockPurchase"]
    filing = dict(acquirer=dict(name="Survivor",ownReturn=9),
                  transferors=[dict(owner=o,taxpayer=dict(name=str(o),ownReturn=o)) for o in (0,1,7)],
                  classes=[dict(stockClass=0,valuePerShare=per_share,venue="neither")],
                  rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    for changes, expected in ((dict(commonRequirements=False), "reorganization"),
                              (dict(commonRequirements=None), "mergerFindings")):
        pending_plan = dict(source, assetPlan=dict(source["assetPlan"], **changes))
        for mode in ([], ["--v1"]):
            compound = cli_json([executable,*mode],input=json.dumps(pending_plan),text=True)
            assert compound["status"] == "stockPurchaseWithFormation", compound
            assert compound["stockPurchase"] == separate_sale, compound
            assert compound["formation"]["code"] == expected, compound
            filed = cli_json([executable,*mode],input=json.dumps(dict(pending_plan,reporting=filing)),text=True)
            report = filed.pop("reporting")
            assert filed == compound, filed
            assert report["actualReview"]["code"] == expected, report
    # A rejected merger register is still an input error even when the sale is complete.
    bad_target = run(dict(source, assetPlan=dict(source["assetPlan"], target=999)))
    assert (bad_target["kind"], bad_target["code"]) == ("invalid", "mergerTarget"), bad_target
    malformed_price = dict(source,parties=[*tx_debt["parties"],dict(cash_stock_seller,cash=99)])
    malformed_owner = dict(source,parties=[*source["parties"],dict(cash_stock_seller,
        lots=[dict(selling_lot,id=36)])])
    malformed_lot = dict(source,parties=[*tx_debt["parties"],dict(cash_stock_seller,
        lots=[dict(selling_lot,id=1)])],relatedAcquisition=dict(complete_purchase,lot=1))
    overlap = dict(source,parties=[*tx_debt["parties"],related_target],
                   relatedAcquisition=dict(complete_purchase,issuer=1))
    for mode in ([],["--v1"]):
        for transaction, kind, code in (
                (malformed_price,"invalid","relatedPrice"),
                (malformed_owner,"invalid","transferorIdentity"),
                (malformed_lot,"invalid","lotIdentity"),
                (overlap,"gap","reorganization")):
            failed = cli_json([executable,*mode],input=json.dumps(transaction),text=True)
            assert (failed["kind"],failed["code"])==(kind,code),failed



    print("V1 triangular merger, separate foreign transfer, court share distributions and A/C/D merger companion boot passed")


if __name__ == "__main__":
    check_v1_compound(Path(sys.argv[1]).resolve())
