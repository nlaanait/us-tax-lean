"""Public CLI regressions for closing gain before installment timing."""

import json
import sys
from fractions import Fraction
from pathlib import Path


def check_exchange_gain(executable: Path) -> None:
    from check_cli import cli_json, observed_input_pairs

    template = cli_json([executable, "--example"])
    base, = template["parties"]
    proto, = base["lots"]

    def asset(lot, value, basis, exposure=None):
        return dict(proto, id=lot, value=value, basis=basis,
                    exposure=exposure or {"operating": {"identity": lot}})

    def holds(*owners):
        return [dict(owner=owner, stockClass=0, shares=count, votesPerShare=1)
                for owner, count in owners]

    holdings = holds((0, 80), (1, 20))

    def run(*parties, audit=False, **fields):
        subject = dict(template, parties=list(parties), holdings=holdings) | fields
        return cli_json([executable, "--v1"] if audit else [executable], input=json.dumps(subject), text=True)

    def gain(result, owner=0, denominator=None):
        denominator = denominator or result.get("amountDenominator", 1)
        for key in ["postings", "qualifiedPostings", "pendingPostings"]:
            for posting in result.get(key, []):
                if posting["owner"] == owner and posting.get("exchangeGain") is not None:
                    row = posting["exchangeGain"]
                    b, c, total = [Fraction(row[field], denominator)
                                   for field in ("section351b", "section357c", "total")]
                    assert total == b + c
                    return b, row["section357bApplies"], c, total
        if "companion" in result:
            return gain(result["companion"], owner, denominator)
        raise AssertionError(result)

    def note(lot_principal, debt=0, collection=20270630, proposal=True):
        return dict(due=20270630, useProposed351=proposal, lots=[
            dict(lot=lot, principal=principal, qualifyingDebt=debt if principal else 0,
                 otherDebt=0, sellingCosts=0, recapture=0, method="eligible",
                 receipts=[dict(date=collection, principal=principal, interestIncome=0)]
                 if principal else [])
            for lot, principal in lot_principal])

    def earnout(lot, right=10, lapsed=False, **extra):
        years = [dict(year=2025, principal=0, interest=0)]
        if lapsed:
            years.append(dict(year=2026, principal=0, interest=0))
        return dict(lot=lot, rightValue=right, qualifyingDebt=0, sellingCosts=0, recapture=0,
                    years=years, terms={"maximum": {"grossPrice": 120}},
                    ended=lapsed, buyerRightCost=right, **extra)

    # §§351(b), 357(a)–(c). The liability result belongs to the transferor.
    for basis, expected in [(120, 0), (40, 20)]:
        p = dict(base, lots=[asset(0, 100, basis)], stockValue=80, cash=20)
        assert gain(run(p)) == (expected, False, 0, expected)
    for avoidance, expected in [(False, 0), (True, 20)]:
        p = dict(base, lots=[asset(0, 100, 40)], stockValue=80, cash=0,
                 debt=20, avoidance=avoidance)
        result = run(p)
        assert gain(result) == (expected, avoidance, 0, expected)
        assert result["postings"][0]["exchangeGain"]["section357bDeemedMoney"] == expected
    p = dict(base, lots=[asset(0, 40, 40, "money"), asset(1, 160, 0)],
             stockValue=120, cash=0, debt=80)
    unresolved = run(p)
    assert unresolved["pendingPostings"][0]["settlementReview"]["code"] == "liabilityWeights"
    assert gain(unresolved) == gain(run(dict(p, debtAllocation=[[0, 0], [1, 80]]))) == (0, False, 40, 40)
    p = dict(base, lots=[asset(0, 100, 40)], stockValue=80, cash=0, otherBoot=20)
    pending = run(p)
    assert pending["pendingPostings"][0]["settlementReview"]["code"] == "corporateBootBasis"
    assert gain(pending) == gain(run(dict(p, bootBasisToCorporation=15))) == (20, False, 0, 20)
    other = dict(base,id=1,lots=[asset(1,80,20)],stockValue=80,cash=0)
    records = dict(acquirer=dict(name="Issuer",ownReturn=9),
        transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i+1)) for i in (0,1)],
        classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    combined = run(p,other,holdings=holds((0,80),(1,80)),reporting=records)
    assert combined["status"] == "qualifiedGainPending", combined
    filed = combined["reporting"]
    assert filed["actualReview"]["code"] == "corporateBootBasis", filed
    assert filed["corporationStatement"] is None, filed
    known, = filed["transferorStatements"]
    assert known["subject"]["name"] == "1", known
    assert known["property"]["other"] == dict(marketValue=80,adjustedBasis=20), known

    # The transferor's gain does not use the issuer's adjusted basis in
    # the boot property. Its own taxable disposition remains under review.
    for boot_value in (10,20,30):
        property = dict(p,stockValue=100-boot_value,otherBoot=boot_value,
                        issuedClasses=[dict(stockClass=0,shares=20,value=100-boot_value)])
        for boot_basis in (None,0,boot_value-5,boot_value+4):
            facts = dict(property,bootBasisToCorporation=boot_basis)
            for audit in (False,True):
                failed = run(facts,holdings=holds((0,79),(1,21)),audit=audit)
                assert failed["status"] == "taxable", failed
                posting, = failed["postings"]
                units = failed["amountDenominator"]
                assert posting["assetResults"] == [dict(lot=0,recognized=60*units,corporateBasis=100*units)]
                assert posting["bootPropertyBasis"] == boot_value*units
                assert posting["stockCost"] == (100-boot_value)*units
                if audit and boot_value == 20 and boot_basis in (None, 15):
                    value = posting["corporateBootRealized"]
                    observed_input_pairs.setdefault("taxableIssuerBootBasis", []).append(
                        None if value is None else int(Fraction(value, units)))
                if boot_basis is None:
                    assert posting["corporateBootRealized"] is None
                    issue = posting["corporateBootRealizedReview"]
                    assert (issue["kind"],issue["code"],issue["authority"]) == ("missing","taxableBootBasis","§1001")
                else:
                    assert posting["corporateBootRealized"] == (boot_value-boot_basis)*units
                    assert "corporateBootRealizedReview" not in posting
                qualified = run(facts,audit=audit)
                assert gain(qualified) == (boot_value,False,0,boot_value)
                if boot_basis is None:
                    waiting, = qualified["pendingPostings"]
                    assert waiting["settlementReview"]["code"] == "corporateBootBasis"
                else:
                    qualified_posting, = qualified["postings"]
                    assert qualified_posting["corporateBootGain"] == max(0,boot_value-boot_basis)

        incoming = dict(property,distributedAssets=[dict(lot=9,value=boot_value,basis=boot_value+4)])
        itemized, = run(incoming,holdings=holds((0,79),(1,21)),audit=True)["postings"]
        assert itemized["corporateBootRealized"] == -4
        assert "corporateBootRealizedReview" not in itemized
        for malformed in (dict(incoming,bootBasisToCorporation=25+boot_value),
                          dict(incoming,distributedAssets=[dict(lot=9,value=boot_value+1,basis=1)])):
            invalid = run(malformed,holdings=holds((0,79),(1,21)),audit=True)
            assert (invalid["kind"],invalid["code"]) == ("invalid","distributedAssetTotals"), invalid

    other_owner = dict(base,id=2,lots=[asset(2,70,20)],stockValue=70,cash=0,
                       issuedClasses=[dict(stockClass=0,shares=9,value=70)])
    for contributors in ((p,other_owner),(other_owner,p)):
        taxable = run(*contributors,holdings=holds((0,70),(2,9),(1,21)),audit=True)
        assert taxable["status"] == "taxable", taxable
        first, second = sorted(taxable["postings"],key=lambda row: row["owner"])
        assert first["assetResults"] == [dict(lot=0,recognized=60,corporateBasis=100)]
        assert first["corporateBootRealizedReview"]["code"] == "taxableBootBasis", first
        assert second["assetResults"] == [dict(lot=2,recognized=50,corporateBasis=70)]
        assert second["corporateBootRealized"] == 0 and "corporateBootRealizedReview" not in second

    # The note's collection dates can change recognition timing, including actual
    # payment at closing. The pre-installment statutory components stay fixed.
    for debt, excess in [(40, 0), (70, 30)]:
        for collection in [20250630, 20260630, 20270630]:
            p = dict(base, lots=[asset(0, 100, 40)], stockValue=90-debt,
                     cash=0, otherBoot=10, debt=debt,
                     purchaseNote=note([(0, 10)], debt, collection))
            result = run(p)
            assert gain(result) == (10, False, excess, 10+excess)
            posting, = result["postings"]
            timing, = posting["installment"]
            immediately = 10 if collection == 20250630 else 0
            assert timing["closingGain"] == excess+immediately and timing["issueNoteBasis"] == immediately, result
            assert posting["aggregateStockBasis"] == 40-debt+excess, result
            assert posting["lots"][0]["corporateBasis"] == 40+excess+immediately, result
            if collection != 20250630:
                assert [row["gain"] for row in timing["years"]] == [excess,10], timing
                assert [row["corporateBasisBeforeRecovery"] for row in timing["years"]] == [40+excess,50+excess], timing
                without = run(dict(p,purchaseNote=dict(p["purchaseNote"],useProposed351=False)))
                assert without["pendingPostings"][0]["settlementReview"]["code"] == "qualifiedInstallment"
    leveraged = dict(base, lots=[asset(0, 100, 40)], stockValue=20, cash=0, otherBoot=10,
                     debt=70, purchaseNote=note([(0, 10)], 70))
    second = dict(base, id=2, lots=[asset(2, 20, 10)], stockValue=20, cash=0)
    table = holds((0, 80), (1, 15), (2, 5))
    for people in [(leveraged, second), (second, leveraged)]:
        companion = run(*people, holdings=table)
        assert gain(companion) == (10, False, 30, 40)
        assert gain(companion, owner=2) == (0, False, 0, 0)

    # An independent $40 sale includes its own cash and the traced note or
    # contingent right in the applicable version. Changing the trace moves
    # the instrument out of the $100 equipment exchange.
    for finance_sale in [False, True]:
        terms = dict(recourseAssumed=0, nonrecourseSubjectTo=0, purchasedLots=[1])
        principal = 20
        p = dict(base, lots=[asset(0, 100, 30), asset(1, 40, 10)],
                 stockValue=100 if finance_sale else 80,
                 cash=20 if finance_sale else 40, otherBoot=20,
                 operatingPurchaseDebt=terms,
                 purchaseNote=note([(0, 0 if finance_sale else principal),
                                    (1, principal if finance_sale else 0)]))
        outcome = run(p)
        sale, = outcome["purchases"]
        companion, = outcome["companion"]["postings"]
        assert outcome["status"] == "operatingAssetPurchase"
        assert gain(outcome) == ((0, False, 0, 0) if finance_sale else (20, False, 0, 20))
        finance_rows = sale["installment"] + companion["installment"]
        assert [(f["lot"], f["method"]) for f in finance_rows] == [
            (1, "taxableInstallment") if finance_sale else (0, "proposed351_1984")]
        assert sum(f["years"][-1]["payments"] for f in finance_rows) == principal*outcome["amountDenominator"]

        p = dict(p, stockValue=100 if finance_sale else 90,
                 cash=30 if finance_sale else 40, otherBoot=10, purchaseNote=None,
                 earnouts=[earnout(1 if finance_sale else 0)])
        outcome = run(p)
        assert gain(outcome) == ((0, False, 0, 0) if finance_sale else (10, False, 0, 10))
        sale, = outcome["purchases"]
        assert [f["lot"] for f in sale["contingentSales"]] == ([1] if finance_sale else [])
        if finance_sale:
            no_annual_schedule = run(dict(p, earnouts=[dict(earnout(1), years=[])]))
            assert gain(no_annual_schedule) == gain(outcome)
            pending_sale, = no_annual_schedule["purchases"]
            assert pending_sale["assetResults"] == []
            assert pending_sale["contingentSaleReviews"][0]["review"]["code"] == "earnoutCollectionRecords"
            realized, = pending_sale["preInstallmentRealized"]
            assert realized["lot"] == 1
            assert Fraction(realized["realized"], no_annual_schedule["amountDenominator"]) == 30
            invalid_schedule = run(dict(p, earnouts=[dict(earnout(1), years=[
                dict(year=2026, principal=0, interest=0)])]))
            assert invalid_schedule["code"] == "earnoutRecords"

    # Only the right's closing FMV is disputed. The same shares remain issued,
    # and their value adjusts so each endpoint still supplies $100 of price.
    for lapsed in [False, True]:
        p = dict(base, lots=[asset(0, 100, 30)], stockValue=90,
                 cash=0, otherBoot=10, earnouts=[earnout(0, lapsed=lapsed)])
        assert gain(run(p)) == (10, False, 0, 10)
        disputed = run(dict(p, earnouts=[earnout(0, lapsed=lapsed, rightValueLower=6)]))
        assert disputed["status"] == "contingentRightValueRange"
        denominator = disputed["amountDenominator"]
        for amount, key in [(6, "atLower"), (10, "atUpper")]:
            completed = run(dict(p, stockValue=100-amount, otherBoot=amount,
                                 earnouts=[earnout(0, right=amount, lapsed=lapsed)]))
            assert gain(disputed[key], denominator=denominator) == gain(completed) == (
                amount, False, 0, amount)
    records = dict(acquirer=dict(name="Issuer",ownReturn=9),
        transferors=[dict(owner=0,taxpayer=dict(name="Owner",ownReturn=8))],
        classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    disputed = dict(p,earnouts=[earnout(0,rightValueLower=6)])
    interval = run(disputed,reporting=dict(records,grandfatheredAgreement=True))
    assert interval["status"] == "contingentRightValueRange", interval
    filed = interval["reporting"]
    assert filed["actualReview"] is None, filed
    corp = filed["corporationStatement"]
    assert corp["grandfatheredProperty"] == dict(marketValue=100,adjustedBasis=30), corp
    assert filed["transferorStatements"][0]["grandfatheredProperty"] == corp["grandfatheredProperty"], filed
    modern = run(disputed,reporting=records)
    assert modern["reporting"]["code"] == "compoundReporting", modern
    without_collections = dict(p, earnouts=[dict(earnout(0), years=[])])
    assert gain(run(without_collections)) == (10, False, 0, 10)
    inverted_range = dict(p, earnouts=[earnout(0, rightValueLower=11)])
    assert run(inverted_range)["code"] == "earnoutValueRange"

    # The binding contract protects the transfer to which it applies. Moving
    # the protection leaves the equipment's fixed sale price unchanged.
    old = dict(bindingSince=19970608, written=True, continuouslyBinding=True,
               fixesPropertyAmount=True, pursuant=True)
    for note_paid in [False, True]:
        for protected in [0, 1]:
            money = dict(base, lots=[asset(0, 81, 81, "money")], stockValue=81,
                         cash=0, investmentContract=old if protected == 0 else None)
            equipment = dict(base, id=1, lots=[asset(1, 19, 1)],
                             stockValue=18 if note_paid else 19, cash=0,
                             otherBoot=1 if note_paid else 0,
                             purchaseNote=note([(1, 1)]) if note_paid else None,
                             investmentContract=old if protected == 1 else None)
            result = run(money, equipment, holdings=holds((0, 81), (1, 19)))
            if protected == 1:
                assert gain(result, owner=1) == (int(note_paid), False, 0, int(note_paid))
            else:
                sale, = result["taxablePostings"]
                assert sale["owner"] == 1
                if note_paid:
                    realized, = sale["preInstallmentRealized"]
                else:
                    realized, = sale["assetResults"]
                assert Fraction(realized.get("realized", realized.get("recognized")),
                                result["amountDenominator"]) == 18
    for protected in [0, 1]:
        p = dict(base, lots=[asset(0, 81, 81, "money"), asset(1, 19, 1)],
                 stockValue=99, cash=0, otherBoot=1, investmentContract=old,
                 investmentContractLots=[protected], purchaseNote=note([(0, 0), (1, 1)]))
        result = run(p, investment=dict(template["investment"], laterDiversification=True))
        assert result["status"] == "mixed", result
        assert gain(result) == (protected, False, 0, protected)
        qualified, = result["qualifiedPostings"]
        taxable, = result["taxablePostings"]
        schedules = qualified["installment"] + taxable["installment"]
        assert [r["lot"] for r in schedules] == [1]

    # The $2 contingent right pays only for the $19 machine. The transfer
    # covered by the binding contract determines which regime takes that right.
    pool = dict(template["investment"], laterDiversification=True)
    for protected in (0, 1):
        def contract_with_right(amount, **terms):
            return dict(base, lots=[asset(0, 81, 81, "money"), asset(1, 19, 1)],
                        stockValue=100-amount, cash=0, otherBoot=amount,
                        earnouts=[earnout(1, right=amount) | terms], investmentContract=old,
                        investmentContractLots=[protected])

        def check_price(out, amount, units):
            assert gain(out, denominator=units) == (protected*amount, False, 0, protected*amount)
            if protected == 1:
                pending, = out["pendingPostings"]
                assert pending["settlementReview"]["code"] == "qualifiedInstallment"
                mixed = out["companion"]
                qualifying = pending
            else:
                mixed = out
                qualifying, = mixed["qualifiedPostings"]
            taxable, = mixed["taxablePostings"]
            for posting, lot_id in [(qualifying, protected), (taxable, 1-protected)]:
                trace = posting["section351Trace"]
                assert trace["propertyLots"] == [lot_id]
                assert trace["contingentRightLots"] == ([1] if lot_id == 1 else [])
                assert Fraction(trace["otherBoot"], units) == (amount if lot_id == 1 else 0)
            if protected == 0:
                realized, = taxable["preInstallmentRealized"]
                assert realized["lot"] == 1 and Fraction(realized["realized"], units) == 18
            return taxable

        for amount in (1, 2):
            answer = run(contract_with_right(amount), audit=True, investment=pool)
            check_price(answer, amount, answer["amountDenominator"])
        missing = run(contract_with_right(2, years=[]), audit=True, investment=pool)
        taxable = check_price(missing, 2, missing["amountDenominator"])
        if protected == 0:
            review, = taxable["contingentSaleReviews"]
            assert review["lot"] == 1 and review["review"]["code"] == "earnoutCollectionRecords"
        interval = run(contract_with_right(2, rightValueLower=1), audit=True, investment=pool)
        assert interval["status"] == "contingentRightValueRange"
        for key, amount in [("atLower", 1), ("atUpper", 2)]:
            check_price(interval[key], amount, interval["amountDenominator"])
        for obligation in ("purchaseNote", "earnout"):
            financed = contract_with_right(2, qualifyingDebt=4)
            financed.update(stockValue=94, debt=4)
            if obligation == "purchaseNote":
                financed.pop("earnouts")
                financed["purchaseNote"] = note([(0, 0), (1, 2)], debt=4)
            result = run(financed, audit=True, investment=pool)
            explicit = dict(financed, debtAllocation=[[0, 0], [1, 4]])
            assert result == run(explicit, audit=True, investment=pool)
            assert gain(result) == (2*protected, False, 3*protected, 5*protected)
            inconsistent = dict(financed, debtAllocation=[[0, 4], [1, 0]])
            assert run(inconsistent, investment=pool)["code"] == (
                "noteDebtTrace" if obligation == "purchaseNote" else "earnoutTrace")
        # Both parcels have a separately priced right. Each side receives its own
        # contract and runs its own sale or formation calculations.
        two_rights = contract_with_right(2)
        two_rights.update(stockValue=95, otherBoot=5,
                          earnouts=[earnout(0, right=3), earnout(1, right=2)])
        answer = run(two_rights, audit=True, investment=pool)
        pending, = answer["pendingPostings"]
        taxable, = answer["companion"]["taxablePostings"]
        for posting, target in [(pending, protected), (taxable, 1-protected)]:
            trace = posting["section351Trace"]
            assert trace["contingentRightLots"] == trace["propertyLots"] == [target]
            assert Fraction(trace["otherBoot"], answer["amountDenominator"]) == (2 if target else 3)
        collection, = taxable["contingentSales"]
        assert collection["lot"] == 1-protected
        assert gain(answer) == (2*protected, False, 0, 2*protected)

    # Exhaust the nonempty proper contract subsets of three parcels. The
    # second machine has only $1 built-in gain to cap its $3 of boot.
    parcels = [asset(0, 81, 81, "money"), asset(1, 10, 1), asset(2, 9, 8)]
    for mask in range(1, 7):
        protected_ids = [lot_id for lot_id in range(3) if mask & (1 << lot_id)]
        taxable_ids = set(range(3)) - set(protected_ids)
        for prices in ({1: 2}, {2: 3}, {1: 2, 2: 3}):
            p = dict(base, lots=parcels, stockValue=100-sum(prices.values()),
                     cash=0, otherBoot=sum(prices.values()), investmentContract=old,
                     investmentContractLots=protected_ids,
                     earnouts=[earnout(lot_id, right=value) for lot_id, value in prices.items()])
            answer = run(p, audit=True, investment=pool)
            units = answer["amountDenominator"]
            expected_gain = sum(min(prices.get(i, 0), parcels[i]["value"]-parcels[i]["basis"])
                                for i in protected_ids)
            assert gain(answer) == (expected_gain, False, 0, expected_gain)
            mixed = answer.get("companion", answer)
            qualified, = answer.get("pendingPostings", mixed["qualifiedPostings"])
            taxable, = mixed["taxablePostings"]
            for posting, ids in [(qualified, set(protected_ids)), (taxable, taxable_ids)]:
                trace = posting["section351Trace"]
                assert set(trace["propertyLots"]) == ids
                assert set(trace["contingentRightLots"]) == ids.intersection(prices)
                assert Fraction(trace["otherBoot"], units) == sum(prices.get(i, 0) for i in ids)
            realized = {r["lot"]: Fraction(r["realized"], units) for r in taxable["preInstallmentRealized"]}
            assert realized == {i: parcels[i]["value"]-parcels[i]["basis"] for i in taxable_ids if i in prices}
    print("V1 gain components, aggregate liabilities, split financing, contingent values and binding contracts passed")


if __name__ == "__main__":
    check_exchange_gain(Path(sys.argv[1]))
