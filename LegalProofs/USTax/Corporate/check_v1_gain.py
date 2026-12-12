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
    for allocation in ([], [[0, 0], [1, 80]]):
        attributed = run(dict(p, debtAllocation=allocation))
        assert gain(attributed) == (0, False, 40, 40), attributed
        posting, = attributed["pendingPostings"]
        assert posting["settlementReview"]["code"] == "domesticExcessLiabilityBasis", attributed
        units = attributed["amountDenominator"]
        assert posting["aggregateStockBasis"] == 0, posting
        assert posting["section357cByLot"] == [[0, 0], [1, 40 * units]], posting
        assert posting["corporateBasisRanges"] == [
            dict(lot=0, lower=40 * units, upper=40 * units),
            dict(lot=1, lower=0, upper=40 * units),
        ], posting

        constraints = posting["corporateBasisConstraints"]
        assert constraints["preCapGain"] == 40 * units == constraints["maximumTotalIncrease"], constraints
        assert constraints["unusedGainRequiresParcelAtCeiling"] is True, constraints
        assert constraints["parcelCaps"] == [
            dict(lot=0,basisBeforeLiabilityGain=40*units,maximumIncrease=0),
            dict(lot=1,basisBeforeLiabilityGain=0,maximumIncrease=160*units),
        ], constraints

    for lots in ([asset(0, 40, 40, "money"), asset(1, 7, 0), asset(2, 153, 0)],
                 [asset(2, 153, 0), asset(1, 7, 0), asset(0, 40, 40, "money")]):
        competing = run(dict(p, lots=lots, debtAllocation=[[0, 0], [1, 0], [2, 80]]))
        assert gain(competing) == (0, False, 40, 40), competing
        posting, = competing["pendingPostings"]
        units = competing["amountDenominator"]
        assert posting["aggregateStockBasis"] == 0 and posting["section357cByLot"] == [[0, 0]], posting
        assert {b["lot"]: (Fraction(b["lower"], units), Fraction(b["upper"], units))
                for b in posting["corporateBasisRanges"]} == {0: (40, 40), 1: (0, 7), 2: (0, 40)}, posting

    no_excess = run(dict(p, stockValue=180, debt=20, debtAllocation=[[0, 0], [1, 20]]))
    assert gain(no_excess) == (0, False, 0, 0), no_excess
    complete, = no_excess["postings"]
    units = no_excess["amountDenominator"]
    assert complete["aggregateStockBasis"] == 20 * units, complete
    assert [row["corporateBasis"] for row in complete["lots"]] == [40 * units, 0], complete
    assert "corporateBasisConstraints" not in complete, complete

    mixed_values = run(dict(p, lots=[p["lots"][0], asset(1, 140, 0), asset(2, 20, 20)],
                            debtAllocation=[[0, 0], [1, 80], [2, 0]]))
    assert gain(mixed_values) == (0, False, 20, 20), mixed_values
    posting, = mixed_values["pendingPostings"]
    units = mixed_values["amountDenominator"]
    assert posting["section357cByLot"] == [[0, 0]], posting
    assert posting["corporateBasisRanges"] == [
        dict(lot=0, lower=40 * units, upper=40 * units),
        dict(lot=1, lower=0, upper=20 * units),
        dict(lot=2, lower=20 * units, upper=20 * units),
    ], posting

    # The same attribution applies to an appreciated security, regardless
    # of whether boot is money or a separately valued item of other property.
    security = asset(1, 160, 0, {"security": {"issuer": 2, "issue": 0}})
    for cash, boot, corporate_basis in ((0, 0, None), (20, 0, None),
                                        (0, 20, 13), (0, 20, None)):
        owner = dict(p, lots=[p["lots"][0], security], cash=cash, otherBoot=boot,
                     stockValue=120-cash-boot, debtAllocation=[[0, 0], [1, 80]],
                     bootBasisToCorporation=corporate_basis,
                     issuedClasses=[dict(stockClass=0, shares=80, value=120-cash-boot)])
        result = run(owner, audit=True)
        posting, = result["pendingPostings"]
        units = result["amountDenominator"]
        boot_gain = 16 if cash or boot else 0
        assert gain(result) == (boot_gain, False, 40, 40 + boot_gain), result
        assert posting["section357cByLot"] == [[0, 0], [1, 40 * units]], posting
        assert posting["knownLots"] == [
            dict(lot=0, section351b=0, stockAcquired=template["date"], assetAcquired=proto["acquired"]),
            dict(lot=1, section351b=boot_gain * units, stockAcquired=proto["acquired"],
                 assetAcquired=proto["acquired"]),
        ], posting
        assert posting["stockClasses"] == [dict(stockClass=0, shares=80, basis=0)], posting
        assert posting["section351Trace"]["route"] == "qualified", posting
        assert posting["aggregateStockBasis"] == 0 and posting["bootPropertyBasis"] == boot * units, posting
        assert posting["corporateBasisRanges"][1] == dict(lot=1, lower=boot_gain * units,
                upper=(40 + boot_gain) * units), posting
        if boot and corporate_basis is None:
            assert posting["corporateBootGain"] is None, posting
            assert posting["corporateBootGainReview"]["code"] == "corporateBootBasis", posting
        else:
            assert posting["corporateBootGain"] == (boot - (corporate_basis or 0)) * units, posting
        assert run(dict(owner, debtAllocation=[[0, 0], [1, 81]]))["code"] == "liabilityAllocation"
        assert run(dict(owner, issuedClasses=[dict(stockClass=0, shares=80, value=1)]))["code"] == "issuedClassValue"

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

    # Inside basis review does not control the filing's pre-transfer amounts.
    currency_exchange = dict(base, lots=[asset(0, 40, 40, "money"), asset(1, 160, 0)],
                             stockValue=120, cash=0, debt=80)
    companion = dict(other, lots=[asset(3, 80, 20)])
    currency_records = dict(records, transferors=[
        dict(owner=0, taxpayer=dict(name="Cash and machine contributor", taxId="M", ownReturn=4)),
        dict(owner=1, taxpayer=dict(name="Equipment contributor", taxId="E", ownReturn=5)),
    ], rulings=[dict(controlNumber="202501001", date=20250501)])
    for loan_trace in ([], [[0, 0], [1, 80]]):
        tx = dict(currency_exchange, debtAllocation=loan_trace)
        plain = run(tx, companion, audit=True)
        with_filing = run(tx, companion, audit=True, reporting=currency_records)
        filed = with_filing.pop("reporting")
        assert with_filing == plain and filed["actualReview"] is None, filed
        statements = {row["subject"]["taxId"]: row for row in filed["transferorStatements"]}
        machine, equipment = statements["M"], statements["E"]
        assert machine["attachToReturns"] == [4] and equipment["attachToReturns"] == [5], statements
        assert machine["rulings"] == currency_records["rulings"], machine
        assert machine["transferDates"] == [template["date"]], machine
        assert machine["property"]["recognized"] == dict(marketValue=160, adjustedBasis=0), machine
        assert machine["property"]["other"] == dict(marketValue=40, adjustedBasis=40), machine
        assert equipment["property"]["other"] == dict(marketValue=80, adjustedBasis=20), equipment
        corp = filed["corporationStatement"]
        assert corp["attachToReturns"] == [9] and corp["property"]["recognized"] == machine["property"]["recognized"], corp
        assert corp["property"]["other"] == dict(marketValue=120, adjustedBasis=60), corp

    as_single = dict(currency_records, transferors=currency_records["transferors"][:1])
    sole = run(currency_exchange, holdings=holds((0, 100)), reporting=as_single)["reporting"]
    assert sole["actualReview"] is None and sole["corporationStatement"]["property"]["recognized"] == dict(
        marketValue=160, adjustedBasis=0), sole
    with_basis = dict(currency_exchange, lots=[asset(0, 40, 40, "money"), asset(1, 160, 20)])
    posted_basis = run(with_basis, holdings=holds((0, 100)), reporting=as_single)["reporting"]
    assert posted_basis["corporationStatement"]["property"]["recognized"] == dict(
        marketValue=160, adjustedBasis=20), posted_basis

    exception_facts = dict(as_single, acquirer=dict(name="Issuer", ownReturn=4), completeAttachmentsOn=[4])
    exc = run(currency_exchange, holdings=holds((0, 100)), reporting=exception_facts)["reporting"]
    assert exc["actualReview"] is None and exc["corporationStatement"] is None and exc["corporationExceptionReturns"] == [4], exc
    bad_attachment = run(currency_exchange, holdings=holds((0, 100)),
                         reporting=dict(as_single, completeAttachmentsOn=[9]))["reporting"]
    assert bad_attachment["code"] == "reportAttachment", bad_attachment

    competing_tx = dict(currency_exchange, lots=[asset(0, 40, 40, "money"),
                                                asset(1, 7, 0), asset(2, 153, 20)])
    plain = run(competing_tx, companion, audit=True)
    with_filing = run(competing_tx, companion, audit=True, reporting=currency_records)
    competing_filing = with_filing.pop("reporting")
    assert with_filing == plain and competing_filing["actualReview"]["code"] == "domesticExcessLiabilityBasis"
    assert competing_filing["corporationStatement"] is None, competing_filing
    statements = {row["subject"]["taxId"]: row for row in competing_filing["transferorStatements"]}
    assert statements["M"]["property"]["other"] == dict(marketValue=40, adjustedBasis=40), statements
    assert statements["M"]["property"]["recognized"] == dict(marketValue=0, adjustedBasis=0), statements
    assert statements["E"]["property"]["other"] == dict(marketValue=80, adjustedBasis=20), statements
    missing_owner = dict(currency_records, transferors=currency_records["transferors"][1:])
    unaffected = run(competing_tx, companion, reporting=missing_owner)["reporting"]
    assert unaffected["actualReview"]["code"] == "reportIdentity", unaffected
    assert [row["subject"]["taxId"] for row in unaffected["transferorStatements"]] == ["E"], unaffected

    # Positive proportional boot on both appreciated parcels settles the
    # filing categories even while their excess-liability gain split is open.
    boot_tx = dict(competing_tx, cash=20, stockValue=100, debtAllocation=[[0, 0], [1, 0], [2, 80]])
    plain = run(boot_tx, companion, audit=True)
    with_filing = run(boot_tx, companion, audit=True, reporting=currency_records)
    boot_filing = with_filing.pop("reporting")
    assert with_filing == plain and boot_filing["actualReview"] is None, boot_filing
    assert gain(plain) == (16, False, 20, 36), plain
    assert plain["amountDenominator"] > 1, plain
    statements = {row["subject"]["taxId"]: row for row in boot_filing["transferorStatements"]}
    assert statements["M"]["property"]["recognized"] == dict(marketValue=160, adjustedBasis=20), statements
    assert statements["M"]["property"]["other"] == dict(marketValue=40, adjustedBasis=40), statements
    assert boot_filing["corporationStatement"]["property"]["recognized"] == dict(
        marketValue=160, adjustedBasis=20), boot_filing
    assert boot_filing["amountDenominator"] == 1, boot_filing

    # Electing out keeps the note boot current. The machine also carries
    # the entire excess liability gain, while the face-value currency has none.
    elected = note([(0, 0), (1, 20)], debt=80, proposal=False)
    elected["lots"][1].update(method="electedOut", receipts=[
        dict(date=20251220, principal=5, interestIncome=0),
        dict(date=20270630, principal=15, interestIncome=2),
    ])
    elected_tx = dict(currency_exchange, stockValue=100, otherBoot=20, purchaseNote=elected,
                      debtAllocation=[[0, 0], [1, 80]])
    plain = run(elected_tx, companion)
    submitted = run(elected_tx, companion, reporting=currency_records)
    elected_filing = submitted.pop("reporting")
    assert submitted == plain and plain["status"] == "qualifiedGainPending", plain
    assert gain(plain) == (20, False, 40, 60), plain
    elected_row, = plain["pendingPostings"]
    assert elected_row["section357cByLot"] == [[0, 0], [1, 40]], elected_row
    assert {r["lot"]: r["section351b"] for r in elected_row["knownLots"]} == {0: 0, 1: 20}, elected_row
    assert elected_row["settlementReview"]["code"] == "domesticExcessLiabilityBasis", elected_row
    assert elected_row["aggregateStockBasis"] == 0 and elected_row["bootPropertyBasis"] == 20, elected_row
    assert elected_row["corporateBootGain"] == 0, elected_row
    assert elected_row["corporateBasisRanges"] == [
        dict(lot=0, lower=40, upper=40), dict(lot=1, lower=20, upper=60)], elected_row
    schedule, = elected_row["installment"]
    assert schedule["method"] == "qualifiedElectedOut" and schedule["lot"] == 1, schedule
    assert (schedule["closingGain"], schedule["issueNoteBasis"], schedule["closingNoteBasis"]) == (60, 20, 20), schedule
    assert [(r["year"], r["payments"], r["gain"], r["remainingNoteBasis"], r["interestIncome"])
            for r in schedule["years"]] == [(2025, 5, 60, 15, 0), (2027, 15, 0, 0, 2)], schedule
    assert elected_filing["actualReview"] is None, elected_filing
    machine = next(r for r in elected_filing["transferorStatements"] if r["subject"]["taxId"] == "M")
    assert machine["property"]["other"] == dict(marketValue=40, adjustedBasis=40), machine
    assert machine["property"]["recognized"] == dict(marketValue=160, adjustedBasis=0), machine
    assert elected_filing["corporationStatement"]["property"]["recognized"] == machine["property"]["recognized"]

    # The zero-principal currency row still needs a valid asset match, and
    # changing it to positive principal cannot overstate the traced boot.
    untraced = dict(elected, lots=elected["lots"][1:])
    bad_untraced = run(dict(elected_tx, purchaseNote=untraced), companion)
    assert bad_untraced["code"] == "purchaseNoteTerms", bad_untraced
    overstated = dict(elected, lots=[dict(elected["lots"][0], principal=1), elected["lots"][1]])
    bad_principal = run(dict(elected_tx, purchaseNote=overstated), companion)
    assert bad_principal["code"] == "purchaseNoteTerms", bad_principal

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

    # Single-parcel contingent right valuation ranges compose cleanly with
    # disjoint corporate companion §351(c)(1) stock distributions and disjoint
    # Reg. §1.351-1(a)(3) qualified cash underwritings across 80%/79% control.
    duw_rep = dict(acquirer=dict(name="Issuer", ownReturn=9),
        transferors=[dict(owner=0, taxpayer=dict(name="Owner0", ownReturn=8)),
                     dict(owner=1, taxpayer=dict(name="Comp1", ownReturn=7)),
                     dict(owner=2, taxpayer=dict(name="UW2", ownReturn=6))],
        classes=[dict(stockClass=0, valuePerShare=1, venue="neither")],
        rulings=[], completeAttachmentsOn=[], grandfatheredAgreement=False)
    for outsider, qualified_uw in ((37, True), (38, True), (37, False)):
        holder = dict(base, id=0, lots=[asset(0, 100, 30)], stockValue=90, cash=0, otherBoot=10,
            issuedClasses=[dict(stockClass=0, shares=90, value=90)],
            earnouts=[earnout(0, rightValueLower=6)])
        comp1 = dict(base, id=1, lots=[asset(1, 50, 20)], stockValue=50, cash=0,
            issuedClasses=[dict(stockClass=0, shares=50, value=50)])
        hs = [dict(owner=0, stockClass=0, shares=90, votesPerShare=1),
              dict(owner=1, stockClass=0, shares=30, votesPerShare=1),
              dict(owner=5, stockClass=0, shares=20, votesPerShare=1),
              dict(owner=2, stockClass=0, shares=10, votesPerShare=1),
              dict(owner=8, stockClass=0, shares=outsider, votesPerShare=1)]
        dists = [dict(corporateTransferor=1, shareholder=5, stockClass=0, shares=20)]
        uws = [dict(purchaser=2, underwriter=9, cashLot=99, cash=10, shares=10, stockClass=0,
                    agent=qualified_uw, transitory=False)]
        if not qualified_uw:
            err = run(holder, comp1, holdings=hs, distributions=dists, cashUnderwritings=uws)
            assert err["code"] == "earnoutValueRange", err
            continue
        out = run(holder, comp1, holdings=hs, distributions=dists, cashUnderwritings=uws, reporting=duw_rep)
        assert out["status"] == "contingentRightValueRange", out
        denom = out["amountDenominator"]
        for amount, key in ((6, "atLower"), (10, "atUpper")):
            completed = run(dict(holder, stockValue=100-amount, otherBoot=amount,
                                 issuedClasses=[dict(stockClass=0, shares=90, value=100-amount)],
                                 earnouts=[dict(earnout(0, right=amount), buyerRightCost=10)]),
                            comp1, holdings=hs, distributions=dists, cashUnderwritings=uws)
            assert out[key] == {k: v for k, v in completed.items() if k != "amountDenominator"}, (amount, out[key], completed)
            if outsider == 37:
                assert gain(out[key], denominator=denom) == (amount, False, 0, amount)
        rep = out["reporting"]
        if outsider == 37:
            assert rep["corporationStatement"] is None, rep
            assert {r["subject"]["name"] for r in rep["transferorStatements"]} == {"Comp1", "UW2"}, rep
        else:
            assert rep["corporationStatement"] is None and rep["transferorStatements"] == [], rep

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
