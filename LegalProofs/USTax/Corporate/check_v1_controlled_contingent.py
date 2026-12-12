"""Public CLI regressions for §§453(g) and 1239 at closing and through collection."""

import json
import subprocess
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path


def cases(executable):
    from check_cli import cli_json

    template = cli_json([executable, "--example"])
    base, = template["parties"]
    lot, = base["lots"]
    for owned, value_known, collections in product((79,80), (True,False,None), (None,7,23)):
        for buyer_cost in ((10,None,6,11) if value_known else (10,)):
            dates = [dict(year=2025,principal=0,interest=0)]
            if collections is not None:
                dates.append(dict(year=2026,principal=collections,interest=3))
            earnout = dict(lot=1,rightValue=10,qualifyingDebt=0,sellingCosts=2,recapture=15,
                years=dates,terms={"maximum":{"grossPrice":60}},ended=False,buyerRightCost=buyer_cost,
                controlledContingentFacts=(None if value_known is None else dict(
                    whollyContingent=True,paymentAfterSaleYear=True,closingFMVAscertainable=value_known)),
                relatedBuyer=dict(ownedValue=owned,totalValue=100,otherwiseRelated1239=False,
                    depreciableToBuyer=True,avoidanceExceptionEstablished=False))
            party = dict(base,stockValue=100,cash=30,otherBoot=10,
                lots=[dict(lot,value=100,basis=30),
                      dict(lot,id=1,value=40,basis=10,exposure={"operating":{"identity":1}})],
                operatingPurchaseDebt=dict(recourseAssumed=0,nonrecourseSubjectTo=0,purchasedLots=[1]),
                earnouts=[earnout])
            inp = dict(template,parties=[party],holdings=[
                dict(owner=0,stockClass=0,shares=owned,votesPerShare=1),
                dict(owner=1,stockClass=0,shares=100-owned,votesPerShare=1)])
            yield (owned,value_known,collections,buyer_cost), inp

def check_result(case, result):
    owned,value_known,collections,buyer_cost = case
    assert result["status"]=="operatingAssetPurchase",result
    sale,=result["purchases"]
    formed=result["companion"]
    assert formed["status"]==("qualified" if owned==80 else "taxable"),result
    owner, = formed["postings"]
    lot, = owner["lots"] if owned==80 else owner["assetResults"]
    assert (lot["lot"],lot["recognized"])==(0,0 if owned==80 else 70*result["amountDenominator"]),result
    assert sale["installment"]==[] and bool(sale["contingentSales"]) == (value_known is False),result
    assert "relatedContingentCashComponents" not in sale,result
    assert "relatedContingentCollectionYears" not in sale,result
    if value_known is True:
        buyer_basis = 30+buyer_cost if buyer_cost is not None and buyer_cost<=10 else None
        assert sale["assetResults"]==([] if buyer_basis is None else [
            dict(lot=1,recognized=28,corporateBasis=buyer_basis)]),result
        assert sale["preInstallmentRealized"]==[dict(lot=1,realized=28)],result
        assert sale["bootPropertyBasis"]==10 and sale["contingentSaleReviews"]==[],result
        closing,=sale["relatedContingentClosings"]
        assert closing==dict(lot=1,sellerPropertyBasis=10,cash=30,rightFMV=10,sellingCosts=2,
            ordinaryGain1239=28,sellerRightBasis=10,buyerPropertyBasis=buyer_basis),result
    else:
        assert sale["preInstallmentRealized"]==[],result
        assert "relatedContingentClosings" not in sale and sale["bootPropertyBasis"] is None,result
        if value_known is False:
            units = result["amountDenominator"]
            flow, = sale["contingentSales"]
            assert flow["immediateRecapture"] == 15*units
            payments = [30] + ([] if collections is None else [collections])
            assert len(flow["years"]) == len(payments)
            for year, amount in zip(flow["years"], payments):
                recovery = Fraction(27*amount,60)
                assert Fraction(year["basisRecovered"],units) == recovery
                assert Fraction(year["gain"],units) == amount-recovery+(15 if year["year"]==2025 else 0)
                assert year["ordinaryGain1239"] == year["gain"]
            assert buyer_cost > 0 and flow["buyerCostAtClosing"] is None
            assert sale["assetResults"] == []
            review, = sale["contingentSaleReviews"]
            assert (review["review"]["kind"], review["review"]["code"]) == ("gap","controlledContingentRatable")
            assert "corresponding inclusion" in review["review"]["reason"], review
            assert review["review"]["authority"] == "§453(g)(1)(B)(i)–(ii), Reg. §15a.453-1(c)", review
        else:
            assert sale["assetResults"] == []
            pending, = sale["contingentSaleReviews"]
            assert pending["review"]["code"] == "controlledContingentFMV", result


def check_ratable_contracts(executable):
    from check_cli import cli_json

    _, tx = next(cases(executable))
    person, = tx["parties"]
    for owned in (79,80):
        _, exact_mixed = next((case, candidate) for case,candidate in cases(executable)
                              if case == (owned,True,7,10))
        inferred = cli_json([executable,"--v1"],input=json.dumps(exact_mixed),text=True)
        exact_mixed["parties"][0]["earnouts"][0]["fixedCashAtClosing"] = 30
        verified = cli_json([executable,"--v1"],input=json.dumps(exact_mixed),text=True)
        assert inferred == verified, verified
        exact_mixed["parties"][0]["earnouts"][0]["fixedCashAtClosing"] = 29
        local_mismatch = cli_json([executable,"--v1"],input=json.dumps(exact_mixed),text=True)
        assert (local_mismatch["kind"],local_mismatch["code"]) == ("invalid","earnoutClosingPrice"), local_mismatch
        exact_mixed["parties"][0]["earnouts"][0]["fixedCashAtClosing"] = 30
        exact_mixed["parties"][0]["operatingPurchaseDebt"] = None
        unseparated = cli_json([executable,"--v1"],input=json.dumps(exact_mixed),text=True)
        assert (unseparated["kind"],unseparated["code"]) == ("missing","earnoutClosingPriceEvidence"), unseparated
    asset = dict(person["lots"][1], basis=26, value=100)
    right = dict(person["earnouts"][0], rightValue=None, buyerRightCost=0,
                 fixedCashAtClosing=10, sellingCosts=2, recapture=2,
                 controlledContingentFacts=dict(whollyContingent=True,
                     paymentAfterSaleYear=True, closingFMVAscertainable=False))
    person.update(lots=[asset], stockValue=0, otherBoot=0, cash=10,
                  operatingPurchaseDebt=None, earnouts=[right])
    def evaluate():
        result = cli_json([executable, "--v1"],input=json.dumps(tx),text=True)
        assert result["status"] == "taxable", result
        posting, = result["postings"]
        return posting, result["amountDenominator"]

    right["years"] = [dict(year=2025+i,principal=n,interest=i) for i,n in enumerate((0,0,30))]
    for terms, expected in ((dict(fixedTerm=dict(firstYear=2025,weights=[1,1,1])),[10,0,20]),
                             (dict(indefinite=dict(saleEstablished=True)),[2,0,Fraction(28,13)])):
        right["terms"] = terms
        posted, units = evaluate()
        flow, = posted["contingentSales"]
        rows = flow["years"]
        # After the empty second year the indefinite contract redistributes
        # all 28 remaining units over the last thirteen years.
        assert [Fraction(y["basisRecovered"],units) for y in rows] == expected
        assert [Fraction(y["gain"],units) for y in rows] == [
            12-expected[0],0,30-expected[2]]
        assert [y["interestIncome"] for y in rows] == [0,units,2*units]

    right["terms"] = dict(fixedTerm=dict(firstYear=2025,weights=[1,2,1]))
    right["years"] = [dict(year=2025+i,principal=n,interest=0) for i,n in enumerate((0,30,30))]
    posted, _ = evaluate()
    def assert_gap(posted):
        issue, = posted["contingentSaleReviews"]
        assert (issue["review"]["kind"],issue["review"]["code"]) == ("gap","controlledContingentRatable"), posted
    assert_gap(posted)
    assert "contract weights" in posted["contingentSaleReviews"][0]["review"]["reason"], posted
    assert posted["contingentSales"] == []
    right["terms"]["fixedTerm"].update(firstYear=2026,weights=[1]*3)
    posted, _ = evaluate()
    assert_gap(posted)
    assert posted["contingentSales"] == []
    right["terms"]["fixedTerm"]["firstYear"] = 2025
    posted, units = evaluate()
    uniform, = posted["contingentSales"]
    assert [y["basisRecovered"] for y in uniform["years"]] == [10*units]*3
    right["years"][-1]["principal"] = 1
    for cost in (0,9):
        right["buyerRightCost"] = cost
        posted, units = evaluate()
        flow, = posted["contingentSales"]
        if cost:
            assert flow["buyerCostAtClosing"] is None and posted["assetResults"] == []
            assert_gap(posted)
        else:
            assert flow["buyerCostAtClosing"] == 10*units
            assert posted["contingentSaleReviews"] == []
        final = flow["years"][-1]
        assert final["terminalLossBeforeLimits"] == 9*units and final["remainingBasis"] == 0
    right["buyerRightCost"] = 0
    for debt in (10,26,30,31):
        person["debt"] = right["qualifyingDebt"] = debt
        posted, _ = evaluate()
        assert_gap(posted)
        assert posted["contingentSales"] == []

    # Compare the entire independent posting and §1.351-3 reporting while the seller
    # exercises every controlledContingentRatable trigger.
    from copy import deepcopy
    report = dict(acquirer=dict(name="Buyer",ownReturn=10),
        transferors=[dict(owner=0,taxpayer=dict(name="Seller",ownReturn=20))],
        classes=[dict(stockClass=i,valuePerShare=1,venue="neither") for i in (0,1)],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    for owned, use_v1 in product((79,80), (True, False)):
        _, split = next((key, value) for key,value in cases(executable) if key[0] == owned)
        seller, = split["parties"]
        seller.update(cash=10,otherBoot=0)
        seller["lots"][1] = deepcopy(asset)
        contract = deepcopy(right)
        seller["earnouts"] = [contract]
        split["reporting"] = deepcopy(report)
        flags = [executable, "--v1"] if use_v1 else [executable]
        baseline_companions = []
        baseline_filings = []
        for debt in (0,10,30,31):
            seller["debt"] = contract["qualifyingDebt"] = debt
            seller["operatingPurchaseDebt"]["recourseAssumed"] = debt
            result = cli_json(flags, input=json.dumps(split), text=True)
            assert result["status"] == "operatingAssetPurchase", result
            sale, = result["purchases"]
            if debt:
                assert_gap(sale)
                assert sale["contingentSales"] == []
            else:
                assert len(sale["contingentSales"]) == 1 and not sale["contingentSaleReviews"]
            assert result["amountDenominator"] == 1
            baseline_companions.append(result["companion"])
            baseline_filings.append(result["reporting"])
        assert all(outcome == baseline_companions[0] for outcome in baseline_companions)
        assert all(filing == baseline_filings[0] for filing in baseline_filings)
        assert baseline_companions[0]["status"] == ("qualified" if owned == 80 else "taxable")

        variants = [
            dict(terms=dict(fixedTerm=dict(firstYear=2025,weights=[1,2,1]))),
            dict(terms=dict(fixedTerm=dict(firstYear=2026,weights=[1,1,1]))),
            dict(terms=dict(incomeForecast=dict(totalPayments=120))),
            dict(buyerRightCost=9),
        ]
        for patch in variants:
            seller["debt"] = contract["qualifyingDebt"] = 0
            seller["operatingPurchaseDebt"]["recourseAssumed"] = 0
            contract.update(terms=dict(fixedTerm=dict(firstYear=2025,weights=[1,1,1])), buyerRightCost=0)
            contract.update(patch)
            variant = cli_json(flags, input=json.dumps(split), text=True)
            sale, = variant["purchases"]
            assert_gap(sale)
            if "buyerRightCost" in patch:
                flow, = sale["contingentSales"]
                assert flow["buyerCostAtClosing"] is None
            else:
                assert sale["contingentSales"] == []
            assert variant["amountDenominator"] == 1
            assert variant["companion"] == baseline_companions[0], variant
            assert variant["reporting"] == baseline_filings[0], variant

    # With no seller recovery pool, fixed cash remains current before the
    # contingent term begins. Forecast receipts still need a valid ledger.
    asset["basis"] = 0
    zero = deepcopy(right)
    zero.update(qualifyingDebt=0,sellingCosts=0,recapture=0,buyerRightCost=None,
                years=[dict(year=y,principal=n,interest=i) for y,n,i in
                       ((2025,0,91),(2026,7,92),(2027,11,93))])
    person.update(debt=0,earnouts=[zero])
    for terms in (dict(fixedTerm=dict(firstYear=2026,weights=[1,2])),
                  dict(incomeForecast=dict(totalPayments=28))):
        zero["terms"] = terms
        posted, units = evaluate()
        flow, = posted["contingentSales"]
        assert flow["openingPayment"] == flow["closingGain"] == 10*units, flow
        assert [y["gain"] for y in flow["years"]] == [10*units,7*units,11*units], flow
        assert [y["interestIncome"] for y in flow["years"]] == [91*units,92*units,93*units], flow
        assert all(y["basisRecovered"] == y["terminalLossBeforeLimits"] == y["remainingBasis"] == 0
                   for y in flow["years"]), flow
        assert posted["contingentSaleReviews"][0]["review"]["code"] == "controlledContingentBuyerCost", posted
    def invalid_zero():
        return cli_json([executable,"--v1"],input=json.dumps(tx),text=True)
    zero["terms"] = dict(fixedTerm=dict(firstYear=2026,weights=[1,2]))
    zero["years"][0]["principal"] = 1
    early = invalid_zero()
    assert (early["kind"],early["code"]) == ("invalid","earnoutPaymentYear"), early
    zero["years"][0]["principal"] = 0
    zero["terms"] = dict(incomeForecast=dict(totalPayments=28))
    zero["years"][1]["revisedAmount"] = 18
    revised, units = evaluate()
    flow, = revised["contingentSales"]
    assert [y["gain"] for y in flow["years"]] == [10*units,7*units,11*units], flow
    zero["years"][0]["revisedAmount"] = 28
    bad_forecast = invalid_zero()
    assert bad_forecast["code"] == "contingentInstallment", bad_forecast
    asset["basis"] = 26
    person["earnouts"] = [right]

    # Two independently priced parcels. Parcel 1 carries a qualifying
    # mortgage and an at-par fixed note. Collecting the note adds only interest.
    person.update(cash=15, debt=10, otherBoot=10)
    right.update(terms=dict(maximum=dict(grossPrice=60)),qualifyingDebt=10)
    right["years"] = [dict(year=2025+i,principal=n,interest=i) for i,n in enumerate((0,0,30))]
    person["lots"].append(dict(asset,id=2,basis=5))
    person["earnouts"].append(dict(right,lot=2,sellingCosts=0,recapture=0,
        fixedCashAtClosing=5,qualifyingDebt=0))
    financed = dict(lot=1,principal=10,qualifyingDebt=10,otherDebt=0,sellingCosts=0,
        recapture=0,method="eligible",receipts=[dict(date=20260701,principal=10,interestIncome=3)])
    person["purchaseNote"] = dict(due=20260701,useProposed351=False,lots=[financed,
        dict(financed,lot=2,principal=0,qualifyingDebt=0,receipts=[])])
    posted, units = evaluate()
    assert_gap(posted)
    b, = posted["contingentSales"]
    assert b["lot"] == 2
    # The same total liability can also be split between qualifying and
    # nonqualifying debt. Both traces reconcile, but the allocation is open.
    right["qualifyingDebt"] = financed["qualifyingDebt"] = 6
    financed["otherDebt"] = 4
    posted, _ = evaluate()
    assert_gap(posted)
    assert [flow["lot"] for flow in posted["contingentSales"]] == [2]
    right["qualifyingDebt"] = financed["qualifyingDebt"] = 0
    financed["otherDebt"] = 10
    posted, units = evaluate()
    a,b = posted["contingentSales"]
    assert (a["lot"],b["lot"]) == (1,2) and not posted["contingentSaleReviews"], posted
    assert a["fixedNoteBasisAtIssue"] == 10*units and a["openingPayment"] == 30*units, a
    assert a["buyerCostAtClosing"] == 30*units, a
    assert [y["gain"] for y in a["years"]] == [17*units,0,15*units], a
    financed["otherDebt"] = 0
    person["debt"] = right["qualifyingDebt"] = financed["qualifyingDebt"] = 0
    posted, units = evaluate()
    a,b = posted["contingentSales"]
    assert posted["installment"] == [] and posted["contingentSaleReviews"] == []
    assert a["fixedNoteBasisAtIssue"] == 10*units and a["openingPayment"] == 20*units
    assert [y["gain"] for y in a["years"]] == [12*units,0,15*units]
    assert [y["interestIncome"] for y in a["years"]] == [0,4*units,2*units]
    assert b["openingPayment"] == 5*units and b["immediateRecapture"] == 0

    person.update(lots=[asset],earnouts=[right],cash=10)
    person["purchaseNote"].update(due=20280701,lots=[financed])
    financed["receipts"] = [dict(date=20280701,principal=10,interestIncome=3)]
    right.update(terms=dict(fixedTerm=dict(firstYear=2025,weights=[1,1,1])),
                 years=[dict(year=2025+i,principal=n,interest=0) for i,n in enumerate((0,0,30))])
    posted, units = evaluate()
    flow, = posted["contingentSales"]
    assert posted["installment"] == [] and posted["contingentSaleReviews"] == []
    assert [row["year"] for row in flow["years"]] == [2025,2026,2027,2028]
    assert [row["basisRecovered"] for row in flow["years"]] == [10*units,0,20*units,0]
    late = flow["years"][-1]
    assert late["interestIncome"] == 3*units and late["principalPayments"] == late["gain"] == 0


def check_controlled_contingent(executable):
    from check_cli import cli_json

    check_ratable_contracts(executable)
    for case, inp in cases(executable):
        check_result(case,cli_json([executable],input=json.dumps(inp),text=True))
    _, exchange = next(cases(executable))
    party, = exchange["parties"]
    right, = party["earnouts"]
    right.update(terms={"maximum": {"grossPrice": 40}}, recapture=0)
    party["lots"][1]["basis"] = 38
    answer = cli_json([executable], input=json.dumps(exchange), text=True)
    sale, = answer["purchases"]
    closing, = sale["relatedContingentClosings"]
    assert closing["ordinaryGain1239"] == 0
    assert sale["assetResults"] == [dict(lot=1, recognized=0, corporateBasis=40)]
    assert sale["preInstallmentRealized"] == [dict(lot=1, realized=0)]
    for cash, collection_year, owned in product((0,30),(2026,2027),(79,80)):
        _, exchange = next((case, inp) for case, inp in cases(executable) if case[0]==owned)
        p, = exchange["parties"]
        e, = p["earnouts"]
        p.update(cash=cash,otherBoot=40-cash)
        p["lots"][1]["basis"] = 0
        e.update(rightValue=40-cash,buyerRightCost=None,sellingCosts=0,recapture=0,
            controlledContingentFacts=dict(
                whollyContingent=True,paymentAfterSaleYear=True,closingFMVAscertainable=False),
            years=[dict(year=y,principal=9 if y==collection_year else 0,interest=0)
                   for y in range(2025,collection_year+1)])
        partial = cli_json([executable],input=json.dumps(exchange),text=True)
        assert partial["status"]=="operatingAssetPurchase",partial
        sold, = partial["purchases"]
        assert sold["relatedContingentCashComponents"]==[
            dict(lot=1,sellerPropertyBasis=0,knownClosingCashGain1239=cash)]
        assert sold["assetResults"]==[] and sold["preInstallmentRealized"]==[]
        assert sold["installment"]==[] and len(sold["contingentSales"])==1
        assert sold["bootPropertyBasis"] is None and "relatedContingentClosings" not in sold
        assert sold["contingentSaleReviews"][0]["review"]["code"]=="controlledContingentBuyerCost"
        companion = partial["companion"]
        assert companion["status"]==("qualified" if owned==80 else "taxable")
        posting, = companion["postings"]
        lot, = posting["lots"] if owned==80 else posting["assetResults"]
        assert lot["recognized"]==(0 if owned==80 else 70)
    for cash, parcel_fmv, owned in product((0,30),(35,40,70),(79,80)):
        _, exchange = next((case, inp) for case, inp in cases(executable) if case[0]==owned)
        p, = exchange["parties"]
        e, = p["earnouts"]
        p.update(cash=cash,otherBoot=0)
        p["lots"][1].update(value=parcel_fmv,basis=0)
        del e["rightValue"]
        e.update(fixedCashAtClosing=cash,buyerRightCost=None,sellingCosts=0,recapture=0,
            controlledContingentFacts=dict(
                whollyContingent=True,paymentAfterSaleYear=True,closingFMVAscertainable=False))
        answer = cli_json([executable],input=json.dumps(exchange),text=True)
        assert answer["status"]=="operatingAssetPurchase",answer
        sale, = answer["purchases"]
        assert sale["relatedContingentCashComponents"]==[
            dict(lot=1,sellerPropertyBasis=0,knownClosingCashGain1239=cash)]
        assert sale["assetResults"]==[] and sale["preInstallmentRealized"]==[]
        assert sale["bootPropertyBasis"] is None and "relatedContingentClosings" not in sale
        assert sale["contingentSaleReviews"][0]["review"]["code"]=="controlledContingentBuyerCost"
        companion = answer["companion"]
        assert companion["status"]==("qualified" if owned==80 else "taxable")
        posting, = companion["postings"]
        lot, = posting["lots"] if owned==80 else posting["assetResults"]
        assert lot["recognized"]==(0 if owned==80 else 70)
    _, exchange = next((case, inp) for case, inp in cases(executable) if case[0]==80)
    p, = exchange["parties"]
    e, = p["earnouts"]
    p.update(cash=30,otherBoot=0,issuedClasses=[
        dict(stockClass=0,shares=80,value=33),dict(stockClass=1,shares=4,value=67)])
    p["lots"][0]["basis"] = 31
    p["lots"][1].update(value=70,basis=0)
    exchange["holdings"].extend([dict(owner=0,stockClass=1,shares=4,votesPerShare=1),
                                 dict(owner=1,stockClass=1,shares=1,votesPerShare=1)])
    e.update(rightValue=None,fixedCashAtClosing=30,buyerRightCost=None,sellingCosts=0,recapture=0,
        controlledContingentFacts=dict(
            whollyContingent=True,paymentAfterSaleYear=True,closingFMVAscertainable=False))
    e["years"].append(dict(year=2026,principal=7,interest=11))
    scaled = cli_json([executable],input=json.dumps(exchange),text=True)
    den = scaled["amountDenominator"]
    assert den == 100,scaled
    sale, = scaled["purchases"]
    assert sale["relatedContingentCashComponents"]==[
        dict(lot=1,sellerPropertyBasis=0,knownClosingCashGain1239=30*den)]
    assert sale["bootPropertyBasis"] is None and sale["preInstallmentRealized"]==[]
    assert scaled["companion"]["postings"][0]["aggregateStockBasis"] == 31*den
    assert sale["relatedContingentCollectionYears"] == [dict(lot=1,year=2026,
        principal=7*den,cumulativePrincipal=37*den,sellerBasisWithCosts=0,
        principalGainLower=7*den,principalGainUpper=7*den,
        cumulativePrincipalGainLower=37*den,cumulativePrincipalGainUpper=37*den)]
    report = dict(acquirer=dict(name="Buyer",ownReturn=10),
        transferors=[dict(owner=0,taxpayer=dict(name="Seller",ownReturn=20))],
        classes=[dict(stockClass=i,valuePerShare=1,venue="neither") for i in (0,1)],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    filed = cli_json([executable],input=json.dumps(dict(exchange,reporting=report)),text=True)
    assert {key:value for key,value in filed.items() if key!="reporting"} == scaled
    filing = filed["reporting"]
    filing_units = filing["amountDenominator"]
    assert filing["corporationStatement"]["property"]["other"]==dict(
        marketValue=100*filing_units,adjustedBasis=31*filing_units)
    standalone = dict(exchange,parties=[dict(p,lots=[p["lots"][1]],stockValue=0,
        issuedClasses=[],operatingPurchaseDebt=None)])
    outright = cli_json([executable],input=json.dumps(standalone),text=True)
    assert outright["status"]=="taxable",outright
    sole_sale, = outright["postings"]
    assert sole_sale["relatedContingentCashComponents"]==[
        dict(lot=1,sellerPropertyBasis=0,knownClosingCashGain1239=30)]
    assert sole_sale["bootPropertyBasis"] is None and sole_sale["assetResults"]==[]
    # The §1239 gain component on fixed cash survives a missing allocation or a later
    # price revision. The interval bounds every admissible application of cost to cash.
    from copy import deepcopy
    for cash, basis, costs, owned in product((0,30), (0,10,35), (0,2), (79,80)):
        tx = deepcopy(exchange)
        seller, = tx["parties"]
        seller["issuedClasses"] = []
        tx["holdings"] = [dict(owner=0,stockClass=0,shares=owned,votesPerShare=1),
                          dict(owner=1,stockClass=0,shares=100-owned,votesPerShare=1)]
        seller.update(cash=cash,stockValue=100,otherBoot=0)
        seller["lots"][0]["basis"] = 30
        seller["lots"][1].update(value=70,basis=basis)
        right, = seller["earnouts"]
        right.update(fixedCashAtClosing=cash,sellingCosts=costs,recapture=0,
            years=[dict(year=2025,principal=0,interest=0),
                   dict(year=2026,principal=9,interest=3,revisedAmount=55)])
        answer = cli_json([executable],input=json.dumps(tx),text=True)
        sold, = answer["purchases"]
        lower = max(0,cash-basis-costs)
        den = answer["amountDenominator"]
        expected = dict(lot=1,sellerPropertyBasis=basis*den)
        if lower == cash:
            expected["knownClosingCashGain1239"] = cash*den
        else:
            expected.update(closingCashGainLower=lower*den,closingCashGainUpper=cash*den)
        assert sold["relatedContingentCashComponents"] == [expected],answer
        assert sold["preInstallmentRealized"] == [] and sold["bootPropertyBasis"] is None
        assert sold["contingentSaleReviews"][0]["review"]["code"] == "controlledContingentBuyerCost"
        companion = answer["companion"]
        assert companion["status"] == ("qualified" if owned==80 else "taxable")
        posting, = companion["postings"]
        lot, = posting["lots"] if owned==80 else posting["assetResults"]
        assert lot["recognized"] == (0 if owned==80 else 70*den)
    # The §453(g) route reconciles actual
    # principal and legally permitted changes to an enforceable price cap.
    _, tx = next((case, inp) for case, inp in cases(executable) if case[0]==80)
    seller, = tx["parties"]
    seller.update(cash=30,otherBoot=0)
    seller["lots"][1].update(value=70,basis=10)
    right, = seller["earnouts"]
    right.update(rightValue=None,fixedCashAtClosing=30,buyerRightCost=None,
        sellingCosts=2,recapture=0,
        controlledContingentFacts=dict(whollyContingent=True,paymentAfterSaleYear=True,
            closingFMVAscertainable=False))
    for cap, receipts, revisions, expected in (
            (30, [], [], "earnoutCap"),
            (60, [40], [None], "earnoutReceipts"),
            (60, [20], [45], "earnoutReceipts"),
            (60, [10], [65], "earnoutRevision"),
            (60, [], [], None),
            (60, [0], [30], None),
            (60, [10,5], [50,45], None)):
        right["terms"] = dict(maximum=dict(grossPrice=cap))
        right["years"] = [dict(year=2025,principal=0,interest=0)] + [
            dict(year=2026+i,principal=payment,interest=50,revisedAmount=revision)
            for i,(payment,revision) in enumerate(zip(receipts,revisions))]
        if not receipts:
            right["years"] = []
        result = cli_json([executable,"--v1"],input=json.dumps(tx),text=True)
        if expected:
            assert result["code"] == expected and result["kind"] == "invalid",result
            continue
        assert result["status"] == "operatingAssetPurchase",result
        purchase, = result["purchases"]
        assert purchase["relatedContingentCashComponents"] == [
            dict(lot=1,sellerPropertyBasis=10*result["amountDenominator"],closingCashGainLower=18*result["amountDenominator"],closingCashGainUpper=30*result["amountDenominator"])]
        assert purchase["contingentSaleReviews"][0]["review"]["code"] == ("controlledContingentBuyerCost" if receipts else "earnoutCollectionRecords")
        if receipts == [10,5]:
            flow, = purchase["contingentSales"]
            units = result["amountDenominator"]
            # 6 basis remains after closing, 3 after the first reduced cap.
            assert [y["basisRecovered"] for y in flow["years"]] == [6*units,3*units,3*units]
            assert [y["gain"] for y in flow["years"]] == [24*units,7*units,2*units]
        assert result["companion"]["status"] == "qualified"

    # Payments after closing in the sale year are principal only. Unknown
    # annual collections do not default to zero, even with verified closing cash.
    for owned, annual, basis in product((79,80), (None,0,15), (0,40,50)):
        current = deepcopy(tx)
        p_current, = current["parties"]
        p_current["lots"][1].update(basis=basis)
        right_current, = p_current["earnouts"]
        right_current.update(sellingCosts=0, terms=dict(maximum=dict(grossPrice=80)),
            years=[] if annual is None else [dict(year=2025,principal=annual,interest=91)])
        current["holdings"] = [
            dict(owner=0,stockClass=0,shares=owned,votesPerShare=1),
            dict(owner=1,stockClass=0,shares=100-owned,votesPerShare=1)]
        assessed = cli_json([executable,"--v1"],input=json.dumps(current),text=True)
        sold, = assessed["purchases"]
        den = assessed.get("amountDenominator",1)
        if annual is None:
            assert "relatedSaleYearCash" not in sold,assessed
        else:
            assert sold["relatedSaleYearCash"] == [dict(lot=1,year=2025,
                closingCash=30*den,postClosingPrincipal=annual*den,sellerBasisWithCosts=basis*den,
                saleYearPrincipalGainLower=max(0,30+annual-basis)*den,
                saleYearPrincipalGainUpper=(30+annual)*den)],assessed
        assert "relatedContingentCollectionYears" not in sold,assessed
        assert sold["assetResults"] == [] and sold["bootPropertyBasis"] is None,assessed
        formation = assessed["companion"]
        assert formation["status"] == ("qualified" if owned==80 else "taxable"),assessed
        posted, = formation["postings"]
        original, = posted["lots"] if owned==80 else posted["assetResults"]
        assert original["recognized"] == (0 if owned==80 else 70*den),assessed

    # Principal bounds for each actual later year and cumulatively through
    # that year consume one shared basis pool, independent of the payment cap.
    # The isolated founder posting is invariant across contract histories.
    from copy import deepcopy
    for owned, separate_owner, cash, (basis,cost) in product(
            (79,80),(False,True),(0,30),((0,0),(10,2),(50,0))):
        for terms, payments in ((dict(maximum=dict(grossPrice=150)),(15,60,0)),
                                (dict(fixedTerm=dict(firstYear=2025,weights=[1,2,9])),(0,7,11))):
            candidate = deepcopy(tx)
            person, = candidate["parties"]
            person["lots"][1].update(value=70,basis=basis)
            person["cash"] = cash
            pending_right, = person["earnouts"]
            pending_right.update(terms=terms,sellingCosts=cost,fixedCashAtClosing=cash,years=[
                dict(year=2025+i,principal=amount,interest=91+i)
                for i,amount in enumerate(payments)])
            pending_right["relatedBuyer"]["ownedValue"] = owned
            candidate["holdings"] = [
                dict(owner=0,stockClass=0,shares=owned,votesPerShare=1),
                dict(owner=1,stockClass=0,shares=100-owned,votesPerShare=1)]
            if separate_owner:
                seller = dict(person,id=2,stockValue=0,issuedClasses=[],lots=[person["lots"][1]],
                              operatingPurchaseDebt=None)
                founder = dict(person,cash=0,lots=[person["lots"][0]],operatingPurchaseDebt=None,earnouts=None)
                candidate["parties"] = [seller,founder] if owned == 79 else [founder,seller]
            answer = cli_json([executable,"--v1"],input=json.dumps(candidate),text=True)
            den = answer["amountDenominator"]
            if separate_owner:
                assert answer["status"] == ("taxable" if owned == 79 else "mixed"), answer
                taxable = answer["postings"] if owned == 79 else answer["taxablePostings"]
                purchase, = [row for row in taxable if row["owner"] == 2]
                founder, = ([row for row in taxable if row["owner"] == 0] if owned == 79
                            else answer["qualifiedPostings"])
            else:
                assert answer["status"] == "operatingAssetPurchase", answer
                purchase, = answer["purchases"]
                assert answer["companion"]["status"] == ("taxable" if owned == 79 else "qualified")
                founder, = answer["companion"]["postings"]
            asset, = founder["assetResults" if owned == 79 else "lots"]
            assert asset["recognized"] == (70*den if owned == 79 else 0)

            budget, cumulative = basis+cost,cash+payments[0]
            expected = []
            for i, amount in enumerate(payments[1:], start=1):
                cumulative += amount
                expected.append(dict(lot=1,year=2025+i,principal=amount*den,cumulativePrincipal=cumulative*den,
                    sellerBasisWithCosts=budget*den, principalGainLower=max(0,amount-budget)*den,
                    principalGainUpper=amount*den,cumulativePrincipalGainLower=max(0,cumulative-budget)*den,
                    cumulativePrincipalGainUpper=cumulative*den))
            assert purchase["relatedContingentCollectionYears"] == expected, purchase
            assert purchase["assetResults"] == [] and purchase["bootPropertyBasis"] is None, purchase
            issue, = purchase["contingentSaleReviews"]
            disputed_weights = "fixedTerm" in terms and budget > 0
            assert (issue["review"]["kind"],issue["review"]["code"]) == (
                ("gap","controlledContingentRatable") if disputed_weights else
                ("missing","controlledContingentBuyerCost")),purchase
            if "fixedTerm" in terms and not budget:
                flow, = purchase["contingentSales"]
                assert flow["buyerCostAtClosing"] is None, flow
                assert (flow["openingPayment"],flow["closingGain"]) == (cash*den,cash*den), flow
                for year, principal, interest in zip(flow["years"],(cash,7,11),(91,92,93)):
                    assert (year["principalPayments"],year["gain"],year["ordinaryGain1239"],
                            year["interestIncome"]) == (principal*den,principal*den,principal*den,interest*den), year
                    assert year["basisRecovered"] == year["terminalLossBeforeLimits"] == year["remainingBasis"] == 0, year

            if budget==0:
                assert all(y["principalGainLower"]==y["principalGainUpper"]==y["principal"]
                           and y["cumulativePrincipalGainLower"]==y["cumulativePrincipalGainUpper"]
                           for y in purchase["relatedContingentCollectionYears"]),purchase

    # The legacy illustrative FMV is not an independent cash-price trace.
    _, legacy = next((case, ledger) for case, ledger in cases(executable) if case == (80,False,7,10))
    account, = legacy["parties"]
    account["earnouts"][0].update(recapture=0,buyerRightCost=None)
    result = cli_json([executable,"--v1"],input=json.dumps(legacy),text=True)
    sale, = result["purchases"]
    assert "relatedContingentCollectionYears" not in sale, result
    assert sale["contingentSaleReviews"][0]["review"]["code"] == "controlledContingentBuyerCost"

    # An unsegregated right in a stock exchange remains a different question.
    mixed = next(transfer for case, transfer in cases(executable) if case == (79,False,7,10))
    mixed_seller, = mixed["parties"]
    mixed_seller["operatingPurchaseDebt"] = None
    mixed_right, = mixed_seller["earnouts"]
    mixed_right.update(recapture=0,buyerRightCost=None)
    assessed = cli_json([executable,"--v1"],input=json.dumps(mixed),text=True)
    assert assessed["status"] == "taxable",assessed
    sold, = assessed["postings"]
    assert sold["section351Trace"]["route"] == "controlFailed",assessed
    assert "relatedSaleYearCash" not in sold,assessed
    assert "relatedContingentCollectionYears" not in sold,assessed
    assert sold["assetResults"] == [dict(lot=0,recognized=70,corporateBasis=100)],assessed
    assert sold["contingentSaleReviews"][0]["review"]["code"] == "controlledFixedConsideration",assessed

    # Missing both prices reaches the assessment. A purported unvalued
    # contract still needs the facts establishing §453(g) treatment.
    e["fixedCashAtClosing"] = None
    missing_price = cli_json([executable],input=json.dumps(exchange),text=True)
    assert (missing_price["kind"],missing_price["code"]) == ("missing","earnoutClosingPriceEvidence"), missing_price
    e.update(fixedCashAtClosing=0,controlledContingentFacts=None)
    invalid = subprocess.run([executable],input=json.dumps(exchange),text=True,capture_output=True)
    assert invalid.returncode == 2 and "fixedCashAtClosing" in invalid.stderr,invalid
    print("Controlled contingent sales passed ratable recovery, recapture, financing, collection-year and companion control checks")


if __name__=="__main__":
    check_controlled_contingent(Path(sys.argv[1]))
