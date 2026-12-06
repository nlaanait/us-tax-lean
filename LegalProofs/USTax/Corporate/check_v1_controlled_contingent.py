"""Public CLI regressions for §§453(g) and 1239 before collection-year timing."""

import json
import subprocess
import sys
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
    owned,value_known,_,buyer_cost = case
    assert result["status"]=="operatingAssetPurchase",result
    sale,=result["purchases"]
    formed=result["companion"]
    assert formed["status"]==("qualified" if owned==80 else "taxable"),result
    owner, = formed["postings"]
    lot, = owner["lots"] if owned==80 else owner["assetResults"]
    assert (lot["lot"],lot["recognized"])==(0,0 if owned==80 else 70),result
    assert sale["installment"]==[] and sale["contingentSales"]==[],result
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
        assert sale["assetResults"]==[] and sale["preInstallmentRealized"]==[],result
        assert "relatedContingentClosings" not in sale and sale["bootPropertyBasis"] is None,result
        pending,=sale["contingentSaleReviews"]
        assert pending["review"]["code"]==(
            "controlledContingentRatable" if value_known is False else "controlledContingentFMV"),result


def check_controlled_contingent(executable):
    from check_cli import cli_json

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
        assert sold["installment"]==[] and sold["contingentSales"]==[]
        assert sold["bootPropertyBasis"] is None and "relatedContingentClosings" not in sold
        assert sold["contingentSaleReviews"][0]["review"]["code"]=="controlledContingentRatable"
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
        expected = dict(lot=1,sellerPropertyBasis=basis)
        if lower == cash:
            expected["knownClosingCashGain1239"] = cash
        else:
            expected.update(closingCashGainLower=lower,closingCashGainUpper=cash)
        assert sold["relatedContingentCashComponents"] == [expected],answer
        assert sold["preInstallmentRealized"] == [] and sold["bootPropertyBasis"] is None
        assert sold["contingentSaleReviews"][0]["review"]["code"] == (
            "controlledContingentBuyerCost" if basis+costs==0 else "controlledContingentRatable")
        companion = answer["companion"]
        assert companion["status"] == ("qualified" if owned==80 else "taxable")
        posting, = companion["postings"]
        lot, = posting["lots"] if owned==80 else posting["assetResults"]
        assert lot["recognized"] == (0 if owned==80 else 70)
    # The §453(g) route leaves gain allocation open but still reconciles actual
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
            dict(lot=1,sellerPropertyBasis=10,closingCashGainLower=18,closingCashGainUpper=30)]
        assert purchase["contingentSaleReviews"][0]["review"]["code"] == "controlledContingentRatable"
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
        previous = None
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
            if previous is not None:
                assert previous == (den,founder)
            previous = den,founder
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
            assert (issue["review"]["kind"],issue["review"]["code"]) == (
                ("missing","controlledContingentBuyerCost") if budget==0 else
                ("gap","controlledContingentRatable")),purchase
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
    assert sale["contingentSaleReviews"][0]["review"]["code"] == "controlledContingentRatable"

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
    assert sold["contingentSaleReviews"][0]["review"]["code"] == "controlledContingentRatable",assessed

    # Right-value omission is accepted only with the documented limited facts.
    e["fixedCashAtClosing"] = None
    invalid = subprocess.run([executable],input=json.dumps(exchange),text=True,capture_output=True)
    assert invalid.returncode == 2 and "fixedCashAtClosing" in invalid.stderr,invalid
    print("Controlled depreciable sales passed the valuation, buyer-cost, no-gain, zero-basis cash and companion control cases")


if __name__=="__main__":
    check_controlled_contingent(Path(sys.argv[1]))
