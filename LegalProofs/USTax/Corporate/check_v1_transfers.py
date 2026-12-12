"""Connected-transfer V1 acceptance cases exercised through the public CLI."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys

def holding(owner, shares, *, stock_class=0, votes=1):
    return dict(owner=owner, stockClass=stock_class, shares=shares, votesPerShare=votes)


def party(owner, lots, **consideration):
    return dict(id=owner, lots=lots, stockValue=0, cash=0) | consideration


def gain(result, owner):
    assert result["status"] in ("taxable", "qualified"), result
    line = next(row for row in result["postings"] if row["owner"] == owner)
    return sum(row["recognized"] for row in line.get("lots", line.get("assetResults", [])))


def check_v1_transfers(executable: Path):
    from check_cli import cli_json, observed_input_pairs

    example = cli_json([executable, "--example"])
    original, = example["parties"][0]["lots"]

    def lot(lot_id, value, basis):
        return dict(original, id=lot_id, value=value, basis=basis)

    def run(people, cap, *, audit=False, **facts):
        template = example["parties"][0]
        record = dict(example, parties=[dict(template) | p for p in people], holdings=cap) | facts
        command = [executable, "--v1"] if audit else [executable]
        return cli_json(command, input=json.dumps(record), text=True)

    def check_filing(expected, people, cap, **facts):
        filing = dict(acquirer=dict(name="Issuer", ownReturn=9), transferors=[],
                      classes=[], rulings=[], completeAttachmentsOn=[], grandfatheredAgreement=False)
        result = run(people, cap, reporting=filing, **facts)
        assert "reporting" in result
        assert {key: value for key, value in result.items() if key != "reporting"} == expected

    machine = lot(0, 100, 40)
    founder = party(0, [machine], stockValue=100)
    for nonvoting in (79, 80):
        cap = [holding(0, 90), holding(2, 10),
               holding(0, nonvoting, stock_class=1, votes=0),
               holding(2, 100-nonvoting, stock_class=1, votes=0)]
        shares = [dict(stockClass=0, shares=20, value=80)]
        payer = party(0, [machine], stockValue=80, cash=20, issuedClasses=shares)
        audited = run([payer], cap, audit=True)
        expected = nonvoting == 80
        assert gain(audited, 0) == (20 if expected else 60)
        posting, = audited["postings"]
        trace = posting.pop("section351Trace")
        assert trace["route"] == ("qualified" if expected else "controlFailed")
        assert trace["control"] == dict(countedOwners=[0], holdings=cap, passes=expected, section351c2=False)
        assert trace["propertyLots"] == [0] and trace["issuedPropertyClasses"] == shares
        assert (trace["propertyStockValue"], trace["cash"], trace["otherBoot"]) == (80, 20, 0)
        assert audited == run([payer], cap)

    ordinary = [holding(0, 59), holding(1, 20), holding(2, 21)]
    special = [holding(0, 60), holding(1, 20), holding(2, 20)]
    second_founder = party(1, [lot(1, 100, 40)], stockValue=100)
    audited = run([second_founder, founder], ordinary, audit=True, distributor355=0,
                  ordinary355ControlTable=ordinary, qualified355ControlTable=special)
    assert audited["status"] == "mixed", audited
    first, = audited["qualifiedPostings"]
    second, = audited["taxablePostings"]
    assert first["owner"] == 0 and second["owner"] == 1
    assert first["section351Trace"]["control"] == dict(
        countedOwners=[1, 0], holdings=special, passes=True, section351c2=True)
    assert second["section351Trace"]["control"] == dict(
        countedOwners=[1, 0], holdings=ordinary, passes=False, section351c2=False)

    # A missing corporate boot basis leaves the qualified person's statutory
    # gain and the evidence for the control determination available.
    payer = party(0, [machine], stockValue=80, otherBoot=20)
    audited = run([payer], [holding(0, 80), holding(2, 20)], audit=True)
    assert audited["status"] == "qualifiedGainPending", audited
    pending, = audited["pendingPostings"]
    assert pending["exchangeGain"]["section351b"] == 20
    assert pending["settlementReview"]["code"] == "corporateBootBasis"
    assert pending["section351Trace"]["control"]["passes"] is True
    assert pending["section351Trace"]["otherBoot"] == 20

    sole_owner = dict(owner=0, stockClass=0, solventBefore=True,
                      commonIssueEconomicallyUnchanged=True)
    for participating in (False, True):
        cap = [holding(0, 99), holding(0, 5, stock_class=1, votes=0)]
        if participating:
            cap.append(holding(0, 10, stock_class=2, votes=0))
        contribution = run([party(0, [machine])], cap, soleOwnerContribution=sole_owner)
        assert contribution["status"] == "soleOwnerContribution", contribution
        assert sum(row["recognized"] for row in contribution["corporateLots"]) == 0
        assert contribution["stockBasisAllocationReview"]["code"] == "soleOwnerClassBasis"
        check_filing(contribution, [party(0, [machine])], cap, soleOwnerContribution=sole_owner)
        sold = run([party(0, [machine], cash=100)], cap)
        assert gain(sold, 0) == 60

    founder_b = party(1, [lot(1, 395, 115)], stockValue=395)
    cap = [holding(0, 1), holding(1, 79), holding(2, 20)]
    barter = party(0, [machine], otherBoot=90, debt=10, debtAllocation=[[0, 10]],
                   distributedAssets=[dict(lot=8, value=90, basis=60)],
                   propertyBarters=[dict(surrenderedLot=0, receivedLot=8, surrenderedKind="equipment",
                                         receivedKind="equipment")])
    subscription = party(0, [machine], stockValue=90, debt=10, debtAllocation=[[0, 10]],
                         issuedClasses=[dict(stockClass=0, shares=1, value=90)])
    for reverse in (False, True):
        people = [barter, founder_b]
        bartered = run(people[::-1] if reverse else people, cap)
        assert bartered["status"] == "propertyBarters", bartered
        assert gain(bartered["companion"], 1) == 280
        row, = bartered["barters"]
        assert (row["owner"], row["liabilityAssumed"]) == (0, 10)
        assert (row["transferor"]["realized"], row["corporation"]["realized"]) == (60, 30)
        if not reverse:
            check_filing(bartered, people, cap)
        people = [subscription, founder_b]
        subscribed = run(people[::-1] if reverse else people, cap)
        assert gain(subscribed, 1) == 0
        assert next(row for row in subscribed["postings"] if row["owner"] == 0)["aggregateStockBasis"] == 30

    # Independently priced equipment for equipment and debt relief. The
    # same owner's separate, documented zero-FMV right buys only issuer stock.
    worthless = lot(3,0,50)
    allotment = dict(lot=3,title={"exchangedForStock":dict(stockClass=1,shares=1)})
    mixed_barter = dict(barter,lots=[machine,worthless],zeroValueFacts=[allotment],allowableLossLots=[3])
    new_b = dict(founder_b,issuedClasses=[dict(stockClass=0,shares=5,value=395)])
    filing_facts = dict(acquirer=dict(name="Issuer",ownReturn=11),
        transferors=[dict(owner=i,taxpayer=dict(name=name,ownReturn=i+5))
                     for i,name in ((0,"Barter owner"),(1,"Other founder"))],
        classes=[dict(stockClass=c,valuePerShare=v,venue="neither") for c,v in ((0,79),(1,0))],
        rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
    for votes, owner_votes, reverse, elect in product((79,80),(1,2),(False,True),(False,True)):
        register = [holding(0,owner_votes,stock_class=1),holding(1,2*votes-owner_votes),holding(2,200-2*votes)]
        people = [dict(mixed_barter,reduceStock=elect),new_b]
        if reverse:
            people.reverse()
            register.reverse()
        result = run(people,register,audit=True,reporting=filing_facts)
        assert result["status"] == "propertyBarters", result
        units = result["amountDenominator"]
        trade, = result["barters"]
        assert (trade["owner"],trade["liabilityAssumed"]) == (0,10*units), trade
        assert Fraction(trade["transferor"]["realized"],units) == 60, trade
        assert Fraction(trade["corporation"]["realized"],units) == 30, trade
        assert not trade["transferor"]["qualifies1031"] and not trade["corporation"]["qualifies1031"], trade
        assert (Fraction(trade["transferor"]["recognized"],units),
                Fraction(trade["corporation"]["recognized"],units)) == (60,30), trade
        formation = result["companion"]
        assert formation["status"] == ("qualified" if votes == 80 else "taxable"), formation
        assert Fraction(gain(formation,1),units) == (0 if votes == 80 else 280), formation
        if owner_votes == 1 and not elect and not reverse:
            observed_input_pairs.setdefault("barterOwnerStockVote", []).append(
                int(Fraction(gain(formation, 1), units)))
        a = next(p for p in formation["postings"] if p["owner"] == 0)
        trace = a["section351Trace"]
        assert set(trace["control"]["countedOwners"]) == {0,1} and trace["control"]["holdings"] == register
        assert (trace["cash"],trace["debt"],trace["otherBoot"],trace["propertyLots"]) == (0,0,0,[3]), trace
        assert Fraction(gain(formation,0),units) == (0 if votes == 80 else -50), a
        if votes == 80:
            assert a["lots"][0]["corporateBasis"] == (50 if elect else 0)*units, a
            assert a["aggregateStockBasis"] == (0 if elect else 50)*units, a
            filing = result["reporting"]
            report_units = filing["amountDenominator"]
            props = filing["corporationStatement"]["property"]
            assert props["lossDuplication"] == dict(marketValue=0,adjustedBasis=50*report_units), props
            assert sum(row["marketValue"] for row in props.values()) == 395*report_units, props
            assert {row["subject"]["name"] for row in filing["transferorStatements"]} == (
                {"Barter owner","Other founder"} if owner_votes == 2 else {"Other founder"}), filing
            if owner_votes == 2 and not reverse and not elect:
                missing = dict(filing_facts,transferors=filing_facts["transferors"][1:])
                filed = run(people,register,audit=True,reporting=missing)
                partial = filed.pop("reporting")
                assert partial["actualReview"]["code"] == "reportIdentity", partial
                assert partial["corporationStatement"] is None, partial
                assert [row["subject"]["name"] for row in partial["transferorStatements"]] == ["Other founder"], partial
                assert filed == {k:v for k,v in result.items() if k != "reporting"}, filed
                remaining, = missing["transferors"]
                for extra in (remaining,dict(remaining,owner=99)):
                    invalid = run(people,register,audit=True,
                        reporting=dict(missing,transferors=[remaining,extra]))
                    rejected = invalid.pop("reporting")
                    assert (rejected["kind"],rejected["code"]) == ("invalid","reportIdentity"), rejected
                    assert invalid == filed, invalid
        else:
            assert result["reporting"]["corporationStatement"] is None, result
    ambiguous = dict(mixed_barter,zeroValueFacts=[dict(lot=3,title="conveyed")])
    pending = run([ambiguous,new_b],register)
    assert pending["status"] == "propertyBarters",pending
    swap, = pending["barters"]
    assert (swap["transferor"]["recognized"],swap["corporation"]["recognized"]) == (60,30),pending
    assert pending["companion"]["review"]["code"] == "zeroExchangeEvidence",pending
    malformed = dict(mixed_barter,propertyBarters=[dict(barter["propertyBarters"][0],surrenderedLot=3)])
    assert run([malformed,new_b],register)["code"] == "barterTrace"
    held = dict(relinquished=True,replacement=True)
    land_terms = dict(surrenderedLot=0,receivedLot=8,surrenderedKind="usLand",receivedKind="usLand",
                      transferor=held,corporation=held,unrelated=True)
    land = dict(mixed_barter,otherBoot=100,debt=0,debtAllocation=[],
                distributedAssets=[dict(lot=8,value=100,basis=60)],propertyBarters=[land_terms])
    for votes, established in product((79,80),(False,True)):
        owners = [holding(0,1,stock_class=1),holding(1,votes-1),holding(2,100-votes)]
        terms = land_terms if established else dict(land_terms,unrelated=None)
        result = run([dict(land,propertyBarters=[terms]),new_b],owners)
        assert result["status"] == "propertyBarters", result
        units = result["amountDenominator"]
        trade, = result["barters"]
        assert Fraction(gain(result["companion"],1),units) == (0 if votes == 80 else 280), result
        if established:
            for actor,basis in (("transferor",40),("corporation",60)):
                assert trade[actor]["qualifies1031"] is True and trade[actor]["recognized"] == 0, trade
                assert Fraction(trade[actor]["replacementBasis"],units) == basis, trade
        else:
            for actor,recognized in (("transferor",60),("corporation",40)):
                assert trade[actor]["qualifies1031"] is None and trade[actor]["recognized"] is None, trade
                assert Fraction(trade[actor]["ifTaxable"]["recognized"],units) == recognized, trade
                assert trade[actor]["ifQualifying"]["recognized"] == 0, trade


    # The surviving right is independently found to have been exchanged for
    # a voting share without an economic interest. That finding does not
    # follow merely from the right's continued existence or its zero FMV.
    right = lot(1, 0, 0)
    abandoned = dict(lot=1, title={"abandoned": dict(
        date=20250601, use={"business": {"lossSustained": 20250601}})})
    surviving = dict(lot=1, title={"exchangedForStock": dict(stockClass=1, shares=1)})
    uncertain = dict(lot=1, title="conveyed")
    for votes, reverse in product((79, 80), (False, True)):
        cap = [holding(0, votes), holding(1, 1, stock_class=1), holding(2, 99-votes)]
        for finding in (abandoned, surviving, uncertain):
            participant = party(1, [right], zeroValueFacts=[finding],
                                services=1 if finding is abandoned else 0)
            people = [founder, participant]
            result = run(people[::-1] if reverse else people, cap)
            if finding is uncertain:
                assert result["status"] == "pendingZeroOwners", result
                if votes == 79:
                    assert gain(result["ifNoneQualify"], 0) == 60
                    assert gain(result["ifAllEligibleQualify"], 0) == 0
                    if not reverse:
                        check_filing(result, people, cap)
                else:
                    assert gain(result["companions"], 0) == 0
                    assert "ifAllEligibleQualify" not in result
            else:
                companion = result["companion"] if finding is abandoned else result
                assert gain(companion, 0) == (60 if votes == 79 and finding is abandoned else 0)
    invalid = dict(lot=1, title={"exchangedForStock": dict(stockClass=1, shares=2)})
    assert run([founder, party(1, [right], zeroValueFacts=[invalid])], cap)["code"] == "zeroValueStockTrace"
    # Independently established property-only allotments for each zero-FMV
    # parcel make the owner a known member of the transfer group.
    parcels = [lot(1, 0, 50), lot(3, 0, 20)]
    def allotments(second_class):
        return [surviving, dict(lot=3, title={"exchangedForStock":dict(stockClass=second_class,shares=1)})]
    for second_class, votes, elect, reverse in product((1,2), (77,78), (False,True), (False,True)):
        cap = [holding(0,votes),holding(2,98-votes)]
        new = [holding(1,2,stock_class=1)] if second_class == 1 else [
            holding(1,1,stock_class=1),holding(1,1,stock_class=2)]
        facts = allotments(second_class)
        holder = party(1, parcels[::-1] if reverse else parcels, reduceStock=elect,
                       zeroValueFacts=facts[::-1] if reverse else facts, allowableLossLots=[1,3])
        people = [holder,founder] if reverse else [founder,holder]
        result = run(people, cap + new, audit=True)
        assert gain(result, 0) == (0 if votes==78 else 60), result
        b = next(r for r in result["postings"] if r["owner"] == 1)
        trace = b["section351Trace"]
        assert trace["propertyStockValue"] == 0 and trace["control"]["passes"] == (votes==78)
        assert set(trace["control"]["countedOwners"]) == {0,1}
        assert trace["issuedPropertyClasses"] == [
            dict(stockClass=h["stockClass"], shares=h["shares"], value=0) for h in new]
        if votes==77:
            assert sorted((row["lot"],row["recognized"],row["corporateBasis"]) for row in b["assetResults"]) == [
                (1,-50,0),(3,-20,0)]
        else:
            standalone = run([holder],new)
            assert standalone["status"] == "qualified", standalone
            for posting in (b,standalone["postings"][0]):
                aggregate = 0 if elect else 70
                assert posting["aggregateStockBasis"] == aggregate, posting
                assert sorted((r["lot"],r["recognized"],r["corporateBasis"]) for r in posting["lots"]) == (
                    [(1,0,50),(3,0,20)] if elect else [(1,0,0),(3,0,0)])
                if second_class != 1 and not elect:
                    assert posting["stockClasses"] == []
                    assert posting["zeroValueClassBasisReview"]["code"] == "zeroValueClassBasis"
                    assert posting["zeroValueClassBasisReview"]["kind"] == "gap"
                    assert posting["zeroValueClassBasisBounds"] == dict(
                        requiredSum=70, minimumBasisPerClass=0, maximumBasisPerClass=70,
                        zeroValueClasses=trace["issuedPropertyClasses"])
                else:
                    assert "zeroValueClassBasisBounds" not in posting
                    assert posting["stockClasses"] == [
                        dict(stockClass=h["stockClass"],shares=h["shares"],basis=aggregate) for h in new]
            if not reverse and not elect:
                check_filing(run(people,cap+new),people,cap+new)

    # The zero-value class constraints share the same exact units as an
    # independently refined positive-value contributor's settlement.
    valued = dict(founder, issuedClasses=[
        dict(stockClass=0, shares=77, value=99), dict(stockClass=3, shares=1, value=1)])
    separate = party(1, parcels, zeroValueFacts=allotments(2))
    cap = [holding(0,77), holding(0,1,stock_class=3), holding(1,1,stock_class=1),
           holding(1,1,stock_class=2), holding(2,20)]
    scaled = run([valued,separate],cap)
    den = scaled["amountDenominator"]
    assert scaled["status"] == "qualified" and den == 5, scaled
    owner = next(post for post in scaled["postings"] if post["owner"] == 1)
    assert owner["stockClasses"] == [] and owner["aggregateStockBasis"] == 70*den, owner
    assert owner["zeroValueClassBasisBounds"] == dict(
        requiredSum=70*den, minimumBasisPerClass=0, maximumBasisPerClass=70*den,
        zeroValueClasses=[dict(stockClass=c,shares=1,value=0) for c in (1,2)]), owner

    cap = [holding(0,78),holding(1,2,stock_class=1),holding(2,20)]
    partial = party(1,parcels,zeroValueFacts=[surviving,dict(lot=3,title="conveyed")])
    unresolved_lot = run([founder,partial],cap)
    assert (unresolved_lot["review"]["code"],unresolved_lot["review"]["kind"]) == ("zeroExchangeEvidence","missing"), unresolved_lot
    assert gain(unresolved_lot["companions"],0) == 0
    assert run([partial],cap)["code"] == "zeroExchangeEvidence"
    untraced = dict(partial,zeroValueFacts=[dict(lot=n,title="conveyed") for n in (1,3)])
    unresolved_owner = run([founder,untraced],cap)
    assert gain(unresolved_owner["ifNoneQualify"],0) == 60
    assert gain(unresolved_owner["ifAllEligibleQualify"],0) == 0
    fully_traced = dict(partial,zeroValueFacts=allotments(1))
    assert run([founder,fully_traced],[holding(0,79),holding(1,1,stock_class=1),holding(2,20)])[
        "code"] == "zeroValueStockTrace"
    for bad in (dict(fully_traced,services=1),dict(fully_traced,nominalForQualification=True),
                dict(fully_traced,cash=1), dict(fully_traced,stockValue=1),
                dict(fully_traced,lots=parcels+[lot(4,1,1)])):
        assert run([founder,bad],cap)["code"] == "zeroValueStockTrace"
    assert run([founder,dict(partial,zeroValueFacts=[invalid,dict(lot=3,title="conveyed")])],
               [holding(0,79),holding(1,1,stock_class=1),holding(2,20)])["code"] == "zeroValueStockTrace"
    # The positive parcel can join the stock exchange, or be independently
    # sold for cash before it. Only the former joins the per-owner loss pool.
    valued = lot(4,100,40)
    for votes, elect, paid_in_stock, reverse in product((77,78),(False,True),(False,True),(False,True)):
        reg = [holding(0,votes),holding(1,2,stock_class=1),holding(2,98-votes)]
        exchange = dict(fully_traced,lots=parcels+[valued],reduceStock=elect,allowableLossLots=[1,3])
        if paid_in_stock:
            exchange.update(stockValue=100,issuedClasses=[dict(stockClass=3,shares=1,value=100)])
            reg += [holding(1,1,stock_class=3,votes=0)]
        else:
            exchange["cash"] = 100
            assert run([founder,exchange],reg)["code"] == "zeroIssueCashTerms"
            exchange["operatingPurchaseDebt"] = dict(recourseAssumed=0,nonrecourseSubjectTo=0,purchasedLots=[4])
        people = [exchange,founder] if reverse else [founder,exchange]
        identities = [dict(owner=i,taxpayer=dict(name=f"Transferor {i}",ownReturn=i+1)) for i in (0,1)]
        classes = [dict(stockClass=c,valuePerShare=v,venue="neither") for c,v in
                   ([(0,1),(1,0),(3,100)] if paid_in_stock else [(0,1),(1,0)])]
        filing = dict(acquirer=dict(name="Issuer",ownReturn=9),transferors=identities,classes=classes,
                      rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
        raw = run(people,reg,reporting=filing)
        result = raw if paid_in_stock else raw["companion"]
        denom = raw["amountDenominator"]
        assert Fraction(gain(result,0),denom) == (60 if votes==77 else 0), raw
        b = next(row for row in result["postings"] if row["owner"] == 1)
        if not paid_in_stock:
            assert raw["status"] == "operatingAssetPurchase"
            sale, = raw["purchases"]
            row, = sale["assetResults"]
            assert sale["owner"] == 1 and row == dict(lot=4,recognized=60*denom,corporateBasis=100*denom)
        if votes == 77:
            assert result["status"] == "taxable" and raw["reporting"]["corporationStatement"] is None, raw
        else:
            assert result["status"] == "qualified", result
            expected_stock = (100 if elect else 110) if paid_in_stock else (0 if elect else 70)
            assert Fraction(b["aggregateStockBasis"],denom) == expected_stock
            bases = {l["lot"]:Fraction(l["corporateBasis"],denom) for l in b["lots"]}
            if paid_in_stock:
                assert bases == ({1:50,3:20,4:40} if elect else {1:Fraction(300,7),3:Fraction(120,7),4:40})
                assert {c["stockClass"]:Fraction(c["basis"],denom) for c in b["stockClasses"]} == {
                    1:0,3:expected_stock}
                assert b.get("zeroValueClassBasisReview") is None
                assert "zeroValueClassBasisBounds" not in b
                solo = run([exchange],[h for h in reg if h["owner"]==1])
                assert solo["status"] == "qualified"
            else:
                assert bases == ({1:50,3:20} if elect else {1:0,3:0})
                assert [c["stockClass"] for c in b["stockClasses"]] == [1]
            filing_totals = raw["reporting"]["corporationStatement"]["property"]
            filing_units = raw["reporting"]["amountDenominator"]
            assert Fraction(sum(r["marketValue"] for r in filing_totals.values()),filing_units) == (
                200 if paid_in_stock else 100)
            assert Fraction(sum(r["adjustedBasis"] for r in filing_totals.values()),filing_units) == (
                150 if paid_in_stock else 110)
        if paid_in_stock:
            contradiction = dict(exchange,issuedClasses=[dict(stockClass=1,shares=1,value=100)])
            assert run([founder,contradiction],reg)["code"] == "zeroValueStockTrace"
    # Rev. Rul. 68-55: only the positive parcel has FMV to absorb the
    # $20 noncash boot. Reg. §1.362-4 then nets the buyer's $30 built-in loss.
    mixed_noncash = dict(fully_traced,lots=parcels+[valued],stockValue=80,otherBoot=20,
                         bootBasisToCorporation=15,issuedClasses=[dict(stockClass=3,shares=1,value=80)])
    for votes, elect, reverse in product((77,78),(False,True),(False,True)):
        reg = [holding(0,votes),holding(1,2,stock_class=1),holding(2,98-votes),
               holding(1,1,stock_class=3,votes=0)]
        holder = dict(mixed_noncash,reduceStock=elect,allowableLossLots=[1,3])
        if reverse:
            holder = dict(holder,lots=holder["lots"][::-1],
                          distributedAssets=[dict(lot=201,value=20,basis=15)])
        participants = [holder,founder] if reverse else [founder,holder]
        filing = dict(acquirer=dict(name="Issuer",ownReturn=9),
            transferors=[dict(owner=i,taxpayer=dict(name=f"Transferor {i}",ownReturn=i+1)) for i in (0,1)],
            classes=[dict(stockClass=c,valuePerShare=v,venue="neither") for c,v in ((0,1),(1,0),(3,80))],
            rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
        result = run(participants,reg,audit=True,reporting=filing)
        denom = result["amountDenominator"]
        a, b = sorted(result["postings"],key=lambda p: p["owner"])
        control = b["section351Trace"]["control"]
        assert set(control["countedOwners"]) == {0,1} and control["holdings"] == reg, control
        assert control["passes"] == (votes == 78), control
        assert Fraction(gain(result,0),denom) == (0 if votes == 78 else 60), result
        assert Fraction(b["bootPropertyBasis"],denom) == 20, b
        statement = result["reporting"]["corporationStatement"]
        if votes == 77:
            assert result["status"] == "taxable" and statement is None, result
            assert a["stockCost"] == 100*denom and b["stockCost"] == 80*denom, result
            assert a["assetResults"] == [dict(lot=0,recognized=60*denom,corporateBasis=100*denom)], a
            assert Fraction(b["corporateBootRealized"],denom) == 5, b
            assert {l["lot"]:(Fraction(l["recognized"],denom),Fraction(l["corporateBasis"],denom))
                    for l in b["assetResults"]} == {1:(-50,0),3:(-20,0),4:(60,100)}, b
            if not elect and not reverse:
                unclear = run([founder,dict(holder,allowableLossLots=[])],reg)
                assert unclear["status"] == "taxable" and Fraction(gain(unclear,0),unclear["amountDenominator"]) == 60, unclear
                uncertain = next(p for p in unclear["postings"] if p["owner"] == 1)
                assert uncertain["assetResults"] == [dict(lot=4,recognized=60,corporateBasis=100)], uncertain
                assert {r["lot"]:(r["realized"],r["review"]["code"]) for r in uncertain["assetLossReviews"]} == {
                    1:(-50,"allowableLoss"),3:(-20,"allowableLoss")}, uncertain
            continue
        assert result["status"] == "qualified", result
        assert Fraction(a["aggregateStockBasis"],denom) == 40 and Fraction(gain(result,1),denom) == 20, result
        assert [(l["lot"],Fraction(l["corporateBasis"],denom)) for l in a["lots"]] == [(0,40)], a
        assert Fraction(b["corporateBootGain"],denom) == 5, b
        assert {l["lot"]:Fraction(l["corporateBasis"],denom) for l in b["lots"]} == (
            {1:50,3:20,4:60} if elect else {1:Fraction(200,7),3:Fraction(80,7),4:60}), b
        assert Fraction(b["aggregateStockBasis"],denom) == (80 if elect else 110), b
        assert {c["stockClass"]:Fraction(c["basis"],denom) for c in b["stockClasses"]} == {
            1:0,3:80 if elect else 110}, b
        if reverse:
            boot, = b["distributedAssetPostings"]
            assert boot == dict(lot=201,recipientBasis=20*denom,corporateRealized=5*denom,recognized311=5*denom), boot
        totals = statement["property"]
        units = result["reporting"]["amountDenominator"]
        assert Fraction(sum(r["marketValue"] for r in totals.values()),units) == 200
        # The statement reports adjusted bases immediately before transfer,
        # including the rights' $70 basis regardless of the joint election.
        assert Fraction(sum(r["adjustedBasis"] for r in totals.values()),units) == 150
        assert Fraction(totals["lossDuplication"]["adjustedBasis"],units) == 70
        assert Fraction(totals["recognized"]["adjustedBasis"],units) == 40

    boot_cap = cap+[holding(1,1,stock_class=3,votes=0)]
    cash_boot = dict(mixed_noncash,otherBoot=0,cash=20,bootBasisToCorporation=None)
    assert run([founder,cash_boot],boot_cap)["code"] == "zeroIssueCashTerms"
    extra_right = dict(lot=5,title={"exchangedForStock":dict(stockClass=4,shares=1)})
    three_rights = dict(mixed_noncash,lots=parcels+[valued,lot(5,0,10)],
                        zeroValueFacts=mixed_noncash["zeroValueFacts"]+[extra_right])
    extra_cap = boot_cap+[holding(1,1,stock_class=4,votes=0)]
    three = run([founder,three_rights],extra_cap)
    b = next(row for row in three["postings"] if row["owner"] == 1)
    assert {l["lot"]:l["corporateBasis"] for l in b["lots"]} == {1:25,3:10,4:60,5:5}
    assert {c["stockClass"]:c["basis"] for c in b["stockClasses"]} == {1:0,3:120,4:0}
    # An open ordinary price is a missing fact. A linked exchange still
    # requires coordination outside the supported pooled calculation.
    multiple_valued = dict(mixed_noncash,lots=parcels+[valued,lot(6,1,1)],otherBoot=21)
    unknown_price = run([founder,multiple_valued],boot_cap)
    assert (unknown_price["kind"],unknown_price["code"]) == ("missing","missingPooledZeroValuePrice"), unknown_price
    pending = run([founder,mixed_noncash],boot_cap,integration="bindingSale",agreementDate=20250601)
    assert pending["status"] == "pendingZeroOwners", pending
    assert pending["review"]["code"] == "bindingZeroStockDelivery", pending
    assert gain(pending["ifNoneQualify"],0) == 60 and gain(pending["ifAllEligibleQualify"],0) == 0, pending
    founder_controls = [
        dict(h,shares=h["shares"]+(2 if h["owner"]==0 else -2 if h["owner"]==2 else 0))
        for h in boot_cap]+[holding(0,4,stock_class=3,votes=0)]
    determined = run([founder,mixed_noncash],founder_controls,integration="bindingSale",
                     agreementDate=20250601)
    assert determined["status"] == "pendingZeroOwners", determined
    assert gain(determined["companions"],0) == 0, determined
    incomplete = dict(mixed_noncash,zeroValueFacts=partial["zeroValueFacts"])
    assert run([founder,incomplete],boot_cap)["code"] == "zeroExchangeEvidence"
    # One documented undivided price can cover several positive-FMV assets.
    # Of $30 total boot, the $60 parcel takes $18 and the $40 parcel takes
    # $12. The second parcel's $10 gain limits its recognized amount.
    price = dict(positiveLots=[4,6],closingReference="Executed agreement, single pooled price")
    pooled_holder = dict(mixed_noncash,lots=parcels+[lot(4,60,10),lot(6,40,30)],
        stockValue=70,cash=10,issuedClasses=[dict(stockClass=3,shares=1,value=70)],
        pooledZeroValuePrice=price,allowableLossLots=[1,3])
    for votes, elect, debt, reverse in product((77,78),(False,True),(0,20),(False,True)):
        reg = [holding(0,votes),holding(1,2,stock_class=1),holding(2,98-votes),
               holding(1,1,stock_class=3,votes=0)]
        holder = dict(pooled_holder,reduceStock=elect,debt=debt,stockValue=70-debt,
                      issuedClasses=[dict(stockClass=3,shares=1,value=70-debt)])
        if debt:
            holder["debtAllocation"] = [[1,0],[3,0],[4,12],[6,8]]
        people = [founder,holder]
        if reverse:
            holder["lots"] = holder["lots"][::-1]
            people.reverse()
        result = run(people,reg,audit=True)
        units = result["amountDenominator"]
        a,b = sorted(result["postings"],key=lambda row: row["owner"])
        assert Fraction(gain(result,0),units) == (0 if votes == 78 else 60), result
        assert b["section351Trace"]["control"]["passes"] == (votes == 78), b
        assert Fraction(b["bootPropertyBasis"],units) == 20, b
        if votes == 77:
            assert result["status"] == "taxable" and b["stockCost"] == (70-debt)*units, result
            assert {row["lot"]:Fraction(row["recognized"],units) for row in b["assetResults"]} == {
                1:-50,3:-20,4:50,6:10}, b
            continue
        assert result["status"] == "qualified", result
        assert Fraction(b["exchangeGain"]["section351b"],units) == 28, b
        assert b["exchangeGain"]["section357c"] == 0, b
        assert Fraction(b["corporateBootGain"],units) == 5, b
        assert {row["lot"]:Fraction(row["recognized"],units) for row in b["lots"]} == {1:0,3:0,4:18,6:10}, b
        assert {row["lot"]:Fraction(row["corporateBasis"],units) for row in b["lots"]} == (
            {1:50,3:20,4:28,6:40} if elect else {1:Fraction(160,7),3:Fraction(64,7),4:28,6:40}), b
        expected = (70 if elect else 108)-debt
        assert Fraction(b["aggregateStockBasis"],units) == expected, b
        assert {row["stockClass"]:Fraction(row["basis"],units) for row in b["stockClasses"]} == {1:0,3:expected}, b

    # Unexercised purchase rights supply part of the pooled price of
    # the operating parcels. Only actual issued common shares add votes.
    for votes,rights in product((77,78),((20,0),(0,20),(7,13))):
        reg = [holding(0,votes),holding(1,2,stock_class=1),holding(2,98-votes),
               holding(1,1,stock_class=3,votes=0)]
        paper = dict(stockRights=rights[0],warrants=rights[1])
        holder = dict(pooled_holder,otherBoot=0,issuerPurchaseRights=paper,
                      bootBasisToCorporation=None,distributedAssets=None)
        result = run([founder,holder],reg,audit=True)
        units = result["amountDenominator"]
        b = next(row for row in result["postings"] if row["owner"]==1)
        assert Fraction(gain(result,0),units)==(0 if votes==78 else 60),result
        assert b["bootPropertyBasis"]==20*units,b
        if votes==78:
            assert b["exchangeGain"]["section351b"]==28*units,b
            assert b["corporateBootGain"]==0,b
            assert {q["lot"]:Fraction(q["recognized"],units) for q in b["lots"]}=={1:0,3:0,4:18,6:10},b
        else:
            assert result["status"]=="taxable" and b["corporateBootRealized"]==0,b
            assert {q["lot"]:Fraction(q["recognized"],units) for q in b["assetResults"]}=={
                1:-50,3:-20,4:50,6:10},b
        missing = run([founder,dict(holder,pooledZeroValuePrice=None)],reg)
        assert (missing["kind"],missing["code"])==("missing","missingPooledZeroValuePrice"),missing

    three_valued = dict(pooled_holder,cash=12,otherBoot=24,stockValue=84,
        issuedClasses=[dict(stockClass=3,shares=1,value=84)],
        lots=pooled_holder["lots"]+[lot(7,20,19)],
        pooledZeroValuePrice=dict(price,positiveLots=[4,6,7]))
    for elect in (False,True):
        extra = run([founder,dict(three_valued,reduceStock=elect)],boot_cap)
        units = extra["amountDenominator"]
        owner = next(row for row in extra["postings"] if row["owner"] == 1)
        assert {row["lot"]:Fraction(row["recognized"],units) for row in owner["lots"]} == {1:0,3:0,4:18,6:10,7:1},owner
        assert Fraction(owner["aggregateStockBasis"],units) == (84 if elect else 122),owner

    no_control = [holding(0,77),holding(1,2,stock_class=1),holding(2,21),
                  holding(1,1,stock_class=3,votes=0)]
    partial_loss = run([founder,dict(pooled_holder,allowableLossLots=[3])],no_control)
    assert partial_loss["status"] == "taxable" and gain(partial_loss,0) == 60, partial_loss
    holder, = [row for row in partial_loss["postings"] if row["owner"] == 1]
    assert {row["lot"]:row["recognized"] for row in holder["assetResults"]} == {3:-20,4:50,6:10},holder
    unknown, = holder["assetLossReviews"]
    assert (unknown["lot"],unknown["realized"],unknown["corporateBasis"],unknown["review"]["code"]) == (
        1,-50,0,"allowableLoss"),unknown

    for invalid_price in (dict(price,positiveLots=[4]),dict(price,positiveLots=[4,4]),dict(price,closingReference="")):
        assert run([founder,dict(pooled_holder,pooledZeroValuePrice=invalid_price)],boot_cap)["code"] == "pooledZeroValuePrice"
    open_price = run([founder,dict(pooled_holder,pooledZeroValuePrice=None)],boot_cap)
    assert (open_price["kind"],open_price["code"]) == ("missing","missingPooledZeroValuePrice"), open_price
    priced = run([founder,pooled_holder],boot_cap)
    recognized = Fraction(gain(priced,1),priced["amountDenominator"])
    assert recognized == 28, priced
    observed_input_pairs["pooledPositivePrice"] = [open_price["code"],int(recognized)]
    pending = run([founder,pooled_holder],boot_cap,integration="bindingSale",agreementDate=20250601)
    assert pending["status"] == "pendingZeroOwners", pending
    assert pending["review"]["code"] == "bindingZeroStockDelivery", pending
    assert gain(pending["ifNoneQualify"],0) == 60 and gain(pending["ifAllEligibleQualify"],0) == 0, pending
    # Intermountain Lumber, 65 T.C. 1025. A binding old-share sale
    # changes the ownership table. Its buyer pays the shareholder directly.
    a25 = dict(founder,issuedClasses=[dict(stockClass=0,shares=25,value=100)])
    b20 = dict(mixed_noncash,issuedClasses=[dict(stockClass=0,shares=20,value=80)],
               allowableLossLots=[1,3])
    old = [holding(1,4),holding(2,9)]
    approval = dict(seller=1,buyer=3,stockClass=0,shares=3,cashPaidToSeller=12,
                    settledOn=20250630,closingReference="June 1 old-share agreement and June 30 settlement",
                    preIssueHoldings=old)
    binding = dict(integration="bindingSale",agreementDate=20250601,date=20250630)
    binding_gains = {}
    for sold, pooled, reverse in product((3,4),(False,True),(False,True)):
        holder = b20
        if pooled:
            holder = dict(b20,lots=parcels+[lot(4,60,10),lot(6,40,30)],
                          pooledZeroValuePrice=dict(positiveLots=[4,6],
                              closingReference="issuer pooled issue and tangible property price"))
        cap_after = [holding(0,25),holding(1,24-sold),holding(1,2,stock_class=1),
                     holding(2,9),holding(3,sold)]
        sale = dict(approval,shares=sold,cashPaidToSeller=4*sold,
                    preIssueHoldings=old[::-1] if reverse else old)
        parties = [holder,a25] if reverse else [a25,holder]
        register = cap_after[::-1] if reverse else cap_after
        result = run(parties,register,audit=True,bindingOldShareSale=sale,**binding)
        units = result["amountDenominator"]
        qualifies = sold == 3
        assert result["status"] == ("qualified" if qualifies else "taxable"), result
        assert Fraction(gain(result,0),units) == (0 if qualifies else 60), result
        if not pooled and not reverse:
            binding_gains[sold] = int(Fraction(gain(result,0),units))
        a, b = sorted(result["postings"],key=lambda posting: posting["owner"])
        assert a.get("lots",a.get("assetResults"))[0]["corporateBasis"] == (40 if qualifies else 100)*units
        trace = a["section351Trace"]["control"]
        assert set(trace["countedOwners"]) == {0,1} and trace["holdings"] == register, trace
        assert trace["passes"] == qualifies, trace
        assert sum(h["shares"] for h in trace["holdings"] if h["owner"] in trace["countedOwners"]) == 51-sold
        assert sum(h["shares"] for h in trace["holdings"]) == 60
        assert Fraction(b["bootPropertyBasis"],units) == 20, b
        if qualifies:
            assert Fraction(gain(result,1),units) == 20, b
            assert Fraction(b["corporateBootGain"],units) == 5, b
        else:
            assert {r["lot"]: Fraction(r["recognized"],units) for r in b["assetResults"]} == (
                {1:-50,3:-20,4:50,6:10} if pooled else {1:-50,3:-20,4:60}), b
        receipt = result["bindingOldShareSale"]
        assert receipt == dict(seller=1,buyer=3,stockClass=0,shares=sold,settledOn=20250630,
                               agreementDate=20250601,closingReference=approval["closingReference"],
                               cashPaidToSeller=4*sold*units), receipt
    observed_input_pairs["bindingOldShareQuantity"] = [binding_gains[3],binding_gains[4]]
    settled_register = [holding(0,25),holding(1,21),holding(1,2,stock_class=1),
                        holding(2,9),holding(3,3)]
    # Buyer 3 also receives five newly issued shares from the corporate
    # contributor. Restore just those five in the control register.
    delivery = dict(corporateTransferor=0,shareholder=3,stockClass=0,shares=5)
    seller = party(1,[lot(1,80,40)],stockValue=80,issuedClasses=b20["issuedClasses"])
    prior = [holding(0,2),holding(1,4),holding(2,7)]
    delivery_sale = dict(approval,preIssueHoldings=prior)
    restored = [holding(0,27),holding(1,21),holding(2,7),holding(3,3)]
    delivered = [holding(0,22),*restored[1:-1],holding(3,8)]
    combined = run([a25,seller],delivered,bindingOldShareSale=delivery_sale,
                   distributions=[delivery],audit=True,**binding)
    assert combined["status"] == "qualified",combined
    trace = combined["postings"][0]["section351Trace"]["control"]
    assert trace["passes"] and trace["holdings"] == restored,trace
    assert combined["bindingOldShareSale"]["shares"] == 3,combined
    misplaced = run([a25,seller],restored,bindingOldShareSale=delivery_sale,
                    distributions=[delivery],**binding)
    assert (misplaced["kind"],misplaced["code"]) == ("invalid","excessDistribution"),misplaced
    wrong_votes = [holding(0,22),*restored[1:],holding(4,5,votes=2)]
    inconsistent = run([a25,seller],wrong_votes,bindingOldShareSale=delivery_sale,
                       distributions=[dict(delivery,shareholder=4)],**binding)
    assert (inconsistent["kind"],inconsistent["code"]) == ("invalid","invalidClass"),inconsistent
    # Both distributions reverse, including the delivery to a buyer who
    # retains the independently purchased old stock. Only those old shares
    # change the §368(c) threshold.
    deliveries = [dict(delivery, shares=2), dict(delivery, shareholder=4, shares=3)]
    opening = [holding(0, 2), holding(1, 4), holding(2, 9)]
    for sold, reverse in product((3, 4), (False, True)):
        sale = dict(delivery_sale, shares=sold, cashPaidToSeller=4*sold, preIssueHoldings=opening)
        register = [holding(0, 22), holding(1, 24-sold), holding(2, 9),
                    holding(3, sold+2), holding(4, 3)]
        scheduled = deliveries[::-1] if reverse else deliveries
        result = run([a25, seller], register, bindingOldShareSale=sale,
                     distributions=scheduled, audit=True, **binding)
        units = result["amountDenominator"]
        posting = next(row for row in result["postings"] if row["owner"] == 0)
        trace = posting["section351Trace"]["control"]
        assert [(h["owner"], h["shares"]) for h in trace["holdings"]] == [
            (0, 27), (1, 24-sold), (2, 9), (3, sold)], result
        assert trace["passes"] == (sold == 3), result
        assert Fraction(gain(result, 0), units) == (0 if sold == 3 else 60), result
    short = [holding(0, 22), holding(1, 21), holding(2, 9), holding(3, 6), holding(4, 2)]
    missing_delivered_shares = run([a25, seller], short,
        bindingOldShareSale=dict(delivery_sale, preIssueHoldings=opening), distributions=deliveries, **binding)
    assert missing_delivered_shares["code"] == "excessDistribution", missing_delivered_shares

    # Distributor 1 also receives the same class from distributor 0.
    # Distributor 1's ledger identifies the shares delivered to buyer 3
    # as its own issue, separate from both the shares received and sold.
    second_delivery = dict(corporateTransferor=1, shareholder=3, stockClass=0, shares=4)
    first_delivery = dict(delivery, shareholder=1)
    downstream = [holding(0, 22), holding(1, 22), holding(2, 9), holding(3, 7)]
    downstream_sale = dict(delivery_sale, preIssueHoldings=opening)
    for source in (None, "", "Issuer allotment 1 followed into disbursement to buyer 3"):
        named = dict(second_delivery, ownIssueSource=source)
        for scheduled in ([first_delivery, named], [named, first_delivery]):
            result = run([a25, seller], downstream, bindingOldShareSale=downstream_sale,
                         distributions=scheduled, audit=True, **binding)
            if not source:
                assert (result["kind"], result["code"]) == ("missing", "bindingDistributionSource"), result
            else:
                assert result["status"] == "qualified", result
                trace = result["postings"][0]["section351Trace"]["control"]
                assert trace["holdings"] == [holding(0,27), holding(1,21), holding(2,9), holding(3,3)], result

    # Reversing the incoming delivery first temporarily leaves distributor
    # 1 at zero. Its own five shares can still be restored in either order.
    small_issue = dict(seller, issuedClasses=[dict(stockClass=0, shares=5, value=80)])
    sold_out_old = dict(downstream_sale, shares=4, cashPaidToSeller=16)
    at_zero = [holding(0,22), holding(1,5), holding(2,9), holding(3,9)]
    supported = dict(second_delivery, shares=5, ownIssueSource="Distributor 1's full original allotment")
    excessive = dict(supported, shares=6)
    for reverse in (False, True):
        ledger = [first_delivery, supported]
        over = [first_delivery, excessive]
        result = run([a25,small_issue],at_zero,bindingOldShareSale=sold_out_old,
                     distributions=ledger[::-1] if reverse else ledger,audit=True,**binding)
        trace = result["postings"][0]["section351Trace"]["control"]
        assert trace["holdings"] == [holding(0,27), holding(1,5), holding(2,9), holding(3,4)], result
        assert result["status"] == "taxable", result
        bad = run([a25,small_issue],at_zero,bindingOldShareSale=sold_out_old,
                  distributions=over[::-1] if reverse else over,**binding)
        assert bad["code"] == "distributedIssueShares", bad

    for malformed in (dict(approval,settledOn=20250701),dict(approval,shares=5),
                      dict(approval,buyer=0),dict(approval,seller=2),dict(approval,cashPaidToSeller=0),
                      dict(approval,preIssueHoldings=old+old[:1])):
        invalid = run([a25,b20],settled_register,bindingOldShareSale=malformed,**binding)
        assert (invalid["kind"],invalid["code"]) == ("invalid","bindingOldShareSaleLedger"), invalid
    bad_register = settled_register[:-1]+[holding(3,2)]
    invalid = run([a25,b20],bad_register,bindingOldShareSale=approval,**binding)
    assert (invalid["kind"],invalid["code"]) == ("invalid","bindingOldShareSaleLedger"), invalid
    # The issuance and the old stock delivery must each reconcile to the
    # correct owner and class before the final holdings can establish control.
    wrong_value = dict(a25,issuedClasses=[dict(a25["issuedClasses"][0],value=99)])
    old_errors = (
        ([wrong_value,b20],settled_register,approval),
        ([a25,b20],[h for h in settled_register if h["owner"] != 0],approval),
        ([a25,b20],settled_register,dict(approval,stockClass=4)),
    )
    for people, register, sale in old_errors:
        invalid = run(people,register,bindingOldShareSale=sale,**binding)
        assert (invalid["kind"],invalid["code"]) == ("invalid","bindingOldShareSaleLedger"), invalid
    missing = run([dict(a25,issuedClasses=[]),b20],settled_register,bindingOldShareSale=approval,**binding)
    assert (missing["kind"],missing["code"]) == ("missing","bindingOldShareIssueTrace"), missing
    other_votes = dict(approval,preIssueHoldings=[holding(1,4,votes=2),old[1]])
    invalid = run([a25,b20],settled_register,bindingOldShareSale=other_votes,**binding)
    assert (invalid["kind"],invalid["code"]) == ("invalid","bindingOldShareSaleLedger"), invalid
    one_right = dict(b20,zeroValueFacts=b20["zeroValueFacts"][:1])
    missing = run([a25,one_right],settled_register,bindingOldShareSale=approval,**binding)
    assert (missing["kind"],missing["code"]) == ("missing","zeroExchangeEvidence"), missing
    empty_right = dict(b20,zeroValueFacts=[dict(lot=1,title={"exchangedForStockAsPackage":
        dict(lots=[1,3],allotments=[])})])
    invalid = run([a25,empty_right],settled_register,bindingOldShareSale=approval,**binding)
    assert (invalid["kind"],invalid["code"]) == ("invalid","zeroValueStockTrace"), invalid
    no_plan = run([a25,b20],settled_register,bindingOldShareSale=approval,
                  reorganizationPlan=True,**binding)
    assert no_plan["status"] == "stockPurchaseWithFormation", no_plan
    assert no_plan["formation"]["code"] == "bindingReorganizationIssue", no_plan
    assert no_plan["stockPurchase"]["cashPaidToSeller"] == 12, no_plan
    filing_facts = dict(acquirer=dict(name="Issuer", ownReturn=80),
        transferors=[dict(owner=i, taxpayer=dict(name=f"Owner {i}", ownReturn=i+80)) for i in (0,1)],
        classes=[dict(stockClass=0, valuePerShare=4, venue="neither")],
        rulings=[], completeAttachmentsOn=[], grandfatheredAgreement=False)
    filing = run([a25,b20],settled_register,bindingOldShareSale=approval,
                 reorganizationPlan=True,reporting=filing_facts,**binding)["reporting"]
    assert filing["actualReview"]["code"] == "bindingReorganizationIssue", filing
    assert filing["transferorStatements"] == [] and filing["corporationStatement"] is None, filing
    deemed = dict(issued=[], classes=[], valueDenominator=1, rulings=[],
                  completeAttachmentsOn=[], grandfatheredAgreement=False)
    orphan_filing = run([a25,b20],settled_register,bindingOldShareSale=approval,
        reorganizationPlan=True,reporting=dict(filing_facts,deemed304=deemed),**binding)
    assert orphan_filing["reporting"]["code"] == "unexpectedDeemedReport", orphan_filing
    for basis, loss_allowed, realized, recognized in ((8, None, 3, 3), (20, None, -9, None),
                                                        (20, False, -9, 0), (20, True, -9, -9)):
        tax = dict(separateTaxableSale=True, soldBlockBasis=basis, sellerCosts=1, buyerCosts=2, capitalLossAllowed=loss_allowed)
        sale = dict(approval, taxFacts=tax)
        result = run([a25,b20], settled_register, bindingOldShareSale=sale,
                     reorganizationPlan=True, **binding)
        assert result["formation"] == no_plan["formation"], result
        stock_sale = result["stockPurchase"]
        assert (stock_sale["sellerAdjustedBasis"], stock_sale["sellerNetProceeds"], stock_sale["sellerRealized"],
                stock_sale["sellerRecognized"], stock_sale["buyerBasis"]) == (basis,11,realized,recognized,14), stock_sale
        assert ("saleReview" in stock_sale) == (recognized is None), stock_sale
    unresolved_treatment = run([a25,b20],settled_register,bindingOldShareSale=dict(
        approval,taxFacts=dict(soldBlockBasis=8,sellerCosts=1,buyerCosts=2)),
        reorganizationPlan=True,**binding)["stockPurchase"]
    assert unresolved_treatment["sellerNetProceeds"] == 11 and unresolved_treatment["sellerAdjustedBasis"] == 8
    assert unresolved_treatment["sellerRecognized"] is None and unresolved_treatment["buyerBasis"] is None
    for taxable in (True, False):
        facts = dict(separateTaxableSale=taxable, soldBlockBasis=8, sellerCosts=1, buyerCosts=2)
        evidence = dict(approval,taxFacts=facts)
        untraced = run([a25,b20],settled_register,bindingOldShareSale=evidence,
                       reorganizationPlan=True,reporting=filing_facts,**binding)
        quoted = untraced["stockPurchase"]
        assert [quoted[k] for k in ("cashPaidToSeller","sellerCosts","buyerCosts","sellerAdjustedBasis",
                                     "sellerNetProceeds")] == [12,1,2,8,11], quoted
        assert quoted["sellerRecognized"] == (3 if taxable else None), quoted
        assert quoted["buyerBasis"] == (14 if taxable else None), quoted
        if not taxable:
            assert quoted["saleReview"]["code"] == "bindingOldShareAlternativeTreatment", quoted
        assert untraced["reporting"] == filing, untraced
        resolved = run([a25,b20],settled_register,bindingOldShareSale=evidence,reporting=filing_facts,**binding)
        ordinary = run([a25,b20],settled_register,bindingOldShareSale=approval,reporting=filing_facts,**binding)
        posted = resolved.pop("bindingOldShareDisposition")
        money_fields = {"cashPaidToSeller", "sellerCosts", "buyerCosts", "sellerAdjustedBasis",
                        "sellerNetProceeds", "sellerRealized", "sellerRecognized", "buyerBasis"}
        def normalized(row, units):
            return {key: Fraction(value,units) if key in money_fields and value is not None else value
                    for key,value in row.items()}
        assert normalized(posted,resolved["amountDenominator"]) == normalized(
            quoted,untraced["amountDenominator"]), (posted,quoted)
        assert resolved == ordinary, resolved
    wrong_old = run([a25,b20],settled_register,bindingOldShareSale=dict(approval,shares=5),
                    reorganizationPlan=True,**binding)
    assert (wrong_old["kind"],wrong_old["code"]) == ("invalid","bindingOldShareOpeningBlock"), wrong_old
    separate_price = run([a25,b20],settled_register,audit=True,
                         bindingOldShareSale=dict(approval,cashPaidToSeller=13,closingReference=None),**binding)
    units = separate_price["amountDenominator"]
    assert Fraction(gain(separate_price,1),units) == 20, separate_price
    assert Fraction(separate_price["bindingOldShareSale"]["cashPaidToSeller"],units) == 13
    # The seller's entire old voting class can leave the seller's register.
    old_class = dict(approval,stockClass=4,shares=4,cashPaidToSeller=16,
                     preIssueHoldings=[holding(1,4,stock_class=4),old[1]])
    sold_out = [holding(0,25),holding(1,20),holding(1,2,stock_class=1),
                holding(2,9),holding(3,4,stock_class=4)]
    result = run([a25,b20],sold_out,audit=True,bindingOldShareSale=old_class,**binding)
    assert result["status"] == "taxable" and gain(result,0) == 60, result
    assert result["bindingOldShareSale"]["stockClass"] == 4, result
    # The raw register reflects the binding disposition but identifies no
    # source block or stock price. Exact companion outcomes follow eligibility.
    for reverse in (False,True):
        people = [a25,b20]
        pending = run(people[::-1] if reverse else people,
                      settled_register[::-1] if reverse else settled_register,**binding)
        assert pending["status"] == "pendingZeroOwners" and pending["owners"] == [1], pending
        assert pending["review"]["code"] == "bindingZeroStockDelivery", pending
        low, high = (pending[key] for key in ("ifNoneQualify","ifAllEligibleQualify"))
        assert gain(low,0) == 60 and gain(high,0) == 0, pending
        assert [row["owner"] for row in low["postings"]] == [0], low
        assert [row["owner"] for row in high["postings"]] == [0], high
    assert gain(run([a25],settled_register),0) == 60
    assert gain(run([a25,b20],settled_register,bindingOldShareSale=approval,**binding),0) == 0
    definitely_below = run([a25,b20],sold_out,**binding)
    assert definitely_below["status"] == "pendingZeroOwners", definitely_below
    assert gain(definitely_below["companions"],0) == 60, definitely_below
    # The $100 of conveyed operating property is in the closing portfolio
    # in both control views. Investing $800 is exactly 80% of $1,000.
    for invested,register,audit in product((30,400,401,800,801),(settled_register,sold_out),(False,True)):
        portfolio = run([a25,b20],register,audit=audit,**binding,
            existingAssets=[dict(owner=9,value=invested,exposure={"security":dict(issuer=10,issue=0)})])
        assert portfolio["status"] == "pendingZeroOwners" and portfolio["review"]["code"] == "bindingZeroStockDelivery"
        if register == sold_out:
            assert gain(portfolio["companions"],0) == 60,portfolio
        elif invested <= 800:
            assert [gain(portfolio[key],0) for key in ("ifNoneQualify","ifAllEligibleQualify")] == [60,0],portfolio
        else:
            assert gain(portfolio["ifNoneQualify"],0) == 60,portfolio
            assert portfolio["ifAllEligibleQualify"]["code"] == "poolExposureChange",portfolio
            for diversifies in (False,True):
                established = run([a25,b20],register,audit=audit,**binding,
                    investment=dict(example["investment"],existingPoolDiversifies=diversifies),
                    existingAssets=[dict(owner=9,value=invested,exposure={"security":dict(issuer=10,issue=0)})])
                assert gain(established["ifAllEligibleQualify"],0) == (60 if diversifies else 0),established

    bz_corp = party(0, [lot(0, 100, 40)], stockValue=100, issuedClasses=[dict(stockClass=0, shares=60, value=100)])
    bz_disp = party(1, [lot(1, 20, 10), lot(11, 0, 0)], stockValue=20,
                    issuedClasses=[dict(stockClass=0, shares=10, value=20)],
                    zeroValueFacts=[dict(lot=11, title=dict(exchangedForStock=dict(stockClass=1, shares=10)))])
    bz_cap = [holding(0, 40), holding(5, 20), holding(1, 10), holding(1, 10, stock_class=1),
              holding(2, 10), holding(3, 20)]
    bz_out = run([bz_corp, bz_disp], bz_cap, **binding,
                 distributions=[dict(corporateTransferor=0, shareholder=5, stockClass=0, shares=20)],
                 cashUnderwritings=[dict(purchaser=2, underwriter=9, cashLot=99, cash=100,
                                         stockClass=0, shares=10, agent=True, transitory=False)])
    assert bz_out["status"] == "pendingZeroOwners" and bz_out["owners"] == [1], bz_out
    assert bz_out["review"]["code"] == "bindingZeroStockDelivery", bz_out
    assert bz_out["ifNoneQualify"]["status"] == "taxable" and gain(bz_out["ifNoneQualify"], 0) == 60, bz_out
    assert bz_out["ifAllEligibleQualify"]["status"] == "qualified", bz_out
    assert [r["aggregateStockBasis"] for r in bz_out["ifAllEligibleQualify"]["postings"]] == [40, 100], bz_out
    bz_bad = run([bz_corp, bz_disp],
                 [holding(0, 40), holding(5, 20), holding(1, 20), holding(1, 10, stock_class=1), holding(3, 20)],
                 **binding,
                 distributions=[dict(corporateTransferor=0, shareholder=5, stockClass=0, shares=20)],
                 cashUnderwritings=[dict(purchaser=1, underwriter=9, cashLot=99, cash=100,
                                         stockClass=0, shares=10, agent=True, transitory=False)])
    assert (bz_bad["kind"], bz_bad["code"]) == ("gap", "worthlessLot"), bz_bad

    outside_barter = party(8,[dict(lot(81,100,40),exposure={"operating":dict(identity=81)})],
        cash=30,otherBoot=70,distributedAssets=[dict(lot=82,value=70,basis=20)],
        propertyBarters=[dict(surrenderedLot=81,receivedLot=82,surrenderedKind="equipment",receivedKind="equipment")])
    for reversed_parties, sold in product((False,True),(3,4)):
        cap = [holding(0,25),holding(1,24-sold),holding(1,2,stock_class=1),
               holding(2,9),holding(3,sold)]
        people = [outside_barter,a25,b20]
        if reversed_parties:
            people.reverse()
        compound = run(people,cap,audit=True,**binding,
                       bindingOldShareSale=dict(approval,shares=sold,cashPaidToSeller=4*sold))
        assert compound["status"] == "propertyBarters",compound
        settled = compound["companion"]
        units = compound["amountDenominator"]
        assert Fraction(gain(settled,0),units) == (0 if sold==3 else 60),settled
        barter_row, = compound["barters"]
        assert (barter_row["owner"],barter_row["surrenderedLot"],barter_row["receivedLot"]) == (8,81,82)
        assert Fraction(barter_row["transferor"]["recognized"],units) == 60
        assert Fraction(barter_row["corporation"]["recognized"],units) == 50
    warrant_seller = dict(seller,stockValue=75,issuedClasses=[dict(b20["issuedClasses"][0],value=75)],
                          issuerPurchaseRights=dict(stockRights=0,warrants=5))
    warrant_sale = dict(approval,preIssueHoldings=[holding(1,4),holding(2,8)])
    warrant_register = [holding(0,25),holding(1,21),holding(2,8),holding(3,3)]
    composed_rights = run([a25,warrant_seller],warrant_register,bindingOldShareSale=warrant_sale,**binding)
    assert composed_rights["status"] == "qualified" and gain(composed_rights,1) == 5, composed_rights

    # The one valued property absorbs all preferred and other boot.
    preferred = dict(b20,stockValue=75,nonqualifiedPreferred=5,
                     issuedClasses=[dict(b20["issuedClasses"][0],value=75)])
    result = run([a25,preferred],settled_register)
    assert result["status"] == "qualified" and gain(result,1) == 25,result
    holder, = [p for p in result["postings"] if p["owner"]==1]
    assert {r["lot"]:r["recognized"] for r in holder["lots"]} == {1:0,3:0,4:25},holder
    # A priced warrant pool can coexist with a bona fide worthless common
    # allotment. The money value of the warrants belongs only to the valued lot.
    warrants = dict(b20,stockValue=0,issuedClasses=[],issuerPurchaseRights=dict(stockRights=0,warrants=80),
                    pooledZeroValuePrice=dict(positiveLots=[4],closingReference="Shared closing price"))
    result = run([a25,warrants],settled_register)
    assert result["status"] == "qualified" and gain(result,1) == 60,result
    holder, = [p for p in result["postings"] if p["owner"]==1]
    assert {r["lot"]:r["recognized"] for r in holder["lots"]} == {1:0,3:0,4:60},holder
    undocumented_warrant_price = run([a25,dict(warrants,pooledZeroValuePrice=None)],settled_register)
    assert (undocumented_warrant_price["kind"],undocumented_warrant_price["code"]) == (
        "missing","missingPooledZeroValuePrice"),undocumented_warrant_price
    no_allotment = dict(warrants,zeroValueFacts=[dict(lot=n,title="conveyed") for n in (1,3)])
    missing_stock = run([a25,dict(no_allotment,pooledZeroValuePrice=None)],settled_register)
    assert missing_stock["status"] == "taxable",missing_stock
    taxable_holder, = [p for p in missing_stock["postings"] if p["owner"] == 1]
    assert taxable_holder["stockCost"] == 0 and taxable_holder["originalPropertyClasses"] == [],taxable_holder
    invalid_pool = run([a25,no_allotment],settled_register)
    assert (invalid_pool["kind"],invalid_pool["code"]) == ("invalid","pooledZeroValuePrice"),invalid_pool
    # An independent two-parcel deal needs evidence of a pooled price
    # before the noncash consideration and preferred shares can be prorated.
    unresolved = dict(preferred,lots=preferred["lots"]+[lot(9,10,1)],otherBoot=30)
    for reverse in (False,True):
        people = [a25,unresolved]
        open_price = run(people[::-1] if reverse else people,settled_register)
        assert (open_price["kind"],open_price["code"]) == ("missing","missingPooledZeroValuePrice"),open_price
        pooled = dict(unresolved,pooledZeroValuePrice=dict(
            positiveLots=[4,9],closingReference="One price for both valued parcels"))
        people = [a25,pooled]
        priced = run(people[::-1] if reverse else people,settled_register)
        assert priced["status"] == "qualified",priced
        row = next(p for p in priced["postings"] if p["owner"] == 1)
        units = priced["amountDenominator"]
        assert {a["lot"]:Fraction(a["recognized"],units) for a in row["lots"]} == {
            1:0,3:0,4:Fraction(350,11),9:Fraction(35,11)},row
        assert Fraction(row["exchangeGain"]["section351b"],units) == 35,row

    # A traced distribution of a different transferor's new stock adjusts
    # §351(c)(1) control while the validated price of both parcels stays fixed.
    distribution = dict(corporateTransferor=0,shareholder=8,stockClass=0,shares=1)
    final_table = [dict(h,shares=h["shares"]-1) if h["owner"]==0 else h for h in settled_register]+[holding(8,1)]
    combined = run([a25,pooled],final_table,audit=True,distributions=[distribution])
    assert combined["status"] == "qualified",combined
    owner, = [p for p in combined["postings"] if p["owner"]==1]
    units = combined["amountDenominator"]
    assert Fraction(owner["exchangeGain"]["section351b"],units) == 35,owner
    assert owner["section351Trace"]["control"]["holdings"] == settled_register,owner
    excessive = run([a25,pooled],final_table,distributions=[dict(distribution,shares=26)])
    assert excessive["code"] == "distributedIssueShares",excessive

    historical = dict(bindingSince=19970608,written=True,continuouslyBinding=True,
                      fixesPropertyAmount=True,pursuant=True)
    entire_legacy_price = run([a25,dict(pooled,investmentContract=historical)],settled_register)
    assert entire_legacy_price["status"] == "qualified",entire_legacy_price
    assert Fraction(gain(entire_legacy_price,1),entire_legacy_price["amountDenominator"]) == 35,entire_legacy_price

    # A dated contract can cover just one asset package. Both prices and the
    # separate zero-stock allotments are documented, so the remaining question
    # is coordinated output across the historical and current computations.
    linked = dict(pooled,pooledZeroValuePrice=None,investmentContract=historical,investmentContractLots=[1,4],
        issuedClasses=[dict(pooled["issuedClasses"][0],shares=15)],
        investmentContractPrice=dict(cash=0,distributedLots=[80],classShares=[[0,14]],
                                     coveredNonqualifiedPreferred=5),
        distributedAssets=[dict(lot=80,value=25,basis=10),dict(lot=81,value=5,basis=5)])
    linked["lots"] = [dict(l,exposure={"preciousMetal":dict(identity=4,activeBusinessAfter=False)})
                      if l["id"] == 4 else l for l in linked["lots"]]
    linked["allowableLossLots"] = [3]
    linked_facts = dict(
        investment=dict(example["investment"],existingPoolDiversifies=True),
        existingAssets=[dict(owner=9,value=400,exposure={"security":dict(issuer=90,issue=0)})])
    for reverse in (False, True):
        people = [linked,a25] if reverse else [a25,linked]
        result = run(people,settled_register,audit=True,**linked_facts)
        assert result["status"] == "mixed", result
        units = result["amountDenominator"]
        h, = [r for r in result["qualifiedPostings"] if r["owner"] == 1]
        c, = [r for r in result["taxablePostings"] if r["owner"] == 1]
        assert Fraction(h["exchangeGain"]["section351b"],units) == 30,h
        assert Fraction(h["corporateBootGain"],units) == 15,h
        assert Fraction(h["aggregateStockBasis"],units) == 90,h
        assert {r["lot"]:Fraction(r["corporateBasis"],units) for r in h["lots"]} == {1:30,4:70},h
        assert {r["lot"]:Fraction(r["recognized"],units) for r in c["assetResults"]} == {3:-20,9:9},c
        assert {r["lot"]:Fraction(r["corporateBasis"],units) for r in c["assetResults"]} == {3:0,9:10},c
        assert Fraction(c["stockCost"],units) == 5,c
        other, = [r for r in result["taxablePostings"] if r["owner"] == 0]
        assert Fraction(other["assetResults"][0]["recognized"],units) == 60,other
        assert {r["stockClass"]:r["shares"] for r in h["originalPropertyClasses"]} == {0:14,1:1},h
        assert {r["stockClass"]:r["shares"] for r in c["originalPropertyClasses"]} == {0:1,1:1},c
    filing_facts = dict(acquirer=dict(name="Issuer",ownReturn=9),
        transferors=[dict(owner=i,taxpayer=dict(name=name,ownReturn=i+5))
                     for i,name in enumerate(("Founder A","Founder B"))],
        classes=[],rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=True)
    filed = run([a25,linked],settled_register,audit=True,reporting=filing_facts,**linked_facts)
    statement, = filed["reporting"]["transferorStatements"]
    assert statement["attachToReturns"] == [6],statement
    assert statement["grandfatheredProperty"] == {"marketValue":100,"adjustedBasis":90},statement
    corporate = filed["reporting"]["corporationStatement"]
    assert corporate["attachToReturns"] == [9],corporate
    assert corporate["grandfatheredProperty"] == statement["grandfatheredProperty"],corporate
    assert statement["property"] is None and corporate["property"] is None,filed

    below_control = [dict(holding,shares=holding["shares"] +
                          (1 if holding["owner"] == 2 else -1 if holding["owner"] == 1 and
                           holding["stockClass"] == 0 else 0)) for holding in settled_register]
    taxable = run([a25,linked],below_control,audit=True,reporting=filing_facts,**linked_facts)
    assert taxable["status"] == "taxable",taxable
    assert not taxable["reporting"]["transferorStatements"],taxable
    taxable_assets = {a["lot"]:a["recognized"] for r in taxable["postings"] for a in r["assetResults"]}
    assert taxable_assets == {0:60,3:-20,4:60,9:9},taxable
    missing = run([a25,dict(linked,investmentContractPrice=None)],settled_register,**linked_facts)
    assert (missing["kind"],missing["code"]) == ("missing","contractPriceTrace"),missing
    wrong_price = dict(linked["investmentContractPrice"],distributedLots=[82])
    invalid = run([a25,dict(linked,investmentContractPrice=wrong_price)],settled_register,**linked_facts)
    assert (invalid["kind"],invalid["code"]) == ("invalid","contractPrice"),invalid

    joint = dict(linked,zeroValueFacts=[
        dict(lot=1,title={"exchangedForStockAsPackage":dict(lots=[1,3],allotments=[[1,2]])}),
        dict(lot=3,title="conveyed")])
    unresolved = run([a25,joint],settled_register,**linked_facts)
    assert (unresolved["kind"],unresolved["code"]) == ("missing","zeroContractStockAllocation"),unresolved
    fractional_price = dict(linked["investmentContractPrice"],classShares=None,classValues=[[0,70]])
    fractional = dict(linked,issuedClasses=[dict(linked["issuedClasses"][0],shares=14)],
                      investmentContractPrice=fractional_price)
    undelivered = run([a25,fractional],settled_register,**linked_facts)
    assert (undelivered["kind"],undelivered["code"]) == ("missing","zeroContractStockAllocation"),undelivered
    open_scope = run([a25,dict(linked,investmentContractPrice=None,pooledZeroValuePrice=pooled["pooledZeroValuePrice"])],
                     settled_register,**linked_facts)
    assert (open_scope["kind"],open_scope["code"]) == ("gap","worthlessLot"),open_scope
    same_regime = run([a25,linked],settled_register,audit=True)
    assert same_regime["status"] == "qualifiedGainPending",same_regime
    units = same_regime["amountDenominator"]
    open_basis, = same_regime["pendingPostings"]
    assert open_basis["owner"] == 1 and open_basis["settlementReview"]["code"] == "zeroContractClosing",open_basis
    assert Fraction(open_basis["exchangeGain"]["section351b"],units) == 35,open_basis
    assert Fraction(open_basis["aggregateStockBasis"],units) == 111,open_basis
    assert {b["lot"]:(Fraction(b["lower"],units),Fraction(b["upper"],units))
            for b in open_basis["corporateBasisRanges"]} == {
                1:(Fraction(170,7),30),3:(4,Fraction(68,7)),4:(70,70),9:(6,6)},open_basis
    independent, = same_regime["companion"]["postings"]
    assert independent["owner"] == 0 and independent["exchangeGain"]["total"] == 0,independent

    partial_filing = run([a25,linked],settled_register,audit=True,reporting=filing_facts)["reporting"]
    assert partial_filing["actualReview"]["code"] == "zeroContractClosing",partial_filing
    statement, = partial_filing["transferorStatements"]
    assert statement["attachToReturns"] == [5],statement
    assert partial_filing["corporationStatement"] is None,partial_filing

    coordinated = dict(linked,investmentContractPrice=dict(linked["investmentContractPrice"],
                                                           oneCoordinatedClosing=True))
    conflicting_order = dict(coordinated,investmentContractPrice=dict(
        coordinated["investmentContractPrice"],firstAcquiredStock=dict(
            first="historical",closingReference="Historical shares were acquired first")))
    rejected = run([a25,conflicting_order],settled_register,audit=True)
    assert (rejected["kind"],rejected["code"]) == ("invalid","contractPrice"),rejected
    together = run([a25,coordinated],settled_register,audit=True)
    assert together["status"] == "qualified",together
    units = together["amountDenominator"]
    q, = [r for r in together["postings"] if r["owner"] == 1]
    assert Fraction(q["exchangeGain"]["section351b"],units) == 35,q
    assert Fraction(q["aggregateStockBasis"],units) == 111,q
    assert {b["lot"]:Fraction(b["corporateBasis"],units) for b in q["lots"]} == {
        1:Fraction(170,7),3:Fraction(68,7),4:70,9:6},q

    class_basis_only = dict(linked,lots=[dict(p,basis=0) if p["value"] == 0 else p
                                          for p in linked["lots"]])
    share_basis_open = run([a25,class_basis_only],settled_register,audit=True)
    share_row, = share_basis_open["pendingPostings"]
    assert share_row["settlementReview"]["code"] == "zeroContractClosing",share_row
    assert share_row["aggregateStockBasis"] == 41,share_row
    assert all(l["lower"] == l["upper"] for l in share_row["corporateBasisRanges"]),share_row

    equal_bases = {1:5,3:1,4:23,9:1}
    invariant = dict(linked,lots=[dict(p,basis=equal_bases[p["id"]]) for p in linked["lots"]])
    same_amounts = run([invariant,a25],settled_register,audit=True)
    proved_joint = dict(invariant,investmentContractPrice=coordinated["investmentContractPrice"])
    assert same_amounts == run([proved_joint,a25],settled_register,audit=True),same_amounts
    assert same_amounts["status"] == "qualified",same_amounts
    q, = [r for r in same_amounts["postings"] if r["owner"] == 1]
    assert Fraction(q["aggregateStockBasis"],same_amounts["amountDenominator"]) == 30,q

    independently_dated = dict(invariant,lots=[
        dict(l,acquired=20240101) if l["id"] == 9 else l for l in invariant["lots"]])
    periods_open = run([a25,independently_dated],settled_register,audit=True)
    assert periods_open["status"] == "qualifiedGainPending",periods_open
    dated_row, = periods_open["pendingPostings"]
    assert dated_row["settlementReview"]["code"] == "zeroContractClosing",dated_row
    assert dated_row["aggregateStockBasis"] == 30,dated_row

    def contract_sequence(earlier_historical, opening_b):
        opening = [holding(1,opening_b),holding(2,9),holding(3,3)]
        first_count = 14 if earlier_historical else 1
        first = [holding(1,opening_b+first_count),holding(1,1,stock_class=1),*opening[1:]]
        final = [holding(0,25),holding(1,opening_b+15),holding(1,2,stock_class=1),*opening[1:]]
        closing = dict(owner=1,historicalFirst=earlier_historical,firstDate=20250601,
            independentClosingsReference="Two delivered issuances, neither conditioned on the other",
            openingHoldings=opening,firstHoldings=first,
            firstExistingAssets=[],firstInvestment=example["investment"],
            earlierLotValuesAtSecond=[[1,0],[4,100]] if earlier_historical else [[3,0],[9,10]],
            firstReporting=dict(filing_facts,transferors=filing_facts["transferors"][1:]))
        return (final,closing)

    for historical_first, opening_shares in product((False, True),(6,65)):
        final, closing = contract_sequence(historical_first,opening_shares)
        separate = run([a25,linked],final,audit=True,separateContractClosings=closing,reporting=filing_facts)
        assert separate["status"] == "separateContractClosings",separate
        assert separate["firstClosing"]["date"] == 20250601,separate
        assert separate["secondClosing"]["date"] == example["date"],separate
        early = separate["firstClosing"]["assessment"]
        late = separate["secondClosing"]["assessment"]
        assert early["status"] == ("taxable" if opening_shares==6 else "qualified"),early
        assert late["status"] == "qualified",late
        first_positive = 4 if historical_first else 9
        next_positive = 9 if historical_first else 4
        first, = early["postings"]
        second, = [r for r in late["postings"] if r["owner"] == 1]
        assets = first.get("lots",first.get("assetResults"))
        expected_first = (60 if historical_first else 9) if opening_shares==6 else (
            30 if historical_first else 5)
        assert next(r["recognized"] for r in assets if r["lot"] == first_positive) == expected_first,early
        assert next(r["recognized"] for r in second["lots"] if r["lot"] == next_positive) == (
            5 if historical_first else 30),late
        assert set(separate["reporting"]) == {"firstClosing","secondClosing"},separate

    def direct_arm(is_historical, ref):
        ids = (1,4) if is_historical else (3,9)
        old = is_historical
        return dict(linked,lots=[l for l in linked["lots"] if l["id"] in ids],
            zeroValueFacts=[f for f in linked["zeroValueFacts"] if f["lot"] in ids],
            investmentContract=historical if old else None,
            investmentContractLots=None,investmentContractPrice=None,
            issuedClasses=[dict(stockClass=0,shares=14 if old else 1,value=70 if old else 5)],
            stockValue=70 if old else 5,nonqualifiedPreferred=5 if old else 0,
            otherBoot=25 if old else 5,bootBasisToCorporation=10 if old else 5,
            distributedAssets=[linked["distributedAssets"][0 if old else 1]],
            allowableLossLots=[] if old else [3],
            pooledZeroValuePrice=dict(positiveLots=[4 if old else 9],closingReference=ref))

    for audit, historical_first in product((False,True),(False,True)):
        final, closing = contract_sequence(historical_first,65)
        separate = run([a25,linked],final,audit=audit,separateContractClosings=closing,reporting=filing_facts)
        ref = closing["independentClosingsReference"]
        early = direct_arm(historical_first,ref)
        late = direct_arm(not historical_first,ref)
        first = run([early],closing["firstHoldings"],audit=audit,date=closing["firstDate"])
        earlier_assets = [dict(owner=1,exposure=l["exposure"],value=l["value"]) for l in early["lots"]]
        second = run([a25,late],final,audit=audit,existingAssets=earlier_assets)
        assert first.pop("amountDenominator") == second.pop("amountDenominator") == separate["amountDenominator"]
        assert separate["firstClosing"]["assessment"] == first,separate
        assert separate["secondClosing"]["assessment"] == second,separate
        fewer_reports = run([a25,linked],final,audit=audit,reporting=filing_facts,
                             separateContractClosings=dict(closing,firstReporting=None))
        assert fewer_reports.pop("reporting") == {"secondClosing":separate.pop("reporting")["secondClosing"]}
        assert fewer_reports == separate,fewer_reports

    for opening_owner in (6,65):
        cap, sequence = contract_sequence(True,opening_owner)
        for field in ("firstExistingAssets","firstInvestment"):
            without_first_portfolio = run([a25,linked],cap,reporting=filing_facts,
                separateContractClosings=dict(sequence,**{field:None}))
            assert without_first_portfolio["secondClosing"]["assessment"]["status"] == (
                "qualified"),without_first_portfolio
            early = without_first_portfolio["firstClosing"]["assessment"]
            if opening_owner == 6:
                assert early["status"] == "taxable",early
            else:
                assert (early["kind"],early["code"]) == ("missing","firstContractClosingPortfolio"),early
                assert without_first_portfolio["reporting"]["secondClosing"]["corporationStatement"],without_first_portfolio

    final, closing = contract_sequence(True,6)
    for register in ("openingHoldings","firstHoldings"):
        missing_register = run([a25,linked],final,separateContractClosings=dict(closing,**{register:None}))
        assert (missing_register["kind"],missing_register["code"]) == ("missing","contractClosingControl"),missing_register
    for audit in (False,True):
        high, registered = contract_sequence(True,65)
        explicit = run([a25,linked],high,separateContractClosings=registered,
                       audit=audit,reporting=filing_facts)
        recovered = run([dict(a25,issuedClasses=[]),linked],high,separateContractClosings=registered,
                        audit=audit,reporting=filing_facts)
        assert recovered == explicit,recovered
        two_classes = [dict(h,shares=20) if h["owner"] == 0 else h for h in high]+[holding(0,5,stock_class=3)]
        pending_classes = run([dict(a25,issuedClasses=[]),linked],two_classes,
                              separateContractClosings=registered,audit=audit,reporting=filing_facts)
        assert pending_classes["firstClosing"] == explicit["firstClosing"],pending_classes
        assert pending_classes["reporting"]["firstClosing"] == explicit["reporting"]["firstClosing"],pending_classes
        later = pending_classes["secondClosing"]
        assert (later["assessment"]["kind"],later["assessment"]["code"]) == ("missing","contractClosingShares"),later
        assert later["unpricedShareAllotments"] == [dict(owner=0,classes=[
            dict(stockClass=0,shares=20),dict(stockClass=3,shares=5)])],later
        absent = run([dict(a25,issuedClasses=[]),linked],[h for h in high if h["owner"] != 0],
                     separateContractClosings=registered,audit=audit)
        assert (absent["kind"],absent["code"]) == ("invalid","contractClosingRegister"),absent
    missing_portfolio = run([a25,linked],final,separateContractClosings=dict(
        closing,earlierLotValuesAtSecond=None))
    assert missing_portfolio["firstClosing"]["assessment"]["status"] == "taxable",missing_portfolio
    pending_later = missing_portfolio["secondClosing"]["assessment"]
    assert (pending_later["kind"],pending_later["code"]) == ("missing","contractClosingPortfolio"),pending_later
    all_operating = dict(linked,lots=[dict(l,exposure=machine["exposure"]) for l in linked["lots"]])
    for historical_first in (False,True):
        operating_register, operating_sequence = contract_sequence(historical_first,65)
        operating_sequence["earlierLotValuesAtSecond"] = None
        unchanged = run([a25,all_operating],operating_register,audit=True,
                        separateContractClosings=operating_sequence)
        assert unchanged["firstClosing"]["assessment"]["status"] == "qualified",unchanged
        assert unchanged["secondClosing"]["assessment"]["status"] == "qualified",unchanged
    reserve = [dict(owner=9,value=400,exposure={"security":dict(issuer=90,issue=0)})]
    no_diversification = run([a25,linked],final,separateContractClosings=dict(
        closing,earlierLotValuesAtSecond=None),existingAssets=reserve,
        investment=dict(example["investment"],existingPoolDiversifies=False))
    assert no_diversification["secondClosing"]["assessment"]["status"] == "qualified",no_diversification

    outside_open = [dict(h,shares=h["shares"]+(1 if h["owner"]==2 else 0))
                    for h in closing["openingHoldings"]]
    outside_first = [dict(h,shares=h["shares"]+(1 if h["owner"]==2 else 0))
                     for h in closing["firstHoldings"]]
    outside_final = [dict(h,shares=h["shares"]+(1 if h["owner"]==2 else 0)) for h in final]
    no_control = run([a25,linked],outside_final,audit=True,separateContractClosings=dict(
        closing,openingHoldings=outside_open,firstHoldings=outside_first,earlierLotValuesAtSecond=None))
    assert no_control["firstClosing"]["assessment"]["status"] == "taxable",no_control
    assert no_control["secondClosing"]["assessment"]["status"] == "taxable",no_control
    wrong_portfolio = run([a25,linked],final,separateContractClosings=dict(
        closing,earlierLotValuesAtSecond=[[1,0],[9,100]]))
    assert (wrong_portfolio["kind"],wrong_portfolio["code"]) == ("invalid","contractClosingRegister"),wrong_portfolio
    def differing_class_votes(register):
        return [dict(h,votesPerShare=2) if h["owner"] == 2 else h for h in register]

    invalid_class = run([a25,linked],differing_class_votes(final),separateContractClosings=dict(
        closing,openingHoldings=differing_class_votes(closing["openingHoldings"]),
        firstHoldings=differing_class_votes(closing["firstHoldings"]),
        firstExistingAssets=None,earlierLotValuesAtSecond=None))
    assert (invalid_class["kind"],invalid_class["code"]) == ("invalid","contractClosingRegister"),invalid_class
    wrong_first = dict(closing,firstHoldings=[h for h in closing["firstHoldings"] if h["stockClass"] == 0])
    wrong = run([a25,linked],final,separateContractClosings=wrong_first)
    assert (wrong["kind"],wrong["code"]) == ("invalid","contractClosingRegister"),wrong
    invalid_date = run([a25,linked],final,separateContractClosings=dict(closing,firstDate=example["date"]))
    assert (invalid_date["kind"],invalid_date["code"]) == ("invalid","contractClosingRegister"),invalid_date
    year_outside = run([a25,linked],final,separateContractClosings=dict(closing,firstDate=20241231))
    assert (year_outside["kind"],year_outside["code"]) == ("scope","formationDate"),year_outside
    after_first = dict(linked,lots=[dict(l,acquired=20250602) if l["id"] == 4 else l for l in linked["lots"]])
    late_title = run([a25,after_first],final,separateContractClosings=closing)
    assert (late_title["kind"],late_title["code"]) == ("invalid","contractClosingRegister"),late_title
    invalid_joint = run([a25,coordinated],final,separateContractClosings=closing)
    assert (invalid_joint["kind"],invalid_joint["code"]) == ("invalid","contractClosingRegister"),invalid_joint
    absent_owner = run([a25,linked],final,separateContractClosings=dict(closing,owner=99))
    assert (absent_owner["kind"],absent_owner["code"]) == ("invalid","contractClosingRegister"),absent_owner
    unsupported_owner = run([a25,linked],final,separateContractClosings=dict(closing,owner=0))
    assert (unsupported_owner["kind"],unsupported_owner["code"]) == ("gap","worthlessLot"),unsupported_owner
    unsupported_distribution = run([a25,linked],final,separateContractClosings=closing,distributions=[distribution])
    assert (unsupported_distribution["kind"],unsupported_distribution["code"]) == ("gap","worthlessLot"),unsupported_distribution

    final, closing = contract_sequence(True,65)
    changing_value = dict(linked,distributedAssets=[
        dict(linked["distributedAssets"][0],value=23),dict(linked["distributedAssets"][1],value=7)])
    separate_prices = run([a25,changing_value],final,audit=True,separateContractClosings=closing)
    assert separate_prices["status"] == "separateContractClosings",separate_prices
    old, = separate_prices["firstClosing"]["assessment"]["postings"]
    new, = [r for r in separate_prices["secondClosing"]["assessment"]["postings"] if r["owner"] == 1]
    assert old["exchangeGain"]["section351b"] == 28,old
    assert new["exchangeGain"]["section351b"] == 7,new
    assert old["section351Trace"]["issuedPropertyClasses"][0] == dict(stockClass=0,shares=14,value=72),old
    assert new["section351Trace"]["issuedPropertyClasses"][0] == dict(stockClass=0,shares=1,value=3),new
    wrongly_prorated = dict(changing_value,investmentContractPrice=dict(
        changing_value["investmentContractPrice"],classShares=[[0,13]]))
    wrong_counts = run([a25,wrongly_prorated],final,separateContractClosings=closing)
    assert (wrong_counts["kind"],wrong_counts["code"]) == ("invalid","contractClosingRegister"),wrong_counts

    missing_contract_price = run([a25,dict(linked,investmentContractPrice=None)],final,
                                 separateContractClosings=closing)
    assert (missing_contract_price["kind"],missing_contract_price["code"]) == ("missing","contractPriceTrace")
    zero_package = run([a25,joint],final,separateContractClosings=closing)
    assert (zero_package["kind"],zero_package["code"]) == ("missing","zeroContractStockAllocation"),zero_package
    zero_later_stock = dict(linked,distributedAssets=[
        dict(linked["distributedAssets"][0],value=20),dict(linked["distributedAssets"][1],value=10)])
    zero_later = run([a25,zero_later_stock],final,separateContractClosings=closing)
    assert (zero_later["kind"],zero_later["code"]) == ("gap","worthlessLot"),zero_later
    extra_class = dict(linked,issuedClasses=[dict(stockClass=0,shares=14,value=70),
                                           dict(stockClass=2,shares=1,value=5)])
    final_extra = [dict(h,shares=h["shares"]-1) if h["owner"]==1 and h["stockClass"]==0 else h
                   for h in final]+[holding(1,1,stock_class=2)]
    missing_multiclass_prices = run([a25,extra_class],final_extra,separateContractClosings=closing)
    assert (missing_multiclass_prices["kind"],missing_multiclass_prices["code"]) == (
        "gap","worthlessLot"),missing_multiclass_prices

    fractional_owner = dict(linked,lots=linked["lots"]+[lot(11,0,7)],investmentContractLots=[1,4,11],
        zeroValueFacts=linked["zeroValueFacts"]+[dict(lot=11,title={"exchangedForStock":dict(stockClass=1,shares=1)})])
    final, closing = contract_sequence(True,65)
    final = [dict(h,shares=3) if h["stockClass"]==1 else h for h in final]
    closing["firstHoldings"] = [dict(h,shares=2) if h["stockClass"]==1 else h for h in closing["firstHoldings"]]
    closing["earlierLotValuesAtSecond"].append([11,0])
    for external in (340,341):
        priced = run([a25,fractional_owner],final,audit=True,separateContractClosings=closing,
            reporting=filing_facts,investment=dict(example["investment"],existingPoolDiversifies=True),
            existingAssets=[dict(owner=9,value=external,exposure={"security":dict(issuer=90,issue=0)})])
        assert priced["status"] == "separateContractClosings",priced
        units = priced["amountDenominator"]
        assert units == 19,priced
        first, = priced["firstClosing"]["assessment"]["postings"]
        assert {r["lot"]:Fraction(r["corporateBasis"],units) for r in first["lots"]} == {
            1:Fraction(500,19),4:70,11:Fraction(70,19)},first
        assert {r["stockClass"]:r["shares"] for r in first["originalPropertyClasses"]} == {0:14,1:2},first
        second = priced["secondClosing"]["assessment"]
        assert second["status"] == ("qualified" if external==340 else "taxable"),second
        reports = priced["reporting"]
        assert reports["firstClosing"]["amountDenominator"] == reports["secondClosing"]["amountDenominator"] == units,reports
        assert reports["firstClosing"]["corporationStatement"]["transferDates"] == [20250601],reports
        statement = reports["secondClosing"]["corporationStatement"]
        if external == 340:
            assert statement["transferDates"] == [example["date"]],reports
            assert Fraction(statement["grandfatheredProperty"]["marketValue"],units) == 110,reports
        else:
            assert statement is None,reports

    # A sale of the entire newly issued nonvoting block can leave the
    # contributor with only its old nonvoting holdings for §368(c).
    new_holder = dict(b20,issuedClasses=[dict(stockClass=3,shares=20,value=80)])
    new_cash_sale = dict(approval,stockClass=3,shares=20,cashPaidToSeller=80)
    for nonvoting, reverse in product((0,79,80),(False,True)):
        old_register = [holding(2,3)]
        if nonvoting:
            old_register.append(holding(1,nonvoting,stock_class=3,votes=0))
        if nonvoting == 79:
            old_register.append(holding(2,1,stock_class=3,votes=0))
        issue_register = [holding(0,25),holding(1,2,stock_class=1),holding(2,3),
                    holding(1,nonvoting+20,stock_class=3,votes=0)]
        final_register = [holding(0,25),holding(1,2,stock_class=1),holding(2,3),
                          holding(3,20,stock_class=3,votes=0)]
        if nonvoting:
            final_register.append(holding(1,nonvoting,stock_class=3,votes=0))
        if nonvoting == 79:
            issue_register.append(holding(2,1,stock_class=3,votes=0))
            final_register.append(holding(2,1,stock_class=3,votes=0))
        people = [a25,new_holder]
        if reverse:
            issue_register.reverse()
            old_register.reverse()
            final_register.reverse()
            people.reverse()
        record = dict(sale=dict(new_cash_sale,preIssueHoldings=old_register),
                      originalIssueHoldings=issue_register,priceEvidence="issueFairValue")
        result = run(people,final_register,audit=True,bindingNewShareSale=record,**binding)
        qualifies = nonvoting == 80
        units = result["amountDenominator"]
        assert result["status"] == ("qualified" if qualifies else "taxable"), result
        assert Fraction(gain(result,0),units) == (0 if qualifies else 60), result
        assert Fraction(result["bindingNewShareSale"]["cashPaidToSeller"],units) == 80, result
        a,b = sorted(result["postings"],key=lambda row: row["owner"])
        trace = a["section351Trace"]["control"]
        assert trace["holdings"] == final_register and trace["passes"] == qualifies, trace
        assert Fraction(b["bootPropertyBasis"],units) == 20, b
        if qualifies:
            assert Fraction(gain(result,1),units) == 20, b
        if not reverse:
            separate_evidence = dict(issueClassValue=80,propertyPriceReference="binding property closing, schedule A",
                                     stockSaleReference="negotiated stock sale, schedule B")
            separate = dict(record,sale=dict(record["sale"],cashPaidToSeller=79),
                            priceEvidence={"separatePrices":separate_evidence})
            priced = run(people,final_register,audit=True,bindingNewShareSale=separate,**binding)
            units = priced["amountDenominator"]
            assert Fraction(gain(priced,0),units) == (0 if qualifies else 60), priced
            assert Fraction(priced["bindingNewShareSale"]["cashPaidToSeller"],units) == 79, priced
            if qualifies:
                assert Fraction(gain(priced,1),units) == 20, priced
        if nonvoting in (79,80):
            combined = run([*people,outside_barter],final_register,audit=True,
                           bindingNewShareSale=record,**binding)
            assert combined["status"] == "propertyBarters",combined
            units = combined["amountDenominator"]
            assert Fraction(gain(combined["companion"],0),units) == (0 if qualifies else 60),combined
            assert Fraction(combined["barters"][0]["transferor"]["recognized"],units) == 60
        if nonvoting in (79,80):
            facts = dict(acquirer=dict(name="Issuer",ownReturn=9),transferors=[
                dict(owner=0,taxpayer=dict(name="Contributor",ownReturn=8)),
                dict(owner=1,taxpayer=dict(name="Seller",ownReturn=7))],
                classes=[dict(stockClass=i,valuePerShare=value,venue="neither") for i,value in ((0,4),(1,0),(3,4))],
                rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
            filed = run(people,final_register,audit=True,bindingNewShareSale=record,reporting=facts,**binding)
            filing = filed.pop("reporting")
            assert filed==result and filing["deemedContribution"] is None,filing
            if not reverse:
                separately_priced = run(people,final_register,bindingNewShareSale=separate,reporting=facts,**binding)
                assert separately_priced["reporting"]==filing,separately_priced
            if qualifies:
                assert {s["subject"]["name"] for s in filing["transferorStatements"]}=={"Contributor","Seller"}
                corp = filing["corporationStatement"]["property"]
                den = filing["amountDenominator"]
                assert corp["recognized"]==dict(marketValue=100*den,adjustedBasis=40*den)
                assert corp["other"]==dict(marketValue=100*den,adjustedBasis=40*den)
                assert corp["lossDuplication"]==dict(marketValue=0,adjustedBasis=70*den)
            else:
                assert filing["transferorStatements"]==[] and filing["corporationStatement"] is None,filing
        if nonvoting == 0 and not reverse:
            testimony = dict(record,sale=dict(record["sale"],cashPaidToSeller=79))
            invalid = run(people,final_register,bindingNewShareSale=testimony,**binding)
            assert (invalid["kind"],invalid["code"]) == ("invalid","bindingNewSharePrice"), invalid
            wrong_issue = dict(record,originalIssueHoldings=issue_register+[holding(8,1)])
            invalid = run(people,final_register,bindingNewShareSale=wrong_issue,**binding)
            assert (invalid["kind"],invalid["code"]) == ("invalid","bindingNewShareSaleLedger"), invalid
            invalid = run(people,final_register,bindingNewShareSale=record,
                          bindingOldShareSale=approval,**binding)
            assert (invalid["kind"],invalid["code"]) == ("invalid","multipleBindingShareSales"), invalid
            # A rejected closing must identify a ledger problem before the
            # taxpayer can rely on the control result for the property issue.
            sale = record["sale"]
            wrong_value = dict(a25,issuedClasses=[dict(a25["issuedClasses"][0],value=99)])
            new_errors = (
                (people,final_register,dict(record,sale=dict(sale,settledOn=20250701))),
                (people,final_register,dict(record,sale=dict(sale,preIssueHoldings=old_register*2))),
                ([wrong_value,new_holder],final_register,record),
                (people,final_register,dict(record,originalIssueHoldings=[
                    h for h in issue_register if h["owner"] != 0])),
                (people,final_register,dict(record,sale=dict(sale,stockClass=4))),
                (people,final_register,dict(record,sale=dict(sale,shares=21,cashPaidToSeller=84))),
                (people,[dict(h,shares=19) if h["owner"] == 3 else h for h in final_register],record),
            )
            for issuers, register, new_sale in new_errors:
                invalid = run(issuers,register,bindingNewShareSale=new_sale,**binding)
                assert (invalid["kind"],invalid["code"]) == ("invalid","bindingNewShareSaleLedger"), invalid
        if nonvoting == 79 and not reverse:
            bad_vote_issue = [dict(h,votesPerShare=1)
                              if h["owner"] == 2 and h["stockClass"] == 3 else h for h in issue_register]
            invalid = run(people,final_register,
                          bindingNewShareSale=dict(record,originalIssueHoldings=bad_vote_issue),**binding)
            assert (invalid["kind"],invalid["code"]) == ("invalid","bindingNewShareSaleLedger"), invalid
    dist_delivery = dict(corporateTransferor=0,shareholder=4,stockClass=0,shares=5)
    delivered_final = [holding(0,20),holding(4,5),holding(1,2,stock_class=1),holding(2,3),
                       holding(1,80,stock_class=3,votes=0),holding(3,20,stock_class=3,votes=0)]
    dist_old = [holding(1,80,stock_class=3,votes=0),holding(2,3)]
    dist_issue = [holding(0,25),holding(1,2,stock_class=1),holding(2,3),holding(1,100,stock_class=3,votes=0)]
    dist_sale = dict(sale=dict(new_cash_sale,preIssueHoldings=dist_old),
                     originalIssueHoldings=dist_issue,priceEvidence="issueFairValue")
    dist_new = run([a25,new_holder],delivered_final,audit=True,bindingNewShareSale=dist_sale,
                   distributions=[dist_delivery],**binding)
    assert dist_new["status"] == "qualified" and gain(dist_new,0) == 0, dist_new
    over_dist = [dict(corporateTransferor=1,shareholder=4,stockClass=3,shares=1)]
    over_final = [holding(0,25),holding(1,2,stock_class=1),holding(2,3),holding(4,1,stock_class=3,votes=0),
                  holding(1,79,stock_class=3,votes=0),holding(3,20,stock_class=3,votes=0)]
    over_res = run([a25,new_holder],over_final,bindingNewShareSale=dist_sale,
                   distributions=over_dist,**binding)
    assert (over_res["kind"],over_res["code"]) == ("invalid","distributedIssueShares"), over_res
    zero_sale_holder = dict(b20,zeroValueFacts=[
        dict(lot=1,title={"exchangedForStock":dict(stockClass=3,shares=1)}),
        dict(lot=3,title={"exchangedForStock":dict(stockClass=1,shares=1)})])
    zero_issue = [holding(0,25),holding(1,20),holding(1,1,stock_class=1),
                  holding(2,3),holding(1,1,stock_class=3,votes=0)]
    zero_closing = zero_issue[:-1]+[holding(3,1,stock_class=3,votes=0)]
    zero_claim = dict(sale=dict(new_cash_sale,shares=1,cashPaidToSeller=1,
                               preIssueHoldings=[holding(2,3)]),originalIssueHoldings=zero_issue,
                      priceEvidence="issueFairValue")
    invalid = run([a25,zero_sale_holder],zero_closing,bindingNewShareSale=zero_claim,**binding)
    assert (invalid["kind"],invalid["code"]) == ("invalid","bindingNewSharePrice"), invalid

    # A buyer-specific premium can be documented separately from the
    # objectively valued issue. A still fails the nonvoting control test.
    independently_priced_zero = dict(zero_claim,priceEvidence={"separatePrices":dict(
        issueClassValue=0,propertyPriceReference="independent issue appraisal",
        stockSaleReference="binding buyer-specific premium paid only to holder")})
    result = run([a25,zero_sale_holder],zero_closing,audit=True,
                 bindingNewShareSale=independently_priced_zero,**binding)
    assert result["status"] == "taxable" and gain(result,0) == 60, result
    assert result["bindingNewShareSale"]["cashPaidToSeller"] == result["amountDenominator"], result
    irreconcilable = dict(independently_priced_zero,priceEvidence={"separatePrices":dict(
        issueClassValue=1,propertyPriceReference="inconsistent issue appraisal",
        stockSaleReference="binding premium")})
    invalid = run([a25,zero_sale_holder],zero_closing,bindingNewShareSale=irreconcilable,**binding)
    assert (invalid["kind"],invalid["code"]) == ("invalid","bindingNewSharePrice"), invalid


    # §1.351-3(d) tests the integrated register and (a)–(b) use only
    # actually contributed parcels. The old shares and their price are separate.
    for listed, sold, reverse in product((False,True),(1,2),(False,True)):
        issued_count, other_issue, outsiders, price = (4,85,9,1) if listed else (9,900,89,1)
        contributed = issued_count*4+price
        issuer_stock = contributed-price
        seller = party(0,[lot(0,1,0),lot(1,contributed-1,5)],stockValue=issuer_stock,cash=price,
                       issuedClasses=[dict(stockClass=0,shares=issued_count,value=issuer_stock)])
        second = party(1,[lot(2,other_issue*4,40)],stockValue=other_issue*4,
                       issuedClasses=[dict(stockClass=0,shares=other_issue,value=other_issue*4)])
        physical = [holding(0,issued_count+2-sold),holding(1,other_issue),
                    holding(2,outsiders),holding(3,sold)]
        earlier = [holding(0,2),holding(2,outsiders)]
        sale = dict(approval,seller=0,shares=sold,cashPaidToSeller=13,preIssueHoldings=earlier)
        original_filing = dict(acquirer=dict(name="Issuer",ownReturn=9),transferors=[
            dict(owner=0,taxpayer=dict(name="Seller",ownReturn=8)),
            dict(owner=1,taxpayer=dict(name="Contributor",ownReturn=9))],
            classes=[dict(stockClass=0,valuePerShare=4,venue="registeredExchange" if listed else "neither")],
            rulings=[],completeAttachmentsOn=[],grandfatheredAgreement=False)
        owners = [seller,second]
        if reverse:
            owners.reverse()
            physical.reverse()
            earlier.reverse()
        filed = run(owners,physical,audit=True,bindingOldShareSale=sale,reporting=original_filing,**binding)
        assert filed["status"]=="qualified",filed
        units = filed["amountDenominator"]
        assert units>1 and filed["bindingOldShareSale"]["cashPaidToSeller"]==13*units,filed
        report = filed["reporting"]
        assert report["amountDenominator"]==1 and report["deemedContribution"] is None,report
        names = {s["subject"]["name"] for s in report["transferorStatements"]}
        assert names==({"Seller","Contributor"} if sold==1 else {"Contributor"}),report
        corporation = report["corporationStatement"]
        assert corporation["property"]["recognized"]==dict(adjustedBasis=5,marketValue=contributed)
        assert corporation["property"]["other"]==dict(adjustedBasis=40,marketValue=other_issue*4)
        if not reverse:
            complete = run(owners,physical,bindingOldShareSale=sale,**binding,
                reporting=dict(original_filing,completeAttachmentsOn=[9]))["reporting"]
            assert complete["corporationStatement"] is None and complete["corporationExceptionReturns"]==[9],complete
            invalid_attachment = run(owners,physical,bindingOldShareSale=sale,**binding,
                reporting=dict(original_filing,completeAttachmentsOn=[8]))["reporting"]
            assert invalid_attachment["code"]=="reportAttachment",invalid_attachment
    no_ledger = run([seller,second],physical,reporting=original_filing,**binding)
    assert no_ledger["status"]=="qualified" and no_ledger["reporting"]["code"]=="compoundReporting",no_ledger
    malformed = run([seller,second],physical,reporting=original_filing,
                    bindingOldShareSale=dict(sale,shares=sold+1),**binding)
    assert malformed["code"]=="bindingOldShareSaleLedger" and "reporting" not in malformed,malformed

    # Fixed deductible obligations follow §§357(c)(3), 358(d)(2)
    # and 358(h). The documented stock and boot remain a relative-FMV pool.
    closing = example["date"]
    dated_closing = {"dated":{"date":closing}}
    owing = dict(id=911,price=20,expense=20,previouslyDeducted=0,sellerPrice="closing",
                 sellerMethod={"cash":{"paidThroughPrice":True}},buyerMethod="cashPayment",
                 payment=dated_closing,expresslyAssumed=True,businessExpense=True)
    schedule = dict(throughDate=20251231,tradeOrBusiness=False,avoidanceDetermination=False,
                    allocation="relativeValues",obligations=[owing])
    deductible = dict(pooled_holder,stockValue=60,cash=10,otherBoot=10,bootBasisToCorporation=4,
        lots=[lot(4,60,50),lot(6,40,30),lot(1,0,35),lot(3,0,15)],allowableLossLots=[1,3],
        deductibleDebt=20,expenseSchedule=schedule,issuedClasses=[dict(stockClass=3,shares=15,value=60)])
    owner25 = dict(founder,issuedClasses=[dict(stockClass=0,shares=25,value=100)])
    whole_business = dict(schedule,tradeOrBusiness=True,
        allocation={"residual":{"classes":[[4,5],[6,5],[1,6],[3,6]]}})
    for share_count, elect, exempt, reverse in product((79,80),(False,True),(False,True),(False,True)):
        reg = [holding(0,share_count-2),holding(1,2,stock_class=1),holding(1,15,stock_class=3,votes=0),
               holding(2,100-share_count)]
        debtor = dict(deductible,reduceStock=elect,nonexcepted358hAmount=0 if exempt else 20,
                      transferredBusinessException=exempt,expenseSchedule=whole_business if exempt else schedule)
        people = [owner25,debtor]
        if reverse:
            people.reverse()
            reg.reverse()
        result = run(people,reg,audit=True)
        units = result["amountDenominator"]
        assert result["status"] == ("qualified" if share_count == 80 else "taxable"), result
        assert Fraction(gain(result,0),units) == (0 if share_count == 80 else 60), result
        debtor_posting = next(row for row in result["postings"] if row["owner"] == 1)
        assert debtor_posting["section351Trace"]["control"]["holdings"] == reg, debtor_posting
        if share_count == 79:
            actual = {r["lot"]:(Fraction(r["recognized"],units),Fraction(r["corporateBasis"],units))
                      for r in debtor_posting["assetResults"]}
            assert actual == {1:(-35,0),3:(-15,0),4:(10,60),6:(10,40)}, debtor_posting
            assert Fraction(debtor_posting["corporateBootRealized"],units) == 6, debtor_posting
        else:
            exchange_gain = debtor_posting["exchangeGain"]
            assert [Fraction(exchange_gain[k],units) for k in ("section351b","section357c","total")] == [18,0,18]
            actual = {r["lot"]:(Fraction(r["recognized"],units),Fraction(r["corporateBasis"],units))
                      for r in debtor_posting["lots"]}
            assert actual == {1:(0,35 if elect else Fraction(7,5)),3:(0,15 if elect else Fraction(3,5)),
                              4:(10,60),6:(8,38)}, debtor_posting
            assert Fraction(debtor_posting["aggregateStockBasis"],units) == 128-48*elect-20*(not exempt)
            assert Fraction(debtor_posting["reduction358h"],units) == (0 if exempt else 20)
            assert Fraction(debtor_posting["corporateBootGain"],units) == 6
    reg = [holding(0,78),holding(1,2,stock_class=1),holding(1,15,stock_class=3,votes=0),holding(2,20)]
    unknown_basis = run([owner25,dict(deductible,reduceStock=True)],reg)
    row, = unknown_basis["pendingPostings"]
    assert row["settlementReview"]["code"] == "businessException", row
    assert Fraction(row["exchangeGain"]["total"],unknown_basis["amountDenominator"]) == 18, row
    assert "aggregateStockBasis" not in row, row
    unknown_price = run([owner25,dict(deductible,pooledZeroValuePrice=None)],reg)
    assert (unknown_price["kind"],unknown_price["code"]) == ("missing","missingPooledZeroValuePrice"), unknown_price
    invalid_sched = run([owner25,dict(deductible,expenseSchedule=dict(schedule,
        obligations=[dict(owing,price=19,expense=19)]))],reg)
    assert (invalid_sched["kind"],invalid_sched["code"]) == ("invalid","assumedExpenseSchedule"), invalid_sched
    invalid_358h = run([owner25,dict(deductible,nonexcepted358hAmount=21)],reg)
    assert (invalid_358h["kind"],invalid_358h["code"]) == ("invalid","inconsistent358hAmount"), invalid_358h
    # Mixed counted liabilities and §357(c)(3) deductible liabilities on the
    # same pooled zero-value transfer settle once the pooled price is documented.
    mixed_debt_base = dict(deductible, stockValue=65, cash=0, otherBoot=0, bootBasisToCorporation=None,
        debt=15, debtAllocation=[[1, 0], [3, 0], [4, 10], [6, 5]], deductibleDebt=20,
        issuedClasses=[dict(stockClass=3, shares=15, value=65)])
    mixed_missing = run([owner25, dict(mixed_debt_base, pooledZeroValuePrice=None)], reg)
    assert (mixed_missing["kind"], mixed_missing["code"]) == ("missing", "missingPooledZeroValuePrice"), mixed_missing
    for exempt, expected_stock in ((True, 115), (False, 95)):
        mixed_debt = dict(mixed_debt_base, transferredBusinessException=exempt,
            nonexcepted358hAmount=0 if exempt else 20,
            expenseSchedule=whole_business if exempt else schedule)
        mixed_ok = run([owner25, mixed_debt], reg, audit=True)
        assert mixed_ok["status"] == "qualified" and gain(mixed_ok, 0) == 0, mixed_ok
        mu = mixed_ok["amountDenominator"]
        mrow = next(r for r in mixed_ok["postings"] if r["owner"] == 1)
        assert mrow["exchangeGain"]["total"] == 0, mrow
        assert mrow["aggregateStockBasis"] == expected_stock * mu, mrow
        assert mrow["reduction358h"] == (0 if exempt else 20) * mu, mrow
        assert {l["lot"]: l["corporateBasis"] for l in mrow["lots"]} == {
            1: 14 * mu, 3: 6 * mu, 4: 50 * mu, 6: 30 * mu}, mrow
    # Excess counted debt + §357(c)(3) deductible debt on a pooled transfer
    # enters the §357(c) excess-debt pending-range path without spurious worthlessLot.
    excess_mixed = dict(deductible, lots=[lot(4, 60, 10), lot(6, 40, 20), lot(1, 0, 5), lot(3, 0, 5)],
        stockValue=25, cash=0, otherBoot=0, bootBasisToCorporation=None,
        debt=55, debtAllocation=[[1, 0], [3, 0], [4, 35], [6, 20]], deductibleDebt=20,
        transferredBusinessException=True, expenseSchedule=whole_business,
        issuedClasses=[dict(stockClass=3, shares=15, value=25)])
    excess_ok = run([owner25, excess_mixed], reg, audit=True)
    assert excess_ok["status"] == "qualifiedGainPending", excess_ok
    ep, = excess_ok["pendingPostings"]
    assert ep["settlementReview"]["code"] == "pooledZeroValueExcessAllocation", ep
    assert ep["exchangeGain"]["section357c"] == 15 * excess_ok["amountDenominator"], ep
    # The proved §357(b) finding treats the full $20 expense obligation
    # as money. Independent allocation predicts gain min(10,24)+min(10,16).
    for elect, reverse in product((False,True),repeat=2):
        parties = [owner25,dict(deductible,avoidance=True,reduceStock=elect)]
        avoided = run(parties[::-1] if reverse else parties,reg[::-1] if reverse else reg)
        assert avoided["status"] == "qualified" and gain(avoided,0) == 0, avoided
        row = next(r for r in avoided["postings"] if r["owner"] == 1)
        assert row["exchangeGain"] == dict(total=20,section351b=20,section357c=0,
            section357bApplies=True,section357bDeemedMoney=20), row
        assert {l["lot"]:l["recognized"] for l in row["lots"]} == {1:0,3:0,4:10,6:10}, row
        assert row["aggregateStockBasis"] == (60 if elect else 110), row
    # Pooled zero-value exchanges also settle §357(b) avoidance with mixed counted
    # and deductible debt (including avoidanceDetermination=True on expenseSchedule).
    avoid_sched = dict(schedule, tradeOrBusiness=False, avoidanceDetermination=True)
    for elect in (False, True):
        avoid_mixed = dict(deductible, avoidance=True, reduceStock=elect,
            stockValue=70, cash=0, otherBoot=0, bootBasisToCorporation=None,
            debt=20, debtAllocation=[[1, 0], [3, 0], [4, 12], [6, 8]], deductibleDebt=10,
            expenseSchedule=dict(avoid_sched, obligations=[dict(owing, price=10, expense=10)]),
            issuedClasses=[dict(stockClass=3, shares=15, value=70)])
        am_res = run([owner25, avoid_mixed], reg)
        assert am_res["status"] == "qualified", am_res
        am_row = next(r for r in am_res["postings"] if r["owner"] == 1)
        assert am_row["exchangeGain"] == dict(total=20, section351b=20, section357c=0,
            section357bApplies=True, section357bDeemedMoney=30), am_row
        assert {l["lot"]: l["recognized"] for l in am_row["lots"]} == {1: 0, 3: 0, 4: 10, 6: 10}, am_row
        assert am_row["aggregateStockBasis"] == (70 if elect else 120), am_row
        assert {l["lot"]: l["corporateBasis"] for l in am_row["lots"]} == (
            {1: 35, 3: 15, 4: 60, 6: 40} if elect else {1: 0, 3: 0, 4: 60, 6: 40}), am_row
    # The same pool can include priced nonqualified preferred as §351(b) boot.
    preferred = dict(deductible,deductibleDebt=0,expenseSchedule=None,nonqualifiedPreferred=20)
    preferred_result = run([owner25,preferred],reg+[holding(1,1,stock_class=4,votes=0)])
    preferred_row = next(r for r in preferred_result["postings"] if r["owner"] == 1)
    assert preferred_row["exchangeGain"]["total"] == 20 and preferred_row["bootPropertyBasis"] == 30, preferred_row
    # Section 351(g)(1)(B) looks to receipt of other stock. Here the
    # zero-FMV common shares are actual and separately identified.
    zero_common = dict(preferred,stockValue=0,cash=0,otherBoot=0,bootBasisToCorporation=None,
                       nonqualifiedPreferred=100,issuedClasses=[])
    common_register = [h for h in reg if h["stockClass"] != 3]+[holding(1,1,stock_class=4,votes=0)]
    assessed = run([owner25,zero_common],common_register,audit=True)
    assert assessed["status"] == "qualified" and gain(assessed,0) == 0, assessed
    assessed_row = next(r for r in assessed["postings"] if r["owner"] == 1)
    assert assessed_row["exchangeGain"]["total"] == 20 and assessed_row["aggregateStockBasis"] == 50, assessed_row
    assert assessed_row["section351Trace"]["route"] == "qualified", assessed_row

    # Without counted debt tracing, the founder's $0 is still established.
    # Two discrete collateral schedules conserve the same $20 total and
    # complete the debtor's gain at different amounts.
    tainted = dict(deductible,stockValue=80,cash=0,otherBoot=0,bootBasisToCorporation=None,
        deductibleDebt=0,expenseSchedule=None,debt=20,avoidance=True,
        issuedClasses=[dict(stockClass=3,shares=15,value=80)])
    open_weights = run([owner25,tainted],reg,audit=True)
    pending, = open_weights["pendingPostings"]
    assert pending["exchangeGain"] is None and pending["settlementReview"]["code"] == "liabilityWeights", pending
    assert pending["owner"] == 1 and gain(open_weights["companion"],0) == 0, open_weights
    for allocation in ((20,0),(10,10)):
        weights = [[1,0],[3,0],[4,allocation[0]],[6,allocation[1]]]
        post = run([owner25,dict(tainted,debtAllocation=weights)],reg)
        b = next(r for r in post["postings"] if r["owner"] == 1)
        assert b["exchangeGain"]["section357bDeemedMoney"] == 20
        assert b["exchangeGain"]["total"] == sum(min(10,n) for n in allocation), b
        assert {l["lot"]:l["recognized"] for l in b["lots"]}[1] == 0
    # The same dollars and holdings alone do not distinguish a single
    # exchange from a separate $20 sale at basis followed by a stock issue.
    same_price = dict(tainted,avoidance=False,debt=0,cash=20,
                      lots=[lot(4,20,20),lot(6,80,40),lot(1,0,35),lot(3,0,15)])
    unresolved_price = dict(same_price,pooledZeroValuePrice=None)
    assert run([owner25,unresolved_price],reg)["code"] == "zeroIssueCashTerms"
    pooled_price = run([owner25,same_price],reg)
    assert Fraction(gain(pooled_price,1),pooled_price["amountDenominator"]) == min(0,4)+min(40,16)
    separately_sold = dict(unresolved_price,operatingPurchaseDebt=dict(
        recourseAssumed=0,nonrecourseSubjectTo=0,purchasedLots=[4]))
    separate = run([owner25,separately_sold],reg)
    assert separate["status"] == "operatingAssetPurchase", separate
    assert separate["purchases"][0]["assetResults"] == [dict(lot=4,recognized=0,corporateBasis=20)]
    assert gain(separate["companion"],1) == 0
    failed_control = [holding(0,77),holding(1,2,stock_class=1),holding(1,15,stock_class=3,votes=0),holding(2,21)]
    unclear = run([owner25,dict(deductible,allowableLossLots=[3])],failed_control)
    assert unclear["status"] == "taxable" and gain(unclear,0) == 60, unclear
    debtor_posting = next(row for row in unclear["postings"] if row["owner"] == 1)
    assert {line["lot"] for line in debtor_posting["assetResults"]} == {3,4,6}, debtor_posting
    missing_right, = debtor_posting["assetLossReviews"]
    assert (missing_right["lot"],Fraction(missing_right["realized"],unclear["amountDenominator"]),
            missing_right["review"]["code"]) == (1,-35,"allowableLoss"), missing_right

    # Take the linked $40 machine purchase out of the pool first. It
    # contributes neither cash boot nor a deductible obligation to the issue.
    purchased = dict(deductible,cash=50,lots=deductible["lots"]+[lot(8,40,24)],
        nonexcepted358hAmount=20,operatingPurchaseDebt=dict(
            recourseAssumed=0,nonrecourseSubjectTo=0,purchasedLots=[8],expenseIds=[]))
    for share_count, table in ((79,failed_control),(80,reg)):
        result = run([owner25,purchased],table,audit=True)
        assert result["status"] == "operatingAssetPurchase", result
        units = result["amountDenominator"]
        cash_sale, = result["purchases"]
        assert cash_sale["owner"] == 1 and cash_sale["assetResults"] == [
            dict(lot=8,recognized=16*units,corporateBasis=40*units)], cash_sale
        formed = result["companion"]
        assert Fraction(gain(formed,0),units) == (0 if share_count == 80 else 60), formed
        b = next(row for row in formed["postings"] if row["owner"] == 1)
        assert b["section351Trace"]["cash"] == 10*units, b
        if share_count == 80:
            assert Fraction(b["exchangeGain"]["section351b"],units) == 18, b
            assert Fraction(b["reduction358h"],units) == 20, b
    bad_pool = dict(purchased,pooledZeroValuePrice=dict(
        deductible["pooledZeroValuePrice"],positiveLots=[4,6,8]))
    split = run([owner25,bad_pool],reg)
    assert (split["kind"],split["code"]) == ("invalid","pooledZeroValuePrice"), split

    debt_holder = dict(pooled_holder,stockValue=50,debt=20,issuedClasses=[dict(stockClass=3,shares=1,value=50)])
    pending_debt = run([founder,debt_holder],boot_cap,audit=True)
    assert pending_debt["status"] == "qualifiedGainPending" and gain(pending_debt["companion"],0) == 0, pending_debt
    row, = pending_debt["pendingPostings"]
    assert row["owner"] == 1 and row["exchangeGain"]["section351b"] == 28, row
    assert row["exchangeGain"]["section357c"] == 0 and row["settlementReview"]["code"] == "pooledZeroValueDebtWeights", row
    unpriced_debt = run([founder,dict(debt_holder,pooledZeroValuePrice=None)],boot_cap)
    assert (unpriced_debt["kind"],unpriced_debt["code"]) == ("missing","missingPooledZeroValuePrice"), unpriced_debt
    overassigned = dict(debt_holder,debtAllocation=[[1,1],[3,0],[4,12],[6,7]])
    assert run([founder,overassigned],boot_cap)["code"] == "pooledZeroValueDebt"

    # With $60 basis, $70 debt and $10 boot, $10 of §357(c) gain is
    # fixed independently of how its parcel-level basis increases are assigned.
    excess_holder = dict(pooled_holder,stockValue=20,cash=4,otherBoot=6,bootBasisToCorporation=2,
        debt=70,lots=[lot(1,0,15),lot(3,0,5),lot(4,60,10),lot(6,40,30)],
        issuedClasses=[dict(stockClass=3,shares=1,value=20)])
    for weights, elect, reverse in product(([],[[1,0],[3,0],[4,42],[6,28]]),(False,True),(False,True)):
        contributor = dict(excess_holder,debtAllocation=weights,reduceStock=elect)
        people = [contributor,founder] if reverse else [founder,contributor]
        excess = run(people,boot_cap,audit=True)
        assert excess["status"] == "qualifiedGainPending" and gain(excess["companion"],0) == 0, excess
        pending, = excess["pendingPostings"]
        units = excess["amountDenominator"]
        assert pending["owner"] == 1 and pending["settlementReview"]["code"] == "pooledZeroValueExcessAllocation", pending
        gains = pending["exchangeGain"]
        assert [Fraction(gains[k],units) for k in ("section351b","section357c","total")] == [10,10,20], pending
        assert "lots" not in pending and pending["aggregateStockBasis"] == 0, pending
        assert {r["lot"]: (Fraction(r["lower"],units), Fraction(r["upper"],units))
                for r in pending["corporateBasisRanges"]} == {1:(15,15), 3:(5,5), 4:(16,26), 6:(34,40)}, pending

        constraints = pending["corporateBasisConstraints"]
        assert constraints["preCapGain"] == constraints["maximumTotalIncrease"] == 10 * units, constraints
        assert {r["lot"]: (r["basisBeforeLiabilityGain"], r["maximumIncrease"])
                for r in constraints["parcelCaps"]} == {
                    1:(15*units,0), 3:(5*units,0), 4:(16*units,44*units), 6:(34*units,6*units)}, constraints

    # A capped boot gain leaves a negative pre-adjustment subtotal here.
    # An arbitrary saturated subtraction cannot establish a stock basis.
    capped = dict(excess_holder,lots=[lot(1,0,15),lot(3,0,0),lot(4,60,10),lot(6,40,40)])
    unresolved = run([founder,capped],boot_cap)
    row, = unresolved["pendingPostings"]
    units = unresolved["amountDenominator"]
    assert tuple(Fraction(row["exchangeGain"][k],units) for k in ("section351b","section357c")) == (6,5), row
    assert "aggregateStockBasis" not in row and "lots" not in row, row
    assert {r["lot"]: (Fraction(r["lower"],units), Fraction(r["upper"],units))
            for r in row["corporateBasisRanges"]} == {1:(15,15), 3:(0,0), 4:(16,21), 6:(40,40)}, row

    for unassigned in (debt_holder,excess_holder):
        invalid358h = run([founder,dict(unassigned,nonexcepted358hAmount=1)],boot_cap)
        assert (invalid358h["kind"],invalid358h["code"]) == ("invalid","inconsistent358hAmount"), invalid358h
        inconsistent_boot = dict(unassigned,distributedAssets=[dict(
            lot=201,value=unassigned["otherBoot"]+1,basis=unassigned["bootBasisToCorporation"])])
        assert run([founder,inconsistent_boot],boot_cap)["code"] == "distributedAssetTotals"
    invalid_debt = dict(excess_holder,debtAllocation=[[1,0],[3,0],[4,42],[6,27]])
    assert run([founder,invalid_debt],boot_cap)["code"] == "liabilityAllocation"

    # A separately contracted $40 cash purchase cannot be included in the
    # register of lots covered by an undivided stock and boot price.
    separated = dict(pooled_holder,cash=40,otherBoot=0,bootBasisToCorporation=None,stockValue=60,
        issuedClasses=[dict(stockClass=3,shares=1,value=60)],
        operatingPurchaseDebt=dict(recourseAssumed=0,nonrecourseSubjectTo=0,purchasedLots=[6]))
    assert run([founder,separated],boot_cap)["code"] == "pooledZeroValuePrice"
    separately_posted = run([founder,dict(separated,pooledZeroValuePrice=None)],boot_cap)
    assert separately_posted["status"] == "operatingAssetPurchase", separately_posted
    purchase, = separately_posted["purchases"]
    units = separately_posted["amountDenominator"]
    assert purchase["assetResults"] == [dict(lot=6,recognized=10*units,corporateBasis=40*units)], purchase
    # Independent rational oracle for pooled exchanges with multiple gain and
    # loss parcels. Include pools with and without an aggregate built-in loss.
    for positive in (((55,15),(45,65)), ((47,11),(30,50),(23,8)),
                     ((34,45),(27,20),(23,30),(16,8))):
        for rights_basis, boot, elected in product((4,52),(13,29),(False,True)):
            values = {10+i:(v,b) for i,(v,b) in enumerate(positive)}
            right_id = 19
            prices = [lot(i,v,b) for i,(v,b) in values.items()] + [lot(right_id,0,rights_basis)]
            stock = 100-boot
            owner = party(1,prices,stockValue=stock,otherBoot=boot,reduceStock=elected,
                distributedAssets=[dict(lot=90,value=boot,basis=5)],
                issuedClasses=[dict(stockClass=3,shares=1,value=stock)],
                zeroValueFacts=[dict(lot=right_id,title={"exchangedForStock":dict(stockClass=1,shares=1)})],
                pooledZeroValuePrice=dict(positiveLots=list(values),closingReference="one pooled property exchange"))
            register = [holding(0,79),holding(1,1,stock_class=1),holding(2,20),holding(1,1,stock_class=3,votes=0)]
            outcome = run([founder,owner],register)
            assert outcome["status"] == "qualified", outcome
            posting = next(row for row in outcome["postings"] if row["owner"]==1)
            units = outcome["amountDenominator"]
            values[right_id] = (0,rights_basis)
            gains = {i:min(max(0,v-b),Fraction(boot*v,100)) for i,(v,b) in values.items()}
            before = {i:b+gains[i] for i,(_,b) in values.items()}
            losses = {i:max(0,before[i]-v) for i,(v,_) in values.items()}
            excess = max(0,sum(before.values())-100)
            actual = {row["lot"]:(Fraction(row["recognized"],units),Fraction(row["corporateBasis"],units))
                      for row in posting["lots"]}
            for i in values:
                reduction = 0 if elected or not excess else Fraction(excess*losses[i],sum(losses.values()))
                assert actual[i] == (gains[i],before[i]-reduction), (owner,actual)
            assert Fraction(posting["aggregateStockBasis"],units) == sum(before.values())-boot-(excess if elected else 0)
            assert Fraction(posting["corporateBootGain"],units) == boot-5

    # One undivided allotment can support every parcel in a joint exchange.
    grouped = dict(lot=1,title={"exchangedForStockAsPackage":dict(lots=[1,3],allotments=[[1,1]])})
    grouped_holder = dict(partial,zeroValueFacts=[grouped,dict(lot=3,title="conveyed")])
    joint_cap = [holding(0,79),holding(1,1,stock_class=1),holding(2,20)]
    grouped_result = run([founder,grouped_holder],joint_cap)
    assert grouped_result["status"] == "qualified" and gain(grouped_result,0) == 0, grouped_result
    grouped_solo = run([grouped_holder],joint_cap[1:2])
    assert grouped_solo["postings"][0]["stockClasses"] == [dict(stockClass=1,shares=1,basis=70)]
    assert run([founder,dict(grouped_holder,zeroValueFacts=[grouped,allotments(1)[1]])],
               cap)["code"] == "zeroValueStockTrace"
    assert run([founder,dict(grouped_holder,zeroValueFacts=[
        dict(grouped,title={"exchangedForStockAsPackage":dict(lots=[1,3,99],allotments=[[1,1]])}),
        dict(lot=3,title="conveyed")])],cap)["code"] == "zeroValueStockTrace"
    # Shell Petroleum, findings at 73–76, supports the separate observed-value
    # endpoint where actual use and future production show a right survives
    # with value. The independent finding remains necessary at a true zero.
    proved_value = party(1, [dict(right, value=5)], stockValue=5)
    assert gain(run([founder, proved_value], [holding(0, 79), holding(1, 1), holding(2, 20)]), 0) == 0

    schedule = dict(issuer=12, instrument=9, purchasedOn=20250101, holdingPeriodStart=20250102,
                    openingBasis=10, accruals=[])
    cap = [holding(0, 79), holding(1, 1), holding(2, 20)]
    investment_security = dict(schedule, marketDiscount={"excluded":dict(recordReference="§1278 issue-price record")},
                               principal={"surrendered": dict(
        stockValue=10, adjustedIssuePrice=10, recapitalization=False)})
    security_holder = party(1, [], issuerDebtFacts=dict(datedSecurity=investment_security,
                                                        excludedCancellation=0))
    nonsecurity_holder = party(1, [], nonsecurityClaim=10, issuerDebtFacts=dict(
        adjustedIssuePrice=10, creditorBasis=10, excludedCancellation=0))
    for security, separate_purchase, reverse in product((False, True), repeat=3):
        holder = security_holder if security else nonsecurity_holder
        if separate_purchase:
            holder = dict(holder, lots=[lot(2, 20, 15)], cash=20, operatingPurchaseDebt=dict(
                recourseAssumed=0, nonrecourseSubjectTo=0, purchasedLots=[2]))
        people = [founder, holder]
        result = run(people[::-1] if reverse else people, cap)
        if separate_purchase:
            assert result["status"] == "operatingAssetPurchase", result
            line, = result["purchases"]
            assert (line["owner"], line["assetResults"][0]["recognized"]) == (1, 5)
            result = result["companion"]
        assert gain(result, 0) == (0 if security else 60)

    for basis, shifted, reverse in product((30, 50), (0, 1), (False, True)):
        bond = dict(schedule, openingBasis=basis, principal="outstanding", accruals=[
            dict(accruedOn=20250101, amount=40-shifted),
            dict(accruedOn=20250601, amount=60+shifted)])
        holder = party(1, [], accruedInterest=100,
                       issuerDebtFacts=dict(datedSecurity=bond, interestPreviouslyIncluded=0))
        people = [founder, holder]
        result = run(people[::-1] if reverse else people, [holding(0, 80), holding(1, 1), holding(2, 19)])
        assert result["status"] == "pendingPurchasedArrears", result
        assert result["review"]["code"] == "purchasedArrearsBasis"
        assert result["owner"] == 1
        assert gain(result["companion"], 0) == 0
        assert set(result["recordsNeeded"]) == {
            "obligationAndSettlement","federalClaimCharacter","couponShareRegister","claimBasisAndPaymentTreatment"}
        assert "ifHolderCounts" not in result
        assert (result["purchasedArrears"], result["excludedInterestStock"], result["currentInterest"]) == (
            40-shifted, 60+shifted, 60+shifted)
        cap = [holding(0, 79), holding(1, 1), holding(2, 20)]
        pivotal = run(people[::-1] if reverse else people, cap, audit=True)
        assert pivotal["status"] == "pendingPurchasedArrears", pivotal
        assert (pivotal["purchasedArrears"], pivotal["excludedInterestStock"]) == (40-shifted, 60+shifted)
        low, high = pivotal["ifHolderDoesNotCount"], pivotal["ifHolderCounts"]
        assert gain(low, 0) == 60 and gain(high, 0) == 0
        for outcome, owners in ((low, {0}), (high, {0, 1})):
            row, = outcome["postings"]
            assert set(row["section351Trace"]["control"]["countedOwners"]) == owners
        if shifted == 0 and not reverse:
            assert run(people, [holding(0, 80), holding(2, 20)])["code"] == "missingArrearsHolding"
            standalone = run([holder], [holding(1, 100)])
            assert standalone["status"] == "pendingPurchasedArrears" and "companion" not in standalone
            assert standalone["controlBounds"] == dict(fixedOwners=[],possibleOwners=[1],
                passesWithoutPossible=False,passesWithPossible=True), standalone
            for special in ({"ricOrReit": True}, {"laterDiversification": True}):
                exceptional = run(people, cap, investment=example["investment"] | special)
                assert exceptional["status"] == "pendingPurchasedArrears", exceptional
                assert "ifHolderCounts" not in exceptional and "companion" not in exceptional
                assert exceptional["companionReview"]["reason"].startswith("Trace the coupon")

    def purchased_holder(owner, basis, interest, purchased=40):
        terms = dict(schedule, instrument=8+owner, openingBasis=basis, principal="outstanding", accruals=[
            dict(accruedOn=20250101, amount=purchased), dict(accruedOn=20250601, amount=100-purchased)])
        return party(owner, [], accruedInterest=100,
                     issuerDebtFacts=dict(datedSecurity=terms, interestPreviouslyIncluded=interest))

    possible = [purchased_holder(1, 30, 0), purchased_holder(2, 50, 5, 30)]
    expected_claims = [
        dict(owner=1, instrument=9, purchasedArrears=40, excludedInterestStock=60, currentInterest=60),
        dict(owner=2, instrument=10, purchasedArrears=30, excludedInterestStock=70, currentInterest=65),
    ]
    for founder_shares in (78, 79, 80):
        cap = [holding(owner, shares) for owner, shares in enumerate((founder_shares, 1, 1, 98-founder_shares))]
        result = run([founder, *possible], cap, audit=True)
        assert result["status"] == "pendingPurchasedClaims" and result["claims"] == expected_claims
        assert result == run([*reversed(possible), founder], cap, audit=True)
        assert result["baseControl"] == dict(countedOwners=[0], holdings=cap, section351c2=False)
        if founder_shares == 80:
            assert gain(result["companion"], 0) == 0
        else:
            assert gain(result["ifControlFails"], 0) == 60
            assert gain(result["ifControlPasses"], 0) == 0
        # Independent oracle: replay every subset with a matched operating-stock
        # founder for each included holder; outsiders keep their original shares.
        for included in ([], [1], [2], [1, 2]):
            known = [party(owner, [lot(owner, 100, 100)], stockValue=100) for owner in included]
            acts = run([founder, *known], cap)
            assert gain(acts, 0) == (0 if founder_shares + len(included) >= 80 else 60)
    by_class = [holding(0, 79), holding(1, 1), holding(3, 20), holding(0, 79, stock_class=1, votes=0),
                holding(2, 1, stock_class=1, votes=0), holding(3, 20, stock_class=1, votes=0)]
    result = run([founder, *possible], by_class, audit=True)
    assert gain(result["ifControlFails"], 0) == 60 and gain(result["ifControlPasses"], 0) == 0
    for included in ([], [1], [2], [1, 2]):
        known = [party(owner, [lot(owner, 100, 100)], stockValue=100) for owner in included]
        assert gain(run([founder, *known], by_class), 0) == (0 if included == [1, 2] else 60)
    duplicate = run([founder, possible[0], dict(possible[1], id=1)], by_class)
    assert duplicate["code"] == "transferorIdentity"
    missing = run([founder, *possible], [h for h in by_class if h["owner"] != 2])
    assert missing["code"] == "missingArrearsHolding"
    reit = run([founder, *possible], by_class, investment=example["investment"] | {"ricOrReit": True})
    assert reit["status"] == "pendingPurchasedClaims" and reit["claims"] == expected_claims
    assert reit["baseControl"] is None and "ifControlPasses" not in reit

    # One holder may settle two bonds, yet the control group contains that
    # actual owner once. The coupons are separately timed and reconciled.
    coupon_rows = [
        dict(security=p["issuerDebtFacts"]["datedSecurity"], accruedInterest=p["accruedInterest"],
             interestPreviouslyIncluded=p["issuerDebtFacts"]["interestPreviouslyIncluded"])
        for p in possible
    ]
    holder_with_two = party(1, [], accruedInterest=200,
                            issuerDebtFacts=dict(continuingCouponPayments=coupon_rows))
    pooled_claims = [dict(c, owner=1) for c in expected_claims]
    for founder_shares, holder_shares in ((78,1), (79,1), (78,2)):
        table = [holding(0,founder_shares), holding(1,holder_shares),
                 holding(3,100-founder_shares-holder_shares)]
        pooled = run([founder,holder_with_two],table,audit=True)
        assert pooled["status"] == "pendingPurchasedClaims" and pooled["claims"] == pooled_claims
        reversed_bonds = dict(holder_with_two, issuerDebtFacts=dict(continuingCouponPayments=coupon_rows[::-1]))
        assert pooled == run([reversed_bonds,founder],table,audit=True)
        if founder_shares + holder_shares == 80:
            assert gain(pooled["ifControlFails"],0) == 60 and gain(pooled["ifControlPasses"],0) == 0
            high, = pooled["ifControlPasses"]["postings"]
            assert sorted(high["section351Trace"]["control"]["countedOwners"]) == [0,1]
        else:
            assert gain(pooled["companion"],0) == 60 and "ifControlPasses" not in pooled
    for invalid, code in [
        (dict(holder_with_two,accruedInterest=199), "continuingCouponPayments"),
        (dict(holder_with_two,issuerDebtFacts=dict(continuingCouponPayments=[coupon_rows[0]]*2)), "continuingCouponPayments"),
        (dict(holder_with_two,issuerDebtFacts=dict(continuingCouponPayments=coupon_rows, interestPreviouslyIncluded=0)), "continuingCouponPayments"),
        (dict(holder_with_two,issuerDebtFacts=dict(continuingCouponPayments=coupon_rows, datedSecurity=coupon_rows[0]["security"])), "continuingCouponPayments"),
        (dict(holder_with_two,issuerDebtFacts=dict(continuingCouponPayments=[
            dict(coupon_rows[0], interestPreviouslyIncluded=61),coupon_rows[1]])), "issuerInterestInclusion"),
        (dict(holder_with_two,issuerDebtFacts=dict(continuingCouponPayments=[
            dict(coupon_rows[0], security=dict(coupon_rows[0]["security"],accruals=[])),coupon_rows[1]])), "securityCouponTrace"),
    ]:
        assert run([founder,invalid],table)["code"] == code
    unknown_inclusion = dict(holder_with_two,issuerDebtFacts=dict(continuingCouponPayments=[
        dict(coupon_rows[0],interestPreviouslyIncluded=None),coupon_rows[1]]))
    assert run([founder,unknown_inclusion],table)["claims"][0]["currentInterest"] is None
    integrated = run([founder,holder_with_two],table,integration="bindingSale",agreementDate=20250101)
    assert integrated["claims"] == pooled_claims and integrated["baseControl"] is None
    assert "ifControlPasses" not in integrated and "companion" not in integrated

    def all_post(row):
        return dict(row, security=dict(row["security"], accruals=[dict(accruedOn=20250601,amount=100)]))

    mixed_rows = [coupon_rows[0], all_post(coupon_rows[1])]
    mixed_holder = dict(holder_with_two, issuerDebtFacts=dict(continuingCouponPayments=mixed_rows))
    partial = run([founder,mixed_holder],table)
    assert partial["status"] == "pendingPurchasedClaims"
    assert gain(partial["ifControlFails"],0) == 60 and gain(partial["ifControlPasses"],0) == 0
    assert partial["claims"][1] == dict(owner=1, instrument=10, purchasedArrears=0,
                                        excludedInterestStock=100, currentInterest=95)

    both_post = list(map(all_post,coupon_rows))
    for founder_shares in (79,80):
        table = [holding(0,founder_shares),holding(1,1),holding(3,99-founder_shares)]
        determined = dict(holder_with_two,issuerDebtFacts=dict(continuingCouponPayments=both_post))
        actual = run([founder,determined],table,audit=True)
        assert gain(actual,0) == (60 if founder_shares == 79 else 0), actual
        holder_line = next(row for row in actual["postings"] if row["owner"] == 1)
        assert holder_line["section351Trace"]["control"]["countedOwners"] == [0]
        issuer = holder_line["issuerDebt"]
        assert issuer["interestStockValue"] == 200 and issuer["currentInterestIncome"] == 195
        assert [(r["instrument"],r["currentInterest"],r["purchasedArrears"]) for r in issuer["securities"]] == [
            (9,100,0), (10,95,0)]
        assert "security" not in issuer
        expected = dict(determined,issuerDebtFacts=dict(continuingCouponPayments=both_post[::-1]))
        assert actual == run([founder,expected],table,audit=True)
    invalid_prior = [dict(both_post[0], interestPreviouslyIncluded=101), both_post[1]]
    for debt_facts, code in [
        (dict(continuingCouponPayments=invalid_prior), "issuerInterestInclusion"),
        (dict(continuingCouponPayments=both_post, excludedCancellation=1), "issuerDebtExclusion"),
        (dict(continuingCouponPayments=coupon_rows, excludedCancellation=1), "issuerDebtExclusion"),
    ]:
        bad = dict(holder_with_two, issuerDebtFacts=debt_facts)
        assert run([founder, bad], table)["code"] == code

    def acquired_finding(row, kind, *, holder=1, claim_class=0, earned_class=0, claim_shares=4, earned_shares=6):
        debt = row["issuerDebtFacts"]["datedSecurity"]
        return dict(holder=holder, issuer=debt["issuer"], bond=debt["instrument"], obligation=50+holder,
                    claimAcquiredOn=debt["purchasedOn"], claimHoldingPeriodStart=debt["holdingPeriodStart"],
                    closing=example["date"], character=kind,
                    determinationReference="Closing opinion, finding 3", obligationReference="Assumed claim register, line 17",
                    closingReference="Executed exchange schedule, line 1",
                    claimStock=dict(stockClass=claim_class, shares=claim_shares, value=40),
                    earnedInterestStock=dict(stockClass=earned_class, shares=earned_shares, value=60))

    def add_finding(holder, proof):
        facts = dict(holder["issuerDebtFacts"], acquiredClaimFindings=[proof])
        return dict(holder, issuerDebtFacts=facts)

    finding_gains = []
    pivotal_cap = [holding(0,790), holding(1,10), holding(3,200)]
    for basis in (30, 50):
        coupon = purchased_holder(1,basis,0)
        disputed = run([founder,coupon],pivotal_cap,audit=True)
        assert gain(disputed["ifHolderDoesNotCount"],0) == 60 and gain(disputed["ifHolderCounts"],0) == 0
        for kind, recognized in (("evidencedBySecurity",0), ("independentNonsecurityDebt",60)):
            proof = acquired_finding(coupon,kind)
            established = run([founder,add_finding(coupon,proof)],pivotal_cap,audit=True)
            assert established["status"] == "pendingPurchasedClaims", established
            if basis == 30:
                finding_gains.append(gain(established["companion"], 0))
            assert gain(established["companion"],0) == recognized
            claim, = established["claims"]
            assert claim["finding"] == proof and claim["currentInterest"] == 60
            assert "recognizedOnProperty" not in claim and "ifControlPasses" not in established

        positive = acquired_finding(coupon,"evidencedBySecurity")
        for malformed in (dict(positive, holder=3),dict(positive, obligation=positive["bond"]),
                          dict(positive, determinationReference=""),dict(positive, closing=20250101),
                          dict(positive, claimHoldingPeriodStart=20250103),
                          dict(positive, claimStock=dict(positive["claimStock"],value=39)),
                          dict(positive, earnedInterestStock=dict(positive["earnedInterestStock"],shares=7))):
            assert run([founder,add_finding(coupon,malformed)],pivotal_cap)["code"] == "acquiredClaimFinding"
        # A register with a separately unaccounted block leaves the founder conditional.
        unaccounted = [holding(0,790),holding(1,11),holding(3,199)]
        still_pending = run([founder,add_finding(coupon,positive)],unaccounted)
        assert gain(still_pending["ifHolderDoesNotCount"],0) == 60 and gain(still_pending["ifHolderCounts"],0) == 0

    observed_input_pairs["acquiredClaimCharacter"] = finding_gains

    def check_taxable_coupon_basis():
        # A verified taxable disposal uses only the adjusted basis allocated to
        # the claim. The original $50 stays reconciled with the continuing bond.
        taxable_coupon = purchased_holder(1,50,0)
        claim = acquired_finding(taxable_coupon,"independentNonsecurityDebt")
        taxable_coupon = add_finding(taxable_coupon,claim)
        basis_record = dict(holder=1,issuer=claim["issuer"],bond=claim["bond"],obligation=claim["obligation"],
            asOf=example["date"],claimAdjustedBasis=5,remainingBondAdjustedBasis=45,
            basisReference="Closing adjusted-basis allocation after prior inclusions",
            taxableExchangeReference="Legal determination and closing schedule for taxable disposition")
        def allocate_claim(holder, allocations):
            return dict(holder,issuerDebtFacts=dict(holder["issuerDebtFacts"],purchasedClaimTaxableAllocations=allocations))
        claim_gains = []
        for claim_basis in (5,35,40,45):
            allocation = dict(basis_record,claimAdjustedBasis=claim_basis,remainingBondAdjustedBasis=50-claim_basis)
            data = run([founder,allocate_claim(taxable_coupon,[allocation])],pivotal_cap,audit=True)
            assert gain(data["companion"],0) == 60, data
            coupon_row, = data["claims"]
            sale = coupon_row["taxableDisposition"]
            assert (sale["stockFMV"],sale["claimAdjustedBasis"],sale["remainingBondAdjustedBasis"]) == (
                40,claim_basis,50-claim_basis), sale
            assert sale["realizedGain"] == 40-claim_basis
            assert sale["recognizedGain"] == (40-claim_basis if claim_basis <= 40 else None)
            if claim_basis in (5,35):
                claim_gains.append(sale["recognizedGain"])
            assert (sale["characterReview"] or {}).get("code") == ("purchasedClaimGainCharacter" if claim_basis < 40 else None)
            requests = data["claimRecordRequests"][0]["recordsNeeded"] if data["claimRecordRequests"] else []
            assert "claimBasisAndPaymentTreatment" not in requests
            assert ("claimLossAllowance" in requests) == (claim_basis > 40)
            if claim_basis == 35:
                # The independently allocated arrears payment settles the
                # separate claim. It leaves the original bond outstanding.
                with_discount = allocate_claim(taxable_coupon,[allocation])
                continuing_bond = with_discount["issuerDebtFacts"]["datedSecurity"]
                with_discount["issuerDebtFacts"]["datedSecurity"] = dict(continuing_bond,
                    marketDiscount={"marketDiscount":dict(recordReference="Continuing principal ledger",
                        asOf=example["date"],accrued=36,previouslyIncluded=6)})
                assert run([founder,with_discount],pivotal_cap,audit=True)==data

        for allowed, recognized in ((True,-5),(False,0)):
            loss_basis = dict(basis_record,claimAdjustedBasis=45,remainingBondAdjustedBasis=5,
                              lossAllowed=allowed)
            loss = run([founder,allocate_claim(taxable_coupon,[loss_basis])],pivotal_cap)["claims"][0]["taxableDisposition"]
            assert (loss["realizedGain"],loss["recognizedGain"]) == (-5,recognized), loss

        observed_input_pairs["purchasedClaimBasis"] = claim_gains
        unreconciled = run([founder,allocate_claim(taxable_coupon,[basis_record])],
                           [holding(0,790),holding(1,11),holding(3,199)],audit=True)
        assert "taxableDisposition" not in unreconciled
        assert "claimBasisAndPaymentTreatment" in unreconciled["recordsNeeded"]
        for invalid_rows in ([],[basis_record,basis_record],[dict(basis_record,obligation=9)],
                             [dict(basis_record,asOf=20250101)],[dict(basis_record,remainingBondAdjustedBasis=46)],
                             [dict(basis_record,taxableExchangeReference="")]):
            invalid = run([founder,allocate_claim(taxable_coupon,invalid_rows)],pivotal_cap)
            assert (invalid["kind"],invalid["code"]) == ("invalid","purchasedClaimTaxableAllocation"), invalid
        without_character = allocate_claim(purchased_holder(1,50,0),[basis_record])
        assert run([founder,without_character],pivotal_cap)["code"] == "purchasedClaimTaxableAllocation"
        no_purchased = purchased_holder(1,50,0,purchased=0)
        no_purchased["issuerDebtFacts"]["datedSecurity"]["accruals"] = [
            dict(accruedOn=20250601,amount=100)]
        no_source = allocate_claim(no_purchased,[basis_record])
        assert run([founder,no_source],pivotal_cap)["code"] == "purchasedClaimTaxableAllocation"

        split_founder = dict(founder,issuedClasses=[
            dict(stockClass=2,shares=20,value=51),dict(stockClass=3,shares=1,value=49)])
        fractional_cap = [holding(0,800,stock_class=2),holding(0,1,stock_class=3,votes=0),
                          holding(1,10),holding(3,190)]
        scaled = run([split_founder,allocate_claim(taxable_coupon,[basis_record])],fractional_cap,audit=True)
        units = scaled["amountDenominator"]
        amounts = scaled["claims"][0]["taxableDisposition"]
        assert units > 1 and (amounts["realizedGain"],amounts["claimAdjustedBasis"],
                               amounts["remainingBondAdjustedBasis"]) == (35*units,5*units,45*units), scaled
    check_taxable_coupon_basis()

    # Separate mature claim satisfaction, with an independently established
    # instrument, adjusted basis, current discount and issuer debt records.
    for founder_votes, claim_character, discount, reverse in product(
            (780,790),("evidencedBySecurity","independentNonsecurityDebt"),(0,6),(False,True)):
        coupon = purchased_holder(1,50,5)
        finding = acquired_finding(coupon,claim_character)
        coupon = add_finding(coupon,finding)
        settled = dict(obligation=finding["obligation"],claimAdjustedBasis=25,remainingBondAdjustedBasis=25,
                       adjustedIssuePrice=50,excludedCancellation=3,unincludedMarketDiscount=discount,
                       residualCapitalAsset=True,recordReference="Separated, mature claim and issuer cancellation ledger")
        coupon["issuerDebtFacts"]["purchasedClaimSettlements"] = [settled]
        people = [founder,coupon]
        if reverse:
            people.reverse()
        table = [holding(0,founder_votes),holding(1,10),holding(3,990-founder_votes)]
        outcome = run(people,table,audit=True)
        assert outcome["status"] == "purchasedClaims" and "review" not in outcome,outcome
        assert outcome["claimRecordRequests"] == []
        posted, = outcome["claims"]
        assert posted["currentInterest"] == 55
        tax = posted["claimSettlement"]
        qualifies = founder_votes == 790 and claim_character == "evidencedBySecurity"
        assert gain(outcome["companion"],0) == (0 if qualifies else 60),outcome
        assert tax == dict(obligation=finding["obligation"],qualifies351=qualifies,stockFMV=40,
                           newStockBasis=25+discount if qualifies else 40,
                           stockAcquired=finding["claimAcquiredOn"] if qualifies else finding["closing"],
                           remainingBondAdjustedBasis=25,
                           realizedGain=15,recognizedGain=discount if qualifies else 15,
                           marketDiscountOrdinary=discount,unrecognizedMarketDiscount=0,deferredMarketDiscountToStock=0,
                           residualGain=0 if qualifies else 15-discount,
                           residualCapitalAsset=True,issuerGrossCancellation=10,issuerTaxableCancellation=7)
        if qualifies:
            coupon["issuerDebtFacts"]["purchasedClaimSettlements"] = [dict(settled,unincludedMarketDiscount=30)]
            unresolved = run(people,table,audit=True)
            assert unresolved["status"] == "pendingPurchasedClaims"
            case, = unresolved["claims"]
            tax = case["claimSettlement"]
            assert (tax["recognizedGain"],tax["newStockBasis"],tax["unrecognizedMarketDiscount"],
                    tax["deferredMarketDiscountToStock"]) == (15,40,15,None)
            assert unresolved["claimRecordRequests"][0]["recordsNeeded"] == ["marketDiscountStockTreatment"]
            assert "original bond remains outstanding" in unresolved["review"]["reason"], unresolved
            assert unresolved["review"]["authority"] == "§351(d)(2)–(3), Reg. §1.61-7(c)", unresolved
            assert gain(unresolved["companion"],0) == 0
            proof = "Separate acquired obligation is a §1278 market-discount bond, extinguished in issuer stock retirement"
            coupon["issuerDebtFacts"]["purchasedClaimSettlements"] = [
                dict(settled,unincludedMarketDiscount=30,retiredMarketDiscountBondReference=proof)]
            closed = run(people,table,audit=True)
            assert closed["status"] == "purchasedClaims" and closed["claimRecordRequests"] == [], closed
            fixed = closed["claims"][0]["claimSettlement"]
            assert (fixed["recognizedGain"],fixed["newStockBasis"],fixed["remainingBondAdjustedBasis"],
                    fixed["deferredMarketDiscountToStock"]) == (15,40,25,15), fixed
            filing = dict(acquirer=dict(name="Acquirer",ownReturn=100),
                transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1)],
                classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],
                completeAttachmentsOn=[],grandfatheredAgreement=False)
            full = run(people,table,audit=True,reporting=filing)
            forms = full.pop("reporting")
            assert full == closed,full
            assert forms["actualReview"] is None,forms
            assert forms["corporationStatement"]["property"]["recognized"] == dict(
                marketValue=40,adjustedBasis=25),forms
            assert forms["corporationStatement"]["property"]["other"] == dict(
                marketValue=100,adjustedBasis=40),forms
            if not reverse:
                # The other contributor's $1 boot splits in thirds. Claim
                # FMV/basis on the statement remain in filing units.
                fractional_founder = dict(founder,lots=[lot(81,30,12),lot(82,60,24)],
                    stockValue=89,cash=1)
                fractional = run([fractional_founder,coupon],table,audit=True,reporting=filing)
                assert fractional["amountDenominator"] == 3,fractional
                posted = fractional["claims"][0]["claimSettlement"]
                assert (posted["stockFMV"],posted["newStockBasis"]) == (120,120),posted
                statement = fractional["reporting"]
                assert statement["amountDenominator"] == 1 and statement["actualReview"] is None,statement
                assert statement["corporationStatement"]["property"]["recognized"] == dict(
                    marketValue=130,adjustedBasis=61),statement
        if claim_character == "independentNonsecurityDebt":
            coupon["issuerDebtFacts"]["purchasedClaimSettlements"] = [
                dict(settled,retiredMarketDiscountBondReference="Contradictory debt characterization")]
            assert run(people,table)["code"] == "purchasedClaimSettlement"
        coupon["issuerDebtFacts"]["purchasedClaimSettlements"] = [dict(settled,remainingBondAdjustedBasis=26)]
        assert run(people,table)["code"] == "purchasedClaimSettlement"
        if founder_votes == 780 and not reverse and discount == 0:
            for invalid in ([], [dict(settled,obligation=99)], [settled,settled]):
                coupon["issuerDebtFacts"]["purchasedClaimSettlements"] = invalid
                assert run(people,table)["code"] == "purchasedClaimSettlement"

    coupon = purchased_holder(1,50,0)
    established = add_finding(coupon,acquired_finding(coupon,"evidencedBySecurity"))
    two = [founder,established,purchased_holder(2,30,5)]
    with_two = run(two,[holding(0,780),holding(1,10),holding(2,10),holding(3,200)],audit=True)
    assert with_two["status"] == "pendingPurchasedClaims"
    assert gain(with_two["ifControlFails"],0) == 60 and gain(with_two["ifControlPasses"],0) == 0
    assert sorted(with_two["baseControl"]["countedOwners"]) == [0,1]
    assert with_two["claims"][1] == dict(owner=2,instrument=10,purchasedArrears=40,excludedInterestStock=60,currentInterest=55)
    other = purchased_holder(2,30,5)
    duplicate_claim = acquired_finding(other,"evidencedBySecurity",holder=2)
    duplicate_claim["obligation"] = 51
    assert run([founder,established,add_finding(other,duplicate_claim)],
               [holding(0,780),holding(1,10),holding(2,10),holding(3,200)])["code"] == "acquiredClaimFinding"

    both_classes = [holding(0,790),holding(1,10),holding(3,200),
                    holding(0,790,stock_class=1,votes=0),holding(1,10,stock_class=1,votes=0),
                    holding(3,200,stock_class=1,votes=0)]
    split = acquired_finding(coupon,"evidencedBySecurity",earned_class=1,claim_shares=10,earned_shares=10)
    qualified = run([founder,add_finding(coupon,split)],both_classes,audit=True)
    assert gain(qualified["companion"],0) == 0
    assert qualified["claims"][0]["finding"] == split

    coupon = purchased_holder(1,50,0)
    established = add_finding(coupon,acquired_finding(coupon,"evidencedBySecurity"))
    two = [founder,established,purchased_holder(2,30,5)]
    with_two = run(two,[holding(0,780),holding(1,10),holding(2,10),holding(3,200)],audit=True)
    assert with_two["status"] == "pendingPurchasedClaims"
    assert gain(with_two["ifControlFails"],0) == 60 and gain(with_two["ifControlPasses"],0) == 0
    assert sorted(with_two["baseControl"]["countedOwners"]) == [0,1]
    assert with_two["claims"][1] == dict(owner=2,instrument=10,purchasedArrears=40,excludedInterestStock=60,currentInterest=55)
    other = purchased_holder(2,30,5)
    duplicate_claim = acquired_finding(other,"evidencedBySecurity",holder=2)
    duplicate_claim["obligation"] = 51
    assert run([founder,established,add_finding(other,duplicate_claim)],
               [holding(0,780),holding(1,10),holding(2,10),holding(3,200)])["code"] == "acquiredClaimFinding"

    both_classes = [holding(0,790),holding(1,10),holding(3,200),
                    holding(0,790,stock_class=1,votes=0),holding(1,10,stock_class=1,votes=0),
                    holding(3,200,stock_class=1,votes=0)]
    split = acquired_finding(coupon,"evidencedBySecurity",earned_class=1,claim_shares=10,earned_shares=10)
    qualified = run([founder,add_finding(coupon,split)],both_classes,audit=True)
    assert gain(qualified["companion"],0) == 0
    assert qualified["claims"][0]["finding"] == split

    def add_ledger(party_record, *, prior=(), other=(), non_nominal=None):
        ledger = dict(registerReference="Issuer ledger at closing, columns 1–4",
                      priorStock=list(prior), otherCouponStock=list(other), nonNominalFindingReference=non_nominal)
        return dict(party_record, issuerDebtFacts=dict(party_record["issuerDebtFacts"], acquiredClaimStockLedger=ledger))

    def check_separate_coupon_property_issue():
        # The same shareholder can receive a separately priced property share
        # and coupon shares. The proven property exchange supplies its membership
        # even while the purchased coupon's federal treatment remains open.
        for basis, founder_shares, reverse in product((30,50),(77,78),(False,True)):
            coupon = purchased_holder(1,basis,0)
            property_holder = dict(coupon,lots=[lot(71,100,70)],stockValue=100,
                                   issuedClasses=[dict(stockClass=0,shares=1,value=100)])
            paid = [dict(stockClass=0,shares=1,value=100)]
            traced = add_ledger(property_holder,other=paid)
            register = [holding(0,founder_shares),holding(1,2),holding(2,98-founder_shares)]
            people = [founder,traced]
            explained = run(people[::-1] if reverse else people,register,audit=True)
            assert explained["status"] == "pendingPurchasedArrears", explained
            assert "couponShareRegister" not in explained["recordsNeeded"], explained
            assert "federalClaimCharacter" in explained["recordsNeeded"], explained
            other = explained["companion"]
            assert "issuerDebt" not in explained and "ifHolderCounts" not in explained
            bounds = explained["controlBounds"]
            assert set(bounds["fixedOwners"]) == {0,1} and bounds["possibleOwners"] == []
            assert bounds["passesWithoutPossible"] == bounds["passesWithPossible"] == (founder_shares == 78)
            expected = (60,30) if founder_shares == 77 else (0,0)
            assert tuple(gain(other,who) for who in (0,1)) == expected, other
            holder_posting = next(p for p in other["postings"] if p["owner"] == 1)
            assert holder_posting["issuerDebt"] is None
            assert set(holder_posting["section351Trace"]["control"]["countedOwners"]) == {0,1}
            if founder_shares == 78:
                # The $20 cash boot is independently traced to equipment.
                # The same owner holds one equipment share and one coupon share.
                paid_holder = dict(traced,cash=20,lots=[lot(71,120,70)])
                filing = dict(acquirer=dict(name="Acquirer",ownReturn=100),
                    transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=i)) for i in (0,1)],
                    classes=[dict(stockClass=0,valuePerShare=100,venue="neither")],rulings=[],
                    completeAttachmentsOn=[],grandfatheredAgreement=False)
                people = [founder,paid_holder]
                outcome = run(people[::-1] if reverse else people,register,audit=True,reporting=filing)
                report = outcome.pop("reporting")
                assert outcome == run(people[::-1] if reverse else people,register,audit=True)
                assert outcome["currentInterest"] == 60 and outcome["purchasedArrears"] == 40,outcome
                assert tuple(gain(outcome["companion"],who) for who in (0,1)) == (0,20),outcome
                full, = report["transferorStatements"]
                assert full["attachToReturns"] == [0],report
                partial, = report["partialTransferorStatements"]
                assert partial["owner"] == 1 and partial["issue"]["code"] == "purchasedArrearsBasis",partial
                assert partial["statement"]["property"]["recognized"] == dict(marketValue=120,adjustedBasis=70),partial
                assert report["corporationStatement"] is None,report
                if not reverse:
                    for claims in ([100,100],[1]):
                        bad = run(people,register,reporting=dict(filing,completeAttachmentsOn=claims))["reporting"]
                        assert bad["actualReview"]["code"] == "reportAttachment",bad
                        assert bad["corporationExceptionReturns"] == [] and len(bad["transferorStatements"]) == 1,bad
            plain = run([founder,dict(traced,debtAllocation=[[71,0]])],register,audit=True)
            no_allocation = run([founder,traced],register,audit=True)
            explicit = next(r for r in plain["companion"]["postings"] if r["owner"] == 1)
            absent = next(r for r in no_allocation["companion"]["postings"] if r["owner"] == 1)
            assert explicit["section351Trace"]["liabilityByLot"] == [[71,0]], explicit
            assert absent["section351Trace"]["liabilityByLot"] == [], absent
            explicit["section351Trace"]["liabilityByLot"] = []
            assert plain == no_allocation, plain
            if not reverse:
                for entries in ([[71,0],[71,0]],[[72,0]],[[71,1]]):
                    rejected = run([founder,dict(traced,debtAllocation=entries)],register,audit=True)
                    assert rejected["kind"] == "invalid" and rejected["code"] == "liabilityAllocation", rejected
            financed_holder = dict(traced,debt=20,lots=[lot(71,120,70)],debtAllocation=[[71,20]])
            financed_people = [founder,financed_holder][::-1] if reverse else [founder,financed_holder]
            financed = run(financed_people,register,audit=True,reporting=filing if founder_shares == 78 else None)
            assert financed["status"] == "pendingPurchasedArrears", financed
            assert financed["purchasedArrears"] == 40 and financed["currentInterest"] == 60, financed
            assert financed["controlBounds"]["passesWithPossible"] == (founder_shares == 78), financed
            companion = financed["companion"]
            debtor = next(p for p in companion["postings"] if p["owner"] == 1)
            if founder_shares == 78:
                assert gain(companion,1) == 0 and debtor["aggregateStockBasis"] == 50, debtor
                assert debtor["lots"][0]["corporateBasis"] == 70, debtor
                partial, = financed["reporting"]["partialTransferorStatements"]
                assert partial["statement"]["property"]["other"] == dict(marketValue=120,adjustedBasis=70), partial
            else:
                assert gain(companion,1) == 50 and debtor["stockCost"] == 100, debtor
                assert debtor["assetResults"] == [dict(lot=71,recognized=50,corporateBasis=120)], debtor
            omitted = run([founder,property_holder],register,audit=True)
            assert omitted["companionReview"]["code"] == "purchasedCouponPropertyShares"
            assert "companion" not in omitted and "couponShareRegister" in omitted["recordsNeeded"]
            if not reverse:
                for blocks in ([dict(stockClass=0,shares=2,value=100)],
                               [dict(stockClass=2,shares=1,value=100)],
                               [dict(stockClass=0,shares=1,value=99)]):
                    bad = run([founder,add_ledger(property_holder,other=blocks)],register)
                    assert (bad["kind"],bad["code"]) == ("invalid","acquiredClaimFinding"), bad
                recognized_only = dict(property_holder,issuedClasses=[dict(stockClass=0,shares=2,value=100)])
                inconsistent = run([founder,add_ledger(recognized_only,other=paid)],register)
                assert (inconsistent["kind"],inconsistent["code"]) == ("invalid","acquiredClaimFinding"), inconsistent

        other_coupon = purchased_holder(2,50,None)
        one_more = run([founder,traced,other_coupon],[holding(0,77),holding(1,2),holding(2,1),holding(3,20)],audit=True)
        assert one_more["status"] == "pendingPurchasedClaims", one_more
        assert set(one_more["baseControl"]["countedOwners"]) == {0,1}
        assert [row["owner"] for row in one_more["claimRecordRequests"]] == [1,2]
        assert "earlierInterestInclusions" in one_more["claimRecordRequests"][1]["recordsNeeded"]
        assert [gain(one_more["ifControlFails"],owner) for owner in (0,1)] == [60,30]
        assert [gain(one_more["ifControlPasses"],owner) for owner in (0,1)] == [0,0]

    check_separate_coupon_property_issue()

    prior_cap = [holding(0,790),holding(1,11),holding(3,199)]
    with_prior = add_ledger(established,prior=[holding(1,1)],non_nominal="Closing opinion, qualification purpose")
    same_prior_unknown = add_ledger(established,prior=[holding(1,1)])
    assert gain(run([founder,with_prior],prior_cap)["companion"],0) == 0
    assert gain(run([founder,same_prior_unknown],prior_cap)["ifHolderDoesNotCount"],0) == 60
    excluded_prior = add_ledger(add_finding(coupon,acquired_finding(coupon,"independentNonsecurityDebt")),
                                prior=[holding(1,1)])
    assert gain(run([founder,excluded_prior],prior_cap)["companion"],0) == 60
    assert run([founder,add_ledger(established,prior=[holding(1,2)])],prior_cap)["code"] == "acquiredClaimFinding"

    drafted = dict(holder_with_two, issuerDebtFacts=dict(continuingCouponPayments=coupon_rows,
                    acquiredClaimFindings=[acquired_finding(coupon,"evidencedBySecurity")]))
    found_and_uncertain = add_ledger(drafted,other=[dict(stockClass=0,shares=10,value=100)])
    part = run([founder,found_and_uncertain],[holding(0,780),holding(1,20),holding(3,200)],audit=True)
    assert part["status"] == "pendingPurchasedClaims" and gain(part["companion"],0) == 0
    assert [c["instrument"] for c in part["claims"] if "finding" in c] == [9]
    assert part["claims"][1] == dict(owner=1,instrument=10,purchasedArrears=30,excludedInterestStock=70,currentInterest=65)

    # One closing class has one FMV per share across traced owner issues.
    same_price = dict(founder, issuedClasses=[dict(stockClass=0,shares=10,value=100)])
    different_price = dict(founder, issuedClasses=[dict(stockClass=0,shares=20,value=100)])
    assert gain(run([same_price,established],pivotal_cap)["companion"],0) == 0
    assert run([different_price,established],pivotal_cap)["code"] == "acquiredClaimFinding"
    differently_priced_holder = add_finding(other,acquired_finding(other,"evidencedBySecurity",holder=2,
                                             claim_shares=2,earned_shares=3))
    assert run([founder,established,differently_priced_holder],
               [holding(0,790),holding(1,10),holding(2,5),holding(3,195)])["code"] == "acquiredClaimFinding"

    # A separately documented stock-only retirement. Market discount is
    # independent of the $40 adjusted basis and the separately settled coupon.
    discount_record = dict(recordReference="Bond acquisition and accrual ledger",asOf=example["date"],
                           accrued=36,previouslyIncluded=6)
    for recap, votes in ((False,79),(False,78),(True,79)):
        bond = dict(schedule, openingBasis=40, principal={"surrendered":dict(
                    stockValue=100,adjustedIssuePrice=100,recapitalization=recap)},
                    accruals=[dict(accruedOn=20250601,amount=20)])
        cap = [holding(0,votes),holding(1,1),holding(3,99-votes)]
        def pay(terms):
            return run([founder,party(1,[],accruedInterest=20,
                issuerDebtFacts=dict(datedSecurity=terms,interestPreviouslyIncluded=5))],cap)
        result = pay(dict(bond,marketDiscount={"marketDiscount":discount_record}))
        assert gain(result,0) == (0 if votes == 79 else 60), result
        holder_result = next(p for p in result["postings"] if p["owner"] == 1)["issuerDebt"]
        actual = holder_result["security"]
        expected = (0,40,0,30) if recap else (30,70,30,0) if votes == 79 else (60,100,30,0)
        assert (actual["recognizedOnProperty"],actual["propertyStockBasis"],
                holder_result["marketDiscount"]["ordinaryInterestRecognized"],
                holder_result["marketDiscount"]["deferredToStock"]) == expected, result
        assert actual["currentInterest"] == 15 and actual["excludedInterestStock"] == 20
        if recap:
            question = holder_result["marketDiscount"]["stockDeferralAuthority"]
            assert "independent authority" in question and "substituted §354 stock" in question, question
        for undetermined in (bond,dict(bond,marketDiscount={"marketDiscount":dict(discount_record,accrued=None)}),
                             dict(bond,marketDiscount={"marketDiscount":dict(discount_record,previouslyIncluded=None)})):
            pending_discount = pay(undetermined)
            assert pending_discount["status"] == "pendingMarketDiscount", pending_discount
            assert pending_discount["review"]["code"] == "marketDiscountEvidence"
            assert pending_discount["review"]["kind"] == "missing"
            assert gain(pending_discount["companion"],0) == (0 if votes == 79 else 60)
            assert pending_discount["bonds"][0]["currentInterest"] == 15
            bounds = pending_discount["bonds"][0]["surrender"]
            expected_bounds = (("section354", 0, 0, 40, 40) if recap else
                               ("section351", 0, 60, 40, 100) if votes == 79 else
                               ("taxable", 60, 60, 100, 100))
            assert tuple(bounds[k] for k in ("treatment","recognizedLower","recognizedUpper",
                                             "stockBasisLower","stockBasisUpper")) == expected_bounds
        if votes == 79 and not recap:
            nominal = party(1, [], accruedInterest=20, nominalForQualification=True,
                issuerDebtFacts=dict(datedSecurity=bond, interestPreviouslyIncluded=5))
            without_holder = [holding(0,79), holding(3,21)]
            assert run([founder, nominal], without_holder)["code"] == "missingHolding"
            for changes, code in ((dict(interestPreviouslyIncluded=21), "issuerInterestInclusion"),
                                  (dict(excludedCancellation=1), "issuerDebtExclusion")):
                wrong = dict(nominal, issuerDebtFacts=nominal["issuerDebtFacts"] | changes)
                assert run([founder, wrong], cap)["code"] == code
            for parties in ([founder, nominal], [nominal, founder]):
                excluded_holder = run(parties, cap, audit=True)
                assert gain(excluded_holder["companion"], 0) == 60
                assert excluded_holder["bonds"][0]["surrender"] == dict(treatment="taxable",
                    recognizedLower=60, recognizedUpper=60, stockBasisLower=100, stockBasisUpper=100)
            documented_nominal = dict(nominal, issuerDebtFacts=nominal["issuerDebtFacts"] | {
                "datedSecurity": dict(bond,marketDiscount={"marketDiscount":discount_record})})
            for founder_votes in (79,80):
                reg = [holding(0,founder_votes),holding(1,1),holding(3,99-founder_votes)]
                settled = run([founder,documented_nominal],reg)
                if founder_votes == 79:
                    assert gain(settled,0) == 60
                    creditor = next(p for p in settled["postings"] if p["owner"] == 1)
                else:
                    assert settled["status"] == "mixed"
                    assert settled["qualifiedPostings"][0]["exchangeGain"]["total"] == 0
                    creditor, = settled["taxablePostings"]
                assert creditor["issuerDebt"]["security"]["recognizedOnProperty"] == 60
                assert creditor["issuerDebt"]["marketDiscount"]["ordinaryInterestRecognized"] == 30
        excluded = pay(dict(bond,marketDiscount={"excluded":dict(recordReference="§1278 exclusion determination")}))
        legacy = next(p for p in excluded["postings"] if p["owner"] == 1)["issuerDebt"]
        assert "marketDiscount" not in legacy
        assert legacy["security"]["recognizedOnProperty"] == (0 if recap or votes == 79 else 60)
        invalid = pay(dict(bond,marketDiscount={"marketDiscount":dict(discount_record,previouslyIncluded=37)}))
        assert invalid["code"] == "marketDiscountSchedule"
        if not recap and votes == 79:
            observed_input_pairs["surrenderMarketDiscount"] = [
                legacy["security"]["recognizedOnProperty"], actual["recognizedOnProperty"]]
            capped = pay(dict(bond,marketDiscount={"marketDiscount":dict(discount_record,accrued=80)}))
            capped_holder = next(p for p in capped["postings"] if p["owner"] == 1)["issuerDebt"]
            assert capped_holder["security"]["recognizedOnProperty"] == 60
            assert capped_holder["security"]["propertyStockBasis"] == 100

    # Purchased arrears recover the combined opening basis first under
    # Reg. §1.61-7(c); §1276 applies to the resulting principal gain.
    mixed_bond = dict(schedule, openingBasis=40, principal={"surrendered":dict(
        stockValue=100, adjustedIssuePrice=100, recapitalization=False)},
        marketDiscount={"marketDiscount":discount_record},
        accruals=[dict(accruedOn=20250101,amount=40),dict(accruedOn=20250601,amount=20)])
    borrower = party(1, [], accruedInterest=60,
        issuerDebtFacts=dict(datedSecurity=mixed_bond,interestPreviouslyIncluded=5))
    filing = dict(acquirer=dict(name="Issuer",ownReturn=9),
        transferors=[dict(owner=i,taxpayer=dict(name=str(i),ownReturn=10+i)) for i in (0,1)],
        classes=[dict(stockClass=0,valuePerShare=1,venue="neither")],rulings=[],
        completeAttachmentsOn=[],grandfatheredAgreement=False)
    simple_bond = dict(mixed_bond, marketDiscount=None, accruals=[dict(accruedOn=20250601,amount=20)])
    simple_borrower = dict(borrower, accruedInterest=20, issuerDebtFacts=dict(
        datedSecurity=simple_bond, interestPreviouslyIncluded=5))
    for opening, discount, recap, vote in product((40,70,160),(30,120),(False,True),(78,79)):
        active = dict(discount_record,accrued=discount+6)
        retired = dict(mixed_bond,openingBasis=opening,marketDiscount={"marketDiscount":active},
                       principal={"surrendered":dict(stockValue=100,adjustedIssuePrice=100,
                                                     recapitalization=recap)})
        credited = dict(borrower,issuerDebtFacts=dict(datedSecurity=retired,interestPreviouslyIncluded=5))
        cap = [holding(0,vote),holding(1,1),holding(3,99-vote)]
        people = [credited,founder] if vote==78 else [founder,credited]
        result = run(people,cap,audit=True,reporting=filing)
        assert gain(result,0) == (0 if vote==79 else 60),result
        credit = next(r for r in result["postings"] if r["owner"]==1)
        debt = credit["issuerDebt"]
        security = debt["security"]
        principal_gain = 100-(opening-40)
        recognized_discount = 0 if recap else min(discount,max(0,principal_gain))
        expected_gain = 0 if recap else recognized_discount if vote==79 else (
            principal_gain if principal_gain>=0 else None)
        expected_basis = opening if recap else opening+recognized_discount if vote==79 else 140
        assert (security["realizedOnProperty"],security["recognizedOnProperty"],
                security["propertyStockBasis"],credit.get("aggregateStockBasis",security["propertyStockBasis"])) == (
                    principal_gain,expected_gain,expected_basis,expected_basis),credit
        assert debt["marketDiscount"]["ordinaryInterestRecognized"]==recognized_discount,debt
        deferred = discount if recap else discount - recognized_discount if vote == 79 else 0
        assert debt["marketDiscount"]["deferredToStock"]==deferred,debt
        if deferred > 0 and not recap:
            assert security["remainingBondBasis"] == 0, security
            assert "exchanged-basis stock" in debt["marketDiscount"]["stockDeferralAuthority"],debt
        assert security["purchasedArrears"]==40 and security["currentInterest"]==15,security
        if vote==79:
            statement = result["reporting"]["corporationStatement"]
            category = "recognized" if recognized_discount else "other"
            expected = dict(marketValue=140,adjustedBasis=opening)
            if category=="other":
                expected = dict(marketValue=240,adjustedBasis=opening+40)
            assert statement["property"][category]==expected,statement
        else:
            assert result["reporting"]["corporationStatement"] is None,result

    # Compare the same stock value for the pre-purchase arrears while
    # the principal survives and as part of the complete bond surrender.
    evidence = dict(instrument=schedule["instrument"], asOf=example["date"],
        settlementReference="Flat purchase and dated issuer settlement ledger",
        federalTreatmentReference="The identified consideration retires the bond or the documented part")
    earned = [dict(accruedOn=20250101, amount=40), dict(accruedOn=20250601, amount=60)]

    def posted_bond(row, opening, mode, discount_facts=None):
        treatment_record = ("Same-bond integrated surrender" if mode == "integratedSurrender" else
            "Taxable §1276(a)(3) partial principal payment" if
            mode["taxableContinuingRetirement"]["partialPrincipalFor1276"] else
            "Taxable §1271 retirement, with §1276(a)(1) gain treatment")
        evidence_record = dict(evidence, treatment=mode, residualCapitalAsset=True,
                               federalTreatmentReference=treatment_record)
        bond = dict(row, openingBasis=opening, accruals=earned, arrearsEvidence=evidence_record)
        if discount_facts is not None:
            bond["marketDiscount"] = discount_facts
        return party(1, [], accruedInterest=100,
            issuerDebtFacts=dict(datedSecurity=bond, interestPreviouslyIncluded=5))

    def postings(result):
        return result.get("postings", result.get("qualifiedPostings", []) + result.get("taxablePostings", []))

    for opening, votes, reverse in product((30, 50), (78, 79), (False, True)):
        holder = posted_bond(mixed_bond, opening, "integratedSurrender")
        people = [founder, holder]
        cap = [holding(0, votes), holding(1, 1), holding(3, 99-votes)]
        result = run(people[::-1] if reverse else people, cap, audit=True)
        assert gain(result, 0) == (0 if votes == 79 else 60), result
        creditor = next(row for row in postings(result) if row["owner"] == 1)
        security = creditor["issuerDebt"]["security"]
        recognized = 30 if votes == 79 else 140-opening
        assert security["purchasedArrears"] == 40 and security["currentInterest"] == 55, result
        assert (security["realizedOnProperty"], security["recognizedOnProperty"],
                security["remainingBondBasis"], security["propertyStockBasis"]) == (
            140-opening, recognized, 0, opening+30 if votes == 79 else 140), result
        assert creditor["issuerDebt"]["marketDiscount"]["ordinaryInterestRecognized"] == 30, result
    wrong = posted_bond(mixed_bond, 30, "integratedSurrender")
    wrong["issuerDebtFacts"]["datedSecurity"]["arrearsEvidence"]["asOf"] = 20250629
    assert run([founder, wrong], cap)["code"] == "bondArrearsEvidence"

    outstanding = dict(mixed_bond, principal="outstanding")
    for opening, votes, partial, reverse in product((30, 50), (79, 80), (False, True), (False, True)):
        holder = posted_bond(outstanding, opening,
            {"taxableContinuingRetirement": dict(partialPrincipalFor1276=partial)})
        people = [founder, holder]
        cap = [holding(0, votes), holding(1, 1), holding(3, 99-votes)]
        result = run(people[::-1] if reverse else people, cap, audit=True)
        founder_post = next(row for row in postings(result) if row["owner"] == 0)
        recognized = sum(row["recognized"] for row in founder_post.get("lots", founder_post.get("assetResults", [])))
        assert recognized == (0 if votes == 80 else 60), result
        creditor = next(row for row in postings(result) if row["owner"] == 1)
        debt = creditor["issuerDebt"]
        posting = debt["security"]["purchasedArrearsRetirement"]
        basis_recovered = 10 if partial else min(opening, 40)
        ordinary = 30 if partial else 40-basis_recovered
        assert (debt["currentInterestIncome"], debt["marketDiscount"]["ordinaryInterestRecognized"]) == (55, ordinary)
        assert posting == dict(stockFMV=40, openingBasis=opening, partialPrincipalFor1276=partial,
            basisRecovered=basis_recovered, remainingBondBasis=opening-basis_recovered,
            marketDiscountOrdinary=ordinary, remainingUnincludedDiscount=30-ordinary,
            totalRecognized=ordinary, otherRecognizedGain=0, residualCapitalAsset=None, stockBasis=40), result
        assert debt["security"]["remainingBondBasis"] == posting["remainingBondBasis"], result

    cap = [holding(0, 79), holding(1, 1), holding(3, 20)]
    mode = {"taxableContinuingRetirement": dict(partialPrincipalFor1276=False)}
    low_discount = posted_bond(outstanding, 30, mode,
        {"marketDiscount": dict(discount_record, accrued=11)})
    resolved = run([founder, low_discount], cap, audit=True)
    creditor = next(p for p in postings(resolved) if p["owner"] == 1)
    recovery = creditor["issuerDebt"]["security"]["purchasedArrearsRetirement"]
    assert (recovery["marketDiscountOrdinary"], recovery["otherRecognizedGain"],
            recovery["residualCapitalAsset"]) == (5, 5, True), resolved
    excluded_discount = posted_bond(outstanding, 30, mode,
        {"excluded": dict(recordReference="Applicable §1278 exclusion finding")})
    no_discount = run([founder, excluded_discount], cap, audit=True)
    creditor = next(p for p in postings(no_discount) if p["owner"] == 1)
    recovery = creditor["issuerDebt"]["security"]["purchasedArrearsRetirement"]
    assert (recovery["marketDiscountOrdinary"], recovery["otherRecognizedGain"],
            recovery["residualCapitalAsset"]) == (0, 10, True), no_discount
    no_discount_record = posted_bond(outstanding, 30, mode,
        {"marketDiscount": dict(discount_record, accrued=None)})
    missing_character = run([founder, no_discount_record], cap, audit=True)
    creditor = next(p for p in postings(missing_character) if p["owner"] == 1)
    recovery = creditor["issuerDebt"]["security"]["purchasedArrearsRetirement"]
    assert (recovery["totalRecognized"], recovery["remainingBondBasis"], recovery["stockBasis"]) == (10,0,40)
    assert recovery["marketDiscountOrdinary"] is None and recovery["otherRecognizedGain"] is None
    partial_discount_open = posted_bond(outstanding, 30,
        {"taxableContinuingRetirement": dict(partialPrincipalFor1276=True)},
        {"marketDiscount": dict(discount_record, accrued=None)})
    pending = run([founder, partial_discount_open], cap, audit=True)
    assert pending["status"] == "pendingPurchasedArrears" and pending["currentInterest"] == 55, pending
    assert (pending["review"]["kind"], pending["review"]["code"]) == ("missing", "marketDiscountEvidence"), pending
    assert pending["recordsNeeded"] == ["retirementMarketDiscountEvidence"], pending
    assert pending["controlBounds"]["possibleOwners"] == []
    assert gain(pending["companion"], 0) == 60, pending
    # Membership turns on the finding. In both cases all shares remain
    # in the denominator, and the $60 earned slice stays excluded.
    unidentified = dict(no_discount_record, issuerDebtFacts=
        dict(no_discount_record["issuerDebtFacts"], datedSecurity=
             dict(no_discount_record["issuerDebtFacts"]["datedSecurity"], arrearsEvidence=None)))
    open_claim = run([founder, unidentified], cap, audit=True)
    assert open_claim["controlBounds"]["possibleOwners"] == [1], open_claim
    assert gain(open_claim["ifHolderDoesNotCount"], 0) == 60, open_claim
    assert gain(open_claim["ifHolderCounts"], 0) == 0, open_claim

    # A settled partial retirement beside a second holder's unresolved
    # coupon is carried identically across the founder's control alternatives.
    separate_known = posted_bond(outstanding, 30, mode)
    other_coupon = purchased_holder(2, 50, 5)
    cap = [holding(0, 79), holding(1, 1), holding(2, 1), holding(3, 19)]
    split = run([founder, separate_known, other_coupon], cap, audit=True)
    assert split["controlBounds"]["possibleOwners"] == [2], split
    low, high = split["ifHolderDoesNotCount"], split["ifHolderCounts"]
    assert gain(low, 0) == 60 and gain(high, 0) == 0, split
    for outcome in (low, high):
        known = next(row for row in postings(outcome) if row["owner"] == 1)
        security = known["issuerDebt"]["security"]
        assert security["currentInterest"] == 55 and security["purchasedArrearsRetirement"]["totalRecognized"] == 10, known

    # The owner may also exchange independently traced equipment entirely
    # for actual shares. Neither issue bears the other's opening basis.
    machine_holder = party(1,[lot(35,100,25)],stockValue=100,accruedInterest=60,
        issuedClasses=[dict(stockClass=0,shares=10,value=100)],issuerDebtFacts=borrower["issuerDebtFacts"])
    for votes in (773,774):
        cap = [holding(0,votes),holding(1,26),holding(3,974-votes)]
        result = run([founder,machine_holder],cap)
        assert gain(result,0) == (0 if votes==774 else 60),result
        assert gain(result,1) == (0 if votes==774 else 75),result
        credit = next(r for r in result["postings"] if r["owner"]==1)
        assert credit["issuerDebt"]["marketDiscount"]["ordinaryInterestRecognized"]==30,credit
        assert credit["issuerDebt"]["security"]["propertyStockBasis"]==(70 if votes==774 else 140),credit


    # Open discount on the bond cannot absorb a separate stock issue by
    # the same holder. The checked immediate-after register counts the
    # holder once, and the statement reports the operating parcel alone.
    unknown_discount = dict(machine_holder, issuerDebtFacts=dict(
        machine_holder["issuerDebtFacts"], datedSecurity=dict(
            machine_holder["issuerDebtFacts"]["datedSecurity"],
            marketDiscount={"marketDiscount": dict(discount_record, accrued=None)})))
    holder_filing = dict(filing, transferors=[filing["transferors"][0],dict(owner=1, taxpayer=dict(
        name="Machine holder", taxId="M", ownReturn=11))])
    for votes in (773, 774):
        cap = [holding(0,votes),holding(1,26),holding(3,974-votes)]
        result = run([founder,unknown_discount],cap)
        assert result["review"]["code"] == "marketDiscountEvidence", result
        assert result["bonds"][0]["currentInterest"] == 15, result
        assert gain(result["companion"],0) == (0 if votes == 774 else 60), result
        assert gain(result["companion"],1) == (0 if votes == 774 else 75), result
        attached = run([founder,unknown_discount],cap,reporting=holder_filing)
        statements = attached.pop("reporting")
        assert attached == result and statements["corporationStatement"] is None, statements
        if votes == 774:
            unaffected, = statements["transferorStatements"]
            assert unaffected["subject"]["name"] == "0", unaffected
            partial, = statements["partialTransferorStatements"]
            assert partial["owner"] == 1 and partial["issue"]["code"] == "marketDiscountEvidence", partial
            statement = partial["statement"]
            assert statement["subject"]["taxId"] == "M" and statement["attachToReturns"] == [11], statement
            assert statement["property"]["other"] == dict(marketValue=100, adjustedBasis=25), statement
            for disputed in ([], [dict(owner=1, taxpayer=dict(name=" ", ownReturn=11))]):
                facts = dict(holder_filing, transferors=[filing["transferors"][0],*disputed])
                untied = run([founder,unknown_discount],cap,reporting=facts)["reporting"]
                assert untied["actualReview"]["code"] == "reportIdentity", untied
                assert [row["subject"]["name"] for row in untied["transferorStatements"]] == ["0"], untied
                assert "partialTransferorStatements" not in untied, untied
            duplicate = dict(holder_filing, transferors=holder_filing["transferors"] + [
                dict(owner=1, taxpayer=dict(name="Wrong filer", ownReturn=99))])
            assert run([founder,unknown_discount],cap,reporting=duplicate)["reporting"]["code"] == "reportIdentity"
        else:
            assert statements["transferorStatements"] == [], statements
            assert "partialTransferorStatements" not in statements, statements

    # A separate cash price on the operating parcel yields its own
    # §351(b) boot gain. Coupon shares and principal remain on the bond.
    for unresolved in (False, True):
        priced = dict(unknown_discount if unresolved else machine_holder, cash=20, stockValue=80,
                      issuedClasses=[dict(stockClass=0, shares=10, value=80)])
        cap = [holding(0,774),holding(1,26),holding(3,200)]
        result = run([founder,priced],cap,reporting=filing)
        if unresolved:
            assert result["review"]["code"] == "marketDiscountEvidence", result
            assert result["bonds"][0]["currentInterest"] == 15, result
            rows = postings(result["companion"])
        else:
            rows = postings(result)
            bond = next(r["issuerDebt"] for r in rows if r["owner"] == 1)
            assert bond["marketDiscount"]["ordinaryInterestRecognized"] == 30, bond
        row = next(r for r in rows if r["owner"] == 1)
        asset_row, = row["lots"]
        assert (asset_row["lot"],asset_row["recognized"],asset_row["corporateBasis"]) == (35,20,45), row
        if unresolved:
            partial, = result["reporting"]["partialTransferorStatements"]
            statement = partial["statement"]
            assert partial["owner"] == 1 and partial["issue"]["code"] == "marketDiscountEvidence", partial
        else:
            statement = next(t for t in result["reporting"]["transferorStatements"] if t["subject"]["name"] == "1")
        expected_property = dict(marketValue=100, adjustedBasis=25) if unresolved else dict(
            marketValue=240, adjustedBasis=65)
        assert statement["property"]["recognized"] == expected_property, statement

    separate_purchase = dict(borrower,lots=[lot(36,20,15)],cash=20,
        operatingPurchaseDebt=dict(recourseAssumed=0,nonrecourseSubjectTo=0,purchasedLots=[36]))
    traded = run([founder,separate_purchase],[holding(0,79),holding(1,1),holding(3,20)])
    assert traded["status"]=="operatingAssetPurchase",traded
    sale, = traded["purchases"]
    assert sale["assetResults"]==[dict(lot=36,recognized=5,corporateBasis=20)],sale
    assert gain(traded["companion"],0)==0,traded
    credit = next(r for r in traded["companion"]["postings"] if r["owner"]==1)["issuerDebt"]
    assert credit["marketDiscount"]["ordinaryInterestRecognized"]==30,credit

    coupon_only = dict(simple_bond,principal="outstanding",
                       marketDiscount={"marketDiscount":discount_record})
    continuing = dict(simple_borrower,issuerDebtFacts=dict(
                      datedSecurity=coupon_only,interestPreviouslyIncluded=5))
    coupon_result = run([founder,continuing],[holding(0,79),holding(1,1),holding(3,20)])
    credit = next(r for r in coupon_result["postings"] if r["owner"]==1)["issuerDebt"]
    assert gain(coupon_result,0)==60 and credit["currentInterestIncome"]==15,credit
    assert credit["security"]["remainingBondBasis"]==40 and credit["marketDiscount"]["ordinaryInterestRecognized"]==0,credit
    assert credit["marketDiscount"]["deferredToStock"] == 0, credit
    coupon_without_discount_amount = dict(coupon_only,marketDiscount={"marketDiscount":dict(discount_record,accrued=None)})
    continuing["issuerDebtFacts"] = dict(datedSecurity=coupon_without_discount_amount,interestPreviouslyIncluded=5)
    bounded = run([founder,continuing],[holding(0,79),holding(1,1),holding(3,20)])
    credit = next(r for r in bounded["postings"] if r["owner"]==1)["issuerDebt"]
    assert gain(bounded,0)==60 and credit["currentInterestIncome"]==15 and credit["security"]["remainingBondBasis"]==40,credit

    excess_arrears = dict(borrower,issuerDebtFacts=dict(
        datedSecurity=dict(mixed_bond,openingBasis=39),interestPreviouslyIncluded=5))
    # The original $40 purchased arrears/$39 basis witness has two
    # lawful treatments when the same-day settlement order is supplied.
    # The prior retirement can be a §1276(a)(3) partial principal payment
    # or a §1271 taxable retirement applying §1276(a)(1) to its gain.
    for vote, status in product((78,79),("integrated","priorPartial","priorRetirement")):
        cap = [holding(0,vote),holding(1,1),holding(3,99-vote)]
        treatment = "integratedSurrender" if status == "integrated" else {
            "taxableRetirementBeforeSurrender": dict(partialPrincipalFor1276=status=="priorPartial")}
        known_terms = dict(mixed_bond,openingBasis=39,arrearsEvidence=dict(
            evidence,treatment=treatment,residualCapitalAsset=True))
        participant = dict(excess_arrears,issuerDebtFacts=dict(
            excess_arrears["issuerDebtFacts"],datedSecurity=known_terms))
        closed = run([founder,participant],cap,audit=True,reporting=filing)
        statement = closed.pop("reporting")
        assert closed == run([founder,participant],cap,audit=True)
        assert gain(closed,0) == (0 if vote==79 else 60), closed
        settled = next(row for row in closed["postings"] if row["owner"]==1)
        credit = settled["issuerDebt"]
        bond = credit["security"]
        assert credit["creditorRealized"] == 101,credit
        if vote == 78:
            assert settled["stockCost"] == 160,settled
        assert credit["currentInterestIncome"] == 15 and bond["remainingBondBasis"] == 0,credit
        assert credit["marketDiscount"]["ordinaryInterestRecognized"] == 30,credit
        if status == "integrated":
            assert (bond["propertyStockValue"],bond["propertyBasisBefore"],bond["recognizedOnProperty"],
                    bond["propertyStockBasis"]) == (140,39,30 if vote==79 else 101,69 if vote==79 else 140),bond
            assert "purchasedArrearsRetirement" not in bond,bond
        else:
            prior = bond["purchasedArrearsRetirement"]
            assert prior["totalRecognized"] == (30 if status=="priorPartial" else 1),prior
            assert prior["stockBasis"] == 40,prior
            assert (bond["propertyStockValue"],bond["propertyBasisBefore"],bond["recognizedOnProperty"],
                    bond["propertyStockBasis"]) == (
                       100,29 if status=="priorPartial" else 0,
                       (0 if status=="priorPartial" else 29) if vote==79 else (71 if status=="priorPartial" else 100),
                       29 if vote==79 else 100),bond
        if vote==79:
            categories = statement["corporationStatement"]["property"]
            if status=="integrated":
                assert categories["recognized"] == dict(marketValue=140,adjustedBasis=39),categories
            elif status=="priorPartial":
                assert categories["other"] == dict(marketValue=200,adjustedBasis=69),categories
            else:
                assert categories["recognized"] == dict(marketValue=100,adjustedBasis=0),categories
        else:
            assert statement["corporationStatement"] is None,statement
        lacking = dict(known_terms,marketDiscount=None)
        unresolved_discount = run([founder,dict(participant,issuerDebtFacts=dict(
            participant["issuerDebtFacts"],datedSecurity=lacking))],cap,audit=True)
        assert unresolved_discount["review"]["code"] == "marketDiscountEvidence",unresolved_discount
        pending_bond, = unresolved_discount["bonds"]
        assert pending_bond["currentInterest"] == 15,pending_bond
        if status == "integrated":
            assert pending_bond["realizedOnProperty"] == 101,pending_bond
            assert "combinedCreditorRealized" not in pending_bond,pending_bond
        else:
            assert pending_bond["combinedCreditorRealized"] == 101,pending_bond
            assert pending_bond["realizedOnProperty"] == (
                None if status == "priorPartial" else 100),pending_bond
        if status == "priorPartial":
            # Read the issue-price balance immediately before the later
            # surrender. The earlier $40 payment is already reflected.
            ending = dict(known_terms,principal=dict(surrendered=dict(
                stockValue=100,adjustedIssuePrice=115,recapitalization=False)))
            same_register = [holding(0,16*vote),holding(1,16),holding(3,16*(99-vote))]
            # At $10 per share the holder has 4 earlier, 10 later and
            # 2 earned-coupon shares. The 16 are counted once.
            holder_terms = dict(participant,issuerDebtFacts=dict(
                participant["issuerDebtFacts"],datedSecurity=ending,excludedCancellation=5))
            timed = run([founder,holder_terms],same_register,audit=True)
            settled = next(p for p in timed["postings"] if p["owner"]==1)
            issuer = settled["issuerDebt"]
            assert (issuer["issuerGrossCancellation"],issuer["issuerTaxableCancellation"]) == (15,10),issuer
            assert issuer["marketDiscount"]["ordinaryInterestRecognized"] == 30,issuer
            control = settled["section351Trace"]["control"]
            assert control["passes"] == (vote==79),control
            assert control["holdings"] == same_register and set(control["countedOwners"]) == {0,1},control
            if vote==78:
                assert settled["stockCost"] == 160,settled

    missing_arrears_discount = dict(borrower,issuerDebtFacts=dict(
        datedSecurity=dict(mixed_bond,marketDiscount={"marketDiscount":dict(discount_record,accrued=None)}),
        interestPreviouslyIncluded=5))
    for borrower_case, code, kind in ((excess_arrears,"marketDiscountBond","gap"),
                                      (missing_arrears_discount,"marketDiscountEvidence","missing"),
                                      (simple_borrower,"marketDiscountEvidence","missing")):
        for vote in (78,79):
            cap = [holding(0,vote),holding(1,1),holding(3,99-vote)]
            outcome = run([founder,borrower_case],cap,audit=True)
            assert outcome["review"]["code"] == code and outcome["review"]["kind"] == kind
            assert outcome["bonds"][0]["currentInterest"] == 15
            assert gain(outcome["companion"],0) == (0 if vote == 79 else 60)
            with_filing = run([founder,borrower_case],cap,audit=True,reporting=filing)
            statements = with_filing.pop("reporting")
            assert with_filing == outcome
            assert statements["corporationStatement"] is None
            assert len(statements["transferorStatements"]) == (1 if vote == 79 else 0)
            assert statements["actualReview"]["code"] == code
            stranger = dict(filing,transferors=filing["transferors"] + [
                dict(owner=3,taxpayer=dict(name="Outside shareholder",ownReturn=13))])
            assert run([founder,borrower_case],cap,reporting=stranger)["reporting"]["code"] == "reportIdentity"

    # The completed issue preceded the corporate founder’s distribution. Physical
    # delivery to the creditor does not turn those shares into payment for the bond.
    for recipient, kind in product((1,3), ("evidencedBySecurity", "independentNonsecurityDebt")):
        physical = [holding(0,785), holding(1,10 + (5 if recipient == 1 else 0)),
                    holding(3,200 + (5 if recipient == 3 else 0))]
        delivery = [dict(corporateTransferor=0, shareholder=recipient, stockClass=0, shares=5)]
        paid = add_finding(coupon, acquired_finding(coupon, kind))
        result = run([same_price, paid], physical, audit=True, distributions=delivery)
        assert result["baseControl"]["holdings"] == pivotal_cap
        assert gain(result["companion"], 0) == (0 if kind == "evidencedBySecurity" else 60)
        assert result["claims"][0]["currentInterest"] == 60
        pending = run([same_price, coupon], physical, audit=True, distributions=delivery)
        assert gain(pending["ifHolderDoesNotCount"], 0) == 60
        assert gain(pending["ifHolderCounts"], 0) == 0
    excessive = [dict(delivery[0], shareholder=3, shares=6), dict(delivery[0], shareholder=1, shares=5)]
    assert run([same_price, coupon], physical, distributions=excessive)["code"] == "distributedIssueShares"

    # Kuper, 533 F.2d 152, III–IV and n. 19. The Tax Court record gives
    # the common share counts and the two litigants' Enterprises bases.
    # Use cents and replay the relative dates in the public CLI's 2025 year.
    # A unit represents each brother's one-third interest in Enterprises.
    cap = [holding(i, 1850) for i in range(3)] + [holding(3, 200)]
    blocks = [dict(owner=i, lot=i, shares=1, basis=668666 if i < 2 else None,
                   redeemedSharesReceived=925 if i < 2 else 0) for i in range(3)]
    dividends = [dict(owner=i, amount=1417118, adjudicated=(i < 2)) for i in range(3)]
    conduit = dict(character="shareholderExchange", acquirer=4, stockClass=0, sourceIssuer=5,
                   sourceIssue=0, sourceSharesOutstanding=3, departing=2, redeemedBlock=10,
                   redeemedShares=1850, redemptionDate=20250301, blocks=blocks,
                   equalizingCash=4251354, constructiveDividends=dividends)
    historical = run([], cap, date=20250228, stockConduitRedemption=conduit)
    assert historical["status"] == "stockConduitRedemption", historical
    swap = historical["shareholderExchange"]
    assert swap["treatment"] == "taxableStockExchange"
    assert swap["exchangedBlocks"] == blocks[:2] and swap["returnedBlock"] == blocks[2], swap
    assert swap["constructiveDividends"] == dividends and swap["equalizingCash"] == 4251354
    assert historical["separateFormation"] is None
    check_filing(historical, [], cap, date=20250228, stockConduitRedemption=conduit)
    invalid_conduit = dict(conduit, redeemedShares=1849)
    assert run([], cap, date=20250228, stockConduitRedemption=invalid_conduit)["code"] == "stockConduitTrace"

    # Independent counterfactual with actual earlier stock issues. The facts
    # in the decided case do not establish these prices or new share issues.
    independent = dict(conduit, character="separateSteps", equalizingCash=0, constructiveDividends=None)
    issues = [party(i, [dict(lot(i, 1000000, 668666), acquired=20240101,
                            exposure={"security": dict(issuer=5, issue=0)})],
                    stockValue=1000000, issuedClasses=[dict(stockClass=0, shares=1850, value=1000000)])
              for i in range(3)]
    for reverse, character in product((False, True), ("separateSteps", "unresolved")):
        facts = dict(independent, character=character)
        result = run(issues[::-1] if reverse else issues, cap, date=20250228, stockConduitRedemption=facts)
        assert result["status"] == "stockConduitRedemption", result
        assert [gain(result["separateFormation"], i) for i in range(3)] == [0, 0, 0]
        assert (result["shareholderExchange"] is None) == (character == "separateSteps")
    prescribed_values = [dict(owner=0,acquiredStockValue=1200000,buyerCashPaid=200000),
                         dict(owner=1,acquiredStockValue=1100000,buyerCashPaid=100000)]
    distribution = dict(distributedStockValue=3000000,departingStockBasis=400000,exchangeTreatment302=True)
    counterfactual = dict(independent,character="unresolved",directValues=prescribed_values,separateDistribution=distribution)
    two = run(issues,cap,date=20250228,stockConduitRedemption=counterfactual)
    assert [row["recognized"] for row in two["shareholderExchange"]["participantPostings"]] == [331334,331334], two
    actual = two["separateDistribution"]
    assert actual["corporateBasis"] == 2005998 and actual["corporateGain"] == 994002, actual
    assert actual["departingRecognized"] == 2600000 and actual["departingPropertyBasis"] == 3000000, actual
    unknown_inside = run([],cap,date=20250228,stockConduitRedemption=counterfactual)["separateDistribution"]
    assert unknown_inside["corporateGain"] is None and unknown_inside["departingRecognized"] == 2600000, unknown_inside
    assert unknown_inside["basisReview"]["code"] == "conduitRedemptionBasis", unknown_inside

    foreign_distribution = dict(foreignAcquirer=True,additionalRegime=False,owners=[
        dict(owner=0,usPerson=True,outsideLossException=False,lots=[
            dict(lot=0,subjectBefore=True,subjectAfter=False,rule="noOutboundTransfer")])])
    for exchange, schedule in product((False, True), (None, foreign_distribution)):
        unresolved_cross_border = run(issues,cap,date=20250228,foreignParty=True,
            international=schedule,
            stockConduitRedemption=dict(counterfactual,separateDistribution=dict(distribution,exchangeTreatment302=exchange)))
        documented = unresolved_cross_border["separateDistribution"]
        expected = "internationalFacts" if schedule is None else "inKindRedemptionInteraction"
        assert documented["taxReview"]["code"] == expected, documented
        assert {k:v for k,v in documented.items() if k != "taxReview"} == dict(
            distributionDate=conduit["redemptionDate"],departing=conduit["departing"],
            distributedStockValue=3000000,reportedDepartingStockBasis=400000), documented

    # A stock-only contribution by a fourth owner can be assessed separately
    # when its issuance follows the independently established shareholder swap.
    companion = party(3,[lot(3,400,200)],stockValue=400,
                      issuedClasses=[dict(stockClass=0,shares=200,value=400)])
    direct_with_companion = dict(conduit,companionIssueAfterSwap=True)
    separate_leg = run([companion],cap,date=20250228,stockConduitRedemption=direct_with_companion)
    assert separate_leg["shareholderExchange"] == historical["shareholderExchange"], separate_leg
    assert separate_leg["directCompanion"]["status"] == "taxable" and gain(separate_leg["directCompanion"],3) == 200, separate_leg
    pending_companion = run([companion],cap,date=20250228,stockConduitRedemption=conduit)
    assert pending_companion["directCompanion"]["code"] == "redemptionCompanionTiming", pending_companion
    untraced_regime = run([companion],cap,date=20250228,foreignParty=True,
                         stockConduitRedemption=dict(direct_with_companion,character="unresolved"))
    known_swap = untraced_regime["shareholderExchange"]
    assert known_swap["treatment"] == "pendingCrossBorderTreatment", known_swap
    assert known_swap["taxReview"]["code"] == "internationalFacts", known_swap
    assert "participantPostings" not in known_swap, known_swap
    for field in ("exchangedBlocks","returnedBlock","equalizingCash","redeemedShares"):
        assert known_swap[field] == historical["shareholderExchange"][field], known_swap
    assert known_swap["recordedDividendFindings"] == historical["shareholderExchange"]["constructiveDividends"], known_swap
    assert untraced_regime["separateFormation"]["code"] == untraced_regime["directCompanion"]["code"] == (
        "internationalFacts"), untraced_regime
    # The actual domestic swap precedes a separate foreign owner's issue.
    # Inbound net loss changes the US corporation's inside basis independently
    # of the historical owners' stock swap and dividend amounts.
    inbound_cap = [holding(0,75),holding(1,75),holding(2,1850),holding(3,8000)]
    loss_asset = party(3,[lot(3,400,650)],stockValue=400,reduceStock=True,
                       issuedClasses=[dict(stockClass=0,shares=200,value=400)])
    inbound_facts = dict(foreignAcquirer=False,additionalRegime=False,owners=[
        dict(owner=3,usPerson=False,outsideLossException=False,lots=[
            dict(lot=3,subjectBefore=False,subjectAfter=True,rule="noOutboundTransfer",actualSaleSubject=False)])])
    foreign_companion_only = dict(direct_with_companion,foreignScopeConfinedToLaterIssue=True)
    inbound = run([loss_asset],inbound_cap,date=20250228,stockConduitRedemption=foreign_companion_only,
                  foreignParty=True,international=inbound_facts)
    assert inbound["shareholderExchange"] == historical["shareholderExchange"], inbound
    assert inbound["directCompanion"]["status"] == "qualified", inbound
    without_owners = run([loss_asset],inbound_cap,date=20250228,
        stockConduitRedemption=foreign_companion_only,foreignParty=True,international=dict(inbound_facts,owners=[]))
    withheld = without_owners["shareholderExchange"]
    assert withheld["treatment"] == "pendingCrossBorderTreatment" and "participantPostings" not in withheld, withheld
    assert withheld["taxReview"]["code"] == without_owners["directCompanion"]["code"] == "internationalFacts", without_owners
    [importer] = inbound["directCompanion"]["postings"]
    assert importer["aggregateStockBasis"] == 650 and importer["lots"][0]["corporateBasis"] == 400, importer
    assert importer["internationalLots"][0]["resetToMarket"] is True, importer
    for finding,key in ((None,"internationalFacts"),(False,"inKindRedemptionInteraction")):
        without_scope = run([loss_asset],inbound_cap,date=20250228,
            stockConduitRedemption=dict(direct_with_companion,foreignScopeConfinedToLaterIssue=finding),
            foreignParty=True,international=inbound_facts)
        assert without_scope["shareholderExchange"]["taxReview"]["code"] == key, without_scope
        assert without_scope["directCompanion"]["code"] == key, without_scope
    malformed_voting = [*inbound_cap[:-1],dict(inbound_cap[-1],votesPerShare=2)]
    bad_control = run([loss_asset],malformed_voting,date=20250228,
        stockConduitRedemption=foreign_companion_only,foreignParty=True,international=inbound_facts)
    assert bad_control["code"] == "stockConduitTrace", bad_control
    already_taxable = dict(inbound_facts, owners=[dict(inbound_facts["owners"][0],lots=[
        dict(inbound_facts["owners"][0]["lots"][0],subjectBefore=True,actualSaleSubject=True)])])
    domestic_gain_regime = run([loss_asset],inbound_cap,date=20250228,
        stockConduitRedemption=foreign_companion_only,foreignParty=True,international=already_taxable)
    assert domestic_gain_regime["shareholderExchange"] == inbound["shareholderExchange"], domestic_gain_regime
    [nonimporter] = domestic_gain_regime["directCompanion"]["postings"]
    assert nonimporter["aggregateStockBasis"] == 400 and nonimporter["lots"][0]["corporateBasis"] == 650, nonimporter
    assert nonimporter["internationalLots"][0]["resetToMarket"] is False, nonimporter
    alternative = run([loss_asset],inbound_cap,date=20250228,
                      stockConduitRedemption=dict(direct_with_companion,character="unresolved"),
                      foreignParty=True,international=inbound_facts)
    assert alternative["shareholderExchange"]["treatment"] == "pendingCrossBorderTreatment", alternative
    assert "participantPostings" not in alternative["shareholderExchange"], alternative
    assert alternative["directCompanion"]["code"] == alternative["separateFormation"]["code"] == (
        "inKindRedemptionInteraction"), alternative
    duplicate_values = dict(conduit,directValues=prescribed_values*2)
    assert run([],cap,date=20250228,stockConduitRedemption=duplicate_values)["code"] == "stockConduitTrace"
    assert run(issues,cap,date=20250228,stockConduitRedemption=conduit)["code"] == "stockConduitTrace"
    missing = run([], cap, date=20250228, stockConduitRedemption=dict(conduit, character="unresolved"))
    assert missing["separateFormation"]["code"] == "independentRedemptionIssue"

    # Domestic traced stock-conduit (Kuper) redemptions compose cleanly with
    # disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across both
    # direct-companion and separate-steps arms and their §1.351-3 filings.
    cu_blocks = [
        dict(owner=0, lot=0, shares=1, basis=50, redeemedSharesReceived=1),
        dict(owner=1, lot=1, shares=1, basis=60, redeemedSharesReceived=1),
        dict(owner=2, lot=2, shares=1, basis=None, redeemedSharesReceived=0),
    ]
    cu_parties = [
        party(i, [dict(lot(i, 100, b), acquired=20240101,
                       exposure={"security": dict(issuer=50, issue=0)})],
              stockValue=100, issuedClasses=[dict(stockClass=0, shares=s, value=100)])
        for i, b, s in ((0, 50, 1), (1, 60, 1), (2, 70, 2))
    ] + [
        party(3, [lot(3, 300, 120)], stockValue=300,
              issuedClasses=[dict(stockClass=0, shares=12, value=300)])
    ]
    cu_rep = dict(
        acquirer=dict(name="AcqCorp", ownReturn=9),
        classes=[dict(stockClass=0, venue="neither", valuePerShare=25)],
        transferors=[dict(owner=i, taxpayer=dict(name=str(i), ownReturn=i)) for i in (0, 1, 2, 3, 4)],
        completeAttachmentsOn=[], rulings=[], grandfatheredAgreement=False)
    cu_rep_dir = dict(cu_rep, transferors=[t for t in cu_rep["transferors"] if t["owner"] in (3, 4)])
    for through_agent, extra_out in product((True, False), (0, 1)):
        cu_sub = dict(purchaser=4, underwriter=90, cashLot=99, cash=100, stockClass=0,
                      shares=4, agent=through_agent, transitory=not through_agent)
        cu_cap = [holding(0, 1), holding(1, 1), holding(2, 2), holding(3, 12), holding(4, 4)] + (
            [holding(5, 1)] if extra_out else [])
        cu_dir = dict(character="shareholderExchange", acquirer=40, stockClass=0, sourceIssuer=50,
                      sourceIssue=0, sourceSharesOutstanding=3, departing=2, redeemedBlock=10,
                      redeemedShares=2, redemptionDate=20250301, blocks=cu_blocks,
                      equalizingCash=0, companionIssueAfterSwap=True)
        res_dir = run([cu_parties[-1]], cu_cap, date=20250228,
                      cashUnderwritings=[cu_sub], stockConduitRedemption=cu_dir, reporting=cu_rep_dir)
        dc = res_dir["directCompanion"]
        assert dc["status"] == ("taxable" if extra_out else "qualified"), res_dir
        assert [r["owner"] for r in dc["postings"]] == [3, 4], dc
        assert len(res_dir["reporting"]["transferorStatements"]) == (0 if extra_out else 2), res_dir["reporting"]

        cu_sep = dict(cu_dir, character="separateSteps",
                      separateDistribution=dict(distributedStockValue=100, departingStockBasis=40, exchangeTreatment302=True))
        res_sep = run(cu_parties, cu_cap, date=20250228,
                      cashUnderwritings=[cu_sub], stockConduitRedemption=cu_sep, reporting=cu_rep)
        sf = res_sep["separateFormation"]
        assert sf["status"] == "qualified" and [r["owner"] for r in sf["postings"]] == [0, 1, 2, 3, 4], res_sep
        assert len(res_sep["reporting"]["transferorStatements"]) == 5, res_sep["reporting"]

        res_unres = run(cu_parties, cu_cap, date=20250228,
                        cashUnderwritings=[cu_sub], stockConduitRedemption=dict(cu_sep, character="unresolved"),
                        reporting=cu_rep)
        alts = res_unres["reporting"]["redemptionAlternatives"]
        assert alts["shareholderExchange"]["issue"]["code"] == "redemptionCompanionTiming", alts
        assert alts["separateSteps"]["statements"] is not None, alts
        assert len(alts["separateSteps"]["statements"]["transferorStatements"]) == 5, alts

    cu_cap0 = [holding(0, 1), holding(1, 1), holding(2, 2), holding(3, 12), holding(4, 4)]
    cu_base = dict(character="unresolved", acquirer=40, stockClass=0, sourceIssuer=50,
                   sourceIssue=0, sourceSharesOutstanding=3, departing=2, redeemedBlock=10,
                   redeemedShares=2, redemptionDate=20250301, blocks=cu_blocks,
                   equalizingCash=0, companionIssueAfterSwap=True)
    for bad_uw in (
        dict(purchaser=4, underwriter=90, cashLot=99, cash=100, stockClass=0, shares=4, agent=False, transitory=False),
        dict(purchaser=0, underwriter=90, cashLot=99, cash=100, stockClass=0, shares=4, agent=True, transitory=False),
    ):
        bad_res = run(cu_parties, cu_cap0, date=20250228, cashUnderwritings=[bad_uw], stockConduitRedemption=cu_base)
        assert bad_res["directCompanion"]["code"] == "inKindRedemptionInteraction", bad_res
        assert bad_res["separateFormation"]["code"] == "inKindRedemptionInteraction", bad_res
    foreign_cu = run([loss_asset], cu_cap0, date=20250228, foreignParty=True,
                     international=inbound_facts,
                     cashUnderwritings=[dict(purchaser=4, underwriter=90, cashLot=99, cash=100, stockClass=0,
                                             shares=4, agent=True, transitory=False)],
                     stockConduitRedemption=dict(cu_base, character="shareholderExchange",
                                                 foreignScopeConfinedToLaterIssue=True))
    assert foreign_cu["directCompanion"]["code"] == "inKindRedemptionInteraction", foreign_cu

    # Domestic traced stock-conduit (Kuper) redemptions also compose with
    # disjoint companion §351(c)(1) stock distributions across direct-companion
    # and separate-steps arms.
    cd_parties = cu_parties[:3] + [
        party(3, [lot(3, 400, 150)], stockValue=400,
              issuedClasses=[dict(stockClass=0, shares=16, value=400)])
    ]
    cd_rep_all = dict(
        acquirer=dict(name="AcqCorp", ownReturn=9),
        classes=[dict(stockClass=0, venue="neither", valuePerShare=25)],
        transferors=[dict(owner=i, taxpayer=dict(name=str(i), ownReturn=i)) for i in (0, 1, 2, 3)],
        completeAttachmentsOn=[], rulings=[], grandfatheredAgreement=False)
    cd_rep_dir = dict(cd_rep_all, transferors=[dict(owner=3, taxpayer=dict(name="3", ownReturn=3))])
    cd_dist = [dict(corporateTransferor=3, shareholder=6, stockClass=0, shares=6)]
    for extra_out in (0, 1):
        cd_cap = [holding(0, 1), holding(1, 1), holding(2, 2), holding(3, 10), holding(6, 6)] + (
            [holding(5, 1)] if extra_out else [])
        res_cd_dir = run([cd_parties[-1]], cd_cap, date=20250228,
                         distributions=cd_dist, stockConduitRedemption=cu_dir, reporting=cd_rep_dir)
        dc = res_cd_dir["directCompanion"]
        assert dc["status"] == ("taxable" if extra_out else "qualified"), res_cd_dir
        assert [r["owner"] for r in dc["postings"]] == [3], dc
        assert len(res_cd_dir["reporting"]["transferorStatements"]) == (0 if extra_out else 1), res_cd_dir["reporting"]

        res_cd_sep = run(cd_parties, cd_cap, date=20250228,
                         distributions=cd_dist, stockConduitRedemption=cu_sep, reporting=cd_rep_all)
        sf = res_cd_sep["separateFormation"]
        assert sf["status"] == "qualified" and [r["owner"] for r in sf["postings"]] == [0, 1, 2, 3], res_cd_sep
        assert len(res_cd_sep["reporting"]["transferorStatements"]) == 4, res_cd_sep["reporting"]

    bad_cd = run(cd_parties, [holding(0, 1), holding(1, 1), holding(2, 2), holding(3, 10), holding(6, 6)],
                 date=20250228,
                 distributions=[dict(corporateTransferor=3, shareholder=0, stockClass=0, shares=6)],
                 stockConduitRedemption=dict(cu_dir, character="unresolved"))
    assert bad_cd["directCompanion"]["code"] == "inKindRedemptionInteraction", bad_cd
    assert bad_cd["separateFormation"]["code"] == "inKindRedemptionInteraction", bad_cd

    # Unsettled market-discount bonds compose cleanly with disjoint corporate
    # companion §351(c)(1) stock distributions and disjoint Reg. §1.351-1(a)(3)
    # qualified cash underwritings across 80% and 79% restored control.
    md_comp = party(0, [lot(0, 100, 40)], stockValue=100, issuedClasses=[dict(stockClass=0, shares=69, value=100)])
    md_bond = dict(issuer=12, instrument=9, purchasedOn=20250101, holdingPeriodStart=20250102,
                   openingBasis=40, principal={"surrendered": dict(
        stockValue=100, adjustedIssuePrice=100, recapitalization=False)},
        accruals=[dict(accruedOn=20250601, amount=20)])
    md_holder = party(1, [], accruedInterest=20,
                      issuerDebtFacts=dict(datedSecurity=md_bond, interestPreviouslyIncluded=5))
    md_dist = [dict(corporateTransferor=0, shareholder=5, stockClass=0, shares=20)]
    md_rep = dict(acquirer=dict(name="Issuer", ownReturn=9),
                  classes=[dict(stockClass=0, valuePerShare=1, venue="neither")],
                  transferors=[dict(owner=i, taxpayer=dict(name=str(i), ownReturn=10+i)) for i in (0, 1, 2)],
                  completeAttachmentsOn=[], rulings=[], grandfatheredAgreement=False)
    for out_shares, through_agent in product((20, 21), (False, True)):
        md_uw = [dict(purchaser=2, underwriter=9, cashLot=99, cash=10, shares=10, stockClass=0,
                      agent=through_agent, transitory=not through_agent)]
        md_cap = [holding(0, 49), holding(5, 20), holding(2, 10), holding(1, 1), holding(3, out_shares)]
        md_res = run([md_comp, md_holder], md_cap, audit=True, distributions=md_dist, cashUnderwritings=md_uw, reporting=md_rep)
        assert md_res["status"] == "pendingMarketDiscount" and md_res["review"]["code"] == "marketDiscountEvidence", md_res
        assert md_res["bonds"][0]["surrender"]["treatment"] == ("section351" if out_shares == 20 else "taxable"), md_res
        if out_shares == 20:
            assert gain(md_res["companion"], 0) == 0 and gain(md_res["companion"], 2) == 0, md_res["companion"]
            assert {r["subject"]["name"] for r in md_res["reporting"]["transferorStatements"]} == {"0", "2"}, md_res["reporting"]
        else:
            assert gain(md_res["companion"], 0) == 60, md_res["companion"]
            assert md_res["reporting"]["transferorStatements"] == [], md_res["reporting"]
        assert md_res["reporting"]["corporationStatement"] is None, md_res["reporting"]
        assert md_res["reporting"]["actualReview"]["code"] == "marketDiscountEvidence", md_res["reporting"]
    assert run([md_comp, md_holder],
        [holding(0, 49), holding(1, 21), holding(2, 10), holding(3, 20)], audit=True,
        distributions=[dict(corporateTransferor=0, shareholder=1, stockClass=0, shares=20)],
        cashUnderwritings=[dict(purchaser=2, underwriter=9, cashLot=99, cash=10, shares=10, stockClass=0, agent=True, transitory=False)])["companion"] is None
    assert run([md_comp, md_holder], [holding(0, 49), holding(5, 20), holding(2, 10), holding(1, 1), holding(3, 20)],
        distributions=md_dist,
        cashUnderwritings=[dict(purchaser=2, underwriter=9, cashLot=99, cash=10, shares=10, stockClass=0, agent=False, transitory=False)])["code"] == "issuerSecurityInteraction"

    # Purchased-arrears coupon transfers compose cleanly with disjoint non-holder
    # companion §351(c)(1) stock distributions and disjoint Reg. §1.351-1(a)(3)
    # qualified cash underwritings across both pending and settled claim arms.
    pa_comp = party(0, [lot(0, 100, 40)], stockValue=100, issuedClasses=[dict(stockClass=0, shares=69, value=100)])
    pa_dist = [dict(corporateTransferor=0, shareholder=5, stockClass=0, shares=20)]
    pa_uw = [dict(purchaser=2, underwriter=9, cashLot=99, cash=10, shares=10, stockClass=0, agent=False, transitory=True)]
    pa_cap = [holding(0, 49), holding(5, 20), holding(2, 10), holding(1, 1), holding(3, 20)]
    pa_terms = dict(issuer=12, instrument=9, purchasedOn=20250101, holdingPeriodStart=20250102,
                    openingBasis=50, principal="outstanding",
                    accruals=[dict(accruedOn=20250101, amount=40), dict(accruedOn=20250601, amount=60)])
    pa_coupon = party(1, [], accruedInterest=100,
                      issuerDebtFacts=dict(datedSecurity=pa_terms, interestPreviouslyIncluded=0))
    pa_pending = run([pa_comp, pa_coupon], pa_cap, audit=True, distributions=pa_dist, cashUnderwritings=pa_uw)
    assert pa_pending["status"] == "pendingPurchasedArrears", pa_pending
    assert gain(pa_pending["ifHolderDoesNotCount"], 0) == 60 and gain(pa_pending["ifHolderCounts"], 0) == 0, pa_pending
    assert gain(pa_pending["ifHolderCounts"], 2) == 0, pa_pending
    pa_finding = acquired_finding(pa_coupon, "evidencedBySecurity")
    pa_settled_holder = add_finding(pa_coupon, pa_finding)
    pa_settled_holder["issuerDebtFacts"]["purchasedClaimSettlements"] = [dict(
        obligation=pa_finding["obligation"], claimAdjustedBasis=25, remainingBondAdjustedBasis=25,
        adjustedIssuePrice=50, excludedCancellation=3, unincludedMarketDiscount=6,
        residualCapitalAsset=True, recordReference="Settled claim with distribution and underwriting")]
    pa_s_comp = party(0, [lot(0, 100, 40)], stockValue=100, issuedClasses=[dict(stockClass=0, shares=10, value=100)])
    pa_s_dist = [dict(corporateTransferor=0, shareholder=5, stockClass=0, shares=5)]
    pa_s_uw = [dict(purchaser=2, underwriter=9, cashLot=99, cash=100, shares=10, stockClass=0, agent=False, transitory=True)]
    pa_s_cap = [holding(0, 775), holding(5, 5), holding(2, 10), holding(1, 10), holding(3, 200)]
    pa_s_rep = dict(md_rep, classes=[dict(stockClass=0, valuePerShare=10, venue="neither")])
    pa_settled = run([pa_s_comp, pa_settled_holder], pa_s_cap, audit=True,
                     distributions=pa_s_dist, cashUnderwritings=pa_s_uw, reporting=pa_s_rep)
    assert pa_settled["status"] == "purchasedClaims" and "review" not in pa_settled, pa_settled
    assert gain(pa_settled["companion"], 0) == 0 and gain(pa_settled["companion"], 2) == 0, pa_settled
    assert pa_settled["reporting"]["corporationStatement"] is not None, pa_settled["reporting"]
    assert {r["subject"]["name"] for r in pa_settled["reporting"]["transferorStatements"]} == {"0", "1", "2"}, pa_settled["reporting"]
    pa_bad_dist = run([pa_comp, pa_coupon], [holding(0, 49), holding(2, 30), holding(1, 1), holding(3, 20)],
                      audit=True, distributions=[dict(corporateTransferor=0, shareholder=2, stockClass=0, shares=20)],
                      cashUnderwritings=pa_uw)
    assert "companion" not in pa_bad_dist and pa_bad_dist["companionReview"]["code"] == "purchasedArrearsBasis", pa_bad_dist
    assert run([pa_comp, pa_coupon], pa_cap, distributions=pa_dist,
               cashUnderwritings=[dict(purchaser=2, underwriter=9, cashLot=99, cash=10, shares=10, stockClass=0,
                                       agent=False, transitory=False)])["code"] == "issuerSecurityInteraction"

    print("V1 connected transfers passed through the public CLI")


if __name__ == "__main__":
    check_v1_transfers(Path(sys.argv[1]))
