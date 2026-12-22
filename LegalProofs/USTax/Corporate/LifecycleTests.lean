import LegalProofs.USTax.Corporate
import LegalProofs.USTax.Corporate.FormationTests
import LegalProofs.USTax.Corporate.ReorgCourtTests
import LegalProofs.USTax.Corporate.ReorgCourtWave25Tests

namespace Legal.USTax.Corporate.LifecycleTests
open FormationTests

/-! Expected amounts are stated in the test. IRS sources and the year of each fixture
are listed in COVERAGE.md. Except.toOption comparisons distinguish unhandled inputs
from a payable tax of zero. -/
#guard ((openBooks (restrictedFounder false)).toOption.map (·.stock)) == some [(0,4000),(1,1500)]
#guard ((openBooks (restrictedFounder true)).toOption.map (·.stock)) == some [(0,4000),(1,7500)]

def x := caseOf [boot]
private def purchasedParcelBooks : Option (List (Nat × Nat) × Int) := do
  let opening ← (openBooks (separatelyBoughtParcel 100 0)).toOption
  let after ← (sellAsset opening 1 140).toOption
  return (opening.assets,after.taxableAssetResult)
#guard purchasedParcelBooks == some ([(0,40),(1,100)],40)

private def abandonmentBooks : Option (List (Nat × Nat) × List (Nat × Nat) × Int) := do
  let owner := {zeroLotOwner with zeroValueFacts := some [⟨1,.abandoned 20250601 (.business 20250601),none⟩]}
  let b ← (openBooks (caseOf [owner])).toOption
  return (b.assets,b.stock,b.taxableAssetResult)
#guard abandonmentBooks == some ([(0,80)],[(0,80)],0)

private def retainedBooks : Option (List (Nat × Nat) × List (Nat × Nat)) := do
  let h : SurrenderHolder := {
    owner := 0, date := 20250401, protectInvestment := true
    surrendered := [⟨1,10,20200101,50⟩], retained := [⟨⟨2,51,20200101,120⟩,some 7,none⟩]}
  let p := {founder 0 200 120 with lots := [⟨7,.security 9 3,200,120,true,20200101⟩]}
  let b ← (openBooks {(caseOf [p]) with priorShareSurrender := some ⟨9,3,49,false,[h]⟩}).toOption
  return (b.assets,b.stock)
#guard retainedBooks == some ([(7,170)],[(0,170)])

private def surrenderIssuerBooks : Option (List (Nat × Nat) × List (Nat × Nat)) := do
  let h : SurrenderHolder := {
    owner := 0, date := 20250401, protectInvestment := true
    surrendered := [⟨1,10,20200101,50⟩], retained := [⟨⟨2,51,20200101,120⟩,none,none⟩]}
  let x := caseOf [founder 0 100 40] [⟨0,3,71,1⟩]
  let registered := {x with
    priorShareSurrender := some ⟨9,3,0,false,[h]⟩
    surrenderIssuerNewShares := some [⟨0,3,20,1⟩]}
  let b ← (openBooks registered).toOption
  return (b.assets,b.stock)
#guard surrenderIssuerBooks == some ([(0,40)],[(0,210)])

private def swapExchange (kind : BarterKind) : Exchange :=
  let use : BarterUse := {relinquished := some true,replacement := some true}
  let terms : BarterFacts := {
    surrenderedLot := 1, receivedLot := 8, surrenderedKind := kind, receivedKind := kind
    transferor := use, corporation := use, unrelated := some true}
  caseOf [{id := 0,stockValue := 0,otherBoot := 100,lots := [asset 1 100 40],
           distributedAssets := some [⟨8,100,60⟩],propertyBarters := some [terms]},
          {id := 1,stockValue := 400,lots := [asset 2 400 120]}] [⟨1,0,80,1⟩]

private def swapBooks (k : BarterKind) := (openBooksExact (swapExchange k)).toOption.map fun (unit,b) =>
  (unit,b.assets,b.stock,b.taxableAssetResult)
#guard swapBooks .equipment == some (1,[(2,120),(1,100)],[(1,120)],40)
#guard swapBooks .usLand == some (1,[(2,120),(1,60)],[(1,120)],0)
#guard (swapBooks .unknown).isNone

-- A second swap sends V $20, while V owes $20 on the first swap.
-- The gain postings are determined before the source of V's cash is traced.
private def opposingCashSwaps : Exchange :=
  let x := swapExchange .equipment
  let use : BarterUse := {relinquished := some true, replacement := some true}
  let second : BarterFacts := {
    surrenderedLot := 3, receivedLot := 9, surrenderedKind := .equipment, receivedKind := .equipment
    transferor := use, corporation := use, unrelated := some true}
  let first := {x.parties[0]! with cash := 20, otherBoot := 80, distributedAssets := some [⟨8,80,60⟩]}
  let buyer : Transferor := {
    id := 3, stockValue := 0, otherBoot := 100,
    lots := [asset 3 80 50, {asset 4 20 20 with exposure := .money}],
    distributedAssets := some [⟨9,100,75⟩], propertyBarters := some [second]}
  {x with parties := [first,buyer,x.parties[1]!]}

#guard match form opposingCashSwaps with
  | .ok (.propertyBarters [a,b] [] (some (.qualified [_]))) =>
    a.cashToOwner == 20 && b.cashToCorporation == 20 &&
    a.corporation.recognized == some 20 && b.corporation.recognized == some 25
  | _ => false
#guard (openBooksExact opposingCashSwaps).toOption.isNone

private def cashPurchaseBooks :=
  let x := swapExchange .equipment
  let p := x.parties[0]!
  let sale : BarterFacts := {
    surrenderedLot := 1, receivedLot := 8,
    surrenderedKind := .usMoney, receivedKind := .equipment}
  let buyer := {p with lots := [{asset 1 100 100 with exposure := .money}], propertyBarters := some [sale]}
  (openBooksExact {x with parties := [buyer,x.parties[1]!]}).toOption.map fun (_,b) =>
    (b.assets,b.stock,b.taxableAssetResult)

#guard cashPurchaseBooks == some ([(2,120),(1,100)],[(1,120)],40)

private def fatherSonBooks (purpose : FounderTransferPurpose) :=
  (openBooks (fatherAndSon purpose)).toOption.map fun b => (b.assets,b.stock,b.taxableAssetResult)

#guard fatherSonBooks .gift == some ([(0,4000),(1,1500)],[(0,1000),(1,4500)],0)
#guard fatherSonBooks .compensation == some ([(0,4000),(1,1500)],[(0,1000),(1,7500)],0)
private def sellEmployerAfterAward (recipient : FounderServiceRecipient) (trace : Bool) : Option (Nat × Int) := do
  let b ← (openBooks (subsidiaryServiceAward recipient trace)).toOption
  let basis ← b.assets.lookup 0
  let after ← (sellAsset b 0 800).toOption
  return (basis,after.taxableAssetResult)

#guard sellEmployerAfterAward .issuer false == some (400,400)
#guard sellEmployerAfterAward directEmployer true == some (500,300)
#guard sellEmployerAfterAward directEmployer false == none

-- Two parent-owned lots of the same employer share class retain distinct
-- bases. The $100 contribution follows the 24 and 56 shares in those lots.
private def sellEmployerLotsAfterAward : Option (Nat × Nat × Int × Int) := do
  let x := subsidiaryServiceAward directEmployer true
  let [a,b] := x.parties | none
  let [award] := x.founderTransfers | none
  let a := {a with lots := [⟨0,.security 5 0,240,100,true,20200101⟩,
    ⟨7,.security 5 0,560,300,true,20210101⟩]}
  let f ← award.serviceFacts
  let f := {f with subsidiaryLots := some [⟨7,0,56,70⟩,⟨0,0,24,30⟩]}
  let books ← (openBooks {x with parties := [a,b], founderTransfers := [{award with serviceFacts := some f}]}).toOption
  let first ← (sellAsset books 0 240).toOption
  let both ← (sellAsset first 7 560).toOption
  return (← books.assets.lookup 0, ← books.assets.lookup 7, first.taxableAssetResult, both.taxableAssetResult)

#guard sellEmployerLotsAfterAward == some (130,370,110,300)

#guard (openBooks corporateFounderAward).toOption.map (·.stock) == some [(0,4000),(1,7500)]
private def awardWithPriorShares : Exchange :=
  {corporateFounderAward with
    holdings := [⟨0,0,30,1⟩,⟨1,0,80,1⟩],
    parties := corporateFounderAward.parties.map fun p => {p with
      issuedClasses := [⟨0,p.stockValue/100,p.stockValue⟩]},
    founderTransfers := corporateFounderAward.founderTransfers.map fun t => {t with
      serviceFacts := t.serviceFacts.map fun f => {f with assignments := [(.preexistingClass 0,800)]}}}

#guard (postings awardWithPriorShares).map (List.map (·.aggregateStockBasis)) == some [3200,7500]
#guard (openBooks awardWithPriorShares).toOption.isNone

private def priorRegisteredAward : Exchange :=
  let h : SurrenderHolder := {
    owner := 0, date := 20250401, protectInvestment := true
    surrendered := [⟨1,1,20200101,50⟩], retained := [⟨⟨2,10,20200101,120⟩,none,none⟩]}
  {awardWithPriorShares with
    priorShareSurrender := some ⟨9,0,0,false,[h]⟩
    surrenderIssuerNewShares := some [⟨0,0,80,1⟩,⟨1,0,20,1⟩]}

#guard ((openBooks priorRegisteredAward).toOption.map fun b => b.stock.lookup 0) == some (some 4170)
#guard fatherSonBooks .unresolved == none
#guard (openBooks (fatherAndSon .gift 12000)).toOption.isNone

#guard (openBooks (founderChain 30 12000)).toOption.isNone
#guard (openBooks (founderChain 60 12000)).toOption.map (·.stock) ==
  some [(0,3000),(1,1500),(2,6700)]

#guard (openBooksExact thirds).toOption.map (fun (unit,b) => (unit,b.stock,b.assets)) ==
  some (3,[(0,3)],[(0,3)])
#guard (openBooksExact (underwriting true false)).toOption.map (fun (_,b) => b.stock) ==
  some [(0,40),(1,22)]

#guard (openBooks (principalPlacement false)).toOption.map (·.stock) == some [(0,40),(1,31)]

def sold : Except String Books := do sellAsset (← openBooks x) 0 100
#guard (sold.toOption.map (·.taxableAssetResult)) == some 40
#guard (do sellAsset (← sold) 0 100).toOption.isNone
def returned : Except String ReturnLines := do federalReturn (← sold) {year := 2025, bookBeforeTax := 60}
#guard (returned.toOption.map
  (fun y => (y.beforeSpecial,y.taxableIncome,y.federalTax))) == some (100,100,21)
#guard (dividendCapacity 30 (-50), dividendCapacity (-30) 50) == (30,20)
def distributed : Except String (Books × Payout) := do distribute (← openBooks x) 0 0 (some (0,100)) 0 30 0
#guard (distributed.toOption.map
  (fun (b,p) => (b.taxableAssetResult,p))) == some (40,⟨30,40,30,100⟩)
#guard (stockDividendBasis 80 20 100 false).toOption == some (80,20)
#guard (stockDividendBasis 80 20 100 true).toOption.isNone
#guard sell306 10 45 20 == (20,15)
#guard relatedPurchaseDividend 60 20 30 15 == ⟨50,10,0,0⟩

def liq (p : Option ParentLiquidation) := do
  liquidate (← openBooks x) [⟨0,0,100,0,none⟩] p
#guard ((liq none).toOption.map (fun r => (r.corporateResult,r.shareholderResult,r.received))) ==
  some (40,[(0,60)],[(0,0,100)])
def parent : ParentLiquidation := ⟨0,100,100,100,100,true,true,true⟩
#guard ((liq (some parent)).toOption.map (fun r => (r.corporateResult,r.shareholderResult,r.received))) ==
  some (0,[(0,0)],[(0,0,60)])
#guard ((liq (some {parent with continuousFromPlan := false})).toOption.map (·.corporateResult)) == some 40
def parentSale : Except String Books := do
  let r ← liq (some parent)
  let b : Books := {assets := r.received.map Prod.snd, stock := [(0,40)]}
  sellAsset b 0 100
#guard parentSale.toOption.map (·.taxableAssetResult) == some 40

def rt (r : Reorganization) := (reorganizationType r (some true)).toOption
#guard rt (.merger true) == some "A"
#guard rt (.merger false) == none
#guard rt (.stockPurchase 0 [⟨0,0,80,1⟩,⟨1,0,20,1⟩] true) == some "B"
#guard rt (.stockPurchase 0 [⟨0,0,79,1⟩,⟨1,0,21,1⟩] true) == none
#guard rt (.assetPurchase true true 100 80 10 10) == some "C"
#guard rt (.assetPurchase true true 100 79 11 10) == none
#guard rt (.assetTransfer true true) == some "D"
#guard rt (.assetTransfer true false) == none
#guard rt (.recapitalization true true) == some "E"
#guard rt (.recapitalization false true) == none
#guard rt (.changeOfForm true true true) == some "F"
#guard rt (.changeOfForm true false true) == none
#guard rt (.insolvency true true) == some "G"
#guard rt (.insolvency false true) == none
#guard (reorganizeStock (.merger true) (some true) 40 80 20 true 10).toOption == some ⟨10,10,40⟩
def spin : Separation := ⟨0,[⟨0,0,100,1⟩],true,true,false,false,true,false⟩
#guard (spinOff spin 100 75 25).toOption == some (75,25)
#guard (spinOff {spin with device := true} 100 75 25).toOption.isNone
#guard (allocateAcquisition 120 [⟨0,1,10⟩,⟨1,5,70⟩,⟨2,7,30⟩]).toOption == some [(0,10),(1,70),(2,40)]
#guard (allocateAcquisition 60 [⟨0,5,80⟩,⟨1,5,40⟩]).toOption == some [(0,40),(1,20)]
#guard (ownershipChange [(0,5000,0)]).toOption == some false
#guard (ownershipChange [(0,5001,0)]).toOption == some true
#guard (annual382Limit 1000000 300 365 365 1000).toOption == some 31000
#guard (succeedLosses "B" {} {}).toOption.isNone
#guard ((succeedLosses "332" ⟨20,30,0⟩ ⟨10,15,0⟩).toOption.map (·.post2017Loss)) == some 45

def r (a : ReturnInputs) := (federalReturn default a).toOption
def base : ReturnInputs := {year := 2025, bookBeforeTax := 1000000}
#guard ((r base).map (·.federalTax)) == some 210000
#guard ((r {base with lossLots := [⟨2023,5000000⟩]}).map (·.federalTax)) == some 42000
#guard ((r {base with lossLots := [⟨2017,100000⟩,⟨2023,1000000⟩]}).map
  (fun l => (l.nolDeduction,l.federalTax,l.lossesRemaining))) == some (820000,37800,[⟨2023,280000⟩])
#guard ((r {base with bookBeforeTax := 10000, qualifiedDomesticDividends := 4000, dividendOwnershipPct := 25}).map (·.drd)) == some 2600
#guard ((r {base with bookBeforeTax := 100, interest := {current := 100, adjustedTaxableIncome := 200}}).map
  (fun a => (a.beforeSpecial,a.disallowedInterest))) == some (140,40)
#guard ((r {base with bookBeforeTax := 10000, afsi := some 20000}).map (fun a => (a.regularTax,a.camt))) ==
  some (2100,900)
#guard (depreciation2025 1000 20250119 2025 true false).toOption == some 520
#guard (depreciation2025 1000 20250120 2025 true false).toOption == some 1000
#guard (depreciation2025 1000 20250231 2025 true false).toOption.isNone
#guard (camtApplicable false [1000000000,1000000000,1000000000] none).toOption == some false
#guard (camtApplicable false [1000000000,1000000000,1000000001]
  (some [100000000,100000000,100000000])).toOption == some true

#guard (affiliated 0 [0,1,2] [⟨0,1,8000,8000⟩,⟨1,2,8000,8000⟩]).toOption == some [2,1,0]
#guard (affiliated 0 [0,1] [⟨0,1,8000,7999⟩]).toOption == some [0]
#guard (matchInventory [0,1] ⟨0,1,40,70⟩ none).toOption == some (0,0)
#guard (matchInventory [0,1] ⟨0,1,40,70⟩ (some 100)).toOption == some (30,30)
#guard adjustedSubsidiaryBasis 50 40 0 0 100 == -10
#guard (outboundGain .ordinaryBusinessProperty 100 40).toOption == some 60
#guard (outboundGain .intangible 100 40).toOption.isNone
#guard (withholding .interest 1000 true false true).toOption == some 0
#guard (withholding .royalty 1000 true false false (some 1000)).toOption == some 100
#guard (withholding .services 1000 false false false).toOption == some 0
#guard (cfcInclusions 2025 [⟨100,200,8⟩,⟨-20,0,12⟩] 2).toOption == some (20,62)
#guard (cfcInclusions 2026 [⟨100,200,8⟩] 2).toOption.isNone
#guard (foreignTaxCredit 10000 2100 [⟨1,2000,900⟩,⟨2,2000,30⟩]).toOption == some 450

private def trace (es : List Relation) (i : Nat) :=
  ((constructiveShares [(0,⟨0,0,100,1⟩)] es i).toOption.map fun hs => (hs.map (·.shares)).sum)
#guard trace [⟨0,1,.family⟩,⟨1,2,.family⟩] 2 == some 0
#guard trace [⟨0,1,.option 0⟩,⟨1,2,.family⟩] 2 == some 100
#guard trace [⟨0,1,.toPartnership⟩,⟨1,2,.fromPartnership 5000⟩] 2 == some 0
#guard trace [⟨0,1,.fromCorporation 5000⟩] 1 == some 50
#guard trace [⟨0,1,.fromCorporation 4900⟩] 1 == some 0

#guard (deemedAcquisition 8000 8000 true true true true 100 [⟨0,5,70⟩,⟨1,7,30⟩]).toOption ==
  some [(0,70),(1,30)]
#guard (deemedAcquisition 7999 8000 true true true true 100 []).toOption.isNone
#guard credit383 900 1000 1500 == 210
#guard usableLoss384 1000 400 900 false == 600
#guard usableLoss384 1000 400 900 true == 900
#guard (classifyInstrument (some .disputed)).toOption.isNone

def mergerThenSale : Except String (Nat × Nat × Int) := do
  let target ← openBooks x
  let m ← assetReorganization (.merger true) (some true) target 0 100 0 80 20 false 0
  let buyer ← sellAsset m.buyerBooks 0 100
  return (m.targetRecognized,m.shareholder.replacementBasis,buyer.taxableAssetResult)
#guard mergerThenSale.toOption == some (0,40,40)

#guard ((inventoryGroupReturn 0 [0,1] [⟨0,1,10000,10000⟩] [(0,50),(1,50)]
  ⟨0,1,40,70⟩ (some 100) {year := 2025, bookBeforeTax := 0}).toOption.map (·.taxableIncome)) == some 160
#guard (transferPricing 60 (some 90) true).toOption == some (30,-30)
#guard ((cfcReturn {year := 2025, bookBeforeTax := 1000} [⟨1000,0,0⟩] 0 [⟨1,500,80⟩]).toOption.map
  (fun l => (l.taxableIncome,l.regularTax,l.federalTax))) == some (1500,315,235)

-- Reg. §1.316-2(c), four quarterly payments from 30,000 current and 12,000 accumulated E&P.
#guard ((cashDistributionYear {assets := [], stock := [(0,90000)]}
  ([20250331,20250630,20250930,20251231].map fun date => ⟨date,0,15000,none⟩) 30000 12000).toOption.map
  (fun (_,rows) => rows.map (·.dividend))) == some [15000,12000,7500,7500]

#guard ((r {base with qualifiedDomesticDividends := 4000, dividendOwnershipPct := 80, affiliatedDividend := some true}).map (·.drd)) == some 4000
#guard ((r {base with qualifiedDomesticDividends := 4000, dividendOwnershipPct := 80, affiliatedDividend := some false}).map (·.drd)) == some 2600

-- Opening corporate books must neither retain the issuer's extinguished debt
-- nor lose the separate tax basis of the shares paid for earned interest.
private def retiredIssuerBond (discount : Option BondMarketDiscount) (recap : Bool := true)
    (firstAccrual : Nat := 20250101) : Exchange := {
  date := 20250630
  parties := [{id := 0, lots := [⟨0,.operating 0,100,40,true,20200101⟩], stockValue := 100},
    {id := 1, lots := [], stockValue := 0, accruedInterest := 100,
     issuerDebtFacts := some {interestPreviouslyIncluded := some 15, datedSecurity := some {
       instrument := 7, issuer := 9, purchasedOn := 20250101, holdingPeriodStart := 20250102,
       openingBasis := 700, principal := .surrendered 800 1000 recap, marketDiscount := discount,
       accruals := [⟨firstAccrual,40⟩,⟨20250601,60⟩]}}}]
  holdings := [⟨0,0,70,1⟩,⟨1,0,30,1⟩]}
#guard match openBooksExact (retiredIssuerBond (some (.excluded "Original issue acquisition"))) with
  | .ok (1,b) => b.assets == [(0,40)] && b.stock == [(0,40),(1,760)]
  | _ => false

-- The §351 surrender recognizes $30 of market discount. Stock basis includes
-- $700 carried over, $30 recognized on principal and $100 of coupon shares.
#guard match openBooksExact (retiredIssuerBond
    (some (.marketDiscount "Accrual ledger" 20250630 (some 36) (some 6))) false 20250102) with
  | .ok (1,b) => b.assets == [(0,40)] && b.stock == [(0,40),(1,830)]
  | _ => false
#guard (openBooksExact (retiredIssuerBond none false 20250102)).toOption.isNone

end Legal.USTax.Corporate.LifecycleTests
