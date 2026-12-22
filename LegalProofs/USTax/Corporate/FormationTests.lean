import LegalProofs.USTax.Corporate.FormationSpec
import LegalProofs.USTax.Corporate.FormationReporting

namespace Legal.USTax.Corporate.FormationTests
-- A concentrated portfolio cannot rescue an independently failing control group.
private def priceControlCase (shares : Nat) : AwardPriceExchange :=
  {propertyShares := 10, independentClosingAfterFounderIssuance := true,
    domesticOperatingIssuer := true, noBindingStockDisposition := true,
    postAwardTaxHoldings := some [⟨1,0,shares,1⟩,⟨0,0,100-shares,1⟩]}
#guard (priceControlCase 79).controlAndPortfolio 1 1000 ⟨20250630,100,0⟩ == some false
#guard (priceControlCase 80).controlAndPortfolio 1 1000 ⟨20250630,100,0⟩ == none
#guard (priceControlCase 80).controlAndPortfolio 1 1000 ⟨20250630,250,0⟩ == some true
#guard ({priceControlCase 80 with diversifiesInterests := some false}).controlAndPortfolio 1 1000 ⟨20250630,100,0⟩ == some true
#guard ({priceControlCase 79 with diversifiesInterests := some false}).controlAndPortfolio 1 1000 ⟨20250630,100,0⟩ == some false

def asset (i value basis : Nat) : Lot := ⟨i,.operating i,value,basis,true,20200101⟩
def founder (i value basis : Nat) : Transferor :=
  { id := i, lots := [asset i value basis], stockValue := value }
def caseOf (ps : List Transferor) (hs : List Holding := [⟨0,0,100,1⟩]) : Exchange :=
  {date := 20250630, parties := ps, holdings := hs}

def postings (x : Exchange) : Option (List Settlement) := do
  let .qualified entries ← (form x).toOption | none
  return entries

def listedReporting (pct : Nat) : Option Bool := significantOwner 0
  [⟨0,0,pct,1⟩,⟨1,0,100-pct,1⟩] [⟨0,1,.registeredExchange⟩]
#guard listedReporting 5 == some true
#guard listedReporting 4 == some false
#guard significantOwner 0 [⟨0,0,1,0⟩,⟨1,1,99,1⟩]
  [⟨0,1,.neither⟩,⟨1,1,.registeredExchange⟩] == some true

def historicalStatement : Option Statement351 := do
  let x := caseOf [founder 0 100 40, founder 1 90 120] [⟨0,0,80,1⟩,⟨1,0,20,1⟩]
  let taxpayer (n : Nat) : ReportTaxpayer := ⟨toString n,none,some n,none⟩
  let facts : ReportingFacts := {
    toIssueStatementFacts := ⟨taxpayer 2,[⟨0,taxpayer 0,none⟩,⟨1,taxpayer 1,none⟩],
      [⟨0,1,.neither⟩],[],[],true⟩}
  let result ← (assessFormation x).toOption
  (← (formationFiling x result facts).toOption).corporationStatement
#guard historicalStatement.any (fun s => s.property.isNone && s.grandfatheredProperty == some ⟨190,160⟩)

-- Exercise the already-scaled filing entry independently of the successor
-- engine, whose admission rules currently exclude debt in either exchange.
private def ordinaryLiabilityFilingScale (snapshotFactor : Nat) : Option Filing351 := do
  let borrower (k : Nat) := {founder 0 (80*k) 0 with
    debt := 20*k, lots := [asset 7 (40*k) (25*k),asset 8 (60*k) (48*k)]}
  let x (k : Nat) := caseOf [borrower k,founder 1 (80*k) (30*k)] [⟨0,0,80,1⟩,⟨1,0,20,1⟩]
  let taxpayer (n : Nat) : ReportTaxpayer := ⟨toString n,none,some n,none⟩
  let facts : ReportingFacts := {toIssueStatementFacts :=
    ⟨taxpayer 2,[⟨0,taxpayer 0,none⟩,⟨1,taxpayer 1,none⟩],[⟨0,1,.neither⟩],[],[],false⟩}
  let result ← (assessFormation (x 3)).toOption
  (formationFiling (x snapshotFactor) result facts 3 1).toOption

#guard (ordinaryLiabilityFilingScale 3).any (fun f =>
  f.actualReview.isNone && f.transferorStatements.any (fun s =>
    s.subject.name == "0" && s.property.any (fun p => p.other == ⟨300,219⟩)))
#guard (ordinaryLiabilityFilingScale 1).any (fun f =>
  f.actualReview.isSome && f.transferorStatements.map (·.subject.name) == ["1"])

/-- Exercise the filing comparison with reordered statements and with one
reportable transfer absent in the other assessed view. -/
private def conditionalAttachments (sameContents : Bool) (allExempt := false) : Option Filing351 := do
  let x := caseOf [founder 0 96 40, founder 1 4 3] [⟨0,0,96,1⟩,⟨1,0,4,1⟩]
  let [first,second] ← postings x | none
  let branch := if sameContents then [second,first] else [first]
  let views := FormationResult.noncorporatePoolAlternatives ⟨2,100,0,0⟩
    (.qualified [first,second]) (.qualified branch)
  let facts : ReportingFacts := {toIssueStatementFacts := {
    acquirer := {
      name := "Issuer"
      ownReturn := some 7
      cfcShareholderReturns := some (if allExempt then [8] else [8,10])}
    transferors := [⟨0,{name := "Owner A", ownReturn := some 7, cfcShareholderReturns := some [8,9]},none⟩,
      ⟨1,{name := "Owner B", ownReturn := some 11},none⟩]
    classes := [⟨0,1,if allExempt then .registeredExchange else .neither⟩]
    rulings := []
    completeAttachmentsOn := [8,7]
    grandfatheredAgreement := false}}
  (formationFiling x views facts).toOption

#guard (conditionalAttachments true).any (fun r => r.transferorStatements.length == 2 &&
  r.corporationExceptionReturns == [8,7] && r.actualReview.isNone &&
  r.corporationStatement.any (fun c => c.attachToReturns == [10]))
#guard (conditionalAttachments false).any (fun r =>
  r.transferorStatements.map (fun s => s.subject.name) == ["Owner A"] &&
  r.corporationExceptionReturns.isEmpty && r.corporationStatement.isNone &&
  r.actualReview.any (fun issue => issue.code == "compoundReporting"))
#guard (conditionalAttachments true true).any (fun r =>
  r.transferorStatements.map (fun s => s.subject.name) == ["Owner A"] &&
  r.corporationExceptionReturns == [8,7] && r.corporationStatement.isNone && r.actualReview.isNone)
#guard (conditionalAttachments false true).any (fun r =>
  r.transferorStatements.map (fun s => s.subject.name) == ["Owner A"] &&
  r.corporationExceptionReturns.isEmpty && r.corporationStatement.isNone &&
  r.actualReview.any (fun issue => issue.code == "compoundReporting"))

def blocks (x : Exchange) : Option (List (Nat × Int × Nat)) := do
  let ps ← postings x
  return (ps.flatMap (·.lots)).map fun r => (r.recognized, r.stockBasis, r.corporateBasis)

-- Reg. §1.351-1(a)(2) examples 1–3: two contributors, 78%, mixed property/services and 80%.
#guard (postings (caseOf [founder 0 25000 10000, founder 1 75000 30000]
  [⟨0,0,25,1⟩,⟨1,0,75,1⟩])).isSome
#guard (postings (caseOf [founder 0 200000 50000] [⟨0,0,78,1⟩,⟨1,0,22,1⟩])).isNone
def servicesExample := caseOf [{founder 0 18000 10000 with services := 2000}]
  [⟨0,0,400,1⟩,⟨1,0,100,1⟩]
#guard (postings servicesExample).map (·.map (·.serviceIncome)) == some [2000]
#guard blocks servicesExample == some [(0,10000,10000)]
#guard (postings (caseOf [founder 0 100 40] [⟨0,0,79,1⟩,⟨1,0,21,1⟩])).isNone
#guard (postings (caseOf [founder 0 100 40]
  [⟨0,0,80,2⟩,⟨1,0,20,2⟩,⟨0,1,79,0⟩,⟨1,1,21,0⟩])).isNone
#guard (postings (caseOf [founder 0 100 40]
  [⟨0,0,80,2⟩,⟨1,0,20,2⟩,⟨0,1,80,0⟩,⟨1,1,20,0⟩])).isSome
#guard (postings (caseOf [founder 0 100 40, {id := 1, lots := [], stockValue := 0, services := 30}]
  [⟨0,0,75,1⟩,⟨1,0,25,1⟩])).isNone
def boot := { founder 0 100 40 with stockValue := 80, cash := 20 }
#guard blocks (caseOf [boot]) == some [(20,40,60)]
#guard blocks (caseOf [{boot with lots := [asset 0 100 120]}]) == some [(0,100,100)]
#guard blocks (caseOf [{boot with lots := [asset 0 100 120], reduceStock := true}]) == some [(0,80,120)]
#guard blocks (caseOf [{boot with cash := 0, nonqualifiedPreferred := 20}]) == some [(20,40,60)]
#guard blocks (caseOf [{boot with cash := 0, debt := 20}]) == some [(0,20,40)]
#guard blocks (caseOf [{boot with cash := 0, stockValue := 50, debt := 50}]) == some [(10,0,50)]
#guard blocks (caseOf [{boot with cash := 0, debt := 20, avoidance := true}]) == some [(20,40,60)]
#guard blocks (caseOf [{boot with cash := 0, deductibleDebt := 20}]) == some [(0,40,40)]
#guard blocks (caseOf [{boot with lots := [asset 1 100 40, asset 2 100 120], cash := 40, stockValue := 160}])
  == some [(20,40,60),(0,100,120)]
#guard ((postings (caseOf [{boot with cash := 0, otherBoot := 20, bootBasisToCorporation := some 7}])).map
  (·.map (·.corporateBootGain))) == some [some 13]

-- §351(f) applies §311 to each item of property given by the corporation.
def twoBootAssets := {boot with
  cash := 0, otherBoot := 20, distributedAssets := some [⟨10,12,4⟩,⟨11,8,18⟩]}
#guard ((postings (caseOf [twoBootAssets])).map (·.map (·.corporateBootGain))) == some [some 8]
#guard (match form (caseOf [twoBootAssets] [⟨0,0,79,1⟩,⟨1,0,21,1⟩]) with
  | .ok (.taxable _ [p]) => p.corporateBootRealized == some (-2) &&
      p.distributedAssetPostings.map (·.corporateRealized) == [8,-10]
  | _ => false)

def stock (owner issuer issue value : Nat) : Position := ⟨owner,.security issuer issue,value⟩
def testInvestment (ps : List Position) (f : InvestmentFacts := {}) :=
  (investmentCompany ps ps f).toOption
def identical := [stock 0 0 0 100, stock 1 0 0 100]
def different := [stock 0 0 0 100, stock 1 1 0 100]
#guard testInvestment identical == some false
#guard testInvestment identical.reverse == some false
#guard testInvestment different == some true
#guard testInvestment different.reverse == some true
#guard testInvestment identical {laterDiversification := true} == some true
-- Reg. §1.351-1(c)(7) Example 1: the insignificant contributor is a collective finding.
#guard testInvestment [stock 0 0 0 10000, stock 1 0 0 10000, stock 2 1 0 200]
  {insignificant := [2]} == some false
-- Example 2: fifty small positions collectively equal the large position.
#guard testInvestment (stock 0 0 0 10000 :: (List.range 50).map (fun i => stock (i+1) (i+1) 0 200)) == some true
def portfolios := (List.range 10).flatMap fun i => [stock 0 i 0 10, stock 1 (10+i) 0 10]
#guard testInvestment portfolios == some false
#guard testInvestment [stock 0 0 0 80, ⟨1,.operating 1,20⟩] == some false

-- Reg. §1.357-1(b): FMV 15,000, basis 10,000, cash 3,000, debt 4,000.
#guard blocks (caseOf [{founder 0 15000 10000 with stockValue := 8000, cash := 3000, debt := 4000}])
  == some [(3000,6000,13000)]
-- §357(c) tests liabilities per person across the exchange; two equally valued/costed lots.
#guard blocks (caseOf [{boot with lots := [asset 1 100 20,asset 2 100 20], cash := 0, debt := 60,
                                  stockValue := 140}]) == some [(10,0,30),(10,0,30)]
#guard ((postings (caseOf [{boot with issuedClasses := [⟨0,60,60⟩,⟨1,20,20⟩]}]
  [⟨0,0,60,1⟩,⟨0,1,20,0⟩])).map (·.map (·.stockClasses))) == some [[(0,60,30),(1,20,10)]]
#guard nonqualifiedPreferred true true false false [⟨true,false,true,false,false,false⟩]
#guard !(nonqualifiedPreferred true true false false [⟨true,false,false,false,false,false⟩])
#guard !(nonqualifiedPreferred true true false false [⟨true,false,true,false,true,false⟩])
#guard nonqualifiedPreferred true true true false []

private def judgment (x : Exchange) := match form x with
  | .ok (.qualified _) => "qualified"
  | .ok (.qualifiedGainPending ..) => "qualifiedGainPending"
  | .ok (.contingentRightValueRange ..) => "contingentRightValueRange"
  | .ok (.noncorporatePoolAlternatives ..) => "noncorporatePoolAlternatives"
  | .ok (.pendingOrdinary355Control ..) => "pendingOrdinary355Control"
  | .ok (.pendingCourtGControlGroup ..) => "pendingCourtGControlGroup"
  | .ok (.successiveIssue ..) => "successiveIssue"
  | .ok (.separateContractClosings ..) => "separateContractClosings"
  | .ok (.awardAndPropertyIssue ..) => "awardAndPropertyIssue"
  | .ok (.pendingIndependentAward ..) => "pendingIndependentAward"
  | .ok (.pendingFounderGift ..) | .ok (.pendingFounderGiftPools ..) => "pendingFounderGift"
  | .ok (.stockConduitRedemption ..) => "stockConduitRedemption"
  | .ok (.pendingPurchasedArrears ..) => "pendingPurchasedArrears"
  | .ok (.pendingPurchasedClaims ..) => "pendingPurchasedClaims"
  | .ok (.pendingMarketDiscount ..) => "pendingMarketDiscount"
  | .ok (.pendingJointNoteCompanionCost ..) => "pendingJointNoteCompanionCost"
  | .ok (.pendingPurchaseDateControl ..) => "pendingPurchaseDateControl"
  | .ok (.pendingJointNotePrice ..) => "pendingJointNotePrice"
  | .ok (.forwardTriangular ..) => "forwardTriangular"
  | .ok (.reverseTriangular ..) => "reverseTriangular"
  | .ok (.typeBReorganization ..) => "typeBReorganization"
  | .ok (.typeERecapitalization ..) => "typeERecapitalization"
  | .ok (.typeFReorganization ..) => "typeFReorganization"
  | .ok (.triangularTypeC ..) => "triangularTypeC"
  | .ok (.separateForeignAsset ..) => "separateForeignAsset"
  | .ok (.shareSurrender ..) => "shareSurrender"
  | .ok (.abandonedProperty ..) => "abandonedProperty"
  | .ok (.operatingAssetPurchase ..) => "operatingAssetPurchase"
  | .ok (.stocklessOperatingTransfer ..) => "stocklessOperatingTransfer"
  | .ok (.stocklessReferral ..) => "pendingStocklessDisposition"
  | .ok (.propertyBarters ..) => "propertyBarters"
  | .ok (.inKindRedemption ..) => "inKindRedemption"
  | .ok (.fixedSeniorAddition ..) => "fixedSeniorContribution"
  | .ok (.soleOwnerAddition ..) => "soleOwner"
  | .ok (.stockSaleSeries _) => "stockSaleSeries"
  | .ok (.cashDebtInstrumentPurchase ..) => "cashDebtInstrumentPurchase"
  | .ok (.cashNoncorporateInterestPurchase ..) => "cashNoncorporateInterestPurchase"
  | .ok (.mixed _ _) => "mixed"
  | .ok (.bindingOldShareDisposition ..) => "bindingOldShareDisposition"
  | .ok (.stockPurchaseWithFormation ..) => "combined"
  | .ok (.principalUnderwriting ..) => "principal"
  | .ok (.courtPlan ..) | .ok (.courtAttributeReductions ..) => "courtPlan"
  | .ok (.directReorganization ..) => "merger"
  | .ok (.taxableAcquisitiveLiquidation _) => "taxableAcquisitiveLiquidation"
  | .ok (.foreignBranchTransfer ..) => "foreignBranch"
  | .ok (.undeterminedLeg _) | .ok (.cashSalesPendingFormation ..) => "review"
  | .ok (.relatedRedemption _) => "relatedRedemption"
  | .ok (.pendingZeroControlViews ..) | .ok (.pendingFounderFormation ..) | .ok (.pendingZeroOwners ..) | .ok (.pendingOutboundBasis ..) => "pending"
  | .ok (.qualifiedPending ..) | .ok (.pendingDebtAllocation ..) | .ok (.pendingNoteSources ..) | .ok (.pendingRedemptionBasis ..) | .ok (.pendingJointRedemption ..) => "pending"
  | .ok (.taxable _ _) => "taxable"
  | .ok (.otherTreatment _) => "other"
  | .error _ => "review"

/-- The same owner sells parcel 1 at full price and takes shares for parcel 0. -/
def separatelyBoughtParcel (owned cash : Nat) : Exchange :=
  let p := {founder 0 80 40 with
    lots := [asset 0 80 40,asset 1 100 30],cash,debt := 100-cash,
    operatingPurchaseDebt := some {recourseAssumed := 100-cash,nonrecourseSubjectTo := 0,purchasedLots := some [1]}}
  caseOf [p] ([⟨0,0,owned,1⟩,⟨1,0,100-owned,1⟩].filter (fun h : Holding => h.shares > 0))

def separateParcelResults (owned cash : Nat) : Option (List (Nat × Int × Nat)) := do
  let .operatingAssetPurchase [sale] issue ← (assessFormation (separatelyBoughtParcel owned cash)).toOption | none
  let other ← match issue with
    | .qualified [row] => some (row.lots.map fun r => (r.lot,(r.recognized : Int),r.corporateBasis))
    | .taxable _ [row] => some row.assetResults
    | _ => none
  return sale.assetResults ++ other

#guard separateParcelResults 80 20 == some [(1,70,100),(0,0,40)]
#guard separateParcelResults 79 0 == some [(1,70,100),(0,40,80)]

/-- AM 2020-005, Situation 2, illustrated using $99 of contributed value.
The former block and the portion attributable to the new property keep distinct dates. -/
def soleOwnerProperty : Exchange := {
  date := 20250801
  parties := [{id := 0, stockValue := 0, lots := [⟨7,.operating 7,99,30,true,20250301⟩]}]
  holdings := [⟨0,0,10,1⟩]
  soleOwnerContribution := some ⟨0,0,true,some [⟨3,10,1,1,20250101⟩],none,none,none⟩}

def soleOwnerTracedDebt : Option (List Nat) := do
  let debtor : Transferor := {
    id := 0,stockValue := 0,debt := 40,
    lots := [asset 7 90 40,asset 8 30 5],debtAllocation := [(7,35),(8,5)]}
  let x := {soleOwnerProperty with
    parties := [debtor],soleOwnerContribution := soleOwnerProperty.soleOwnerContribution.map fun f =>
      {f with equityByLot := some [(7,55),(8,25)]}}
  let .soleOwnerAddition _ (some [b]) ← (assessFormation x).toOption | none
  return b.addedPeriods.map (·.value)

#guard soleOwnerTracedDebt == some [55,25]

#guard match assessFormation soleOwnerProperty with
  | .ok (.soleOwnerAddition q (some [b])) => q.lots.map (·.recognized) == [0] &&
    q.lots.map (·.corporateBasis) == [30] && b.finalBasis == 31 && b.prior.shares == 10 &&
    b.prior.acquired == 20250101 && b.addedPeriods == [⟨7,99,20250301⟩]
  | _ => false

def existingPool (issuer : Nat) (finding : Option Bool := none) : Exchange :=
  {caseOf [{founder 0 400 140 with lots := [{asset 0 400 140 with exposure := .security 4 0}]}]
    [⟨0,0,80,1⟩,⟨1,0,20,1⟩] with
    existingAssets := [stock 1 issuer 0 100]
    investment := {existingPoolDiversifies := finding}}
#guard judgment (existingPool 4) == "qualified"
#guard (match assessFormation (existingPool 5) with | .error r => r.code | _ => "") == "poolExposureChange"
#guard blocks (existingPool 5 (some false)) == some [(0,140,140)]
#guard ((form (existingPool 5 (some true))).toOption.map (fun
  | .taxable _ ps => ps.flatMap (·.assetResults) | _ => [])) == some [(0,260,400)]
#guard judgment {(existingPool 4) with investment := {laterDiversification := true}} == "taxable"
#guard judgment (existingPool 4 (some true)) == "review"
#guard (assessExistingPool portfolios (portfolios ++ [stock 42 42 0 100]) {}).toOption == some false

-- A binding taxable sale that leaves the property transferor below 80%.
#guard judgment {caseOf [founder 0 100 40] [⟨0,0,60,1⟩,⟨1,0,40,1⟩] with
    integration := .bindingSale, agreementDate := some 20250601} == "taxable"
#guard judgment {caseOf [founder 0 100 40] with integration := .unresolved} == "review"
-- Rev. Rul. 2003-51: W to Z, W and X to Y together, then Y to Z. All four
-- contributions qualify under the ruling's established integration finding.
def ruling (x : Exchange) : Exchange :=
  {x with integration := .qualifiedSuccessive, agreementDate := some 20250501}
#guard judgment (ruling (caseOf [founder 0 40 25])) == "qualified"
def secondAndThird : Exchange := {
  (caseOf [{founder 0 40 25 with lots := [⟨0,.security 2 0,40,25,true,20250501⟩]},
           {founder 1 30 30 with lots := [⟨1,.money,30,30,false,20250630⟩]}]
          [⟨0,0,40,1⟩,⟨1,0,60,1⟩]) with
  existingAssets := [⟨1,.operating 5,30⟩]
  postLookThrough := some [⟨0,.operating 4,40⟩,⟨1,.operating 5,30⟩,⟨1,.money,30⟩] }
#guard judgment (ruling secondAndThird) == "qualified"
#guard judgment (ruling (caseOf [{founder 0 60 50 with
  lots := [asset 0 30 20,⟨1,.money,30,30,false,20250630⟩]}])) == "qualified"

-- §351(c)(1) corporate transferor distributed all newly issued stock to its shareholder.
#guard judgment {caseOf [founder 0 100 40] [⟨1,0,100,1⟩] with
  distributions := [⟨0,1,0,100,none⟩]} == "qualified"
#guard judgment {caseOf [founder 0 100 40] with bankruptcyStockForDebt := true} == "review"
#guard judgment {caseOf [founder 0 100 40] with foreignParty := true} == "review"
#guard judgment {caseOf [founder 0 100 40] with date := 20250230} == "review"

#guard judgment {caseOf [founder 0 100 40] with bankruptcyStockForDebt := true, bankruptcyStockUsed := some 100} == "review"
#guard judgment {caseOf [founder 0 100 40] with bankruptcyStockForDebt := true, bankruptcyStockUsed := some 0} == "qualified"
#guard blocks (caseOf [{founder 0 100 100 with stockValue := 80, deductibleDebt := 20, transferredBusinessException := some false}]) == some [(0,80,100)]
#guard ((form (caseOf [founder 0 200000 50000] [⟨0,0,78,1⟩,⟨1,0,22,1⟩])).toOption.map
  (fun | .taxable _ ps => ps.flatMap (·.assetResults) | _ => [])) == some [(0,150000,200000)]

-- Multiasset §362(e)(2) election preserves inside bases, with a shareholder-level FMV cap.
def netLossElection := caseOf [{boot with lots := [asset 0 100 160,asset 1 100 80], stockValue := 200, cash := 0, reduceStock := true}]
#guard (postings netLossElection).map (·.map (·.aggregateStockBasis)) == some [200]
#guard (postings netLossElection).map (fun ps => (ps.flatMap (·.lots)).map (·.corporateBasis)) == some [160,80]
-- A supported heterogeneous debt allocation, matched to each transferred lot.
#guard blocks (caseOf [{boot with lots := [asset 0 100 80,asset 1 100 40], stockValue := 170, cash := 0,
                                  debt := 30, debtAllocation := [(0,20),(1,10)]}]) == some [(0,60,80),(0,30,40)]

#guard judgment (caseOf [{founder 0 100 40 with stockValue := 0, nonqualifiedPreferred := 100}]) == "taxable"
#guard testInvestment different {insignificant := [0,1]} == none

-- Reg. §1.351-1(b)(2), Example 1. The regulation gives FMVs and shares.
-- These illustrative tax bases let the tests distinguish a gift from payment for services.
def fatherAndSon (purpose : FounderTransferPurpose) (fatherBasis : Nat := 4000) : Exchange :=
  {caseOf [{founder 0 8000 fatherBasis with stockValue := 2000},
           {founder 1 2000 1500 with stockValue := 8000}] [⟨0,0,20,1⟩, ⟨1,0,80,1⟩] with
   founderTransfers := [{payer := 0, recipient := 1, shares := 60, purpose := purpose}]}

def corporateFounderAward : Exchange :=
  {fatherAndSon .compensation with founderTransfers := [{
    payer := 0, recipient := 1, shares := 60, purpose := .compensation,
    serviceFacts := some {serviceRecipient := .issuer, expense := some .ordinaryCurrent}}]}

def corporateFounderAmounts : Option (Int × Nat × Option Nat × Nat × Nat) := do
  let [father, son] ← postings corporateFounderAward | none
  let [payment] := father.outgoingFounderTransfers | none
  let [service] := father.founderServices | none
  return (payment.payerRealizedGain, father.aggregateStockBasis, service.issuerDeduction,
    son.founderCompensationIncome, son.aggregateStockBasis)

theorem corporateFounderAward_amounts :
    corporateFounderAmounts = some (0,4000,some 6000,6000,7500) := by decide +kernel

def restrictedFounder (elect : Bool) : Exchange :=
  {corporateFounderAward with founderTransfers := corporateFounderAward.founderTransfers.map fun t =>
    {t with serviceFacts := t.serviceFacts.map fun f => {f with restrictedIssuerAward := some {
      validElection := elect, firstEvent := some (.vest 20260630 9000),
      providerYearEndMonth := some 12, issuerYearEndMonth := some 12}}}}

def restrictedFounderAmounts (elect : Bool) : Option (Nat × Nat × Option Nat × Option Nat × Option Nat) := do
  let [father, son] ← postings (restrictedFounder elect) | none
  let [service] := father.founderServices | none
  let award ← service.restrictedAward
  return (father.aggregateStockBasis, son.aggregateStockBasis, service.issuerDeduction,
    award.eventIssuerDeduction, award.issuerDeductionTaxYearEnd)

#guard restrictedFounderAmounts true == some (4000,7500,some 6000,some 0,some 202512)
#guard restrictedFounderAmounts false == some (4000,1500,some 0,some 9000,some 202612)
#guard (founderIssueHoldings (restrictedFounder false)).toOption == some [⟨0,0,80,1⟩,⟨1,0,20,1⟩]

def paidFounderCash (paid : Nat) : Option (Nat × Nat × Nat × Option Nat) := do
  let full : Fraction304 := ⟨1,1⟩
  let facts : PayerCashFacts := {
    availableEP := some paid
    ownership := some ⟨full,full,full,full,true,false,some false⟩ }
  let x := restrictedFounder true
  let ts := x.founderTransfers.map fun t => {t with serviceFacts := t.serviceFacts.map fun f => {f with
    restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
      amountPaidToPayingFounder := paid, payerCashFacts := if paid == 0 then none else some facts}}}
  let [father,son] ← postings {x with founderTransfers := ts} | none
  let [svc] := father.founderServices | none
  let award ← svc.restrictedAward
  return (father.aggregateStockBasis,son.aggregateStockBasis,son.founderCompensationIncome,award.payerCash.bind (·.dividend))

#guard paidFounderCash 0 == some (4000,7500,6000,none)
#guard paidFounderCash 1000 == some (4000,7500,5000,some 1000)

/-- The same $1,000 price may include cash and an at-cost or separately
taxable investment asset. The corporation distributes the entire price once. -/
def founderPriceInKind (cash value basis : Nat) : Option (Nat × Nat × Nat × Int × Nat) := do
  let full : Fraction304 := ⟨1,1⟩
  let x := restrictedFounder true
  let facts : PayerCashFacts := {
    availableEP := some (cash+value)
    ownership := some ⟨full,full,full,full,true,false,some false⟩}
  let ts := x.founderTransfers.map fun t => {t with serviceFacts := t.serviceFacts.map fun f => {f with
    restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
      amountPaidToPayingFounder := cash, payerCashFacts := some facts
      priceProperties := [⟨17,value,basis,some true,none,none,none⟩]}}}
  let [father,son] ← postings {x with founderTransfers := ts} | none
  let [svc] := father.founderServices | none
  let award ← svc.restrictedAward
  let [item] := award.priceProperties | none
  let dividend ← award.payerDistribution.bind (·.dividend)
  return (son.founderCompensationIncome,son.aggregateStockBasis,dividend,item.employeeRealization,item.founderReceiptBasis)

#guard founderPriceInKind 0 1000 1000 == some (5000,7500,1000,0,1000)
#guard founderPriceInKind 250 750 200 == some (5000,7500,1000,550,750)

theorem founderPriceInKind_taxable_appreciation :
    founderPriceInKind 250 750 200 = some (5000,7500,1000,550,750) := by decide +kernel

def undocumentedFounderPrice (route : Option Bool) : Exchange :=
  let x := restrictedFounder true
  {x with founderTransfers := x.founderTransfers.map fun t =>
    {t with serviceFacts := t.serviceFacts.map fun f => {f with
      restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
        priceProperties := [⟨17,1000,300,route,none,none,none⟩]}}}}

def undocumentedPriceReview (route : Option Bool) : Option (Nat × String) := do
  let .pendingIndependentAward _ _ _ asset why _ _ ← (assessFormation (undocumentedFounderPrice route)).toOption | none
  return (asset,why.code)

theorem founderPrice_evidence_required :
    undocumentedPriceReview none = some (17,"awardPriceExchangeEvidence") ∧
    undocumentedPriceReview (some false) = some (17,"awardPriceExchangeEvidence") := by decide +kernel

def documentedFounderPrice (outsider : Bool) : Exchange :=
  let x := undocumentedFounderPrice none
  let holdings := x.holdings ++ (if outsider then [⟨9,0,1,1⟩] else [])
  let evidence : AwardPriceExchange :=
    { propertyShares := 10
      independentClosingAfterFounderIssuance := true
      domesticOperatingIssuer := true
      noBindingStockDisposition := true
      postAwardTaxHoldings := some holdings
      portfolioBeforePayment := some ⟨20250630,10000,0⟩ }
  let cashFacts : PayerCashFacts :=
    { availableEP := some 1000
      ownership := some ⟨⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,true,false,some false⟩ }
  {x with
    holdings := holdings
    parties := x.parties.map fun p => {p with issuedClasses :=
      [{stockClass := 0, shares := if p.id == 0 then 20 else 80, value := p.stockValue}]}
    founderTransfers := x.founderTransfers.map fun t =>
      {t with serviceFacts := t.serviceFacts.map fun f => {f with
        restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
          firstEvent := none
          payerCashFacts := some cashFacts
          priceExchange := some evidence}}}}

def documentedFounderPriceAmounts (outsider : Bool) : Option (Option Bool × Nat × Nat × Nat × Nat) := do
  let [father,_] ← postings (documentedFounderPrice outsider) | none
  let [svc] := father.founderServices | none
  let a ← svc.restrictedAward
  let [p] := a.priceProperties | none
  return (a.priceSection351,p.employeeRecognizedGain,p.issuerReceiptBasis,p.issuerDistributionGain,svc.providerStockBasis)

theorem documentedFounderPrice_routes :
    documentedFounderPriceAmounts false = some (some true,0,300,700,5300) ∧
    documentedFounderPriceAmounts true = some (some false,700,1000,0,6000) := by decide +kernel

private def founderPriceWithoutPortfolio (outsider : Bool) : Exchange :=
  let x := documentedFounderPrice outsider
  {x with founderTransfers := x.founderTransfers.map fun t => {t with
    serviceFacts := t.serviceFacts.map fun f => {f with
      restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
        priceExchange := a.priceExchange.map fun e => {e with portfolioBeforePayment := none}}}}}

#guard (match assessFormation (founderPriceWithoutPortfolio false) with
  | .ok (.pendingIndependentAward _ _ _ 17 issue _ _) => issue.code == "awardPriceClosingPortfolio"
  | _ => false)
#guard (match postings (founderPriceWithoutPortfolio true) with
  | some (father :: _) => father.founderServices.any (fun s => s.restrictedAward.any (·.priceSection351 == some false))
  | _ => false)

private def datedAwardParcel (duplicate : Bool) : Exchange :=
  let x := restrictedFounder true
  let first := x.founderTransfers.headD {payer := 0, recipient := 1, shares := 60}
  let second := {first with shares := 30, serviceFacts := first.serviceFacts.map fun f => {f with
    restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
      priceProperties := [⟨if duplicate then 17 else 18,1000,1000,some true,none,none,none⟩]}}}
  let subscription : AwardPropertySubscription := {
    awardIndex := 0, closing := 20251215, parcel := asset 17 1000 300, stock := ⟨0,1,1000⟩,
    holdings := [⟨0,0,20,1⟩,⟨1,0,80,1⟩], operatingAssets := [⟨8,.operating 9,10000⟩],
    separatelyContracted := true}
  {x with founderTransfers := [{first with shares := 30}, second], awardPropertySubscription := some subscription}

#guard (match assessFormation (datedAwardParcel true) with
  | .error issue => issue.code == "awardSubscriptionTrace"
  | _ => false)
#guard (match assessFormation (datedAwardParcel false) with
  | .ok (.awardAndPropertyIssue 0 1 _ _ (.qualified [_])) => true
  | _ => false)

private def pendingFounderPrices (firstAsset secondAsset : Nat) : Exchange :=
  let x := restrictedFounder true
  let pricedAward (t : FounderShareTransfer) (id : Nat) : FounderShareTransfer := {t with
    shares := 30
    serviceFacts := t.serviceFacts.map fun f => {f with
      restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
        priceProperties := [⟨id,1000,300,none,none,none,none⟩]}}}
  {x with founderTransfers := x.founderTransfers.flatMap fun t => [pricedAward t firstAsset, pricedAward t secondAsset]}

private def pendingFounderPriceOrder (a b : Nat) : Bool :=
  match assessFormation (pendingFounderPrices a b) with
  | .ok (.pendingIndependentAward 0 0 1 first firstIssue _
      (.pendingIndependentAward 1 0 1 second secondIssue _ (.qualified [_, _]))) =>
    first == a && second == b && firstIssue == awardPriceExchangeEvidence && secondIssue == awardPriceExchangeEvidence
  | _ => false

#guard pendingFounderPriceOrder 17 18 && pendingFounderPriceOrder 18 17
#guard (match assessFormation (pendingFounderPrices 17 17) with
  | .error issue => issue.code == "duplicateAwardPriceParcel"
  | _ => false)

/-- The exact production evaluator applies the net-loss rule to the entire
award, then refines the monetary unit for the two impaired assets. -/
def multiAwardExchange (outsider elect : Bool) : Exchange :=
  let x := documentedFounderPrice outsider
  {x with founderTransfers := x.founderTransfers.map fun t => {t with
    serviceFacts := t.serviceFacts.map fun f => {f with
      restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
        priceProperties := [
          {asset := 17, marketValue := 400, employeeBasis := 100},
          {asset := 23, marketValue := 300, employeeBasis := 500},
          {asset := 24, marketValue := 300, employeeBasis := 800}]
        priceExchange := a.priceExchange.map fun e => {e with reduceStock := some elect}}}}}

def exactMultiAwardAmounts (outsider elect : Bool) :
    Option (Nat × Option Bool × Nat × List Nat × List Nat × List Nat) := do
  let r ← (assessExact (multiAwardExchange outsider elect)).toOption
  let .qualified (father :: _) := r.result | none
  let [svc] := father.founderServices | none
  let a ← svc.restrictedAward
  return (r.denominator,a.priceSection351,svc.providerStockBasis,
    a.priceProperties.map (·.issuerReceiptBasis),a.priceProperties.map (·.employeeRecognizedGain),
    a.propertySharePortions.map (·.stockBasis))

theorem exactMultiAward_routes :
    (exactMultiAwardAmounts false false == some (7,some true,44800,[700,2700,3600],[0,0,0],[3920,2940,2940])) = true ∧
    (exactMultiAwardAmounts false true == some (1,some true,6000,[100,500,800],[0,0,0],[400,300,300])) = true ∧
    (exactMultiAwardAmounts true false == some (1,some false,6000,[400,300,300],[300,0,0],[])) = true := by decide +kernel

def twoAwardPriceParcels (barred : Bool) : Option (Nat × Nat × Nat × Nat) := do
  let full : Fraction304 := ⟨1,1⟩
  let x := restrictedFounder true
  let facts : PayerCashFacts := {ownership := some ⟨full,full,full,full,true,false,some false⟩, availableEP := some 1000}
  let gold : FounderPriceProperty := {asset := 17, marketValue := 700, employeeBasis := 300, separateTaxableDisposition := some true}
  let silver : FounderPriceProperty := {asset := 23, marketValue := 300, employeeBasis := 700, separateTaxableDisposition := some true}
  let ts := x.founderTransfers.map fun t => {t with serviceFacts := t.serviceFacts.map fun f => {f with
    restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
      payerCashFacts := some facts, priceProperties := [gold,silver], priceLossDisallowed267 := some barred}}}
  let [father,son] ← postings {x with founderTransfers := ts} | none
  let [svc] := father.founderServices | none
  let award ← svc.restrictedAward
  let dist ← award.payerDistribution
  let losses ← award.priceProperties.mapM (·.employeeLossAfter267)
  return (son.founderCompensationIncome,dist.distribution,(award.priceProperties.map (·.employeeRecognizedGain)).sum,losses.sum)

#guard twoAwardPriceParcels true == some (5000,1000,400,0)
#guard twoAwardPriceParcels false == none

/-- §1.1032-3(e), Example 9. A supplies ten $10 X shares for B's
services. X received A's Y stock in the original formation. -/
def subsidiaryServiceAward (recipient : FounderServiceRecipient) (trace : Bool) : Exchange :=
  let a := {founder 0 800 400 with stockValue := 700, lots := [⟨0,.security 5 0,800,400,true,20200101⟩]}
  let b := {founder 1 200 150 with stockValue := 300}
  let facts : FounderServiceFacts := {
    serviceRecipient := recipient, expense := some .ordinaryCurrent,
    subsidiaryLots := if trace then some [⟨0,0,80,100⟩] else none}
  {caseOf [a,b] [⟨0,0,70,1⟩,⟨1,0,30,1⟩] with founderTransfers := [{
    payer := 0, recipient := 1, shares := 10, purpose := .compensation, serviceFacts := some facts}]}

def directEmployer : FounderServiceRecipient := .controlledSubsidiary 4 5 [⟨4,0,80,1⟩,⟨8,0,20,1⟩]

def employerAwardAmounts : Option (Nat × Nat × Nat × Nat × Option Nat × Nat) := do
  let [a,b] ← postings (subsidiaryServiceAward directEmployer true) | none
  let [service] := a.founderServices | none
  let y ← service.subsidiary
  return (a.aggregateStockBasis,b.aggregateStockBasis,service.compensationIncome,
    y.parentBasisIncreaseInEmployer,y.employerDeduction,y.employerRecognizedOnParentStock)

#guard employerAwardAmounts == some (400,250,100,100,some 100,0)

private def fatherSonMatches (purpose : FounderTransferPurpose) (sonIncome sonBasis : Nat)
    (fatherGain : Int) : Bool := Id.run do
  let some [father, son] := postings (fatherAndSon purpose) | return false
  let [event] := father.outgoingFounderTransfers | return false
  return father.owner == 0 && son.owner == 1 && son.outgoingFounderTransfers.isEmpty &&
    event.toFounderShareTransfer == {payer := 0, recipient := 1, shares := 60, purpose := purpose} && event.value == 6000 &&
    event.payerBasis == 3000 && event.payerRealizedGain == fatherGain &&
    event.recipientGainBasis == sonBasis - 1500 && event.recipientLossBasis == sonBasis - 1500 &&
    father.stockClasses == [(0,20,1000)] && son.stockClasses == [(0,80,sonBasis)] &&
    father.aggregateStockBasis == 1000 && son.aggregateStockBasis == sonBasis &&
    father.founderCompensationIncome == 0 && son.founderCompensationIncome == sonIncome &&
    father.serviceIncome == 0 && son.serviceIncome == 0 &&
    (father.lots ++ son.lots).map (fun l => (l.recognized,l.stockBasis,l.corporateBasis)) ==
      [(0,4000,4000),(0,1500,1500)]

def fatherGiftAboveExclusion (prior : Nat) : Option MoneyBounds := do
  let some (father::_) := postings {(fatherAndSon .gift) with
    ordinaryGiftHistories := some [⟨0,1,1,prior,[0]⟩]} | none
  let [gift] := father.outgoingFounderTransfers | none
  return (← gift.annualGiftExclusion).aboveExclusion

#guard fatherGiftAboveExclusion 0 == some ⟨0,0⟩
#guard fatherGiftAboveExclusion 17000 == some ⟨4000,4000⟩
#guard fatherGiftAboveExclusion 19000 == some ⟨6000,6000⟩

theorem fatherSonGift : fatherSonMatches .gift 0 4500 0 = true := by decide +kernel
theorem fatherSonCompensation : fatherSonMatches .compensation 6000 7500 3000 = true := by decide +kernel

#guard ((form (fatherAndSon .unresolved)).toOption.map (fun
  | .qualifiedPending ps _ => ps.map (·.stockClasses)
  | _ => [])) == some [[(0,80,4000)],[(0,20,1500)]]
#guard judgment {(fatherAndSon .gift) with founderTransfers := []} == "review"
#guard judgment {(fatherAndSon .gift) with
  founderTransfers := [{payer := 0, recipient := 1, shares := 59, purpose := .gift}]} == "review"
#guard ((postings (fatherAndSon .gift 12000)).map (fun ps => (ps.flatMap (·.outgoingFounderTransfers)).map
  (fun t => (t.payerRealizedGain,t.recipientGainBasis,t.recipientLossBasis)))) == some [(0,9000,6000)]
#guard ((postings (fatherAndSon .compensation 12000)).map (fun ps => (ps.flatMap (·.outgoingFounderTransfers)).map
  (·.payerRealizedGain))) == some [-3000]

def fatherDebt (basis : Option Nat) : Exchange :=
  {fatherAndSon .debtPayment with founderTransfers :=
    [{payer := 0, recipient := 1, shares := 60, purpose := .debtPayment,
      principalDischarged := some 6000, creditorBasis := basis}]}

#guard ((postings (fatherDebt (some 6000))).map (fun ps => (ps.flatMap (·.outgoingFounderTransfers)).map
  (fun t => (t.payerRealizedGain,t.creditorRealizedGain,t.recipientGainBasis)))) == some [(3000,some 0,6000)]
#guard judgment (fatherDebt none) == "pending"
#guard ((postings (fatherDebt (some 6000))).map (·.map (fun s => (s.founderCompensationIncome,s.aggregateStockBasis)))) ==
  some [(0,1000),(0,7500)]

def founderTwoNotes : Exchange := {fatherAndSon .debtPayment with
  founderTransfers := [{payer := 0, recipient := 1, shares := 60, purpose := .debtPayment, notePayments := some [
    {claimId := 11, retirement := .recourse 3000 none, shareValue := 3500, interestPaid := 300, priorInterestIncome := 80,
     holderBasis := some 2900, accruedMarketDiscount := some 120, residualCapital := some true, deductiblePremium := some 120},
    {claimId := 12, retirement := .recourse 3100 (some 200), shareValue := 2500, interestPaid := 0,
     priorInterestIncome := 0, holderBasis := some 2700, accruedMarketDiscount := some 90, residualCapital := some true}]}]}
#guard match postings founderTwoNotes with
  | some [father,son] => father.outgoingFounderTransfers.any fun e =>
    son.aggregateStockBasis == 7500 && e.creditorRealizedGain == some 100 && e.taxableDebtCancellation == some 400 &&
    (e.notePostings.getD []).map (·.capitalResidual) == [some 180,some (-200)]
  | _ => false

-- Reg. §1.1001-2(c), Examples 7 and 8, applied to the same $6,000 stock block.
def discountedFounderDebt (terms : FounderDebtTerms) := Id.run do
  let x := fatherDebt (some 7500)
  return ({x with founderTransfers := x.founderTransfers.map fun t =>
    {t with principalDischarged := some 7500, debtTerms := some terms}} : Exchange)
def discountedAmounts (terms : FounderDebtTerms) := (postings (discountedFounderDebt terms)).map fun ps =>
  (ps.flatMap (·.outgoingFounderTransfers)).map fun e =>
    (e.payerRealizedGain,e.grossDebtCancellation,e.taxableDebtCancellation,e.creditorRealizedGain,e.recipientGainBasis)
#guard discountedAmounts (.recourse (some 500)) == some [(3000,1500,some 1000,some (-1500),6000)]
#guard discountedAmounts (.recourse none) == some [(3000,1500,none,some (-1500),6000)]
#guard discountedAmounts .nonrecourseCollateral == some [(4500,0,some 0,some (-1500),6000)]
#guard judgment (discountedFounderDebt (.recourse (some 1501))) == "review"

def bargainSettlement (fatherBasis : Nat) := {(fatherAndSon .debtPayment fatherBasis) with
  founderTransfers := [{
    payer := 0, recipient := 1, shares := 60, purpose := .debtPayment
    principalDischarged := some 4500, creditorBasis := some 4500, debtAllocation := some {gift := 1500}}]}
private def bargainAmounts (b : Nat) := (postings (bargainSettlement b)).map fun ps =>
  (ps.flatMap (·.outgoingFounderTransfers)).map fun e =>
    (e.payerRealizedGain,e.recipientGainBasis,e.recipientLossBasis,e.grossGift,e.creditorRealizedGain)
#guard bargainAmounts 4000 == some [(1500,4500,4500,1500,some 0)]
#guard bargainAmounts 8000 == some [(0,6000,6000,1500,some 0)]
#guard bargainAmounts 12000 == some [(0,9000,6000,1500,some 0)]

-- The second disposition identifies the gift block by its zero-based transfer index.
def founderChain (forward : Nat := 30) (basis : Nat := 4000) : Exchange :=
  {caseOf [{founder 0 8000 basis with stockValue := 2000},
           {founder 1 2000 1500 with stockValue := (80-forward)*100},
           {founder 2 1000 700 with stockValue := (10+forward)*100}]
    [⟨0,0,20,1⟩,⟨1,0,80-forward,1⟩,⟨2,0,10+forward,1⟩] with
    founderTransfers := [{payer := 0, recipient := 1, shares := 60, purpose := .gift},
      {payer := 1, recipient := 2, shares := forward, purpose := .compensation, sourceTransfer := some 0}]}

#guard (postings (founderChain)).map (·.map (fun p => (p.aggregateStockBasis,p.founderCompensationIncome))) ==
  some [(1000,0),(3000,0),(3700,3000)]
#guard (postings (founderChain 30 12000)).map (fun ps => (ps.flatMap (·.outgoingFounderTransfers)).map
  (fun t => (t.payerBasis,t.payerLossBasis,t.payerRealizedGain))) == some [(9000,9000,0),(4500,3000,0)]

def founderTwoClasses := {caseOf [
  {founder 0 10000 5000 with stockValue := 4000, issuedClasses := [⟨0,20,2000⟩,⟨1,10,2000⟩]},
  {founder 1 4000 2000 with stockValue := 10000, services := 500, issuedClasses := [⟨0,80,8000⟩,⟨1,10,2000⟩]}]
  [⟨0,0,20,1⟩,⟨0,1,10,0⟩,⟨1,0,85,1⟩,⟨1,1,10,0⟩,⟨2,0,10,1⟩] with
  founderTransfers := [{payer := 0,recipient := 1,shares := 60,purpose := .gift,stockClass := some 0}]}
#guard (postings founderTwoClasses).map (·.map (fun p => (p.stockClasses,p.serviceIncome))) ==
  some [([(0,20,1000),(1,10,1000)],0), ([(0,80,4000),(1,10,1000)],500)]

#guard (match assessFormation {founderTwoClasses with
    founderTransfers := founderTwoClasses.founderTransfers.map (fun t => {t with stockClass := none})} with
  | .error r => r.code | _ => "") == "founderTransferClass"
#guard (match assessFormation {founderTwoClasses with
    parties := founderTwoClasses.parties.map (fun p => {p with issuedClasses := []})} with
  | .error r => r.code | _ => "") == "founderIssueBlocks"

-- Different legal control views under §351(c)(2). Previously issued outside stock
-- remains in both tables. Only the distributor qualifies on the special view.
def mixedFounderGift : Exchange :=
  {fatherAndSon .gift with
    parties := [{founder 0 8000 4000 with stockValue := 2000, issuedClasses := [⟨0,20,2000⟩]},
                {founder 1 2000 1500 with stockValue := 8000, issuedClasses := [⟨0,80,8000⟩]}]
    qualified355ControlTable := some [⟨0,0,80,1⟩,⟨1,0,20,1⟩,⟨2,0,25,1⟩]
    distributor355 := some 0
    ordinary355ControlTable := some [⟨0,0,79,1⟩,⟨1,0,20,1⟩,⟨2,0,26,1⟩]}
#guard (match form mixedFounderGift with
  | .ok (.mixed [a] [b]) =>
    a.aggregateStockBasis == 1000 && b.assetResults == [(1,500,2000)] &&
    b.finalPropertyStockClasses == [(0,80,5000)]
  | _ => false)

def taxableFounderGift (purpose : FounderTransferPurpose) : Exchange := Id.run do
  let x := fatherAndSon purpose
  return {x with parties := x.parties.map fun p =>
    {p with lots := p.lots.map fun l => {l with exposure := .security p.id 0}}}
#guard ((form (taxableFounderGift .gift)).toOption.map (fun
  | .taxable _ ps => ps.map fun p => (p.stockCost,p.finalPropertyStockClasses,p.assetResults)
  | _ => [])) == some [(8000,[(0,20,2000)],[(0,4000,8000)]),(2000,[(0,80,8000)],[(1,500,2000)])]
#guard ((form (taxableFounderGift .unresolved)).toOption.map (fun
  | .pendingFounderFormation [] ps [] => ps.map (·.stockCost) | _ => [])) == some [8000,2000]

-- A $1 cost allocated across three equally valuable shares. One goes to class 1.
def thirds := caseOf [{founder 0 3 1 with issuedClasses := [⟨0,2,2⟩,⟨1,1,1⟩]}]
  [⟨0,0,2,1⟩,⟨0,1,1,0⟩]
#guard ((assessExact thirds).toOption.map (fun r => (r.denominator, match r.result with
  | .qualified ps => ps.flatMap (·.stockClasses) | _ => []))) == some (3,[(0,2,2),(1,1,1)])

-- Reg. §1.351-1(b)(2), Example 2: services performed for the corporation itself.
def issuerServices := caseOf [founder 0 4500 2000, founder 1 4500 3000,
  {id := 2, lots := [], stockValue := 0, services := 1000}]
  [⟨0,0,45,1⟩,⟨1,0,45,1⟩,⟨2,0,10,1⟩]
#guard ((postings issuerServices).map (fun ps => ps.map (fun s => (s.serviceIncome,(s.lots.map (·.recognized)).sum)))) ==
  some [(0,0),(0,0),(1000,0)]

-- Only the distributor can disregard the later issuance under §351(c)(2).
def splitControl := {caseOf [founder 0 60 30, founder 1 20 6] [⟨0,0,60,1⟩,⟨1,0,20,1⟩,⟨2,0,30,1⟩] with
  distributor355 := some 0, ordinary355ControlTable := some [⟨0,0,60,1⟩,⟨1,0,20,1⟩,⟨2,0,30,1⟩],
  qualified355ControlTable := some [⟨0,0,60,1⟩,⟨1,0,20,1⟩,⟨2,0,20,1⟩]}
#guard ((form splitControl).toOption.map (fun
  | .mixed [a] [b] => (a.owner,a.aggregateStockBasis,b.owner,b.assetResults)
  | _ => (9,0,9,[]))) == some (0,30,1,[(1,14,20)])

def underwriting (agent transitory : Bool) :=
  {caseOf [founder 0 78 40] [⟨0,0,78,1⟩,⟨1,0,22,1⟩] with
   cashUnderwritings := [⟨1,9,1,22,0,22,agent,transitory,none⟩]}
#guard (postings (underwriting true false)).map (·.map (·.aggregateStockBasis)) == some [40,22]
#guard (postings (underwriting false true)).map (·.map (·.aggregateStockBasis)) == some [40,22]
#guard judgment (underwriting false false) == "review"

def principalPlacement (bound : Bool) : Exchange := Id.run do
  let x := underwriting false false
  return {x with
    holdings := [⟨0,0,78,1⟩,⟨if bound then 1 else 9,0,22,1⟩]
    integration := if bound then .bindingSale else .independent
    agreementDate := if bound then some 20250601 else none
    cashUnderwritings := x.cashUnderwritings.map fun u => {u with
      cash := 30, principalResale := some ⟨22,20250801,1,some 2,some 1⟩}}
#guard (match form (principalPlacement false) with
  | .ok (.principalUnderwriting (.qualified [a,b]) [r]) =>
    a.aggregateStockBasis == 40 && b.owner == 9 && b.aggregateStockBasis == 22 &&
    (r.proceeds,r.originalBasis,r.adjustedBasis,r.realized,r.purchaserBasis) == (28,some 22,some 23,some 5,31)
  | _ => false)
#guard (match form (principalPlacement true) with
  | .ok (.principalUnderwriting (.taxable _ [a,b]) [r]) =>
    a.assetResults == [(0,38,78)] && b.owner == 9 && r.realized == some 5
  | _ => false)

-- With ordinary cash excluded, a concentrated stock portfolio stays concentrated.
#guard testInvestment [stock 0 0 0 10, ⟨0,.money,90⟩,stock 1 1 0 10,⟨1,.money,90⟩] == some true
#guard testInvestment (portfolios ++ [⟨0,.money,90⟩,⟨1,.money,90⟩]) == some false

def preferredForProperty (indexed : Bool) :=
  let issue : PreferredIssue := {
    stockClass := 1, shares := 20, value := 20, limitedPreferred := true,
    noMeaningfulGrowth := true, indexedRate := indexed, acquiredOrRelinquishedIssuerTradable := false,
    plannedTradability := false, rights := []}
  let p := {founder 0 100 40 with stockValue := 80, issuedClasses := [⟨0,80,80⟩], preferredIssues := [issue]}
  caseOf [p] [⟨0,0,80,1⟩,⟨0,1,20,0⟩]
#guard blocks (preferredForProperty true) == some [(20,40,60)]
#guard blocks (preferredForProperty false) == some [(0,40,40)]

def datedPreferred (date : Nat) : Exchange :=
  let x := preferredForProperty false
  let right : DatedPreferredRight := ⟨.holderPut,.related267b,date,false,[],none,false,none⟩
  let parties := x.parties.map fun p =>
    let issues := p.preferredIssues.map fun i => {i with datedRights := some [right]}
    {p with preferredIssues := issues}
  {x with parties}

#guard blocks (datedPreferred ((preferredForProperty false).date + 200000 - 1)) == some [(20,40,60)]
#guard blocks (datedPreferred ((preferredForProperty false).date + 200000)) == some [(0,40,40)]

def replacementPreferred (similar : Bool) : Exchange :=
  let x := datedPreferred 20250630
  let separation := [PurchaseEvent.separation .issuer]
  let history : ServiceStockExchange := ⟨0,.issuer,true,separation,[⟨20150630,similar,separation⟩],true,none⟩
  {x with parties := x.parties.map fun p =>
    {p with lots := p.lots.map fun l => {l with exposure := .security 6 0}
            preferredIssues := p.preferredIssues.map fun issue => {issue with
              datedRights := issue.datedRights.map fun rs => rs.map fun r =>
                {r with events := separation, replacement := some history}}}}
#guard blocks (replacementPreferred true) == some [(0,40,40)]
#guard blocks (replacementPreferred false) == some [(20,40,60)]

#guard blocks {preferredForProperty true with preferredTransition := some (.rulingRequest 19970608)} == some [(0,40,40)]
#guard blocks {preferredForProperty true with preferredTransition := some (.rulingRequest 19970609)} == some [(20,40,60)]

/-- JCT 1997 §1014 example: B's class counts in group control although B's
own received shares are all nonqualified. The founders have different bases. -/
def preferredOnlySecond (basis : Nat) : Exchange :=
  let a := founder 0 90 30
  let b := {founder 1 10 basis with stockValue := 0, nonqualifiedPreferred := 10, allowableLossLots := [1]}
  caseOf [a,b] [⟨0,0,90,1⟩,⟨1,1,10,0⟩]
#guard match assessFormation (preferredOnlySecond 4) with
  | .ok (.mixed [a] [b]) => a.aggregateStockBasis == 30 && b.assetResults == [(1,6,10)]
  | _ => false

-- Government securities count only in the concentration denominator unless acquired
-- for the test. In both variants there are nonidentical contributions to a new company.
def govPortfolio (forTest : Bool) := (List.range 2).flatMap fun i =>
  [stock i i 0 20, (⟨i,.governmentSecurity i forTest,80⟩ : Position)]
#guard testInvestment (govPortfolio false) == some false
#guard testInvestment (govPortfolio true) == some true

-- With control at 79%, exchange of a corporation's appreciated boot asset is taxable.
def taxedCorporateBoot := caseOf [{boot with cash := 0, otherBoot := 20, bootBasisToCorporation := some 7}]
  [⟨0,0,79,1⟩,⟨1,0,21,1⟩]
#guard (match form taxedCorporateBoot with
  | .ok (.taxable _ [p]) => some (p.assetResults,p.stockCost,p.bootPropertyBasis,p.corporateBootRealized)
  | _ => none) == some ([(0,60,100)],80,some 20,some 13)

def taxedCorporateBootUnknownBasis := caseOf [{boot with cash := 0, otherBoot := 20}]
  [⟨0,0,79,1⟩,⟨1,0,21,1⟩]
def taxableBootBasisIsolated : Bool := match assessFormation taxedCorporateBootUnknownBasis with
  | .ok (.taxable _ [p]) => p.assetResults == [(0,60,100)] && p.bootPropertyBasis == some 20 &&
      p.corporateBootRealized.isNone && (p.corporateBootRealizedReview.map (·.code)) == some "taxableBootBasis"
  | _ => false
#guard taxableBootBasisIsolated

-- An existing founder buys through an agent twice, once in each stock class.
def combinedPlacement := {caseOf [{founder 0 60 30 with issuedClasses := [⟨0,60,60⟩]}]
    [⟨0,0,70,1⟩,⟨0,1,30,0⟩] with
  cashUnderwritings := [⟨0,9,1,10,0,10,true,false,none⟩,⟨0,9,2,30,1,30,true,false,none⟩]}
#guard (postings combinedPlacement).map (·.map (·.stockClasses)) == some [[(0,70,49),(1,30,21)]]

-- Treas. Reg. §1.304-2(c), Example 1 (2025 law). The seller's constructive
-- ownership after the sale is 85/200, so the 80% reduction test fails.
def stake304 (vote value : Nat) : Control304 := ⟨⟨vote,100⟩,⟨value,100⟩⟩
def sale304Facts : RelatedAcquisition := {
  owner := 0, lot := 0, issuer := 4, acquirer := 5,
  issuerInAcquirer := stake304 0 0, sellersInIssuer := stake304 50 50, sellersInAcquirer := stake304 50 50,
  debts := [], acquiringAvailableEP := some 35000, issuingAvailableEP := some 15000,
  redemption := some ⟨⟨100,200⟩,⟨85,200⟩,⟨100,200⟩,⟨85,200⟩,true,false,some false,none,none⟩}
/-- Treasury's Smith equipment facts with the $5,000 boot financed by the
corporation. The $4,000 recapture is immediate and the residual $1,000 follows
the selected proposed installment method. -/
def smithNote : Exchange :=
  let financed : FinancedLot := ⟨0,5000,0,0,0,4000,.eligible,[⟨20270630,5000,0⟩],none⟩
  caseOf [{founder 0 10000 4000 with
    stockValue := 5000, otherBoot := 5000, purchaseNote := some ⟨20270630,true,[financed],some true⟩}]
#guard match assessFormation smithNote with
  | .ok (.qualified [q]) => q.installment.any (fun p => p.closingGain == 4000 &&
      p.issueNoteBasis == 4000 && p.years.map (·.gain) == [4000,1000])
  | _ => false

def stockSale304 (a : RelatedAcquisition) :=
  {caseOf [{id := 0, lots := [⟨0,.security 4 0,50000,10000,true,20200101⟩], stockValue := 0, cash := 50000}] with
   relatedAcquisition := some a}
/-- Both sellers together hold exactly half of each corporation. The first
seller retains 32.25% of the issuer after attribution. The second retains 5.25%. -/
def pairedStockSale : Exchange :=
  let first := {sale304Facts with
    sellersInIssuer := stake304 25 25, sellersInAcquirer := stake304 49 49,
    acquiringAvailableEP := none, issuingAvailableEP := none,
    redemption := some ⟨⟨25,100⟩,⟨3225,10000⟩,⟨25,100⟩,⟨3225,10000⟩,true,false,some false,none,none⟩}
  let second := {first with
    owner := 1, lot := 1, sellersInAcquirer := stake304 1 1,
    redemption := some ⟨⟨25,100⟩,⟨525,10000⟩,⟨25,100⟩,⟨525,10000⟩,true,false,some false,none,none⟩}
  {date := 20250801, holdings := [⟨0,0,49,1⟩,⟨1,0,1,1⟩,⟨2,0,50,1⟩],
   parties := [{id := 0, stockValue := 0, cash := 5000, lots := [⟨0,.security 4 0,5000,1000,true,20200101⟩]},
               {id := 1, stockValue := 0, cash := 20000, lots := [⟨1,.security 4 0,20000,8000,true,20200101⟩]}],
   stockSaleSeries := some {
     sales := [first,second], relatedSales := some true,
     issuerBlocks := [⟨0,25,25,[0]⟩,⟨1,25,25,[1]⟩,⟨2,50,50,[]⟩],
     acquirerBlocks := [⟨0,49,49,[0]⟩,⟨1,1,1,[1]⟩,⟨2,50,50,[]⟩],
     acquiringDividendBudget := 3000, issuingDividendBudget := 2000, currentYearOnly := some true}}

#guard match assessFormation pairedStockSale with
  | .ok (.stockSaleSeries [(0,.redemption a),(1,.redemption b)]) =>
    a.acquiringDividend == some 3000 && a.issuingDividend == some 2000 &&
    b.exchangeTreatment == some true && b.sellerRealizedGain == some 12000
  | _ => false

/-- The same 40/10/50 target-stock exchange under §1.304-5(b).
The sole variable is who holds one preexisting acquirer share. -/
def proprietarySeries304 (retain : Bool) : Exchange :=
  let n := if retain then 1 else 0
  let seller := fun owner price basis =>
    ({id := owner, stockValue := 0, cash := price,
      lots := [⟨owner,.security 4 0,price,basis,true,20200101⟩]} : Transferor)
  let offer := fun owner price held => {sale304Facts with
    owner, lot := owner, sellersInIssuer := stake304 price price, sellersInAcquirer := stake304 held held,
    acquiringAvailableEP := some 0, issuingAvailableEP := some 0,
    redemption := some ⟨⟨price,100⟩,⟨held,100⟩,⟨price,100⟩,⟨held,100⟩,held > 0,false,some false,none,none⟩}
  {date := 20250801, parties := [
      {id := 0, stockValue := 40, lots := [⟨0,.security 4 0,40,8,true,20200101⟩],issuedClasses := [⟨0,80,40⟩]},
      seller 1 10 4,seller 2 50 12],
   holdings := [⟨0,0,80,1⟩,⟨8,0,20-n,1⟩] ++ (if retain then [⟨1,0,1,1⟩] else []),
   stockSaleSeries := some {
     sales := [offer 1 10 n,offer 2 50 0],relatedSales := some true,
     issuerBlocks := [⟨0,40,40,[0]⟩,⟨1,10,10,[1]⟩,⟨2,50,50,[2]⟩],
     acquirerBlocks := [⟨0,80,80,[0]⟩,⟨8,20-n,20-n,[]⟩] ++ (if retain then [⟨1,1,1,[1]⟩] else []),
     proprietaryOwners := some (if retain then [0,1] else [0]),
     acquiringDividendBudget := 0,issuingDividendBudget := 0}}

def proprietarySeriesRoute (retain : Bool) : Option AcquisitionRoute := do
  let .stockPurchaseWithFormation (.stockSaleSeries [(1,b),(2,.ordinarySale _)]) (.qualified [a]) ←
      (assessFormation (proprietarySeries304 retain)).toOption | none
  guard (a.owner == 0 && a.aggregateStockBasis == 8)
  match b with
  | .redemption r => if r.exchangeTreatment == some true then some r.priority.route else none
  | .ordinarySale _ => some .ordinary
  | .pending _ => none

#guard proprietarySeriesRoute true == some .brotherSister
#guard proprietarySeriesRoute false == some .ordinary

/-- Once the public input has reconciled the lot schedule, replacing that
schedule preserves §304(c) group control for every seller and both tables. -/
theorem proprietaryControl_lotSchedule (g : ProprietaryGroup304) (seller : Nat)
    (lots : List (Nat × Nat)) :
    ({g with stockTransfers := lots} : ProprietaryGroup304).controlsFor seller = g.controlsFor seller := rfl

/-- Two separately acquired lots of the same target stock count as one
proprietary owner. The corporation keeps the individual carryover bases. -/
def splitTargetBases : Option (List Nat) := do
  let x := proprietarySeries304 true
  let parties := x.parties.map fun p => if p.id != 0 then p else
    {p with lots := [⟨0,.security 4 0,16,3,true,20200101⟩,⟨3,.security 4 0,24,5,true,20210101⟩]}
  let .stockPurchaseWithFormation (.stockSaleSeries [(1,.redemption b),(2,.ordinarySale _)]) (.qualified [a]) ←
      (assessFormation {x with parties}).toOption | none
  guard (b.exchangeTreatment == some true && b.sellerRealizedGain == some 6)
  return a.lots.map (·.corporateBasis)

#guard splitTargetBases == some [3,5]

/-- Equal stock consideration for two packages. Only a cofounder who
transfers T shares can enter the extended §304 group with cash seller B. -/
def mixedTargetRoute (target : Bool) : Option AcquisitionRoute := do
  let x := proprietarySeries304 true
  let asset := if target then Exposure.security 4 0 else .operating 7
  let parties := x.parties.map fun p => if p.id != 0 then p else
    {p with
      stockValue := 64, issuedClasses := [⟨0,80,64⟩],
      lots := [⟨0,asset,40,8,true,20200101⟩,⟨3,.operating 8,24,5,true,20200101⟩]}
  let series := x.stockSaleSeries.map fun s => {s with
    proprietaryOwners := some (if target then [0,1] else [1])}
  let .stockPurchaseWithFormation (.stockSaleSeries [(1,b),(2,.ordinarySale _)]) (.qualified [a]) ←
      (assessFormation {x with parties, stockSaleSeries := series, existingAssets := [⟨8,.operating 20,1⟩]}).toOption | none
  guard (a.aggregateStockBasis == 13)
  match b with
  | .redemption r => return r.priority.route
  | .ordinarySale _ => return .ordinary
  | .pending _ => none

#guard mixedTargetRoute true == some .brotherSister
#guard mixedTargetRoute false == some .ordinary

/-- A exchanges $40 of target stock for n P shares. B's $10 distribution
deems n/4 shares issued to B before redemption. B keeps ten old P shares. -/
def jointSeriesBoundary (n : Nat) : Exchange :=
  let x := proprietarySeries304 true
  {x with
    holdings := [⟨0,0,n,1⟩,⟨1,0,10,1⟩,⟨8,0,90-n,1⟩],
    parties := x.parties.map fun p => if p.id == 0 then {p with issuedClasses := [⟨0,n,40⟩]} else p,
    stockSaleSeries := x.stockSaleSeries.map fun s => {s with
      jointFormationIssue := some (.atIssuePrice 0),
      acquirerBlocks := [⟨0,n,n,[0]⟩,⟨1,10,10,[1]⟩,⟨8,90-n,90-n,[]⟩],
      sales := s.sales.map fun a => if a.owner != 1 then a else {a with
        sellersInAcquirer := stake304 10 10,
        redemption := some ⟨⟨10,100⟩,⟨10,100⟩,⟨10,100⟩,⟨10,100⟩,true,false,some false,none,none⟩}}}

def jointSeriesGain (n : Nat) : Option Int := do
  let .stockPurchaseWithFormation (.stockSaleSeries [(1,.redemption b),(2,.ordinarySale _)]) actual ←
      (assessFormation (jointSeriesBoundary n)).toOption | none
  guard (b.exchangeTreatment == some false && b.acquiredLotBasis == some 4)
  match actual with
  | .qualified [a] => return Int.ofNat (← a.lots.head?).recognized
  | .taxable _ [a] => return (← a.assetResults.head?).2.1
  | _ => none

#guard jointSeriesGain 66 == some 32
#guard jointSeriesGain 67 == some 0

/-- Two §304 cash sellers. A later adds equipment after the cash purchases.
His preexisting 49 shares still count toward his §351 control. -/
def equipmentAfterCashSeries (n : Nat) : Exchange := {pairedStockSale with
  holdings := [⟨0,0,49+n,1⟩,⟨1,0,1,1⟩,⟨2,0,50,1⟩],
  parties := pairedStockSale.parties.map fun p => if p.id != 0 then p else
    {p with
      lots := p.lots ++ [⟨93,.operating 93,n*1000,40000,true,20200101⟩],
      stockValue := n*1000, issuedClasses := [⟨0,n,n*1000⟩]},
  stockSaleSeries := pairedStockSale.stockSaleSeries.map fun s => {s with
    purchasesBeforeCompanion := some true,
    sales := s.sales.map fun a => if a.owner == 0 then {a with separateCashPrice := some 5000} else a}}

#guard match assessFormation (equipmentAfterCashSeries 155) with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [(_, .redemption a), (_, .redemption b)])
      (.qualified [q])) => a.acquiringDividend == some 3000 && b.sellerRealizedGain == some 12000 &&
        q.owner == 0 && q.aggregateStockBasis == 40000 && q.lots.map (·.lot) == [93]
  | _ => false

def awardAfterCashSeries (elect : Bool) : Exchange :=
  let x := equipmentAfterCashSeries 155
  let award : ServiceAward83 := ⟨42,1000,elect,none,0,1⟩
  let employee : Transferor := {
    id := 8, lots := [], stockValue := 0, services := 1000, restrictedServiceAwards := some [award]}
  {x with
    parties := x.parties ++ [employee],
    holdings := x.holdings ++ (if elect then [⟨8,0,1,1⟩] else [])}

#guard (courtOpeningHoldings (awardAfterCashSeries true)).toOption ==
  some [⟨0,0,49,1⟩,⟨1,0,1,1⟩,⟨2,0,50,1⟩]
#guard (courtOpeningHoldings (awardAfterCashSeries false)).toOption ==
  (courtOpeningHoldings (awardAfterCashSeries true)).toOption

def preferenceAfterCashSeries (indexedRate : Bool) : Exchange :=
  let x := equipmentAfterCashSeries 155
  let pref : PreferredIssue := {
    stockClass := 1, shares := 1, value := 1000, limitedPreferred := true, noMeaningfulGrowth := true,
    indexedRate, plannedTradability := false, acquiredOrRelinquishedIssuerTradable := false, rights := []}
  {x with holdings := x.holdings ++ [⟨0,1,1,0⟩], parties := x.parties.map fun p =>
    if p.id != 0 then p else {p with
      preferredIssues := [pref], lots := p.lots.map fun l => if l.id == 93 then {l with value := 156000} else l}}

#guard (courtOpeningHoldings (preferenceAfterCashSeries true)).toOption ==
  some [⟨0,0,49,1⟩,⟨1,0,1,1⟩,⟨2,0,50,1⟩]
#guard match assessExact (preferenceAfterCashSeries true) with
  | .ok ⟨u,.stockPurchaseWithFormation (.stockSaleSeries [(_, .redemption a), (_, .redemption b)])
      (.qualified [q]),_⟩ => a.acquiringDividend == some (3000*u) && b.sellerRealizedGain == some (12000*u) &&
        q.lots.map (·.recognized) == [1000*u]
  | _ => false

/-- Only the combined group controls the intermediate company by vote.
It in turn controls the acquirer by value. -/
def indirectSeries304 : Exchange := {pairedStockSale with
  holdings := [⟨2,0,100,1⟩,⟨8,1,100,0⟩],
  stockSaleSeries := pairedStockSale.stockSaleSeries.map fun s => {s with
    acquirerBlocks := [⟨0,100,100,[]⟩],
    sales := s.sales.map fun a => {a with sellersInAcquirer := stake304 0 0},
    intermediaryBlocks := some [(8,[⟨0,25,1,[0]⟩,⟨1,25,1,[1]⟩,⟨2,50,98,[]⟩])],
    corporateLinks := some [⟨8,5,stake304 0 50⟩]}}
def indirectSeriesRoutes : List AcquisitionRoute := match assessFormation indirectSeries304 with
  | .ok (.stockSaleSeries [(_, .redemption a), (_, .redemption b)]) => [a.priority.route,b.priority.route]
  | _ => []
#guard indirectSeriesRoutes == [.brotherSister,.brotherSister]

def pairedDividends304 : Exchange := {pairedStockSale with
  stockSaleSeries := pairedStockSale.stockSaleSeries.map fun s => {s with
    acquiringDividendBudget := 1000, issuingDividendBudget := 2000,
    sales := s.sales.map fun a => {a with
      redemption := a.redemption.map fun r => {r with disqualifyingSeries := true}}}}

#guard match assessFormation pairedDividends304 with
  | .ok (.stockSaleSeries [(0,.redemption a),(1,.redemption b)]) =>
    (a.acquiringDividend,b.acquiringDividend,a.issuingDividend,b.issuingDividend) ==
      (some 200,some 800,some 400,some 1600)
  | _ => false

/-- Only the first year's acquirer and the second year's issuer have earnings.
The related sales share the §304 control test across the year boundary. -/
def datedSaleDividends : Option (List (Nat × Nat)) := do
  let x := pairedDividends304
  let s ← x.stockSaleSeries
  let atSale := fun (owner date : Nat) =>
    (⟨owner,date,s.issuerBlocks,s.acquirerBlocks,x.holdings⟩ : SaleSnapshot304)
  let dated : SaleTimeline304 := {
    snapshots := [atSale 0 20241230,atSale 1 20250103],
    finalIssuer := s.issuerBlocks, finalAcquirer := s.acquirerBlocks,
    years := [⟨2024,1000,0⟩,⟨2025,0,2000⟩]}
  let .stockSaleSeries rows ← (assessFormation {x with stockSaleSeries := some {s with timeline := some dated}}).toOption | none
  rows.mapM fun (_,r) => do
    let .redemption post := r | none
    return (← post.acquiringDividend, ← post.issuingDividend)

#guard datedSaleDividends == some [(1000,0),(0,2000)]

/-- The acquiring corporation's calendar-year pool funds A in full.
The issuing corporation's overlapping June year can then fund only B. -/
def fiscalSourceDividends : Option (List (Nat × Nat)) := do
  let x := pairedDividends304
  let s ← x.stockSaleSeries
  let snap := fun (owner date : Nat) => (⟨owner,date,s.issuerBlocks,s.acquirerBlocks,x.holdings⟩ : SaleSnapshot304)
  let t : SaleTimeline304 := {
    snapshots := [snap 0 20241230,snap 1 20250103], finalIssuer := s.issuerBlocks, finalAcquirer := s.acquirerBlocks
    years := [], sourcePeriods := some {
      acquiring := [⟨20240101,20241231,5000⟩,⟨20250101,20251231,0⟩], issuing := [⟨20240701,20250630,6000⟩]}}
  let group := {s with timeline := some t, acquiringDividendBudget := 5000, issuingDividendBudget := 6000}
  let .stockSaleSeries rows ← (assessFormation {x with stockSaleSeries := some group}).toOption | none
  rows.mapM fun (_,r) => do
    let .redemption p := r | none
    return (← p.acquiringDividend, ← p.issuingDividend)

#guard fiscalSourceDividends == some [(5000,0),(0,6000)]

/-- Ten dollars of stock have already been purchased. Fifty more dollars of
stock can close before the equipment issuance or independently afterward. -/
def interleavedEquipmentGain (later : Bool) : Option Int := do
  let template := proprietarySeries304 false
  let series ← template.stockSaleSeries
  let original : List Holding := [⟨8,0,20,1⟩]
  let cap := (⟨0,0,80,1⟩ : Holding) :: original
  let issuer : List ControlBlock304 := [⟨0,10,10,[1]⟩,⟨1,50,50,[2]⟩,⟨2,40,40,[]⟩]
  let afterB : List ControlBlock304 := [⟨0,50,50,[2]⟩,⟨1,50,50,[]⟩]
  let buyer : List ControlBlock304 := [⟨0,20,20,[]⟩]
  let secondCap := if later then cap else original
  let secondBuyer : List ControlBlock304 := [⟨0,if later then 100 else 20,if later then 100 else 20,[]⟩]
  let timeline : SaleTimeline304 := {
    snapshots := [⟨1,20250601,issuer,buyer,original⟩,
                  ⟨2,if later then 20250901 else 20250701,afterB,secondBuyer,secondCap⟩]
    finalIssuer := [⟨0,100,100,[]⟩], finalAcquirer := secondBuyer, years := [⟨2025,0,0⟩]
    salesAfterIndependentIssue := some (if later then [2] else [])}
  let s := {series with
    proprietaryOwners := none, relatedSales := some false,
    issuerBlocks := issuer, acquirerBlocks := buyer, timeline := some timeline}
  let p := {founder 0 10 8 with issuedClasses := [⟨0,80,10⟩]}
  let x := {template with
    stockSaleSeries := some s, holdings := cap,
    parties := p :: template.parties.filter (fun t => t.id != 0), investment := {existingPoolDiversifies := some true}}
  let .stockPurchaseWithFormation (.stockSaleSeries _) actual ← (assessFormation x).toOption | none
  match actual with
  | .qualified [q] => return (← q.lots.head?).recognized
  | .taxable _ [t] => return (← t.assetResults.head?).2.1
  | _ => none

#guard interleavedEquipmentGain false == some 2
#guard interleavedEquipmentGain true == some 0

/-- On a constructive-control stock sale the seller has no physical shares of
the acquirer. Its single deemed share hits the public 5% threshold at 1/20. -/
def deemedFiling (existing : Nat) : Option StatementSet351 := do
  let x := {stockSale304 sale304Facts with holdings := [⟨2,0,existing,1⟩]}
  let d : Deemed304StatementFacts := ⟨none,[⟨0,0,1,1⟩],[⟨0,50000,.registeredExchange⟩],1,none,[],[],false⟩
  let owner : ReportOwner := ⟨0,⟨"seller",none,some 1,none⟩,none⟩
  let f : ReportingFacts := {
    toIssueStatementFacts := ⟨⟨"buyer",none,some 2,none⟩,[owner],[],[],[],false⟩
    deemed304 := some d}
  let settlement ← (assessFormation x).toOption
  (← (formationFiling x settlement f).toOption).deemedContribution
#guard (deemedFiling 19).any (fun r => r.transferorStatements.length == 1 &&
  r.corporationStatement.any (fun c => c.property.any (fun p => p.other == ⟨50000,10000⟩)))
#guard (deemedFiling 20).any (fun r => r.transferorStatements.isEmpty && r.corporationStatement.isSome)

/-- Each purchase is a separate deemed exchange. Its corporation statement
contains only the issuer stock contributed in that exchange. -/
def separateClosingPrices : Option (List Nat) := do
  let x := {pairedDividends304 with stockSaleSeries := pairedDividends304.stockSaleSeries.map fun s =>
    {s with simultaneousDeemedIssue := some false}}
  let taxpayer (i : Nat) : ReportTaxpayer := ⟨toString i,none,some i,none⟩
  let schedule (i n : Nat) : SaleClosing304 :=
    ⟨[i],some ⟨none,[⟨i,0,n,1⟩],[⟨0,1000,.neither⟩],1,none,[],[],false⟩,none⟩
  let f : ReportingFacts := {
    acquirer := taxpayer 9, transferors := [⟨0,taxpayer 0,none⟩,⟨1,taxpayer 1,none⟩],
    classes := [], rulings := [], completeAttachmentsOn := [], grandfatheredAgreement := false,
    saleClosings304 := some [schedule 0 5,schedule 1 20]}
  let settlement ← (assessFormation x).toOption
  let closings ← (← (formationFiling x settlement f).toOption).saleClosings
  closings.mapM fun c => do
    let statement ← (← c.statements).corporationStatement
    return (← statement.property).other.marketValue
#guard separateClosingPrices == some [5000,20000]

def rightsForStock (cash warrants : Nat) := {stockSale304 sale304Facts with
  parties := [{
    id := 0, lots := [⟨0,.security 4 0,100,40,true,20200101⟩],
    stockValue := 100 - cash - warrants, cash, issuerPurchaseRights := some ⟨0,warrants⟩}]}

#guard match assessFormation (rightsForStock 0 20) with
  | .ok (.qualified [p]) => p.lots.map (·.recognized) == [20] && p.corporateBootGain == some 0 &&
      p.bootPropertyBasis == 20 && p.aggregateStockBasis == 40
  | _ => false
#guard match assessFormation (rightsForStock 0 100) with
  | .ok (.taxable _ [p]) => p.assetResults == [(0,60,100)] && p.bootPropertyBasis == some 100
  | _ => false
#guard match assessFormation (rightsForStock 10 20) with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r)
      (.pendingRedemptionBasis [p] 0 30 40 issue [])) =>
    r.priority.redemptionProperty == 10 && r.acquiringDividend == some 10 &&
      r.beforeRedemptionBasis == some 40 && r.acquiredLotBasis == some 60 &&
      p.lots.map (·.recognized) == [20] && p.aggregateStockBasis == 40 &&
      p.bootPropertyBasis == 20 && issue.code == "jointRedemptionBasis304"
  | _ => false

def relatedPreferredPrice (cash : Nat) : Exchange :=
  let x := rightsForStock cash 20
  {x with
    holdings := [⟨0,0,100,1⟩,⟨0,1,1,0⟩]
    parties := x.parties.map fun p => {p with nonqualifiedPreferred := 20,issuerPurchaseRights := none}}
#guard match assessFormation (relatedPreferredPrice 0) with
  | .ok (.qualified [p]) => p.lots.map (·.recognized) == [20] && p.bootPropertyBasis == 20
  | _ => false
#guard match assessFormation (relatedPreferredPrice 10) with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) _) =>
    r.priority.redemptionProperty == 10 && r.acquiringDividend == some 10
  | _ => false

def individualRightsDividend : Exchange :=
  let x := rightsForStock 10 20
  {x with
    relatedAcquisition := some {sale304Facts with individualSeller := some true}
    parties := x.parties.map fun p => {p with issuedClasses := [⟨0,100,70⟩]}}
#guard match assessFormation individualRightsDividend with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.qualified [p])) =>
      r.acquiringDividend == some 10 && r.acquiredLotBasis == some 60 && r.beforeRedemptionBasis == some 40 &&
      p.lots.map (·.recognized) == [20] && p.aggregateStockBasis == 40 && p.bootPropertyBasis == 20
  | _ => false

def subsidiaryRecovery : Exchange :=
  let a := {sale304Facts with
    issuerInAcquirer := stake304 100 100, individualSeller := some true
    acquiringAvailableEP := some 10000, issuingAvailableEP := some 5000
    retainedParentBasis := some 7000, subsidiaryStockAcquisitionCosts := some 250,
    redemptionSchedule := some (.identified [⟨1,10000,9000,10000⟩,⟨2,40000,1000,40000⟩])}
  stockSale304 a
#guard match assessFormation subsidiaryRecovery with
  | .ok (.relatedRedemption p) =>
    p.returnedBasis == some 8000 && p.gainAboveBasis == some 27000 && p.remainingParentBasis == some 9000 &&
    p.acquiredLotBasis == some 50250 && p.sellerBasisAddedToAcquirerStock.isNone && p.directDeemedBasisBounds.isNone
  | _ => false

def estateWaiver : EntityWaiver302 := {
  kind := .estate, entityConditions := ⟨true,true,true,some false,false,false,false,none⟩
  attribution := [⟨7,1,20,20⟩,⟨8,2,5,5⟩,⟨9,3,2,0⟩], completeAttribution := true
  agreements := [⟨1,true,true,some true,some false,false,false,none⟩,
                 ⟨2,true,true,some true,some false,false,false,none⟩]}
#guard estateWaiver.qualifies == some true
#guard {estateWaiver with agreements := estateWaiver.agreements.take 1}.qualifies == none
#guard {estateWaiver with agreements := estateWaiver.agreements.map (fun (p : RelatedWaiver302) =>
  ({p with jointlyAndSeverallyLiable := some (p.person != 2)} : RelatedWaiver302))}.qualifies == some false

def corporateExtraordinary : Exchange :=
  let a := {sale304Facts with
    individualSeller := some false, corporateDividend := some ⟨20250630,[⟨1,50000,some 10000,some 50000,some 25000⟩]⟩}
  stockSale304 a
#guard match assessFormation corporateExtraordinary with
  | .ok (.relatedRedemption r) =>
    r.corporateDividendBlocks.any (fun rs => rs.any (fun b => b.extraordinaryGain == some 15000 &&
      b.basisReduction == some 10000)) && r.sellerBasisAddedToAcquirerStock == some 0 &&
      r.acquiredLotBasis == some 10000
  | _ => false

def posting304 (x : Exchange) := match form x with
  | .ok (.relatedRedemption p) => some p | _ => none
#guard (posting304 (stockSale304 sale304Facts)).map (fun p =>
  (p.redeemedCorporation,p.priority.redemptionProperty,p.acquiringDividend,p.issuingDividend,p.acquiredLotBasis)) ==
  some (5,50000,some 35000,some 15000,some 10000)
#guard (posting304 (stockSale304 {sale304Facts with issuerInAcquirer := stake304 0 50})).map
  (fun p => (p.priority.route,p.redeemedCorporation)) == some (.subsidiary,4)
#guard judgment (stockSale304 {sale304Facts with sellersInIssuer := stake304 49 49}) == "taxable"

private def dividendFunding (purpose : Option Bool) : DividendSource304 := {
  corporation := 6, foreignCorporation := false, control := stake304 100 100,
  connectedStep := some true, principalAvoidancePurpose := purpose, availableEP := some 50000}

def sourced304 (purpose : Option Bool) :=
  posting304 (stockSale304 {sale304Facts with
    acquiringAvailableEP := some 0,
    issuingAvailableEP := some 50000, potentialAcquiringSource := some (dividendFunding purpose)})

#guard (sourced304 (some true)).map (fun r => (r.redeemedCorporation,r.acquiringDividend,r.issuingDividend)) ==
  some (5,some 50000,some 0)
#guard (sourced304 (some false)).map (fun r => (r.acquiringDividend,r.issuingDividend)) == some (some 0,some 50000)
#guard (sourced304 none).map (fun r => (r.acquiringDividend,r.issuingDividend,r.excessOverEP,
  r.dividendSources.map (List.map (·.acquiringSource)))) == some (none,none,some 0,some [5,6])

-- Reg. §1.362-4(h), Example 7: actual and deemed holdings must retain different bases.
def lossSale304 (elect : Bool) : Exchange := {
  date := 20250630, holdings := [⟨0,0,100,1⟩]
  parties := [{id := 0, lots := [⟨0,.security 4 0,60,90,true,20200101⟩], stockValue := 0, cash := 60}]
  relatedAcquisition := some {sale304Facts with
    sellersInAcquirer := stake304 100 100, sellersInIssuer := stake304 100 100, reduceDeemedStock := some elect
    acquiringAvailableEP := some 0, issuingAvailableEP := some 0, distributionStockBasis := some 0
    redemption := some ⟨⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,true,false,some false,none,none⟩}}
#guard (posting304 (lossSale304 false)).map (fun r => (r.acquiredLotBasis,r.sellerBasisAddedToAcquirerStock)) ==
  some (some 60,some 30)
#guard (posting304 (lossSale304 true)).map (fun r => (r.acquiredLotBasis,r.sellerBasisAddedToAcquirerStock)) ==
  some (some 90,some 0)

-- The same seller contracts to sell issuing stock for $50,000 and separately
-- exchanges equipment worth $100,000 for $80,000 buyer stock plus $20,000.
def combinedCashAcquisition : Exchange := {
  date := 20250630, holdings := [⟨0,0,80,1⟩,⟨2,0,20,1⟩]
  parties := [{id := 0, lots := [⟨0,.security 4 0,50000,10000,true,20200101⟩,
                                  asset 1 100000 40000], stockValue := 80000, cash := 70000}]
  relatedAcquisition := some {sale304Facts with separateCashPrice := some 50000}}
#guard (match form combinedCashAcquisition with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.qualified [p])) =>
    r.priority.redemptionProperty == 50000 && r.acquiringDividend == some 35000 &&
    r.issuingDividend == some 15000 && r.acquiredLotBasis == some 10000 &&
    p.aggregateStockBasis == 40000 && p.lots.map (fun l => (l.lot,l.recognized,l.corporateBasis)) == [(1,20000,60000)]
  | _ => false)
#guard (match form {combinedCashAcquisition with holdings := [⟨0,0,79,1⟩,⟨2,0,21,1⟩]} with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.taxable _ [p])) =>
    r.priority.redemptionProperty == 50000 && p.assetResults == [(1,60000,100000)]
  | _ => false)
#guard (match form {combinedCashAcquisition with
    relatedAcquisition := some {sale304Facts with separateCashPrice := some 50000, sellersInIssuer := stake304 49 49}} with
  | .ok (.stockPurchaseWithFormation (.taxable _ [p]) (.qualified [q])) =>
    p.assetResults == [(0,40000,50000)] && q.aggregateStockBasis == 40000
  | _ => false)

-- Isolate protected acquisition debt from cash received on a qualifying exchange.
def debt304 (related refi : Bool) := {
  caseOf [{id := 0, lots := [⟨0,.security 4 0,100,50,true,20200101⟩],
           stockValue := 70, debt := 20, cash := 10}] with
  relatedAcquisition := some {sale304Facts with debts := [⟨20,refi,related,false⟩]}}
#guard (posting304 (debt304 false true)).map (·.priority) == some ⟨.brotherSister,10,20,0⟩
#guard (posting304 (debt304 true true)).map (·.priority) == some ⟨.brotherSister,30,0,0⟩
#guard (posting304 (debt304 false false)).map (·.priority) == some ⟨.brotherSister,30,0,0⟩
-- Two actual property contributors count together. Only the seller's $20
-- acquisition debt is protected when the group reaches exactly 80% control.
def groupDebt304 (otherShares : Nat) : Exchange := Id.run do
  let x := debt304 false true
  return {x with
    parties := x.parties ++ [founder 1 100 40]
    holdings := [⟨0,0,40,1⟩,⟨1,0,otherShares,1⟩,⟨2,0,60-otherShares,1⟩]}
#guard (match form (groupDebt304 40) with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.qualified [p])) =>
    r.priority == ⟨.brotherSister,10,20,0⟩ && p.owner == 1 && p.aggregateStockBasis == 40
  | _ => false)
#guard (match form (groupDebt304 39) with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.taxable _ [p])) =>
    r.priority == ⟨.brotherSister,30,0,0⟩ && p.assetResults == [(1,60,100)]
  | _ => false)

def bank304 : BankFormation304 := ⟨20230630,true,true,true,stake304 49 49,⟨9,100⟩,10⟩
#guard bank304.exceptionApplies 20250630
#guard !(bank304.exceptionApplies 20250701)
#guard !({bank304 with sellerInHoldingCompany := ⟨10,100⟩}.exceptionApplies 20250630)

-- One encumbered lot contributes -30 to outside basis, the second contributes +80.
def crossLot := caseOf [{id := 0, lots := [asset 0 100 20, asset 1 100 80], stockValue := 150,
                         debt := 50, debtAllocation := [(0,50),(1,0)]}]
#guard blocks crossLot == some [(0,-30,20),(0,80,80)]
#guard (postings crossLot).map (·.map (·.aggregateStockBasis)) == some [50]
-- §358(h) caps the owner's basis reduction at the excess over stock FMV and
-- allows different obligations to have different business-transfer findings.
def deductibleLots (nonexcepted : Nat) :=
  caseOf [{id := 0, lots := [asset 0 100 90, asset 1 100 100], stockValue := 160,
           deductibleDebt := 40, nonexcepted358hAmount := some nonexcepted}]
#guard (postings (deductibleLots 20)).map (·.map (fun p => (p.aggregateStockBasis,p.reduction358h))) == some [(170,20)]
#guard (postings (deductibleLots 40)).map (·.map (fun p => (p.aggregateStockBasis,p.reduction358h))) == some [(160,30)]
#guard judgment (deductibleLots 41) == "review"
#guard blocks (caseOf [{founder 0 100 40 with stockValue := 50, debt := 30, deductibleDebt := 20, avoidance := true}])
  == some [(50,40,90)]

def nominal (coreShares : Nat) := caseOf [founder 0 100 40,
  {founder 1 5 2 with nominalForQualification := true}] [⟨0,0,coreShares,1⟩,⟨1,0,100-coreShares,1⟩]
#guard (match form (nominal 80) with
  | .ok (.mixed [p] [q]) => some (p.owner,p.aggregateStockBasis,q.owner,q.assetResults)
  | _ => none) == some (0,40,1,[(1,3,5)])
#guard judgment (nominal 79) == "taxable"

-- A parent controls the buyer through an intermediate subsidiary. An unconnected
-- cycle in the graph must not create another route.
#guard ({sale304Facts with indirectOwnership := some [⟨4,8,stake304 50 0⟩,⟨8,5,stake304 0 50⟩]}).route == .subsidiary
#guard ({sale304Facts with sellersInIssuer := stake304 0 0, indirectOwnership := some [⟨8,7,stake304 100 100⟩,⟨7,8,stake304 100 100⟩]}).route == .ordinary
#guard (posting304 (stockSale304 {sale304Facts with acquiringAvailableEP := some 3000, issuingAvailableEP := some 2000, distributionStockBasis := some 5000})).map
  (fun p => (p.returnedBasis,p.gainAboveBasis)) == some (some 15000,some 30000)

def zeroLotOwner : Transferor := {
  id := 0, stockValue := 100, lots := [asset 0 100 80, asset 1 0 50],
  zeroValueFacts := some [⟨1,.conveyed,none⟩]}

private def zeroSnapshot (p : Transferor) : Option (Nat × List (Nat × Nat × Nat)) := do
  let [owner] ← postings (caseOf [p]) | none
  return (owner.aggregateStockBasis, owner.lots.map (fun l => (l.lot,l.recognized,l.corporateBasis)))

#guard zeroSnapshot zeroLotOwner == some (130,[(0,0,80),(1,0,20)])
#guard zeroSnapshot {zeroLotOwner with reduceStock := true} == some (100,[(0,0,80),(1,0,50)])
#guard zeroSnapshot {zeroLotOwner with lots := [asset 0 100 40, asset 1 0 50]} ==
  some (90,[(0,0,40),(1,0,50)])

def priorWriteoff : PriorLotLoss := ⟨20241231,50,50,none⟩
def oldRight (title : ZeroValueTitle) : Transferor := {
  zeroLotOwner with
  lots := [asset 0 100 80, asset 1 0 0],
  zeroValueFacts := some [⟨1,title,some priorWriteoff⟩]}
#guard zeroSnapshot (oldRight .conveyed) == some (80,[(0,0,80),(1,0,0)])
#guard zeroSnapshot (oldRight (.extinguished 20241231)) == some (80,[(0,0,80)])
#guard judgment (caseOf [{(oldRight (.extinguished 20241231)) with lots := [asset 1 0 0], stockValue := 0}]) == "other"
private def zeroIssue (p : Transferor) := match assessFormation (caseOf [p]) with
  | .error r => r.code | _ => ""
#guard zeroIssue {zeroLotOwner with zeroValueFacts := none} == "zeroValueTitle"
#guard zeroIssue {zeroLotOwner with zeroValueFacts := some [⟨1,.conveyed,some priorWriteoff⟩]} == "priorLossBasis"
#guard zeroIssue {zeroLotOwner with stockValue := 0, lots := [asset 1 0 50]} == "zeroExchangeEvidence"
#guard zeroIssue (oldRight (.extinguished 20250631)) == "zeroValueDates"

def zeroFounderControl (votes : Nat) := caseOf [founder 0 100 40,
  {founder 1 0 50 with zeroValueFacts := some [⟨1,.conveyed,none⟩]}]
  [⟨0,0,votes,1⟩,⟨1,0,1,1⟩,⟨2,0,99-votes,1⟩]

private def distributedZeroIssue (issued delivered : Nat) : Exchange :=
  let contributor := {founder 1 0 0 with
    zeroValueFacts := some [⟨1,.exchangedForStock 1 issued,none⟩]}
  {caseOf [founder 0 100 40, contributor] [⟨0,0,78,1⟩,⟨2,1,delivered,1⟩,⟨3,0,22-delivered,1⟩] with
    distributions := [⟨1,2,1,delivered,none⟩]}

theorem distributed_zero_issue_requires_actual_issue :
    (match assessFormation (distributedZeroIssue 1 2) with
     | .error r => r.code == "distributedIssueShares"
     | _ => false) = true ∧
    judgment (distributedZeroIssue 1 1) = "taxable" ∧
    judgment (distributedZeroIssue 2 2) = "qualified" := by decide +kernel

#guard match assessFormation (zeroFounderControl 79) with
  | .ok (.pendingZeroOwners [1] _ (.taxable _ [t]) (some (.qualified [q]))) =>
    t.assetResults == [(0,60,100)] && q.aggregateStockBasis == 40
  | _ => false
def twoTracedZeroRights (otherClass : Nat) (elect : Bool) : Transferor :=
  { founder 1 0 50 with
    lots := [asset 1 0 50, asset 3 0 20]
    reduceStock := elect
    zeroValueFacts := some [⟨1,.exchangedForStock 1 1,none⟩,⟨3,.exchangedForStock otherClass 1,none⟩] }

private def twoZeroClassPosting (elect : Bool) : Option Settlement := do
  let x := caseOf [founder 0 100 40, twoTracedZeroRights 2 elect]
    [⟨0,0,78,1⟩,⟨1,1,1,1⟩,⟨1,2,1,1⟩,⟨2,0,20,1⟩]
  let result ← (assessExact x).toOption
  let .qualified [companion,owner] := result.result | none
  if companion.lots.map (·.recognized) == [0] then some owner else none

theorem twoZeroClassBasis_exact :
    (twoZeroClassPosting false).any (fun b =>
      b.aggregateStockBasis == 70 && b.lots.map (·.recognized) == [0,0] &&
      b.lots.map (·.corporateBasis) == [0,0] && b.stockClasses.isEmpty &&
      b.zeroValueClassBasisReview.any (·.code == "zeroValueClassBasis") &&
      b.zeroValueClassBasisBounds == some ⟨70,0,70,[⟨1,1,0⟩,⟨2,1,0⟩]⟩) = true ∧
    (twoZeroClassPosting true).any (fun b =>
      b.aggregateStockBasis == 0 && b.lots.map (·.recognized) == [0,0] &&
      b.lots.map (·.corporateBasis) == [50,20] && b.stockClasses == [(1,1,0),(2,1,0)] &&
      b.zeroValueClassBasisReview.isNone && b.zeroValueClassBasisBounds.isNone) = true := by
  constructor <;> cbv

private def positiveClassPosting : Option (Nat × Settlement) := do
  let holder := {twoTracedZeroRights 2 false with
    lots := [asset 1 0 50, asset 3 0 20, asset 4 100 40]
    stockValue := 100
    issuedClasses := [⟨3,1,100⟩]}
  let x := caseOf [holder] [⟨1,1,1,1⟩,⟨1,2,1,1⟩,⟨1,3,1,0⟩]
  let result ← (assessExact x).toOption
  let .qualified [b] := result.result | none
  return (result.denominator,b)

theorem positiveClassBasis_exact :
    positiveClassPosting.any (fun (units,b) =>
      b.stockClasses == [(3,1,110*units),(1,1,0),(2,1,0)] &&
      b.zeroValueClassBasisReview.isNone && b.zeroValueClassBasisBounds.isNone) = true := by
  cbv

#guard match assessFormation (caseOf [twoTracedZeroRights 1 true] [⟨1,1,2,1⟩]) with
  | .ok (.qualified [b]) => b.aggregateStockBasis == 0 &&
      b.lots.map (·.corporateBasis) == [50,20] && b.stockClasses == [(1,2,0)]
  | _ => false

#guard match assessFormation (caseOf [twoTracedZeroRights 1 true] [⟨1,1,1,1⟩]) with
  | .error r => r.code == "zeroValueStockTrace"
  | _ => false

#guard match assessFormation (caseOf [{twoTracedZeroRights 1 false with
    zeroValueFacts := some [⟨1,.exchangedForStockAsPackage [1,3] [(1,1)],none⟩,⟨3,.conveyed,none⟩]}]
    [⟨1,1,1,1⟩]) with
  | .ok (.qualified [b]) => b.aggregateStockBasis == 70 && b.stockClasses == [(1,1,70)]
  | _ => false

def corporateDistributionZeroCompanion (post voteDistribution : Nat) : Option (List Int) := do
  let x := zeroFounderControl post
  let ds := if voteDistribution == 0 then [] else [⟨0,2,0,voteDistribution,none⟩]
  let .pendingZeroOwners [1] _ low high ← (assessFormation {x with distributions := ds}).toOption | none
  let gain := fun (r : FormationResult) => match r with
    | .taxable _ [t] => t.assetResults.head?.map fun (_,g,_) => g
    | .qualified [q] => q.lots.head?.map fun b => Int.ofNat b.recognized
    | _ => none
  (low :: high.toList).mapM gain

#guard corporateDistributionZeroCompanion 77 0 == some [60]
#guard corporateDistributionZeroCompanion 77 2 == some [60,0]
#guard corporateDistributionZeroCompanion 78 2 == some [0]

/-- Additional shares issued to owner 2 count only in the ordinary view.
The two positive-value corporations have 78 shares between them. -/
def zeroOwner355Cases (later : Nat) : Option (List (Bool × Bool)) := do
  let table := fun n => [⟨0,0,40,1⟩,⟨1,0,2,1⟩,⟨2,0,1+n,1⟩,⟨3,0,38,1⟩,⟨4,0,19,1⟩]
  let zero := fun id => {founder id 0 50 with zeroValueFacts := some [⟨id,.conveyed,none⟩]}
  let x := caseOf [founder 0 40 10,zero 1,zero 2,founder 3 38 18] (table later)
  let .pendingZeroControlViews _ _ _ _ _ rows ← (assessFormation {x with
    distributor355 := some 0, qualified355ControlTable := some (table 0),
    ordinary355ControlTable := some (table later)}).toOption | none
  return rows.map fun (ordinary,special,_,_) => (ordinary,special)

#guard zeroOwner355Cases 0 == some [(false,false),(true,true)]
#guard zeroOwner355Cases 10 == some [(false,false),(false,true),(true,false),(true,true)]

def zeroWithCashSeller : Exchange :=
  let x := zeroFounderControl 79
  {x with parties := x.parties ++ [{founder 2 20 8 with stockValue := 0,cash := 20}]}
#guard match assessFormation zeroWithCashSeller with
  | .ok (.pendingZeroOwners [1] _ (.taxable _ [_,s]) (some (.mixed [q] [t]))) =>
    s.assetResults == [(2,12,20)] && t.assetResults == s.assetResults && q.aggregateStockBasis == 40
  | _ => false
#guard match assessFormation (zeroFounderControl 80) with
  | .ok (.pendingZeroOwners [1] _ (.qualified [q]) none) => q.aggregateStockBasis == 40
  | _ => false
#guard match assessFormation (zeroFounderControl 78) with
  | .ok (.pendingZeroOwners [1] _ (.taxable _ [t]) none) => t.assetResults == [(0,60,100)]
  | _ => false

def debtCreditor : Transferor := {
  id := 1, stockValue := 0, lots := [], nonsecurityClaim := 16, accruedInterest := 5,
  issuerDebtFacts := some {
    adjustedIssuePrice := some 20, creditorBasis := some 19
    interestPreviouslyIncluded := some 2, excludedCancellation := some 1}}
def debtAt (n : Nat) := caseOf [founder 0 100 40,debtCreditor] [⟨0,0,n,1⟩,⟨1,0,100-n,1⟩]
def debtExpected : IssuerDebtPosting := ⟨16,5,some (-3),some 3,some 4,some 3,none,none,none⟩
#guard match form (debtAt 79) with
  | .ok (.taxable _ [p,c]) => p.assetResults == [(0,60,100)] && c.stockCost == 21 && c.issuerDebt == some debtExpected
  | _ => false
#guard match form (debtAt 80) with
  | .ok (.qualified [p,c]) => p.aggregateStockBasis == 40 && c.issuerDebt == some debtExpected
  | _ => false

def premiumExchange := {(fatherDebt (some 5700)) with founderTransfers := [{
  payer := 0, recipient := 1, shares := 60, purpose := .debtPayment,
  principalDischarged := some 5900, creditorBasis := some 5700, repurchase := some ⟨5800,some 100⟩}]}
#guard match postings premiumExchange with
  | some (p :: _) => p.outgoingFounderTransfers.any fun e =>
    e.repurchasePremium == 200 && e.currentlyDeductiblePremium == some 100 &&
    e.creditorRealizedGain == some 300 && e.payerRealizedGain == 3000
  | _ => false

def jointRelatedExchange (owned debt : Nat) (acquisitionDebt : Bool) : Exchange := {
  date := 20250630
  holdings := [⟨0,0,owned,1⟩,⟨1,0,100-owned,1⟩]
  parties := [{
    id := 0, stockValue := 150-debt, debt, debtAllocation := [(0,debt),(1,0)]
    lots := [⟨0,.security 8 0,50,30,true,20200101⟩,asset 1 100 40]}]
  relatedAcquisition := some {
    owner := 0, lot := 0, issuer := 8, acquirer := 9
    issuerInAcquirer := stake304 0 0, sellersInIssuer := stake304 60 60, sellersInAcquirer := stake304 owned owned
    debts := if debt == 0 then [] else [⟨debt,acquisitionDebt,false,false⟩]}}
#guard blocks (jointRelatedExchange 80 0 false) == some [(0,30,30),(0,40,40)]
#guard judgment (jointRelatedExchange 79 0 false) == "taxable"
#guard blocks (jointRelatedExchange 80 20 true) == some [(0,10,30),(0,40,40)]
private def jointDebtPriority (n : Nat) (acquisitionDebt : Bool) :=
  match assessFormation (jointRelatedExchange n 20 acquisitionDebt) with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption p) (.undeterminedLeg r)) =>
    some (p.priority.redemptionProperty, p.priority.acquisitionDebtOutside304, r.code)
  | _ => none
#guard jointDebtPriority 79 true == some (20,0,"combinedRelatedAcquisition")
#guard jointDebtPriority 80 false == some (20,0,"combinedRelatedAcquisition")

def ratableCash304 : Exchange := {
  date := 20250630, holdings := [⟨0,0,80,1⟩,⟨2,0,20,1⟩]
  parties := [{id := 0, stockValue := 120, cash := 30, issuedClasses := [⟨0,80,120⟩]
               lots := [⟨0,.security 4 0,50,10,true,20200101⟩, asset 1 100 95]}]
  relatedAcquisition := some {sale304Facts with
    ratableCashExchange := true, individualSeller := some true
    sellersInIssuer := stake304 100 100, sellersInAcquirer := stake304 80 80
    redemption := some ⟨⟨100,100⟩,⟨80,100⟩,⟨100,100⟩,⟨80,100⟩,true,false,some false,none,none⟩}}
#guard match form ratableCash304 with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption p) (.qualified [q])) =>
    p.acquiringDividend == some 10 && q.lots.map (·.recognized) == [0,5] &&
    q.lots.map (·.corporateBasis) == [10,100] && q.stockClasses == [(0,80,90)]
  | _ => false

private def pendingJointCorporate304 (votes : Nat) (sellerType : Option Bool) (ep : Option Nat) :
    Exchange := {ratableCash304 with
  holdings := [⟨0,0,votes,1⟩,⟨2,0,100-votes,1⟩]
  parties := ratableCash304.parties.map fun p => {p with issuedClasses := [⟨0,votes,120⟩]}
  relatedAcquisition := ratableCash304.relatedAcquisition.map fun a => {a with
    individualSeller := sellerType, acquiringAvailableEP := ep, issuingAvailableEP := some 0}}

#guard ([(some false,some 10),(none,none),(some false,some 0)] :
    List (Option Bool × Option Nat)).all fun (seller,ep) =>
  match assessExact {pendingJointCorporate304 80 seller ep with auditSection351 := some true} with
  | .ok ⟨1,.stockPurchaseWithFormation (.relatedRedemption r)
      (.pendingRedemptionBasis [q] 0 80 90 issue []),_⟩ =>
    r.acquiringDividend == ep && r.beforeRedemptionBasis == some 90 &&
    r.returnedBasis == (if ep == some 10 then some 0 else none) &&
    issue.code == "jointRedemptionBasis304" && q.exchangeGain.any (·.section351b == 5) &&
    q.section351Trace.any (fun t => t.cash == 20 && t.control.passes) && q.lots.map (·.corporateBasis) == [10,100]
  | _ => false

#guard match assessExact (pendingJointCorporate304 79 (some false) (some 10)) with
  | .ok ⟨1,.stockPurchaseWithFormation (.relatedRedemption r)
      (.pendingJointRedemption 0 [(1,5,100)] issue),_⟩ =>
    r.acquiringDividend == some 10 && r.acquiredLotBasis.isNone &&
    issue.code == "jointRedemptionBasis304"
  | _ => false

/-- The related-stock seller holds one common block. Only the other founder
receives nonqualified preferred. Its taxable posting survives the redemption. -/
def mixedRatable304 : Exchange := {ratableCash304 with
  relatedAcquisition := ratableCash304.relatedAcquisition.map fun (a : RelatedAcquisition) => {a with sellersInAcquirer := stake304 80 75}
  holdings := ratableCash304.holdings ++ [⟨1,1,10,0⟩]
  parties := ratableCash304.parties ++ [{(founder 1 10 4) with lots := [asset 2 10 4], stockValue := 0, nonqualifiedPreferred := 10}]}

#guard match assessFormation mixedRatable304 with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.mixed [seller] [other])) =>
    r.acquiringDividend == some 10 && seller.aggregateStockBasis == 90 &&
    other.assetResults == [(2,6,10)]
  | _ => false

-- Same aggregate basis, two redeemed blocks of equal value. One has zero basis.
def twoRedemptionBlocks : Exchange := {ratableCash304 with
  relatedAcquisition := ratableCash304.relatedAcquisition.map fun (a : RelatedAcquisition) => {a with
    acquiringAvailableEP := some 2, issuingAvailableEP := some 3
    redemptionSchedule := some (.identified [⟨7,5,0,5⟩,⟨8,5,5,5⟩,⟨9,120,85,0⟩])}}
#guard match assessExact twoRedemptionBlocks with
  | .ok ⟨d,.stockPurchaseWithFormation (.relatedRedemption p) (.qualified [q]),_⟩ =>
    d == 2 && p.returnedBasis == some 5 && p.gainAboveBasis == some 5 &&
      q.aggregateStockBasis == 175 && q.lots.map (·.corporateBasis) == [20,200]
  | _ => false

def courtPayment (n b : Nat) : CourtPayment := {
  claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := n,
  assets := [⟨0,n,b⟩], claim := some ⟨n+10,n+5,false,true,none,some true⟩}
def courtExchange (n b : Nat) := {
  caseOf [{founder 0 100 40 with issuedClasses := [⟨0,100,100⟩]},founder 1 20 15]
    [⟨0,0,100-n,1⟩,⟨1,0,20,1⟩,⟨2,0,n,1⟩] with
  bankruptcyStockForDebt := true, courtPayments := some [courtPayment n b]}
/-- A transitory underwriter introduces a $20 cash subscriber in the retained
court exchange. One share transferred to the creditor moves control below 80%. -/
def courtTransitorySubscriberBoundary : Bool := Id.run do
  let transaction := fun paid =>
    let base := courtExchange paid 10
    {base with
      parties := base.parties.take 1
      cashUnderwritings := [⟨1,9,8,20,0,20,false,true,none⟩]}
  let .ok (.courtPlan (some false) [first] (.qualified [debtor,buyer])) :=
    assessFormation (transaction 24) | return false
  let .ok (.courtPlan (some false) [second] (.taxable _ [taxed,cash])) :=
    assessFormation (transaction 25) | return false
  return first.assets.map (·.recognized) == [some 14] &&
    second.assets.map (·.recognized) == [some 15] &&
    debtor.aggregateStockBasis == 30 && buyer.aggregateStockBasis == 20 &&
    taxed.assetResults == [(0,45,75)] && cash.assetResults == [(8,0,20)]
#guard courtTransitorySubscriberBoundary

-- 96/120 shares belong to the two remaining property transferors.
#guard match form (courtExchange 24 10) with
  | .ok (.courtPlan (some false) [c] (.qualified [a,b])) =>
    c.stockValue == 24 && c.assets.map (·.recognized) == [some 14] &&
    c.creditorRecognized == some (-5) && c.creditorStockBasis == some 24 &&
    c.grossDischarge == some 10 && c.taxableDischarge == some 0 &&
    a.aggregateStockBasis == 30 && b.aggregateStockBasis == 15
  | _ => false
#guard match form (courtExchange 25 10) with
  | .ok (.courtPlan (some false) [c] (.taxable _ [a,b])) =>
    c.assets.map (·.corporateBasis) == [some 25] && a.assetResults == [(0,45,75)] &&
    b.assetResults == [(1,5,20)]
  | _ => false

/-- A new outsider vote dilutes the property contributors from 96/120 to
96/121. Only the distributing debtor is entitled to ignore that issue. -/
def court355MixedAmounts : Bool := Id.run do
  let base := courtExchange 24 10
  let ordinary := base.holdings ++ [⟨3,0,1,1⟩]
  let facts := {base with
    holdings := ordinary, distributor355 := some 0
    qualified355ControlTable := some base.holdings, ordinary355ControlTable := some ordinary}
  let .ok (.courtPlan (some false) [payment] (.mixed [debtor] [founder])) := assessFormation facts
    | return false
  return payment.assets.map (·.recognized) == [some 14] &&
    debtor.owner == 0 && debtor.lots.map (·.recognized) == [0] &&
    debtor.aggregateStockBasis == 30 && founder.owner == 1 && founder.assetResults == [(1,5,20)]

#guard court355MixedAmounts

/-- A founder's unresolved loss on the ordinary view leaves the distributor's
retained exchange and the cost of the founder's machine determined. -/
def court355SeparateLoss : Bool := Id.run do
  let base := courtExchange 24 10
  let ordinary := base.holdings ++ [⟨3,0,1,1⟩]
  let facts := {base with
    holdings := ordinary, distributor355 := some 0
    qualified355ControlTable := some base.holdings, ordinary355ControlTable := some ordinary
    parties := base.parties.map fun p =>
      if p.id == 1 then {p with lots := [asset 1 20 30], allowableLossLots := []} else p}
  let .ok (.courtPlan (some false) [payment] (.mixed [debtor] [founder])) := assessFormation facts
    | return false
  let [loss] := founder.assetLossReviews | return false
  return payment.assets.map (·.recognized) == [some 14] &&
    debtor.owner == 0 && debtor.lots.map (·.recognized) == [0] &&
    debtor.aggregateStockBasis == 30 && founder.owner == 1 && founder.assetResults.isEmpty &&
    loss.lot == 1 && loss.realized == -10 && loss.corporateBasis == 20 &&
    loss.lossReview.code == "allowableLoss"

#guard court355SeparateLoss

def courtRetainedNote (paid : Nat) : Exchange :=
  let note : FinancedLot := ⟨3,20,0,0,0,0,.eligible,[⟨20270630,20,2⟩],none⟩
  let debtor := {founder 0 paid 8 with
    lots := [asset 0 paid 8,asset 3 100 40],
    stockValue := 80+paid, issuedClasses := [⟨0,80+paid,80+paid⟩], otherBoot := 20,
    purchaseNote := some ⟨20270630,true,[FinancedLot.unfinanced 0,note],none⟩}
  {caseOf [debtor] [⟨0,0,80,1⟩,⟨2,0,paid,1⟩] with
   bankruptcyStockForDebt := true, courtPayments := some [courtPayment paid 8], courtRetainedConsideration := some [0]}
#guard match assessFormation (courtRetainedNote 21) with
  | .ok (.courtPlan (some false) [c] (.taxable _ [r])) =>
    c.assets.map (·.recognized) == [some 13] && r.installment.map (·.lot) == [3] &&
    r.installment.any (fun n => n.closingGain == 48 && n.years.map (·.gain) == [48,12])
  | _ => false

def fullCourt (g : Bool) : Exchange := {
  date := 20250630, parties := [{founder 0 100 40 with issuedClasses := [⟨0,100,100⟩]}],
  holdings := [⟨2,0,100,1⟩], bankruptcyStockForDebt := true, bankruptcyStockUsed := some 100,
  reorganizationPlan := g, courtG := if g then some {
    corporatePartiesAndContinuity := true, courtApprovedPlan := true
    substantiallyAllAssets := true, distributesAllProperties := true} else none,
  courtPayments := some [{courtPayment 100 40 with claim := some ⟨110,90,true,true,none,none⟩}]}
#guard match form (fullCourt true) with
  | .ok (.courtPlan (some true) [c] _) => c.assets.map (·.recognized) == [some 0] &&
    c.assets.map (·.corporateBasis) == [some 40] && c.creditorRealized == some 10 &&
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 90
  | _ => false
#guard match form (fullCourt false) with
  | .ok (.courtPlan (some false) [c] _) => c.assets.map (·.recognized) == [some 60] &&
    c.assets.map (·.corporateBasis) == [some 100] && c.creditorRecognized == some 10 &&
    c.creditorStockBasis == some 100
  | _ => false

def courtWarrantExchange (g : Bool) : Exchange :=
  let debtor := {founder 0 100 40 with
    stockValue := 80, issuedClasses := [⟨0,80,80⟩], issuerPurchaseRights := some ⟨0,20⟩}
  let pay := {courtPayment 80 32 with
    commonWarrantAssets := some [⟨0,20,8⟩], claim := some ⟨110,60,true,true,none,none⟩}
  {fullCourt g with
    parties := [debtor], holdings := [⟨2,0,80,1⟩], bankruptcyStockUsed := some 80, courtPayments := some [pay]}

def courtWarrantOutcome : Bool :=
  match assessFormation (courtWarrantExchange true), assessFormation (courtWarrantExchange false) with
  | .ok (.courtPlan (some true) [g] _), .ok (.courtPlan (some false) [c] (.taxable _ [r])) =>
    g.creditorRecognized == some 0 && g.creditorStockBasis == some 48 &&
    g.creditorWarrantBasis == some 12 && g.grossDischarge == some 10 &&
    c.creditorRecognized == some 40 && c.assets.map (·.recognized) == [some 48] &&
    r.assetResults == [(0,12,20)]
  | _,_ => false

#guard courtWarrantOutcome

def metalTransfer (v : Nat) (active : Option Bool) : Exchange := {
  caseOf [{founder 0 v 20 with lots := [{asset 0 v 20 with exposure := .preciousMetal 79 active}]},
          founder 1 (100-v) 10] [⟨0,0,v,1⟩,⟨1,0,100-v,1⟩] with
  investment := {laterDiversification := true}}
/-- The father transfers investment metal under a fixed-amount contract. The other
transferor contributes operating property after the statutory cutoff. -/
def protectedMetal : Exchange := Id.run do
  let x := metalTransfer 81 (some false)
  let c : InvestmentContract := ⟨19970608,true,true,true,true⟩
  return {x with parties := x.parties.map fun p => if p.id == 0 then {p with investmentContract := some c} else p}
#guard match assessFormation protectedMetal with
  | .ok (.mixed [deferred] [sold]) => deferred.owner == 0 && deferred.aggregateStockBasis == 20 &&
    sold.owner == 1 && sold.assetResults == [(1,9,19)]
  | _ => false
/-- One share and $6 cash buy $81 of covered metal and $19 of uncovered
equipment. The contract assigns $2 of the cash to the metal. -/
def mixedContractBlock : Exchange := {
  date := 20250630, holdings := [⟨0,0,1,1⟩],
  parties := [{
    id := 0, stockValue := 94, cash := 6, issuedClasses := [⟨0,1,94⟩],
    lots := [⟨0,.preciousMetal 79 (some false),81,20,true,20200101⟩,asset 1 19 10],
    investmentContract := some ⟨19970608,true,true,true,true⟩, investmentContractLots := some [0],
    investmentContractPrice := some {cash := some 2}}],
  investment := {laterDiversification := true}}
#guard match assessFormation mixedContractBlock with
  | .ok (.mixed [q] [t]) => q.owner == t.owner && q.lots.map (·.recognized) == [2] &&
    q.contractStockBlocks == [⟨0,79,94,79,20⟩] && t.contractStockBlocks == [⟨0,15,94,15,15⟩] &&
    t.assetResults == [(1,9,19)]
  | _ => false

/-- Same $99 of stock and $1 warrant in both transfers. The contract
assigns the warrant to one of the two specifically identified parcels. -/
def contractWarrantResult (covered : Nat) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let x := {mixedContractBlock with parties := mixedContractBlock.parties.map fun p => {p with
    stockValue := 99, cash := 0, issuedClasses := [⟨0,1,99⟩], issuerPurchaseRights := some ⟨0,1⟩,
    investmentContractPrice := some {coveredRights := some ⟨0,covered⟩}}}
  let .mixed [q] [t] ← (assessFormation x).toOption | none
  let [lot] := q.lots | none
  return (lot.recognized,lot.corporateBasis,q.bootPropertyBasis,← t.bootPropertyBasis,t.stockCost)
#guard contractWarrantResult 1 == some (1,21,1,0,19)
#guard contractWarrantResult 0 == some (0,20,0,1,18)

/-- The indexed preference costs $1 and either comes from the old written
agreement or from the independent equipment purchase. Report its qualified
stock value on the metal exchange in the evaluator's exact monetary unit. -/
def contractPreferredValue (old : Bool) : Option Nat := do
  let n := if old then 1 else 0
  let issue : PreferredIssue := {
    stockClass := 1, shares := 1, value := 1,
    limitedPreferred := true, noMeaningfulGrowth := true, indexedRate := true,
    acquiredOrRelinquishedIssuerTradable := false, plannedTradability := false,
    rights := [], bindingContractShares := some n}
  let x := {mixedContractBlock with
    holdings := [⟨0,0,99,1⟩,⟨0,1,1,0⟩],
    parties := mixedContractBlock.parties.map fun p => {p with
      stockValue := 99, cash := 0, issuedClasses := [⟨0,99,99⟩], preferredIssues := [issue],
      investmentContractPrice := some {classShares := some ([(0,81-n)] ++ (if old then [(1,1)] else []))}}}
  let r ← (assessExact x).toOption
  let .mixed [q] [_] := r.result | none
  return ((q.contractStockBlocks.find? (·.stockClass == 1)).elim 0 (·.value))/r.denominator

#guard contractPreferredValue false == some 0
#guard contractPreferredValue true == some 1

#guard judgment (metalTransfer 80 (some false)) == "qualified"
#guard judgment (metalTransfer 81 (some false)) == "taxable"
#guard judgment (metalTransfer 81 (some true)) == "qualified"
#guard judgment (metalTransfer 80 none) == "qualified"
#guard judgment (metalTransfer 81 none) == "review"

def poolPortfolio (owner : Nat) := (⟨owner,.interest owner 0 .ric,100⟩ : Position)
def fundProfile (i : Nat) : PortfolioProfile := {
  exposure := (poolPortfolio i).exposure, referenceValue := 100,
  parts := (List.range 10).map fun j => ⟨.issuer (i*10+j),10⟩}
def investmentPools := [poolPortfolio 0,poolPortfolio 1]
#guard testInvestment investmentPools == none
#guard testInvestment investmentPools {portfolioProfiles := some [fundProfile 0,fundProfile 1]} == some false
#guard testInvestment investmentPools {
    portfolioProfiles := some [fundProfile 0,fundProfile 1], issuerGroups := some [(0,7),(1,7)]} == some true
#guard testInvestment [stock 0 0 0 100,poolPortfolio 1] == some true

def subBalance : EntityAssets := ⟨2,[⟨.operating 0,100⟩]⟩
def subStake (votes : Nat) : SubsidiaryStake := ⟨1,2,⟨votes,100⟩,⟨40,100⟩,⟨40,100⟩⟩
def subsidiaryTest (votes : Nat) : Exchange := {
  caseOf [{founder 0 82 35 with lots := [⟨0,.security 2 0,82,35,true,20200101⟩]},
          founder 1 18 10] [⟨0,0,82,1⟩,⟨1,0,18,1⟩] with
  investment := {subsidiaryStructure := some ⟨1,[subBalance],[subStake votes]⟩}}
#guard judgment (subsidiaryTest 49) == "taxable"
#guard judgment (subsidiaryTest 50) == "qualified"

-- Explicit corporate shares enter §304. A note from the same issuer cannot.
private def saleInstrument (k : InstrumentKind) := Id.run do
  let x := stockSale304 sale304Facts
  return {x with parties := x.parties.map fun p =>
    {p with lots := p.lots.map fun l => {l with exposure := .instrument k 4 0 .investment}} : Exchange}
#guard judgment (saleInstrument .corporateStock) == "relatedRedemption"
#guard (match assessFormation (saleInstrument .debt) with | .error r => r.code | _ => "") == "relatedIssuer"

def businessExpense : AssumedExpense := {
  id := 4, price := 20, expense := 20, previouslyDeducted := 0, sellerPrice := .closing,
  sellerMethod := .accrual (.dated 20250101) .afterReport,
  buyerMethod := .accrualPaymentLiability (.dated 20250101), payment := .dated 20250930,
  expresslyAssumed := true, businessExpense := true}

def expenseExchange (shares : Nat) : Exchange := {
  date := 20250630, parties := [{
    id := 0, stockValue := 80, deductibleDebt := 20,
    lots := [⟨0,.operating 0,100,40,true,20200101⟩],
    expenseSchedule := some ⟨20251231,true,false,.relativeValues,[businessExpense]⟩}],
  holdings := [⟨0,0,shares,1⟩,⟨1,0,100-shares,1⟩]}

#guard match form (expenseExchange 79) with
  | .ok (.taxable _ [p]) =>
    p.assetResults == [(0,60,80)] &&
    (p.expenseAssets.bind (·.head?)).map (·.throughReport.corporateBasis) == some ⟨100,100⟩ &&
    (p.expensePostings.bind (·.head?)).map (·.closing.sellerDeduction) == some ⟨20,20⟩
  | _ => false
#guard match form (expenseExchange 80) with
  | .ok (.qualified [p]) => p.lots.map (fun l => (l.recognized,l.corporateBasis)) == [(0,40)]
  | _ => false

def mortgageSale : Exchange := {
  date := 20250630
  parties := [{
    id := 0, stockValue := 0, otherBoot := 3000, debt := 6000,
    lots := [⟨0,.operating 0,9000,4400,true,20200101⟩],
    purchaseNote := some ⟨20280630,false,[⟨0,3000,6000,0,600,0,.eligible,[⟨20260630,1000,240⟩],none⟩],none⟩}]
  holdings := [⟨1,0,100,1⟩]}

#guard match assessFormation mortgageSale with
  | .ok (.taxable _ [p]) => p.assetResults == [(0,1000,9000)] &&
    (p.installment.head?.map (fun r => (r.contractPrice,r.years.map (·.gain)))) == some (4000,[1000,1000])
  | _ => false

def domesticAndInboundNote : Exchange :=
  let x := smithNote
  let imported := founder 1 25 35
  {x with
    parties := x.parties ++ [imported]
    holdings := [⟨0,0,80,1⟩, ⟨1,0,20,1⟩]
    international := some {
      foreignAcquirer := false, additionalRegime := false
      owners := [⟨0,true,[⟨0,true,true,.noOutboundTransfer,none,none,none,none⟩],false⟩,
                 ⟨1,false,[⟨1,false,true,.noOutboundTransfer,none,none,none,none⟩],false⟩]}}
#guard match assessFormation domesticAndInboundNote with
  | .ok (.qualified [d,f]) => d.installment.any (fun n => n.closingGain == 4000) &&
      d.lots.map (·.corporateBasis) == [8000] && f.lots.map (·.corporateBasis) == [25] &&
      f.aggregateStockBasis == 35
  | _ => false

/-- Reg. §1.362-3(f), Example 6(iii)–(iv), one parcel throughout. -/
def exemptParcel (elect : Bool) : Exchange :=
  let parcel : InternationalLot := {
    lot := 0, subjectBefore := false, subjectAfter := true, rule := .noOutboundTransfer,
    debtFinancedBefore := some ⟨40,200,200,true⟩}
  {date := 20251231
   parties := [{(founder 0 150 200) with reduceStock := elect}]
   holdings := [⟨0,0,150,1⟩]
   international := some {
     foreignAcquirer := false, additionalRegime := false
     owners := [⟨0,true,[parcel],false⟩]}}

#guard [false,true].all fun elect => match assessFormation (exemptParcel elect) with
  | .ok (.qualified [q]) => q.lots.map (·.corporateBasis) == [if elect then 160 else 150] &&
    q.aggregateStockBasis == (if elect then 190 else 200) && q.lossDuplicationLots == [0] &&
    q.internationalLots.map (·.importationAmounts) == [⟨160,160,120⟩]
  | _ => false

def importedExchange : Exchange := {
  date := 20250630
  parties := [{
    id := 0, lots := [⟨0,.operating 0,150,40,true,20200101⟩,⟨1,.operating 1,30,120,true,20200101⟩],
    stockValue := 180, reduceStock := true},
    {id := 1, lots := [⟨2,.operating 2,20,140,true,20200101⟩], stockValue := 20}]
  holdings := [⟨0,0,90,1⟩,⟨1,0,10,1⟩]
  international := some {
    foreignAcquirer := false, additionalRegime := false
    owners := [⟨0,false,[⟨0,false,true,.noOutboundTransfer,none,none,none,none⟩,⟨1,true,true,.noOutboundTransfer,none,none,none,none⟩],false⟩,
               ⟨1,false,[⟨2,false,true,.noOutboundTransfer,none,none,none,none⟩],false⟩]}}

#guard match assessFormation importedExchange with
  | .ok (.qualified [a,b]) => a.aggregateStockBasis == 70 && b.aggregateStockBasis == 140 &&
    a.lots.map (·.corporateBasis) == [150,120] && b.lots.map (·.corporateBasis) == [20]
  | _ => false

-- Treasury Reg. §1.362-4(h), Example 3. Y's shareholders take
-- exchanged bases in X. Y's $40 inside loss survives the merger.
def mergerWithContributor : Exchange := {
  date := 20250630, parties := [founder 0 130 120, founder 1 210 250],
  holdings := [⟨0,0,130,1⟩,⟨2,0,210,1⟩], reorganizationPlan := true,
  assetPlan := some {
    target := 1, acquirer := 3, stockClass := 0, statutoryMerger := some true, commonRequirements := some true,
    shareholders := [⟨2,210,0,[],[],[⟨5,210,150,none⟩],some false,none,none,none⟩]}}

#guard match assessFormation mergerWithContributor with
  | .ok (.directReorganization r (some (.qualified [a]))) =>
    r.acquiredAssets == [⟨1,250⟩] && (r.shareholders.flatMap (·.blocks)).map (·.replacementBasis) == [150] &&
    a.aggregateStockBasis == 120 && a.lots.map (·.corporateBasis) == [120]
  | _ => false

private def acquisitiveLiabilityCase (merger : Bool) : Exchange :=
  let target := {founder 1 480 40 with stockValue := 400, debt := 80, issuedClasses := [⟨0,40,400⟩]}
  let contributor := {founder 0 100 40 with issuedClasses := [⟨0,10,100⟩]}
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 3, stockClass := 0, statutoryMerger := some true, commonRequirements := some true
    shareholders := [⟨2,40,0,[],[],[⟨5,400,150,none⟩],some false,none,none,none⟩]}
  {caseOf [target,contributor] [⟨0,0,40,1⟩,⟨2,0,40,1⟩,⟨8,0,20,1⟩] with
    reorganizationPlan := merger
    assetPlan := if merger then some plan else none
    distributions := if merger then [] else [⟨1,2,0,40,none⟩]}

theorem acquisitive_liability_differs_from_351_only :
    (match assessFormation (acquisitiveLiabilityCase true) with
     | .ok (.directReorganization r (some (.qualified [_]))) =>
       r.targetExchangeGain == some 0 && r.acquiredAssets == [⟨1,40⟩]
     | _ => false) = true ∧
    (match assessFormation (acquisitiveLiabilityCase false) with
     | .ok (.qualified [target,_]) =>
       target.exchangeGain.any (·.section357c == 40) && target.lots.map (·.corporateBasis) == [80]
     | _ => false) = true := by decide +kernel

private def leveragedInstallmentIssue : Exchange :=
  let financing : FinancedLot := ⟨0,10,70,0,0,0,.eligible,[⟨20270630,10,0⟩],none⟩
  let seller := {founder 0 100 40 with
    stockValue := 20
    debt := 70
    otherBoot := 10
    purchaseNote := some ⟨20270630,true,[financing],none⟩}
  caseOf [seller]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem leveraged_installment_preserves_current_excess :
    (match assessFormation leveragedInstallmentIssue with
     | .ok (.qualified [p]) =>
       p.exchangeGain.any (fun g => g.section351b == 10 && g.section357c == 30) &&
       p.aggregateStockBasis == 0 && p.lots.map (·.corporateBasis) == [70] &&
       p.installment.any (fun n => n.closingGain == 30 && n.issueNoteBasis == 0 &&
         n.years.map (·.gain) == [30,10])
     | _ => false) = true := by cbv

/-- Treasury Reg. §15a.453-1(c)(3)(ii), Example 2, in thousands. -/
def lowFirstHarvest : Earnout := {
  lot := 0, rightValue := some 6000, qualifyingDebt := 0, sellingCosts := 0, recapture := 0,
  terms := .fixedTerm 2025 [1,1,1,1,1], ended := false,
  years := [⟨2025,900,0,none⟩,⟨2026,1500,0,none⟩]}

#guard match postEarnout lowFirstHarvest 2025 6000 5000 with
  | .ok p => p.years.map (·.basisRecovered) == [900,1100] && p.years.map (·.gain) == [0,400]
  | _ => false

def noteRedemption : Exchange :=
  let x := stockSale304 sale304Facts
  let terms : FinancedLot := ⟨0,30000,0,0,0,0,.eligible,[⟨20270630,30000,1500⟩],none⟩
  {x with parties := x.parties.map fun p =>
    {p with cash := 20000, otherBoot := 30000, purchaseNote := some ⟨20270630,false,[terms],none⟩}}

#guard match assessFormation noteRedemption with
  | .ok (.relatedRedemption r) => r.acquiringDividend == some 35000 &&
    r.redemptionNote.any (fun n => n.issueNoteBasis == 30000 && n.years.map (·.gain) == [0,0])
  | _ => false

def courtWithProperty : Exchange :=
  let x := fullCourt true
  let p : Transferor := {founder 0 120 40 with
    stockValue := 100, otherBoot := 20, issuedClasses := [⟨0,100,100⟩], distributedAssets := some [⟨51,20,8⟩]}
  let c : CourtPayment := {courtPayment 100 40 with
    assets := [⟨0,120,40⟩], propertyLots := some [51], claim := some ⟨130,110,true,true,none,none⟩}
  {x with parties := [p], courtPayments := some [c]}

#guard match assessFormation courtWithProperty with
  | .ok (.courtPlan (some true) [c] _) =>
    c.stockValue == 100 && c.creditorStockBasis == some 100 && c.creditorRecognized == some 10 &&
    c.creditorProperty.map (·.corporateRealized) == [12]
  | _ => false

def directCompanionOrdinaryBoot (outsidePlan : Option Bool) : Exchange :=
  let subscriber := {founder 0 100 40 with
    stockValue := 80
    otherBoot := 20
    issuedClasses := [⟨0,8,80⟩]
    distributedAssets := some [⟨32,20,6⟩]}
  let target := {founder 1 210 100 with issuedClasses := [⟨0,21,210⟩]}
  let holder : MergerShareholder := {
    owner := 2, sharesReceived := 21, cash := 0, acquirerLots := [],
    targetProperty := [], blocks := [⟨1,210,150,none⟩]}
  let x := caseOf [subscriber,target] [⟨0,0,59,1⟩,⟨2,0,21,1⟩,⟨8,0,20,1⟩]
  let plan : DirectAssetPlan := {
    target := 1
    acquirer := 9
    stockClass := 0
    statutoryMerger := some true
    commonRequirements := some true
    shareholders := [holder]
    companionBootOutsidePlan := outsidePlan.map fun flag => [(0,flag)]
  }
  {x with reorganizationPlan := true, assetPlan := some plan}

#guard match assessFormation (directCompanionOrdinaryBoot none),
    assessFormation (directCompanionOrdinaryBoot (some true)) with
  | .ok (.directReorganization _ (some (.qualified [pending]))),
    .ok (.directReorganization _ (some (.qualified [known]))) =>
    pending.corporateBootGain == none && known.corporateBootGain == some 14 &&
      pending.lots == known.lots && pending.lots.map (·.recognized) == [20] &&
      pending.lots.map (·.corporateBasis) == [60] && pending.aggregateStockBasis == 40
  | _, _ => false

/-- The nonsecurity creditor receives $40 of shares and $8 of separate debtor
collateral. Distributing the other $60 of stock to an old shareholder supplies
the qualifying exchange for the G reorganization. -/
def creditorAndEquityG : Exchange :=
  let x := fullCourt true
  let payment := {courtPayment 40 16 with
    claim := some ⟨58,30,false,true,none,none⟩, debtorCollateral := some [⟨⟨81,8,2⟩,none⟩]}
  let h : MergerShareholder := {
    owner := 4, sharesReceived := 60, cash := 0,
    acquirerLots := [], targetProperty := [], blocks := [⟨3,60,20,none⟩]}
  {x with bankruptcyStockUsed := some 40, courtPayments := some [payment], holdings := [⟨2,0,40,1⟩,⟨4,0,60,1⟩],
          assetPlan := some {target := 0, acquirer := 9, stockClass := 0,
                             statutoryMerger := none, commonRequirements := none, shareholders := [h]}}

#guard match assessFormation creditorAndEquityG with
  | .ok (.courtPlan (some true) [c] (.directReorganization m none)) =>
    c.creditorRecognized == some 18 && c.grossDischarge == some 10 &&
    c.debtorCollateral.map (·.debtorRecognized) == [some 6] && m.reorganizationType == "G" &&
    m.acquiredAssets.map (·.basis) == [24] && m.shareholders.map (·.recognized) == [some 0]
  | _ => false

def courtSuccessorYear : Exchange :=
  {creditorAndEquityG with courtTaxYears := some [{
    debtor := 0, attributes := [], electedBasisFirst := 0, eligibleDepreciableBasis := 0,
    additionalDischarges := [], ordinaryBasisRegister := some {
      adjustedBasisAndMoneyAfterDischarge := 100, liabilitiesAfterDischarge := 0, property := [],
      passiveLoss := 0, passiveCredit := 0, foreignCredits := []},
    successorRegister := some ⟨9,[⟨0,.otherBusinessOrInvestment,none,-4,none⟩]⟩}]}

#guard match assessFormation courtSuccessorYear with
  | .ok (.courtAttributeReductions _ [y] []) =>
    y.successorBases == [⟨0,9,40,-4,0,36,some 26⟩]
  | _ => false

def cashSalesBeforeCourt : Exchange :=
  let x := pairedStockSale
  let p := {founder 3 500000 50000 with issuedClasses := [⟨0,500,500000⟩]}
  let claim := {courtPayment 20 10 with
    debtor := 3, creditor := 0, assets := [⟨3,20000,10000⟩],
    claim := some ⟨23000,15000,false,true,none,none⟩}
  {x with
    parties := x.parties ++ [p], holdings := [⟨0,0,69,1⟩,⟨1,0,1,1⟩,⟨2,0,50,1⟩,⟨3,0,480,1⟩],
    bankruptcyStockForDebt := true, courtPayments := some [claim],
    stockSaleSeries := x.stockSaleSeries.map fun s => {s with purchasesBeforeCompanion := some true}}

#guard (courtOpeningHoldings cashSalesBeforeCourt).toOption == some pairedStockSale.holdings
#guard match assessFormation cashSalesBeforeCourt with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [(_, .redemption a), (_, .redemption b)])
      (.courtPlan (some false) [c] (.qualified [r]))) =>
    a.acquiringDividend == some 3000 && b.sellerRealizedGain == some 12000 &&
    c.stockValue == 20000 && r.aggregateStockBasis == 40000
  | _ => false

def title11CreditYear : Exchange :=
  let x := fullCourt true
  {x with courtTaxYears := some [{
    debtor := 0, electedBasisFirst := 0, eligibleDepreciableBasis := 0,
    additionalDischarges := [], attributes := [⟨7,.businessCredit,2025,2,some 1⟩]}]}

#guard match assessFormation title11CreditYear with
  | .ok (.courtAttributeReductions (.courtPlan (some true) [_] _) [y] []) =>
    y.totalExcluded == 10 && y.reductions.map (·.reduction) == [2] &&
    y.remainingForBasisAndLaterAttributes == 4 && y.byDebt.map (·.appliedBeforeOrdinaryBasis) == [6]
  | _ => false

/-- The maximum on the secured personal property occurs at the $9 realty
breakpoint, strictly inside the feasible $0–12 allocation to the first claim. -/
def courtInteriorCap : CourtTaxYear := {
  debtor := 1, attributes := [], electedBasisFirst := 0, eligibleDepreciableBasis := 0,
  additionalDischarges := [], ordinaryBasisRegister := some {
    adjustedBasisAndMoneyAfterDischarge := 200, liabilitiesAfterDischarge := 170,
    property := [⟨60,.securedReal,3,some 1⟩,⟨61,.securedReal,6,some 1⟩,
      ⟨62,.securedPersonal,20,some 1⟩,⟨63,.securedReal,8,some 9⟩,⟨64,.otherBusinessOrInvestment,48,none⟩],
    passiveLoss := 0, passiveCredit := 0, foreignCredits := []}}
def courtInteriorMaximum : Option Nat := do
  let unit := 1547
  let y ← ((courtInteriorCap.scale unit).post 2025 [(1,12*unit),(9,48*unit)]).toOption
  let result ← y.laterAttributes
  let lot ← result.parcelBounds.find? (·.lot == 62)
  return lot.remaining.maximum
#guard courtInteriorMaximum == some (275*91)

def commonBuildingRemaining : Option Nat := do
  let old ← courtInteriorCap.ordinaryBasisRegister
  let register : CourtBasisRegister := {old with
    property := [⟨60,.securedReal,40,some 1⟩,⟨61,.otherBusinessOrInvestment,60,none⟩],
    additionalLiens := some [(60,9)]}
  let year : CourtTaxYear := {courtInteriorCap with ordinaryBasisRegister := some register}
  let posting ← (year.post 2025 [(1,12),(9,48)]).toOption
  let attributes ← posting.laterAttributes
  let rows ← attributes.property
  return (← rows.find? (·.lot == 60)).remaining
#guard commonBuildingRemaining == some 10

private def orderedSharedCollateral (claims : List Nat) : Option (Nat × List Nat) := do
  let units := 2060
  let opening ← courtInteriorCap.ordinaryBasisRegister
  let register := {opening with
    property := [⟨70,.securedReal,12,some 1⟩,⟨71,.securedReal,28,some 1⟩,
      ⟨72,.securedPersonal,10,some 1⟩,⟨73,.otherBusinessOrInvestment,50,none⟩,
      ⟨74,.inventoryOrReceivables,5,none⟩]
    ordinaryBasisByClaim := some [(1,8),(9,22)]
    ordinaryBasisAuthority := some ⟨.bindingFederalTaxDetermination,"Stipulated adjudicated cap attribution for this example"⟩
    additionalLiens := some [(70,9)]
    securedBasisOrder := some ⟨claims,"Independent shared-collateral legal determination",
      some ⟨.bindingFederalTaxDetermination,"Stipulated federal basis order for this example"⟩⟩}
  let ledger := {courtInteriorCap with ordinaryBasisRegister := some register}
  let posting ← ((ledger.scale units).post 2025 [(1,12*units),(9,48*units)]).toOption
  let result ← posting.laterAttributes
  let basis ← result.property
  return (result.basisReduction,basis.map (·.remaining))

set_option maxRecDepth 2048 in
theorem orderedSharedCollateral_results :
    orderedSharedCollateral [1,9] = some (61800,[0,39200,17500,87500,10300]) ∧
    orderedSharedCollateral [9,1] = some (61800,[0,36050,18025,90125,10300]) := by
  constructor <;> cbv

#guard courtOrdinaryBasisLimit 100 10 70 == 20

def conditionalEquipment : Exchange :=
  let obligation := {businessExpense with
    sellerPrice := .contingentWhenFixed (.dated 20260701), installmentPriceEvent := some (.received 20270801),
    buyerMethod := .cashPayment, payment := .dated 20280901}
  let terms : FinancedLot := ⟨0,40,0,20,0,0,.eligible,[⟨20260630,20,3⟩,⟨20270630,20,2⟩],none⟩
  let p : Transferor := {founder 0 100 40 with
    stockValue := 0, cash := 40, otherBoot := 40, deductibleDebt := 20,
    purchaseNote := some ⟨20300630,false,[terms],none⟩,
    expenseSchedule := some ⟨20281231,true,false,.relativeValues,[obligation]⟩}
  caseOf [p] [⟨0,0,79,1⟩,⟨1,0,21,1⟩]

#guard match assessFormation conditionalEquipment with
  | .ok (.taxable _ [p]) => p.assetResults == [(0,24,80)] &&
      p.contingentSales.any (fun c => c.years.map (·.gain) == [24,12,24,0])
  | _ => false

def splitStatement (x : Exchange) (f : ReportingFacts) : Option ReportTotals := do
  let exact ← (assessExact x).toOption
  let filing ← (formationFiling x exact.result f exact.denominator).toOption
  (← filing.corporationStatement).property

def ordinaryRecords : ReportingFacts := {
  acquirer := ⟨"buyer",none,some 2,none⟩
  transferors := [⟨0,⟨"seller",none,some 0,none⟩,none⟩,⟨1,⟨"founder",none,some 1,none⟩,none⟩]
  classes := [⟨0,1,.registeredExchange⟩], rulings := [], completeAttachmentsOn := [], grandfatheredAgreement := false}

def blockSaleFiling : Option ReportTotals :=
  let x := {ratableCash304 with relatedAcquisition := ratableCash304.relatedAcquisition.map fun a => {a with
    redemption := a.redemption.map fun r => {r with otherExchangeGround := some true}
    issuerSaleSchedule := some (.identified [⟨1,10,4,10⟩,⟨2,40,6,0⟩])}}
  splitStatement x {ordinaryRecords with transferors := ordinaryRecords.transferors.take 1}
#guard blockSaleFiling.any (fun p => p.other == ⟨40,6⟩ && p.recognized == ⟨100,95⟩)
#guard (splitStatement (courtExchange 24 10) ordinaryRecords).any (fun p => p.other == ⟨96,45⟩)

def equipmentSeller (shares : Nat) (denied : Bool := false) : Exchange :=
  let seller := {founder 1 100 130 with
    stockValue := 0, cash := 100, section267CashLossLots := if denied then some [1] else none}
  caseOf [founder 0 80 40, seller] [⟨0,0,shares,1⟩,⟨1,0,100-shares,1⟩]

#guard match assessFormation (equipmentSeller 80) with
  | .ok (.mixed [q] [s]) => q.aggregateStockBasis == 40 && s.assetResults.isEmpty &&
      s.cashSaleLosses.any (fun l => l.realized == -30 && l.corporateBasis == some 100 && l.deductibleLoss.isNone)
  | _ => false
#guard match assessFormation (equipmentSeller 79 true) with
  | .ok (.taxable _ [q,s]) => q.assetResults == [(0,40,80)] && s.assetResults == [(1,0,100)]
  | _ => false

/-- Returning IP with $100 FMV, $50 cash and qualifying stock. Each
adjusted basis belongs to a specified owner at a specified transfer date. -/
def returnedIP (former foreignBasis : Nat) : Exchange :=
  let facts : IPReturnFacts := {
    foreignOwner := 6, recipient := ⟨8,.domesticCorporation,true⟩, withinUsefulLife := true,
    reporting := some ⟨true,false,false,false⟩, dispositionEP := some 50}
  let rule := ForeignAssetRule.returningIntangible ⟨0,20220101,former⟩ facts
  {caseOf [{founder 6 100 foreignBasis with cash := 50, stockValue := 50}]
    [⟨6,0,80,1⟩,⟨19,0,20,1⟩] with foreignParty := true, international := some {
      foreignAcquirer := false, additionalRegime := false,
      owners := [⟨6,false,[⟨6,true,true,rule,some true,none,none,none⟩],false⟩]}}

def returnAmounts (former foreignBasis : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let .qualified [p] ← (assessFormation (returnedIP former foreignBasis)).toOption | none
  let [row] := p.internationalLots | none
  let r ← row.ipDisposition
  let [b] := p.lots | none
  return (r.foreignDispositionGain,r.usDispositionGain,b.corporateBasis,p.aggregateStockBasis)

#guard returnAmounts 0 0 == some (50,50,50,0)
#guard returnAmounts 90 10 == some (50,10,60,10)
#guard returnAmounts 10 90 == some (10,50,60,50)

def encumberedPatent (former foreignBasis debt : Nat) : Exchange :=
  let x := returnedIP former foreignBasis
  {x with parties := x.parties.map fun p => {p with stockValue := 100-debt, cash := 0, debt}}

def patentDebtGains (former foreignBasis debt : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let .qualified [q] ← (assessFormation (encumberedPatent former foreignBasis debt)).toOption | none
  let [b] := q.lots | none
  let [r] := q.internationalLots | none
  let d ← r.ipDisposition
  return (d.foreignDispositionGain,d.usDispositionGain,b.corporateBasis,q.aggregateStockBasis)

#guard patentDebtGains 10 80 40 == some (0,30,40,40)
#guard patentDebtGains 80 10 40 == some (30,0,40,0)

/-- The machine has basis 30. A loan of 40 equals the aggregate basis
with the former patent basis of 10, while the foreign patent has basis 80. -/
def returnWithMachineDebt (debt : Nat) :=
  let x := returnedIP 10 80
  let parties := x.parties.map fun p => {p with
    lots := p.lots ++ [⟨7,.operating 7,130,30,true,20200101⟩],
    stockValue := 230-debt, cash := 0, debt, debtAllocation := [(6,0),(7,debt)]}
  let international := x.international.map fun f => {f with owners := f.owners.map fun o =>
    {o with lots := o.lots ++ [⟨7,true,true,.noOutboundTransfer,some true,none,none,none⟩]}}
  {x with parties, international}

def machineDebtBoundary : Bool :=
  match assessFormation (returnWithMachineDebt 40), assessFormation (returnWithMachineDebt 41) with
  | .ok (.qualified [q]), .ok (.qualifiedGainPending [pending] _) =>
    q.aggregateStockBasis == 70 && q.lots.map (·.corporateBasis) == [10,30] &&
      pending.gain.any (·.section357c == 0) && pending.aggregateStockBasis == some 69 &&
      pending.settlementReview.code == "foreignExchange" &&
      pending.returningIPLiability.any (fun d => d.patentLot == 6 &&
        d.actualAggregateBasis == 110 && d.formerBasisAggregate == 40 &&
        d.hypotheticalAggregateGain == 1 && d.actualPatentGainUpperBound == 0 &&
        d.hypotheticalPatentGainUpperBound == 1 &&
        d.domesticPatentBasisLowerBeforeLimits == 10 && d.domesticPatentBasisUpperBeforeLimits == 11)
  | _,_ => false
#guard machineDebtBoundary

/-- Gross transfer gain is 45, including 10 attributed to §904(f)(3).
The separate §91(c) offset is 35 before the TCJA transition rule. -/
def foreignBranchExchange (legacy : Nat) : Exchange :=
  let years : List BranchTaxYear := [
    ⟨20200101,20201231,[⟨20200401,100,100⟩],0⟩, ⟨20230101,20231231,[],20⟩]
  let b : BranchTransfer := {
    owner := 0, branch := 4, lots := [0], domesticCorporation := true,
    substantiallyAll := true, ownershipAfter := ⟨⟨100,100⟩,⟨100,100⟩⟩, otherDomesticUSShareholder := false,
    shareholderPFIC := false, controlledForeignCorporation := true, years := some years,
    recapture904 := some 10, overlap904 := some 10, legacyRecapture := some legacy}
  {caseOf [founder 0 100 55] with foreignParty := true, international := some {
    foreignAcquirer := true, owners := [⟨0,true,[⟨0,true,false,.tangible,none,none,none,none⟩],false⟩],
    additionalRegime := false, branchTransfers := some [b]}}

def branchAmounts (legacy : Nat) : Option (Nat × Nat × Nat) := do
  let .foreignBranchTransfer (.qualified [q]) [row] ← (assessFormation (foreignBranchExchange legacy)).toOption | none
  let [l] := q.lots | none
  return (l.recognized,← row.gainAfterTransition,← row.usSourceIncome91)

#guard branchAmounts 0 == some (45,35,35)
#guard branchAmounts 15 == some (45,20,50)
#guard branchAmounts 45 == some (45,0,70)

/-- Coyle's share counts and price under the pinned law. The basis of
the deemed shares is known even though the father holds no actual buyer shares. -/
def coylePurchase (ep : Nat) : Exchange :=
  let ctl : Control304 := ⟨⟨658,688⟩,⟨658,688⟩⟩
  let a := {sale304Facts with
    sellersInIssuer := ctl, sellersInAcquirer := stake304 100 100,
    individualSeller := some true, acquiringAvailableEP := some ep, issuingAvailableEP := some 0,
    redemption := some ⟨ctl.votes,ctl.votes,ctl.value,ctl.value,true,false,some false,none,none⟩}
  {caseOf [{id := 0,lots := [⟨0,.security 4 0,19800,9900,true,20200101⟩],stockValue := 0,cash := 19800}]
    [⟨1,0,125,1⟩,⟨2,0,125,1⟩,⟨3,0,125,1⟩] with relatedAcquisition := some a}

#guard match posting304 (coylePurchase 19800) with
  | some r => r.acquiringDividend == some 19800 && r.beforeRedemptionBasis == some 9900 &&
    r.sellerBasisAddedToAcquirerStock == some 0 && r.constructiveOwnershipBasis.any fun b =>
      b.residualBasis == ⟨9900,9900⟩ && b.allocationIssue.isSome
  | _ => false
#guard match posting304 (coylePurchase 0) with
  | some r => r.returnedBasis == some 9900 && r.gainAboveBasis == some 9900 &&
    r.constructiveOwnershipBasis.any fun b => b.residualBasis == ⟨0,0⟩ && b.allocationIssue.isNone
  | _ => false

def coyleDirectPartial (prior : Option Nat) : Exchange :=
  let x := coylePurchase 12000
  {x with holdings := [⟨0,0,1,1⟩,⟨1,0,124,1⟩,⟨2,0,125,1⟩,⟨3,0,125,1⟩]
          relatedAcquisition := x.relatedAcquisition.map fun a => {a with distributionStockBasis := prior}}

#guard match posting304 (coyleDirectPartial (some 0)) with
  | some r => r.returnedBasis == some 7800 && r.sellerBasisAddedToAcquirerStock == some 2100 &&
    r.directDeemedBasisBounds.any (· == ⟨2100,2100⟩)
  | _ => false
#guard match posting304 (coyleDirectPartial (some 1)) with
  | some r => r.returnedBasis == some 7800 && r.sellerBasisAddedToAcquirerStock.isNone &&
    r.directDeemedBasisBounds.any (· == ⟨2100,2101⟩)
  | _ => false

def coyleDirectDividend (individual : Option Bool) : Exchange :=
  let x := coyleDirectPartial none
  {x with relatedAcquisition := x.relatedAcquisition.map fun a => {
    a with individualSeller := individual, acquiringAvailableEP := some 19800}}

#guard match posting304 (coyleDirectDividend none) with
  | some r => r.returnedBasis == some 0 && r.sellerBasisAddedToAcquirerStock.isNone &&
    r.directDeemedBasisBounds.any (· == ⟨0,9900⟩)
  | _ => false
#guard match posting304 (coyleDirectDividend (some true)) with
  | some r => r.sellerBasisAddedToAcquirerStock == some 9900 &&
    r.directDeemedBasisBounds.any (· == ⟨9900,9900⟩)
  | _ => false

def awardIncomeAtClosing (elect : Bool) : Option Nat := do
  let award : ServiceAward83 := ⟨83,60,elect,some (.vest 20260630 90),0,4⟩
  let [p] ← postings (caseOf [{founder 0 100 40 with services := 60, restrictedServiceAwards := some [award]}]) | none
  return p.serviceIncome

#guard [awardIncomeAtClosing true,awardIncomeAtClosing false] == [some 60,some 0]

private def datedBond (first : Nat) : DatedIssuerSecurity := {
  issuer := 9, instrument := 7, purchasedOn := 20250101, holdingPeriodStart := 20250102
  openingBasis := 700, principal := .surrendered 800 1000 false
  accruals := [⟨first,40⟩,⟨20250601,60⟩]}

#guard [(datedBond 20250101).excludedInterest,(datedBond 20250102).excludedInterest] == [60,100]
#guard ((datedBond 20250101).post true (some 15)).currentInterest == some 45
#guard ((datedBond 20250102).post true (some 15)).currentInterest == some 85
#guard [firstBondHoldingDay 20240228, firstBondHoldingDay 20240229, firstBondHoldingDay 20241231] ==
       [20240229,20240301,20250101]


/-- A small first issuance does not cap exact refinements for independent
class basis allocations in the supported second issuance. -/
private def successivePrimeClasses (primes : List Nat) (units : Nat := 1) : Exchange :=
  let divisor := primes.prod
  let weights := primes.map (divisor / ·)
  let weights := weights ++ [divisor - weights.sum]
  let first : List IssuedClass := [⟨0, 1, 10 * units⟩]
  let extra : List IssuedClass := weights.zipIdx.map fun (w, i) => ⟨i + 1, 1, w * units⟩
  let founder := fun (lot : Lot) => ({id := 0, lots := [lot], stockValue := 10 * units, issuedClasses := first} : Transferor)
  let held := fun owner (classes : List IssuedClass) => classes.map fun c =>
    (⟨owner, c.stockClass, c.shares, 1⟩ : Holding)
  let date := 20250630
  let original : Lot := {id := 0, exposure := .operating 0, value := 10 * units, basis := 2 * units, acquired := 20200101}
  let tender : Lot := {id := 10, exposure := .security 20 0, value := 10 * units, basis := 0, acquired := date}
  let property : Lot := {id := 11, exposure := .operating 0, value := divisor * units, basis := units, acquired := 20200101}
  let successor : SuccessiveIssue := {
    firstIssuer := 20, secondIssuer := 21, secondDate := date,
    sequenceReference := "First and second issuance registers in closing order",
    stockDeliveries := [{owner := 0, stockClass := 0, lot := 10, shares := 1}],
    parties := [founder tender, {id := 1, lots := [property], stockValue := divisor * units, issuedClasses := extra}],
    holdings := held 0 first ++ held 1 extra }
  { date := date, integration := .qualifiedSuccessive, agreementDate := some 20250601,
    parties := [founder original], holdings := held 0 first, successiveIssue := some successor }

private def observesSuccessivePrimeBasis (primes : List Nat) (units : Nat) : Bool :=
  let divisor := primes.prod
  let weights := primes.map (divisor / ·)
  match assessExact (successivePrimeClasses primes units) with
  | .ok ⟨denominator, .successiveIssue _ none _ (.qualified [first, extra]), _⟩ =>
    denominator * units == divisor && first.aggregateStockBasis == 2 * divisor &&
      extra.aggregateStockBasis == divisor &&
      extra.stockClasses.map (fun (_, _, basis) => basis) == weights ++ [divisor - weights.sum]
  | _ => false

set_option maxHeartbeats 0 in
#guard
  let primes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
  observesSuccessivePrimeBasis primes 1 && observesSuccessivePrimeBasis primes primes.prod

/-- The public budget allows eleven distinct refinements even when the
first issuance has only one owner, one lot and one class. -/
private theorem successivePrimeBudget :
    11 ≤ allocationRetryBudget (successivePrimeClasses [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]) := by
  decide +kernel

private def controlledRatableVariant (owned qDebt : Nat) (terms : ContingentTerms)
    (buyerCost : Option Nat) : Exchange :=
  let e : Earnout := {
    lot := 1, rightValue := none, fixedCashAtClosing := some 10,
    qualifyingDebt := qDebt, sellingCosts := 2, recapture := 2, ended := false,
    buyerRightCost := buyerCost,
    controlledContingentFacts := some ⟨true, true, false⟩,
    relatedBuyer := some ⟨owned, 100, false, true, false⟩,
    terms := terms,
    years := [⟨2025, 0, 0, none⟩, ⟨2026, 30, 0, none⟩, ⟨2027, 30, 0, none⟩] }
  let p : Transferor := {
    id := 0,
    lots := [asset 0 100 30, asset 1 100 26],
    stockValue := 100, cash := 10, debt := qDebt,
    operatingPurchaseDebt := some ⟨qDebt, 0, some [1], none⟩,
    earnouts := some [e] }
  { date := 20250630, parties := [p], holdings := [⟨0, 0, owned, 1⟩, ⟨1, 0, 100 - owned, 1⟩] }

private def companionKey : FormationResult → Option (Bool × Nat × List Int × List (Nat × Int × Nat))
  | .qualified [q] => some (true, q.aggregateStockBasis, q.lots.map (·.recognized), [])
  | .taxable _ [t] => some (false, t.stockCost, [], t.assetResults)
  | _ => none

private def controlledCompanionAndFiling (owned qDebt : Nat) (terms : ContingentTerms)
    (buyerCost : Option Nat) : Option (Nat × Option (Bool × Nat × List Int × List (Nat × Int × Nat)) × Filing351) := do
  let x := controlledRatableVariant owned qDebt terms buyerCost
  let exact ← (assessExact x).toOption
  let .operatingAssetPurchase _ companion := exact.result | none
  let taxpayer (name : String) (n : Nat) : ReportTaxpayer := ⟨name, none, some n, none⟩
  let facts : ReportingFacts := {
    toIssueStatementFacts := ⟨taxpayer "Buyer" 9, [⟨0, taxpayer "Seller" 0, none⟩], [⟨0, 1, .neither⟩], [], [], false⟩ }
  let filing ← (formationFiling x exact.result facts exact.denominator).toOption
  return (exact.denominator, companionKey companion, filing)

private def controlledVariantIsolated (owned : Nat) : Bool :=
  let baseline := controlledCompanionAndFiling owned 0 (.fixedTerm 2025 [1, 1, 1]) (some 0)
  baseline.any (fun (d, c, f) =>
    d == 1 &&
    (if owned == 80 then
      c == some (true, 30, [0], []) &&
        f.corporationStatement.any (fun s => s.property.any (·.other == ⟨100, 30⟩))
     else
      c == some (false, 100, [], [(0, 70, 100)]) &&
        f.corporationStatement.isNone && f.transferorStatements.isEmpty)) &&
  [ controlledCompanionAndFiling owned 0 (.fixedTerm 2025 [1, 2, 1]) (some 0),
    controlledCompanionAndFiling owned 0 (.fixedTerm 2026 [1, 1, 1]) (some 0),
    controlledCompanionAndFiling owned 10 (.fixedTerm 2025 [1, 1, 1]) (some 0),
    controlledCompanionAndFiling owned 0 (.incomeForecast 120) (some 0),
    controlledCompanionAndFiling owned 0 (.fixedTerm 2025 [1, 1, 1]) (some 9)
  ].all (· == baseline)

#guard controlledVariantIsolated 79 && controlledVariantIsolated 80

/-- Every `controlledContingentRatable` trigger (nonuniform weights, pre-term fixed cash,
assumed qualifying debt, income forecast, and positive buyer closing cost for an unvalued
right) leaves the companion §351 determination and §1.351-3 filing identically unchanged
across the 79%/80% control boundary. -/
theorem controlledContingentRatable_isolates_companion_and_filing :
    controlledVariantIsolated 79 = true ∧ controlledVariantIsolated 80 = true := by
  constructor <;> cbv

private def partialContractOnwardCase (inc : Nat) (serviceOnward identified : Bool) : Exchange :=
  let p0 : Transferor := {
    id := 0,
    lots := [⟨0, .preciousMetal 79 (some false), 81, 9, true, 20200101⟩, asset 1 9 9],
    stockValue := 72,
    investmentContract := some ⟨19970608, true, true, true, true⟩,
    investmentContractLots := some [0] }
  let p1 : Transferor := { id := 1, lots := [asset 2 1 1], stockValue := 13 }
  let p2 : Transferor := { id := 2, lots := [asset 3 1 1], stockValue := 7 }
  let t0 : FounderShareTransfer := {
    payer := 0, recipient := 1, shares := 18, purpose := .gift, giftTaxBasisIncrease := 1,
    sourceContract := if identified then some .historical else none,
    sourceIdentification := if identified then some (.certificate "H-1") else none }
  let t1 : FounderShareTransfer :=
    if serviceOnward then {
      payer := 1, recipient := 2, shares := 6, purpose := .compensation, sourceTransfer := some 0,
      serviceFacts := some { serviceRecipient := .payingFounder, expense := some .ordinaryCurrent } }
    else {
      payer := 1, recipient := 2, shares := 6, purpose := .gift, giftTaxBasisIncrease := inc,
      sourceTransfer := some 0 }
  { date := 20250630,
    parties := [p0, p1, p2],
    holdings := [⟨0, 0, 72, 1⟩, ⟨1, 0, 13, 1⟩, ⟨2, 0, 7, 1⟩],
    founderTransfers := [t0, t1],
    investment := { laterDiversification := true } }

/-- An onward gift with a §1015(d) gift-tax basis increase over an unidentified mixed pool
defers to `founderGiftPoolIdentification` (and rejects increases above gift FMV), while an
onward service transfer over a mixed contract either requests lot identification or settles once
the root block is identified. -/
theorem partialContract_onwardGiftAndService_settled :
    (match assessFormation (partialContractOnwardCase 1 false false) with
     | .ok (.pendingFounderGiftPools [pool] r (.mixed _ _)) =>
       r.code == "founderGiftPoolIdentification" && pool.onwardGifts == [⟨1, 0, 1, 2, 6, 6⟩]
     | _ => false) = true ∧
    (match assessFormation (partialContractOnwardCase 7 false false) with
     | .error r => r.kind == .invalid && r.code == "giftAdjustmentValue"
     | _ => false) = true ∧
    (match assessFormation (partialContractOnwardCase 0 true false) with
     | .ok (.pendingFounderGift _ r (.mixed _ _)) =>
       r.code == "founderContractGiftIdentification"
     | _ => false) = true ∧
    (match assessFormation (partialContractOnwardCase 0 true true) with
     | .ok (.mixed _ ts) =>
       ts.any (fun row => row.owner == 1 &&
         row.founderServices.any (fun s => s.compensationIncome == 6 && s.payingFounderDeduction == some 6))
     | _ => false) = true := by
  repeat (first | constructor | decide +kernel | cbv)

private def bindingDistributionCase (source : Option String) : Exchange :=
  let a : Transferor := { id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 25, 100⟩] }
  let b : Transferor := { id := 1, lots := [asset 1 80 40], stockValue := 80, issuedClasses := [⟨0, 20, 80⟩] }
  let old : List Holding := [⟨0, 0, 2, 1⟩, ⟨1, 0, 4, 1⟩, ⟨2, 0, 7, 1⟩]
  let sale : BindingOldShareSale := {
    seller := 1, buyer := 3, stockClass := 0, shares := 3, cashPaidToSeller := 12,
    settledOn := 20250630, preIssueHoldings := old }
  let d1 : ShareDistribution := ⟨0, 1, 0, 5, none⟩
  let d2 : ShareDistribution := ⟨1, 3, 0, 4, source⟩
  { date := 20250630, integration := .bindingSale, agreementDate := some 20250601,
    parties := [a, b],
    holdings := [⟨0, 0, 22, 1⟩, ⟨1, 0, 22, 1⟩, ⟨2, 0, 7, 1⟩, ⟨3, 0, 7, 1⟩],
    distributions := [d1, d2],
    bindingOldShareSale := some sale }

private def bindingNewDistributionCase (distShares : Nat) : Exchange :=
  let a : Transferor := { id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 25, 100⟩] }
  let b : Transferor := { id := 1, lots := [asset 1 80 40], stockValue := 80, issuedClasses := [⟨0, 20, 80⟩] }
  let old : List Holding := [⟨1, 0, 80, 1⟩, ⟨2, 0, 5, 1⟩]
  let orig : List Holding := [⟨0, 0, 25, 1⟩, ⟨1, 0, 100, 1⟩, ⟨2, 0, 5, 1⟩]
  let sale : BindingOldShareSale := {
    seller := 1, buyer := 3, stockClass := 0, shares := 20, cashPaidToSeller := 80,
    settledOn := 20250630, preIssueHoldings := old }
  let newSale : BindingNewShareSale := ⟨sale, orig, .issueFairValue⟩
  let holdings :=
    if distShares == 0 then [⟨0, 0, 20, 1⟩, ⟨4, 0, 5, 1⟩, ⟨1, 0, 80, 1⟩, ⟨2, 0, 5, 1⟩, ⟨3, 0, 20, 1⟩]
    else [⟨0, 0, 25, 1⟩, ⟨1, 0, 79, 1⟩, ⟨4, 0, distShares, 1⟩, ⟨2, 0, 5, 1⟩, ⟨3, 0, 20, 1⟩]
  let dists :=
    if distShares == 0 then [⟨0, 4, 0, 5, none⟩]
    else [⟨1, 4, 0, distShares, none⟩]
  { date := 20250630, integration := .bindingSale, agreementDate := some 20250601,
    parties := [a, b], holdings := holdings, distributions := dists,
    bindingNewShareSale := some newSale }

set_option maxHeartbeats 1000000 in
/-- Overlapping same-class deliveries under a binding share sale request `bindingDistributionSource`
when `ownIssueSource` is absent and qualify once traced, while `bindingNewShareSale` composes with
traced §351(c)(1) distributions and rejects combined over-distribution. -/
theorem bindingShareSale_tracedDistributions :
    (match assessFormation (bindingDistributionCase none) with
     | .error r => r.kind == .missing && r.code == "bindingDistributionSource"
     | _ => false) = true ∧
    (match assessFormation (bindingDistributionCase (some "Own allotment")) with
     | .ok (.qualified [p0, _]) => p0.lots.map (·.recognized) == [0]
     | _ => false) = true ∧
    (match assessFormation (bindingNewDistributionCase 0) with
     | .ok (.qualified [p0, _]) => p0.lots.map (·.recognized) == [0]
     | _ => false) = true ∧
    (match assessFormation (bindingNewDistributionCase 1) with
     | .error r => r.kind == .invalid && r.code == "distributedIssueShares"
     | _ => false) = true := by
  repeat (first | constructor | cbv)

private def postPurchaseCouponCase (openerShares : Nat) : Exchange :=
  let opener : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100 }
  let bond : DatedIssuerSecurity := {
    instrument := 9, issuer := 12, purchasedOn := 20250101, holdingPeriodStart := 20250102,
    openingBasis := 700, principal := .outstanding,
    accruals := [⟨20250102, 40⟩, ⟨20250601, 60⟩],
    marketDiscount := some (.excluded "Separate §1278 status review") }
  let holder : Transferor := {
    id := 1, lots := [asset 31 100 22], stockValue := 90, debt := 10, avoidance := true,
    accruedInterest := 100,
    issuerDebtFacts := some {
      datedSecurity := some bond,
      interestPreviouslyIncluded := some 15,
      excludedCancellation := some 0 } }
  { date := 20250630, parties := [opener, holder],
    holdings := [⟨0, 0, openerShares, 1⟩, ⟨1, 0, 10, 1⟩, ⟨2, 0, 90 - openerShares, 1⟩] }

private def postPurchaseCouponQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [_, h]) =>
    match h.lots, h.issuerDebt with
    | [l], some idp =>
      match idp.security with
      | some s =>
        l.recognized == 10 && l.corporateBasis == 32 &&
        h.aggregateStockBasis == 22 && h.interestConsideration == 100 &&
        s.remainingBondBasis == 700 && s.excludedInterestStock == 100 && s.currentInterest == some 85
      | none => false
    | _, _ => false
  | _ => false

private def postPurchaseCouponTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxable _ [_, h]) =>
    match h.assetResults, h.issuerDebt with
    | [(31, 78, 100)], some idp =>
      match idp.security with
      | some s =>
        h.stockCost == 190 &&
        s.remainingBondBasis == 700 && s.excludedInterestStock == 100 && s.currentInterest == some 85
      | none => false
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A pure post-purchase continuing coupon (`§351(d)(3)`) on an outstanding bond
alongside a domestic property exchange with §357(b) avoidance debt settles cleanly at
both 80% control (qualified, §357(b) recognition on the equipment only) and 79% control
(taxable), preserving exact excluded-interest and remaining-bond-basis amounts. -/
theorem postPurchaseCoupon_withAvoidanceDebt_settled :
    postPurchaseCouponQualKey (postPurchaseCouponCase 70) = true ∧
    postPurchaseCouponTaxKey (postPurchaseCouponCase 69) = true := by
  constructor <;> cbv

private def postPurchaseCouponUnderwritingCase (openerShares : Nat) : Exchange :=
  let opener : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100 }
  let bond : DatedIssuerSecurity := {
    instrument := 9, issuer := 12, purchasedOn := 20250101, holdingPeriodStart := 20250102,
    openingBasis := 700, principal := .outstanding,
    accruals := [⟨20250102, 40⟩, ⟨20250601, 60⟩],
    marketDiscount := some (.excluded "Separate §1278 status review") }
  let holder : Transferor := {
    id := 1, lots := [asset 31 100 22], stockValue := 90, debt := 10,
    accruedInterest := 100,
    issuerDebtFacts := some {
      datedSecurity := some bond,
      interestPreviouslyIncluded := some 15,
      excludedCancellation := some 0 } }
  { date := 20250630, parties := [opener, holder],
    holdings := [⟨0, 0, openerShares, 1⟩, ⟨1, 0, 10, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, 70 - openerShares, 1⟩],
    cashUnderwritings := [⟨2, 9, 99, 200, 0, 20, true, false, none⟩] }

private def postPurchaseCouponUnderwritingQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [_, h, u]) =>
    match h.lots, h.issuerDebt with
    | [l], some idp =>
      match idp.security with
      | some s =>
        l.recognized == 0 && l.corporateBasis == 22 &&
        h.aggregateStockBasis == 12 && h.interestConsideration == 100 &&
        s.remainingBondBasis == 700 && s.excludedInterestStock == 100 && s.currentInterest == some 85 &&
        u.owner == 2 && u.aggregateStockBasis == 200
      | none => false
    | _, _ => false
  | _ => false

private def postPurchaseCouponUnderwritingTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxable _ [_, h, _]) =>
    match h.assetResults, h.issuerDebt with
    | [(31, 78, 100)], some idp =>
      match idp.security with
      | some s =>
        s.remainingBondBasis == 700 && s.excludedInterestStock == 100 && s.currentInterest == some 85
      | none => false
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A pure post-purchase continuing coupon (`§351(d)(3)`) on an outstanding bond composes
cleanly with a disjoint Reg. §1.351-1(a)(3) qualified cash underwriting at both 80% and
79% control. -/
theorem postPurchaseCoupon_withCashUnderwriting_settled :
    postPurchaseCouponUnderwritingQualKey (postPurchaseCouponUnderwritingCase 50) = true ∧
    postPurchaseCouponUnderwritingTaxKey (postPurchaseCouponUnderwritingCase 49) = true := by
  constructor <;> cbv

private def soleOwnerMixedDeductibleCase : Exchange :=
  let land : Lot := { id := 7, exposure := .operating 7, value := 90, basis := 45, acquired := 20200301, tackable := true }
  let machine : Lot := { id := 8, exposure := .operating 8, value := 30, basis := 5, acquired := 20240101, tackable := true }
  let owner : Transferor := {
    id := 0, lots := [land, machine], stockValue := 0, debt := 20, deductibleDebt := 22,
    debtAllocation := [(7, 15), (8, 5)],
    transferredBusinessException := some true }
  let blocks : List PriorCommonBlock := [⟨11, 1, 5, 8, 20220101⟩, ⟨12, 2, 10, 6, 20240301⟩]
  { date := 20250801, parties := [owner], holdings := [⟨0, 0, 3, 1⟩],
    soleOwnerContribution := some {
      owner := 0, stockClass := 0, solventBefore := true, priorBlocks := some blocks,
      equityByLot := some [(7, 60), (8, 18)] } }

private def soleOwnerDeductibleAvoidanceCase : Exchange :=
  let lot : Lot := { id := 7, exposure := .operating 7, value := 110, basis := 60, acquired := 20250301, tackable := true }
  let owner : Transferor := {
    id := 0, lots := [lot], stockValue := 0, deductibleDebt := 20, avoidance := true }
  let blocks : List PriorCommonBlock := [⟨11, 1, 5, 8, 20220101⟩, ⟨12, 2, 10, 6, 20240301⟩]
  { date := 20250801, parties := [owner], holdings := [⟨0, 0, 3, 1⟩],
    soleOwnerContribution := some {
      owner := 0, stockClass := 0, solventBefore := true, priorBlocks := some blocks } }

private def soleOwnerMixedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.soleOwnerAddition ex (some [b1, b2])) =>
    match ex.lots, b1.addedPeriods, b2.addedPeriods with
    | [l1, l2], [p1a, p1b], [p2a, p2b] =>
      ex.aggregateStockBasis == 30 &&
      l1.recognized == 0 && l2.recognized == 0 &&
      b1.basisIncrease == 10 && b2.basisIncrease == 20 &&
      p1a.lot == 7 && p1a.value == 20 && p1a.acquired == 20200301 &&
      p1b.lot == 8 && p1b.value == 6 && p1b.acquired == 20240101 &&
      p2a.lot == 7 && p2a.value == 40 && p2a.acquired == 20200301 &&
      p2b.lot == 8 && p2b.value == 12 && p2b.acquired == 20240101
    | _, _, _ => false
  | _ => false

private def soleOwnerAvoidanceKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.soleOwnerAddition ex (some [b1, b2])) =>
    match ex.lots with
    | [l] =>
      ex.aggregateStockBasis == 60 &&
      l.recognized == 20 && l.corporateBasis == 80 &&
      b1.basisIncrease == 20 && b2.basisIncrease == 40
    | _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A solvent sole-owner contribution with mixed counted and §357(c)(3) deductible
liabilities across multiple lots settles with exact basis and per-lot holding-period
increments once `equityByLot` is supplied, and a §357(b) avoidance deductible liability
recognizes gain and increases corporate and continuing-block basis cleanly. -/
theorem soleOwner_mixedDeductibleAndAvoidance_settled :
    soleOwnerMixedKey soleOwnerMixedDeductibleCase = true ∧
    soleOwnerAvoidanceKey soleOwnerDeductibleAvoidanceCase = true := by
  constructor <;> cbv

private def successiveBootDebtCase : Exchange :=
  let p0 : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 70, cash := 20, debt := 10,
    issuedClasses := [⟨0, 70, 70⟩] }
  let p1 : Transferor := {
    id := 1, lots := [asset 1 10 4], stockValue := 10,
    issuedClasses := [⟨0, 10, 10⟩] }
  let s0 : Transferor := {
    id := 0, lots := [⟨10, .security 20 0, 70, 0, true, 20250630⟩],
    stockValue := 60, cash := 10, issuedClasses := [⟨0, 60, 60⟩] }
  let s1 : Transferor := {
    id := 1, lots := [⟨12, .security 20 0, 10, 0, true, 20250630⟩],
    stockValue := 10, issuedClasses := [⟨0, 10, 10⟩] }
  let s2 : Transferor := {
    id := 2, lots := [asset 2 30 12], stockValue := 30,
    issuedClasses := [⟨0, 30, 30⟩] }
  let succ : SuccessiveIssue := {
    firstIssuer := 20, secondIssuer := 21, secondDate := 20250630,
    sequenceReference := "Rev. Rul. 2003-51 closing registers with boot and debt",
    stockDeliveries := [⟨0, 0, none, 10, 70⟩, ⟨1, 0, none, 12, 10⟩],
    parties := [s0, s1, s2],
    holdings := [⟨0, 0, 60, 1⟩, ⟨1, 0, 10, 1⟩, ⟨2, 0, 30, 1⟩, ⟨3, 0, 10, 1⟩] }
  { date := 20250630, integration := .qualifiedSuccessive, agreementDate := some 20250601,
    parties := [p0, p1],
    holdings := [⟨0, 0, 70, 1⟩, ⟨1, 0, 10, 1⟩, ⟨4, 0, 20, 1⟩],
    successiveIssue := some succ }

private def successiveBootDebtKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.successiveIssue _ none (.qualified [q0, _]) (.qualified [r0, _, _])) =>
    match q0.lots, r0.lots, q0.exchangeGain, r0.exchangeGain with
    | [ql], [rl], some qg, some rg =>
      qg.total == 20 && ql.corporateBasis == 60 && q0.aggregateStockBasis == 30 &&
      rg.total == 10 && rl.corporateBasis == 40 && r0.aggregateStockBasis == 30
    | _, _, _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A qualifying Rev. Rul. 2003-51 successive §351 exchange with §351(b) cash boot and
§357(a) assumed debt in Step 1 and cash boot in Step 2 settles cleanly, carrying exact
§358 basis (`40 + 20 - 20 - 10 = 30`) into Step 2 (`30 + 10 - 10 = 30`). -/
theorem successiveIssue_cashBootAndDebt_settled :
    successiveBootDebtKey successiveBootDebtCase = true := by
  cbv

private def successiveTangibleBootCase : Exchange :=
  let p0 : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 90, otherBoot := 10,
    bootBasisToCorporation := some 4, issuedClasses := [⟨0, 90, 90⟩] }
  let p1 : Transferor := {
    id := 1, lots := [asset 1 10 10], stockValue := 10,
    issuedClasses := [⟨0, 10, 10⟩] }
  let s0 : Transferor := {
    id := 0, lots := [⟨10, .security 20 0, 90, 0, true, 20250630⟩],
    stockValue := 75, otherBoot := 15, bootBasisToCorporation := some 10,
    issuedClasses := [⟨0, 75, 75⟩] }
  let s1 : Transferor := {
    id := 1, lots := [⟨11, .security 20 0, 10, 0, true, 20250630⟩],
    stockValue := 10, issuedClasses := [⟨0, 10, 10⟩] }
  let s2 : Transferor := {
    id := 2, lots := [asset 2 35 10], stockValue := 35,
    issuedClasses := [⟨0, 35, 35⟩] }
  let succ : SuccessiveIssue := {
    firstIssuer := 20, secondIssuer := 21, secondDate := 20250630,
    sequenceReference := "Rev. Rul. 2003-51 closing registers with tangible noncash boot",
    stockDeliveries := [⟨0, 0, none, 10, 90⟩, ⟨1, 0, none, 11, 10⟩],
    parties := [s0, s1, s2],
    holdings := [⟨0, 0, 75, 1⟩, ⟨1, 0, 10, 1⟩, ⟨2, 0, 35, 1⟩, ⟨3, 0, 30, 1⟩] }
  { date := 20250630, integration := .qualifiedSuccessive, agreementDate := some 20250601,
    parties := [p0, p1],
    holdings := [⟨0, 0, 90, 1⟩, ⟨1, 0, 10, 1⟩, ⟨4, 0, 25, 1⟩],
    successiveIssue := some succ }

private def successiveTangibleBootKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.successiveIssue _ none (.qualified [q0, _]) (.qualified [r0, _, _])) =>
    match q0.lots, r0.lots with
    | [ql], [rl] =>
      ql.recognized == 10 && ql.corporateBasis == 50 &&
      q0.corporateBootGain == some 6 && q0.bootPropertyBasis == 10 && q0.aggregateStockBasis == 40 &&
      rl.recognized == 15 && rl.corporateBasis == 55 &&
      r0.corporateBootGain == some 5 && r0.bootPropertyBasis == 15 && r0.aggregateStockBasis == 40
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A qualifying Rev. Rul. 2003-51 successive §351 exchange settles cleanly with
ordinary tangible noncash property boot (`otherBoot`, §351(f)/§311(b)) in both steps. -/
theorem successiveIssue_tangibleBoot_settled :
    successiveTangibleBootKey successiveTangibleBootCase = true := by
  cbv

private def pooledZeroMixedDebtCase : Exchange :=
  let owner0 : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 78, 100⟩] }
  let oblig : AssumedExpense := {
    id := 911, price := 10, expense := 10, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := true, avoidanceDetermination := false,
    allocation := .residual [(4, 5), (6, 5), (1, 6), (3, 6)],
    obligations := [oblig] }
  let holder : Transferor := {
    id := 1,
    lots := [asset 1 0 35, asset 3 0 15, asset 4 60 50, asset 6 40 30],
    stockValue := 75, debt := 15, deductibleDebt := 10,
    debtAllocation := [(1, 0), (3, 0), (4, 10), (6, 5)],
    expenseSchedule := some sched,
    transferredBusinessException := some true,
    allowableLossLots := [1, 3],
    zeroValueFacts := some [⟨1, .exchangedForStockAsPackage [1, 3] [(1, 2)], none⟩, ⟨3, .conveyed, none⟩],
    pooledZeroValuePrice := some ⟨[4, 6], "Executed pooled agreement with mixed debt"⟩,
    issuedClasses := [⟨3, 15, 75⟩] }
  { date := 20250630, parties := [owner0, holder],
    holdings := [⟨0, 0, 78, 1⟩, ⟨1, 1, 2, 1⟩, ⟨1, 3, 15, 0⟩, ⟨2, 0, 20, 1⟩] }

private def pooledZeroMixedDebtKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [_, h]) =>
    match h.lots, h.exchangeGain with
    | [l1, l3, l4, l6], some g =>
      g.total == 0 && h.aggregateStockBasis == 115 &&
      l1.corporateBasis == 14 && l3.corporateBasis == 6 &&
      l4.corporateBasis == 50 && l6.corporateBasis == 30
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A pooled zero-value §351 exchange carrying both counted assumed liabilities and
§357(c)(3) deductible liabilities settles cleanly with §362(e)(2) inside-basis reduction
and preserved `§358` aggregate stock basis. -/
theorem pooledZeroValue_mixedCountedAndDeductibleDebt_settled :
    pooledZeroMixedDebtKey pooledZeroMixedDebtCase = true := by
  cbv

private def linkedAwardBootDebtCase : Exchange :=
  let base := documentedFounderPrice false
  let parties := base.parties.map fun p =>
    if p.id != 0 then p else
      {p with lots := [asset 0 9000 4000], cash := 600, debt := 400}
  let ts := base.founderTransfers.map fun t =>
    {t with serviceFacts := t.serviceFacts.map fun f =>
      {f with restrictedIssuerAward := f.restrictedIssuerAward.map fun a =>
        {a with priceExchange := a.priceExchange.map fun e =>
          {e with independentClosingAfterFounderIssuance := false}}}}
  {base with parties, founderTransfers := ts}

private def linkedAwardBootDebtKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [f, _]) =>
    match f.lots, f.founderServices with
    | [fl], [svc] =>
      match svc.restrictedAward with
      | some a =>
        fl.recognized == 600 && fl.corporateBasis == 4600 &&
        svc.compensationIncome == 5000 && a.priceSection351 == some true
      | none => false
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Original founders in a common award closing settle cleanly with ordinary §351(b)
cash boot and §357(a) assumed debt on appreciated operating property while preserving the
employee's §351(a)/§83(b) property exchange and compensation amounts. -/
theorem linkedAward_originalFounderBootAndDebt_settled :
    linkedAwardBootDebtKey linkedAwardBootDebtCase = true := by
  cbv

private def linkedAwardTangibleBootCase : Exchange :=
  let base := documentedFounderPrice false
  let parties := base.parties.map fun p =>
    if p.id != 0 then p else
      {p with lots := [asset 0 9000 4000], otherBoot := 1000, bootBasisToCorporation := some 400}
  let ts := base.founderTransfers.map fun t =>
    {t with serviceFacts := t.serviceFacts.map fun f =>
      {f with restrictedIssuerAward := f.restrictedIssuerAward.map fun a =>
        {a with priceExchange := a.priceExchange.map fun e =>
          {e with independentClosingAfterFounderIssuance := false}}}}
  {base with parties, founderTransfers := ts}

private def linkedAwardTangibleBootKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [f, _]) =>
    match f.lots, f.founderServices with
    | [fl], [svc] =>
      match svc.restrictedAward with
      | some a =>
        fl.recognized == 1000 && fl.corporateBasis == 5000 &&
        f.corporateBootGain == some 600 && f.bootPropertyBasis == 1000 &&
        f.aggregateStockBasis == 4000 &&
        svc.compensationIncome == 5000 && a.priceSection351 == some true
      | none => false
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Original founders in a common award closing settle cleanly with ordinary tangible
noncash property boot (`otherBoot`, §351(f)/§311(b)) on appreciated operating property while
preserving the employee's §351(a)/§83(b) property exchange and compensation amounts. -/
theorem linkedAward_originalFounderTangibleBoot_settled :
    linkedAwardTangibleBootKey linkedAwardTangibleBootCase = true := by
  cbv

private def barterDistributionCase : Exchange :=
  let u : BarterUse := { relinquished := some true, replacement := some true, lossAllowed := some true }
  let barter : BarterFacts := {
    surrenderedLot := 1, receivedLot := 8,
    surrenderedKind := .equipment, receivedKind := .equipment,
    transferor := u, corporation := u, unrelated := some true }
  let p0 : Transferor := {
    id := 0, lots := [asset 1 100 40], stockValue := 0, otherBoot := 100,
    distributedAssets := some [⟨8, 100, 60⟩],
    propertyBarters := some [barter] }
  let p1 : Transferor := {
    id := 1, lots := [asset 2 400 120], stockValue := 400,
    issuedClasses := [⟨0, 80, 400⟩] }
  { date := 20250630, parties := [p0, p1],
    holdings := [⟨1, 0, 65, 1⟩, ⟨2, 0, 35, 1⟩],
    distributions := [⟨1, 2, 0, 15, none⟩] }

private def barterDistributionKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.propertyBarters [swap] [] (some (.qualified [q]))) =>
    swap.transferor.recognized == some 60 && swap.transferor.replacementBasis == some 100 &&
    swap.corporation.recognized == some 40 && swap.corporation.replacementBasis == some 100 &&
    q.owner == 1 && q.aggregateStockBasis == 120 &&
    q.lots.map (·.recognized) == [0]
  | _ => false

set_option maxHeartbeats 1500000 in
/-- An independent documented equipment barter by one party composes cleanly with a
corporate co-transferor's §351(c)(1) stock distribution restoring 80% control without
affecting the barter posting. -/
theorem barter_withCorporateDistribution_settled :
    barterDistributionKey barterDistributionCase = true := by
  cbv

private def deductibleNoteCase (basis : Nat) (exc : Option Bool) : Exchange :=
  let note : PurchaseNote := {
    due := 20300630, useProposed351 := true,
    lots := [⟨0, 20, 10, 0, 0, 0, .eligible, [⟨20260630, 20, 0⟩], none⟩] }
  let seller : Transferor := {
    id := 0, lots := [asset 0 100 basis], stockValue := 70, otherBoot := 20,
    deductibleDebt := 10, transferredBusinessException := exc,
    purchaseNote := some note }
  { date := 20250630, parties := [seller], holdings := [⟨0, 0, 80, 1⟩, ⟨1, 0, 20, 1⟩] }

private def deductibleNoteSettledKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [q]) =>
    match q.lots, q.installment with
    | [l], [n] =>
      match n.years with
      | [y0, y1] =>
        l.recognized == 0 && l.corporateBasis == 40 && q.aggregateStockBasis == 40 &&
        n.issueNoteBasis == 0 && y0.gain == 0 && y1.gain == 20 &&
        y0.corporateBasisBeforeRecovery == some 40 &&
        y1.corporateBasisBeforeRecovery == some 60
      | _ => false
    | _, _ => false
  | _ => false

private def deductibleNotePendingKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualifiedGainPending [q] _) =>
    q.settlementReview.code == "qualifiedInstallment"
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A single-parcel §351 installment exchange with `basis ≤ stockValue`, no counted debt,
and a §357(c)(3) deductible liability settles cleanly under the 1984 proposed method, while
`basis > stockValue` stays on the `qualifiedInstallment` pending boundary. -/
theorem qualifiedInstallment_withDeductibleDebt_settled :
    deductibleNoteSettledKey (deductibleNoteCase 40 none) = true ∧
    deductibleNotePendingKey (deductibleNoteCase 80 (some true)) = true := by
  constructor <;> cbv

private def fixedSeniorDeductibleCase (exc : Option Bool) (avoid : Bool) : Exchange :=
  let lot : Lot := { id := 7, exposure := .operating 7, value := 100, basis := 96, acquired := 20230501, tackable := true }
  let owner : Transferor := {
    id := 0, lots := [lot], stockValue := 0, deductibleDebt := 20,
    avoidance := avoid, transferredBusinessException := exc }
  let oldCommon : List PriorCommonBlock := [⟨11, 1, 5, 8, 20220101⟩, ⟨12, 1, 5, 9, 20240101⟩]
  let oldSenior : List PriorCommonBlock := [⟨21, 2, 86, 75, 20210101⟩]
  { date := 20250801, parties := [owner], holdings := [⟨0, 0, 2, 0⟩, ⟨0, 1, 2, 1⟩],
    soleOwnerContribution := some {
      owner := 0, stockClass := 0, solventBefore := true, priorBlocks := some oldCommon },
    soleOwnerFixedSenior := some {
      stockClass := 1, priorityPerShare := 50, netLiquidationBefore := 60, netLiquidationAfter := 140,
      onlyFixedLiquidationPreference := true, commonIssueLeavesClassRightsUnchanged := true,
      priorBlocks := oldSenior, commonComponentByLot := some [(7, 40)] } }

private def fixedSeniorDeductibleKey (x : Exchange) (rec corpB stockB red358h blkAdd : Nat) : Bool :=
  match assessFormation x with
  | .ok (.fixedSeniorAddition ex post) =>
    match ex.lots, post.common with
    | [l], some [b1, b2] =>
      l.recognized == rec && l.corporateBasis == corpB &&
      ex.aggregateStockBasis == stockB && ex.reduction358h == red358h &&
      post.priority == 100 && post.afterTransfer.preferred == 100 && post.afterTransfer.common == 40 &&
      b1.addedBasis == blkAdd && b2.addedBasis == blkAdd
    | _, _ => false
  | _ => false

private def fixedSeniorDeductibleMissingKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualifiedGainPending [q] _) => q.settlementReview.code == "businessException"
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A fixed-senior preferred sole-owner capitalization with a §357(c)(3) deductible
liability settles cleanly across `§358(h)` exception/reduction and `§357(b)` avoidance
outcomes, while requiring `§358(h)(2)` exception facts when `before358h > stockValue`. -/
theorem soleOwnerFixedSenior_deductibleDebt_settled :
    fixedSeniorDeductibleKey (fixedSeniorDeductibleCase (some true) false) 0 96 96 0 48 = true ∧
    fixedSeniorDeductibleKey (fixedSeniorDeductibleCase (some false) false) 0 96 80 16 40 = true ∧
    fixedSeniorDeductibleKey (fixedSeniorDeductibleCase none true) 4 100 80 0 40 = true ∧
    fixedSeniorDeductibleMissingKey (fixedSeniorDeductibleCase none false) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def mergerDeductibleCase (stat : Option Bool) (stock debt ded received : Nat)
    (acq : Option AcquisitiveTransfer := none)
    (div : Option MergerDivisiveDistributionFinding := none)
    (preHoldings : Option (List Holding) := none) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 1 100 40], stockValue := stock, debt := debt, deductibleDebt := ded }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := received, cash := 0, acquirerLots := [], targetProperty := [],
    blocks := [⟨1, stock, 35, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := stat, commonRequirements := some true,
    shareholders := [h], acquisitiveTransfer := acq,
    targetPreDistributionHoldings := preHoldings, targetDivisiveDistribution := div }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, received, 1⟩, ⟨8, 0, 100 - received, 1⟩], assetPlan := some plan }

private def mergerDeductibleKey (x : Exchange) (route : String) (gain basis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization p none) =>
    p.reorganizationType == route && p.targetExchangeGain == some gain &&
    p.acquiredAssets == [⟨1, basis⟩]
  | _ => false

private def acq49 : AcquisitiveTransfer := {
  substantiallyAll := some true, completeDistribution := some true,
  targetGroupAfter := ⟨⟨49, 100⟩, ⟨49, 100⟩⟩, votingStockFor368 := true }

private def acq80 : AcquisitiveTransfer := {
  substantiallyAll := some true, completeDistribution := some true,
  targetGroupAfter := ⟨⟨80, 100⟩, ⟨80, 100⟩⟩, votingStockFor368 := true }

private def divD : MergerDivisiveDistributionFinding := {
  target := 1, acquirer := 9, distributionDate := 20250630,
  reference := "Executed divisive Type D distribution finding", jointlyQualifies := true }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Target §357(c)(3) deductible liabilities settle cleanly in qualifying direct Type A, C,
and divisive Type D reorganizations, while being excluded from divisive D §357(c)(1)(B)
excess-liability gain. -/
theorem merger_targetDeductibleDebt_settled :
    mergerDeductibleKey (mergerDeductibleCase (some true) 60 20 20 60) "A" 0 40 = true ∧
    mergerDeductibleKey (mergerDeductibleCase (some false) 50 20 30 1 (some acq49)) "C" 0 40 = true ∧
    mergerDeductibleKey (mergerDeductibleCase (some false) 50 30 20 80 (some acq80) (some divD)
      (some [⟨1, 0, 80, 1⟩, ⟨8, 0, 20, 1⟩])) "D" 0 40 = true ∧
    mergerDeductibleKey (mergerDeductibleCase (some false) 40 45 15 80 (some acq80) (some divD)
      (some [⟨1, 0, 80, 1⟩, ⟨8, 0, 20, 1⟩])) "D" 5 45 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def barterUnderwritingCase (s1 s3 : Nat) : Exchange :=
  let u : BarterUse := { relinquished := some true, replacement := some true, lossAllowed := some true }
  let barter : BarterFacts := {
    surrenderedLot := 1, receivedLot := 8,
    surrenderedKind := .equipment, receivedKind := .equipment,
    transferor := u, corporation := u, unrelated := some true }
  let p0 : Transferor := {
    id := 0, lots := [asset 1 100 40], stockValue := 0, otherBoot := 100,
    distributedAssets := some [⟨8, 100, 60⟩],
    propertyBarters := some [barter] }
  let p1 : Transferor := {
    id := 1, lots := [asset 2 400 120], stockValue := 400,
    issuedClasses := [⟨0, s1, 400⟩] }
  { date := 20250630, parties := [p0, p1],
    holdings := [⟨1, 0, s1, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, s3, 1⟩],
    cashUnderwritings := [⟨2, 9, 99, 200, 0, 20, true, false, none⟩] }

private def barterUnderwritingQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.propertyBarters [swap] [] (some (.qualified [q1, q2]))) =>
    swap.transferor.recognized == some 60 && swap.corporation.recognized == some 40 &&
    q1.owner == 1 && q1.aggregateStockBasis == 120 &&
    q2.owner == 2 && q2.aggregateStockBasis == 200
  | _ => false

private def barterUnderwritingTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.propertyBarters [swap] [] (some (.taxable _ [t1, t2]))) =>
    swap.transferor.recognized == some 60 && swap.corporation.recognized == some 40 &&
    t1.owner == 1 && t2.owner == 2
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- An independent documented equipment barter composes cleanly with a Reg. §1.351-1(a)(3)
qualified cash underwriting at both 80% and 79% control without affecting the barter posting. -/
theorem barter_withCashUnderwriting_settled :
    barterUnderwritingQualKey (barterUnderwritingCase 60 20) = true ∧
    barterUnderwritingTaxKey (barterUnderwritingCase 59 21) = true := by
  constructor <;> cbv

private def mixedDebtNoteCase (basis stock debt : Nat) (exc : Option Bool := none) : Exchange :=
  let note : PurchaseNote := {
    due := 20300630, useProposed351 := true,
    lots := [⟨0, 20, debt + 10, 0, 0, 0, .eligible, [⟨20260630, 20, 0⟩], none⟩] }
  let seller : Transferor := {
    id := 0, lots := [asset 0 100 basis], stockValue := stock, otherBoot := 20,
    debt := debt, deductibleDebt := 10, transferredBusinessException := exc,
    purchaseNote := some note }
  { date := 20250630, parties := [seller], holdings := [⟨0, 0, 80, 1⟩, ⟨1, 0, 20, 1⟩] }

private def mixedDebtNoteSettledKey (x : Exchange)
    (stockBasis closeGain collectGain rec0 rec1 : Nat) : Bool :=
  match assessFormation x with
  | .ok (.qualified [q]) =>
    match q.lots, q.installment with
    | [l], [n] =>
      match n.years with
      | [y0, y1] =>
        l.recognized == closeGain && l.corporateBasis == rec0 &&
        q.aggregateStockBasis == stockBasis && n.issueNoteBasis == 0 &&
        y0.gain == closeGain && y1.gain == collectGain &&
        y0.corporateBasisBeforeRecovery == some rec0 &&
        y1.corporateBasisBeforeRecovery == some rec1
      | _ => false
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A single-parcel §351 installment exchange with mixed counted debt (within or above
basis) and §357(c)(3) deductible liabilities settles under the 1984 proposed method
when `basis ≤ stockValue + debt`, while `basis > stockValue + debt` remains open. -/
theorem qualifiedInstallment_mixedDebtAndDeductible_settled :
    mixedDebtNoteSettledKey (mixedDebtNoteCase 60 50 20) 40 0 20 60 80 = true ∧
    mixedDebtNoteSettledKey (mixedDebtNoteCase 40 10 60) 0 20 20 60 80 = true ∧
    deductibleNotePendingKey (mixedDebtNoteCase 80 50 20 (some true)) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def linkedAwardDistinctLossCase (founderReduce empReduce : Bool) : Exchange :=
  let p0 : Transferor := {
    id := 0, lots := [asset 0 8000 10000], stockValue := 2000, reduceStock := founderReduce,
    issuedClasses := [⟨0, 20, 2000⟩] }
  let p1 : Transferor := {
    id := 1, lots := [asset 1 2000 1500], stockValue := 2000,
    issuedClasses := [⟨0, 20, 2000⟩] }
  let p2 : Transferor := {
    id := 2, lots := [], stockValue := 6000, issuedClasses := [⟨0, 60, 6000⟩] }
  let facts : PayerCashFacts := {
    availableEP := some 1000,
    ownership := some ⟨⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,true,false,some false⟩ }
  let priceEx : AwardPriceExchange := {
    propertyShares := 10, independentClosingAfterFounderIssuance := false,
    domesticOperatingIssuer := true, noBindingStockDisposition := true,
    diversifiesInterests := some false, reduceStock := some empReduce,
    linkedRelativelySmallProperty := some false,
    postAwardTaxHoldings := some [⟨0, 0, 20, 1⟩, ⟨1, 0, 20, 1⟩, ⟨2, 0, 60, 1⟩] }
  let award : RestrictedFounderAward := {
    validElection := true,
    priceProperties := [⟨17, 1000, 1200, none, none, none, none⟩],
    providerYearEndMonth := some 12, issuerYearEndMonth := some 12,
    payerCashFacts := some facts, priceExchange := some priceEx }
  let tr : FounderShareTransfer := {
    payer := 0, recipient := 2, shares := 60, purpose := .compensation,
    serviceFacts := some { serviceRecipient := .issuer, expense := some .ordinaryCurrent,
                           restrictedIssuerAward := some award } }
  { date := 20250630, parties := [p0, p1, p2],
    holdings := [⟨0, 0, 20, 1⟩, ⟨1, 0, 20, 1⟩, ⟨2, 0, 60, 1⟩], founderTransfers := [tr] }

private def linkedAwardDistinctLossKey (x : Exchange)
    (founderCorp founderStock empReceipt empClosing : Nat) : Bool :=
  match assessFormation x with
  | .ok (.qualified (f :: _)) =>
    match f.lots, f.founderServices with
    | [fl], [svc] =>
      match svc.restrictedAward with
      | some a =>
        match a.priceProperties with
        | [item] =>
          fl.recognized == 0 && fl.corporateBasis == founderCorp &&
          f.aggregateStockBasis == founderStock &&
          svc.compensationIncome == 5000 && a.priceSection351 == some true &&
          item.issuerReceiptBasis == some empReceipt && a.employee.closingBasis == empClosing
        | _ => false
      | none => false
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- In a common closing linked with a distinct employee's property-and-service award,
both the original founder's built-in loss operating property and the employee's built-in
loss price property settle cleanly under §362(e)(2) and §362(e)(2)(C). -/
theorem awardPriceLinkedClosing_distinctLoss_settled :
    linkedAwardDistinctLossKey (linkedAwardDistinctLossCase false false) 8000 10000 1000 6200 = true ∧
    linkedAwardDistinctLossKey (linkedAwardDistinctLossCase true true) 10000 8000 1200 6000 = true := by
  constructor <;> cbv

private def successiveUnderwritingCase : Exchange :=
  let p0 : Transferor := {
    id := 0, lots := [asset 0 60 25], stockValue := 60, issuedClasses := [⟨0, 60, 60⟩] }
  let s0 : Transferor := {
    id := 0, lots := [⟨10, .security 20 0, 60, 0, true, 20250630⟩],
    stockValue := 60, issuedClasses := [⟨0, 60, 60⟩] }
  let s5 : Transferor := {
    id := 5, lots := [⟨11, .security 20 0, 20, 0, true, 20250630⟩],
    stockValue := 20, issuedClasses := [⟨0, 20, 20⟩] }
  let s2 : Transferor := {
    id := 2, lots := [asset 13 20 12], stockValue := 20, issuedClasses := [⟨0, 20, 20⟩] }
  let succ : SuccessiveIssue := {
    firstIssuer := 20, secondIssuer := 21, secondDate := 20250630,
    sequenceReference := "Rev. Rul. 2003-51 with Step 1 cash underwriting",
    stockDeliveries := [⟨0, 0, none, 10, 60⟩, ⟨5, 0, none, 11, 20⟩],
    parties := [s0, s5, s2],
    holdings := [⟨0, 0, 60, 1⟩, ⟨5, 0, 20, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, 25, 1⟩] }
  { date := 20250630, integration := .qualifiedSuccessive, agreementDate := some 20250601,
    parties := [p0],
    holdings := [⟨0, 0, 60, 1⟩, ⟨5, 0, 20, 1⟩, ⟨4, 0, 20, 1⟩],
    cashUnderwritings := [⟨5, 9, 99, 20, 0, 20, true, false, none⟩],
    successiveIssue := some succ }

private def successiveUnderwritingKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.successiveIssue _ none (.qualified [q0, q5]) (.qualified [r0, r5, _])) =>
    q0.owner == 0 && q0.aggregateStockBasis == 25 &&
    q5.owner == 5 && q5.aggregateStockBasis == 20 &&
    r0.owner == 0 && r0.aggregateStockBasis == 25 &&
    r5.owner == 5 && r5.aggregateStockBasis == 20 &&
    r5.lots.map (·.corporateBasis) == [20]
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A Step 1 Reg. §1.351-1(a)(3) qualified cash underwriting composes cleanly with a
Rev. Rul. 2003-51 successive §351 transfer, counting toward Step 1 §368(c) control and
carrying exact cash-issue basis (`20`) into Step 2 when delivered. -/
theorem successiveIssue_withCashUnderwriting_settled :
    successiveUnderwritingKey successiveUnderwritingCase = true := by
  cbv

private def mergerUnderwritingCase (targetShares : Nat) : Exchange :=
  let cash := 100 - targetShares
  let t : Transferor := {
    id := 1, lots := [asset 1 100 40], stockValue := targetShares, cash := cash }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := targetShares, cash := cash, acquirerLots := [],
    targetProperty := [], blocks := [⟨1, 100, 35, none⟩] }
  let c : Transferor := {
    id := 3, lots := [asset 3 20 12], stockValue := 20, issuedClasses := [⟨0, 10, 20⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true, shareholders := [h] }
  { date := 20250630, reorganizationPlan := true, parties := [t, c],
    holdings := [⟨2, 0, targetShares, 1⟩, ⟨3, 0, 10, 1⟩, ⟨4, 0, 20, 1⟩, ⟨8, 0, 100 - targetShares - 30, 1⟩],
    cashUnderwritings := [⟨4, 9, 99, 40, 0, 20, true, false, none⟩],
    assetPlan := some plan }

private def mergerUnderwritingQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization p (some (.qualified [q3, q4]))) =>
    p.reorganizationType == "A" && q3.owner == 3 && q3.aggregateStockBasis == 12 &&
    q4.owner == 4 && q4.aggregateStockBasis == 40
  | _ => false

private def mergerUnderwritingTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization p (some (.taxable _ [t3, t4]))) =>
    p.reorganizationType == "A" && t3.owner == 3 && t4.owner == 4
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic direct Type A reorganizations compose cleanly with companion
Reg. §1.351-1(a)(3) qualified cash underwritings across 80% and 79% control. -/
theorem merger_withCashUnderwriting_settled :
    mergerUnderwritingQualKey (mergerUnderwritingCase 50) = true ∧
    mergerUnderwritingTaxKey (mergerUnderwritingCase 49) = true := by
  constructor <;> cbv

private def inKindRedemptionUnderwritingCase (holderShares : Nat) : Exchange :=
  let p0 : Transferor := {
    id := 0, lots := [⟨0, .security 20 2, 120, 20, true, 20200101⟩],
    stockValue := 120, issuedClasses := [⟨0, 1, 120⟩] }
  let c : Transferor := {
    id := 2, lots := [asset 2 400 50], stockValue := 400, issuedClasses := [⟨0, 4, 400⟩] }
  let r : InKindRedemption := {
    contributor := 0, departing := 1, acquirer := 10, sourceIssuer := 20, sourceIssue := 2,
    contributedLot := 0, redeemedBlock := 32, stockClass := 0, redeemedShares := 1,
    redeemedBasis := 50, redemptionDate := 20251231, propertyValueAtRedemption := 120,
    character := .unresolved, attributedSharesAfter := 0, qualifies355 := false,
    personalPurchaseObligation := false, equalizingCash := 0, companionIssueAfterSwap := some true }
  { date := 20250630, parties := [p0, c],
    holdings := [⟨0, 0, holderShares, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 4, 1⟩, ⟨4, 0, 4, 1⟩],
    cashUnderwritings := [⟨4, 9, 99, 100, 0, 4, true, false, none⟩],
    inKindRedemption := some r }

private def inKindUnderwritingQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.inKindRedemption .unresolved (some direct) (some separate) (some (.qualified [_, _, _]))
      (some (.qualified [_, c4])) none none _) =>
    direct.contributorRecognized == some 100 && separate.corporateGain == some 100 &&
    c4.owner == 4 && c4.aggregateStockBasis == 100
  | _ => false

private def inKindUnderwritingTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.inKindRedemption .unresolved _ _ (some (.qualified [_, _, _]))
      (some (.taxable _ [_, t4])) none none _) =>
    t4.owner == 4 && t4.stockCost == 100
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic traced in-kind redemptions compose cleanly with disjoint
Reg. §1.351-1(a)(3) qualified cash underwritings across direct-swap companions
(at both 80% and <80% control) and the separate-steps formal issuance. -/
theorem inKindRedemption_withCashUnderwriting_settled :
    inKindUnderwritingQualKey (inKindRedemptionUnderwritingCase 2) = true ∧
    inKindUnderwritingTaxKey (inKindRedemptionUnderwritingCase 3) = true := by
  constructor <;> cbv

private def pooledZeroAvoidanceCase : Exchange :=
  let owner0 : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 78, 100⟩] }
  let oblig : AssumedExpense := {
    id := 911, price := 10, expense := 10, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := true,
    allocation := .relativeValues, obligations := [oblig] }
  let holder : Transferor := {
    id := 1,
    lots := [asset 1 0 35, asset 3 0 15, asset 4 60 50, asset 6 40 30],
    stockValue := 70, debt := 20, deductibleDebt := 10, avoidance := true,
    debtAllocation := [(1, 0), (3, 0), (4, 12), (6, 8)],
    expenseSchedule := some sched,
    allowableLossLots := [1, 3],
    zeroValueFacts := some [⟨1, .exchangedForStockAsPackage [1, 3] [(1, 2)], none⟩, ⟨3, .conveyed, none⟩],
    pooledZeroValuePrice := some ⟨[4, 6], "Executed pooled agreement with §357(b) avoidance debt"⟩,
    issuedClasses := [⟨3, 15, 70⟩] }
  { date := 20250630, parties := [owner0, holder],
    holdings := [⟨0, 0, 78, 1⟩, ⟨1, 1, 2, 1⟩, ⟨1, 3, 15, 0⟩, ⟨2, 0, 20, 1⟩] }

private def pooledZeroAvoidanceKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [_, h]) =>
    match h.lots, h.exchangeGain with
    | [l1, l3, l4, l6], some g =>
      g.section357bApplies && g.section357bDeemedMoney == 30 && g.section357c == 0 &&
      g.total == 20 && l1.recognized == 0 && l3.recognized == 0 &&
      l4.recognized == 10 && l6.recognized == 10 &&
      l4.corporateBasis == 60 && l6.corporateBasis == 40 && h.aggregateStockBasis == 120
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Pooled zero-value §351 exchanges settle cleanly with §357(b) tax-avoidance
counted and deductible liabilities (including `avoidanceDetermination = true`). -/
theorem pooledZeroValue_avoidanceDebt_settled :
    pooledZeroAvoidanceKey pooledZeroAvoidanceCase = true := by
  cbv

private def conduitUnderwritingDirectCase (extraShares : Nat) : Exchange :=
  let blocks : List ConduitStockBlock := [
    ⟨0, 0, 1, some 50, 1⟩,
    ⟨1, 1, 1, some 60, 1⟩,
    ⟨2, 2, 1, none, 0⟩]
  let p3 : Transferor := {
    id := 3, lots := [asset 3 300 120],
    stockValue := 300, issuedClasses := [⟨0, 12, 300⟩] }
  let r : StockConduitRedemption := {
    character := .shareholderExchange, acquirer := 40, stockClass := 0, sourceIssuer := 50,
    sourceIssue := 0, sourceSharesOutstanding := 3, departing := 2,
    redeemedBlock := 10, redeemedShares := 2, redemptionDate := 20250301,
    blocks := blocks, equalizingCash := 0, companionIssueAfterSwap := some true }
  let baseHoldings := [⟨0, 0, 1, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 2, 1⟩, ⟨3, 0, 12, 1⟩, ⟨4, 0, 4, 1⟩]
  let hs := if extraShares == 0 then baseHoldings else baseHoldings ++ [⟨5, 0, extraShares, 1⟩]
  { date := 20250228, parties := [p3],
    holdings := hs,
    cashUnderwritings := [⟨4, 90, 99, 100, 0, 4, true, false, none⟩],
    stockConduitRedemption := some r }

private def conduitUnderwritingSeparateCase : Exchange :=
  let blocks : List ConduitStockBlock := [
    ⟨0, 0, 1, some 50, 1⟩,
    ⟨1, 1, 1, some 60, 1⟩,
    ⟨2, 2, 1, none, 0⟩]
  let p0 : Transferor := {
    id := 0, lots := [⟨0, .security 50 0, 100, 50, true, 20240101⟩],
    stockValue := 100, issuedClasses := [⟨0, 1, 100⟩] }
  let p1 : Transferor := {
    id := 1, lots := [⟨1, .security 50 0, 100, 60, true, 20240101⟩],
    stockValue := 100, issuedClasses := [⟨0, 1, 100⟩] }
  let p2 : Transferor := {
    id := 2, lots := [⟨2, .security 50 0, 100, 70, true, 20240101⟩],
    stockValue := 100, issuedClasses := [⟨0, 2, 100⟩] }
  let p3 : Transferor := {
    id := 3, lots := [asset 3 300 120],
    stockValue := 300, issuedClasses := [⟨0, 12, 300⟩] }
  let r : StockConduitRedemption := {
    character := .separateSteps, acquirer := 40, stockClass := 0, sourceIssuer := 50,
    sourceIssue := 0, sourceSharesOutstanding := 3, departing := 2,
    redeemedBlock := 10, redeemedShares := 2, redemptionDate := 20250301,
    blocks := blocks, equalizingCash := 0 }
  { date := 20250228, parties := [p0, p1, p2, p3],
    holdings := [⟨0, 0, 1, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 2, 1⟩, ⟨3, 0, 12, 1⟩, ⟨4, 0, 4, 1⟩],
    cashUnderwritings := [⟨4, 90, 99, 100, 0, 4, true, false, none⟩],
    stockConduitRedemption := some r }

private def conduitUnderwritingQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockConduitRedemption red none (some (.qualified [c3, c4])) none none) =>
    red.character == .shareholderExchange &&
    c3.owner == 3 && c3.aggregateStockBasis == 120 &&
    c4.owner == 4 && c4.aggregateStockBasis == 100
  | _ => false

private def conduitUnderwritingTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockConduitRedemption red none (some (.taxable _ [t3, t4])) none none) =>
    red.character == .shareholderExchange &&
    t3.owner == 3 && t4.owner == 4 && t4.stockCost == 100
  | _ => false

private def conduitUnderwritingSepKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockConduitRedemption red (some (.qualified [s0, s1, s2, s3, s4])) none none none) =>
    red.character == .separateSteps &&
    s0.owner == 0 && s1.owner == 1 && s2.owner == 2 && s3.owner == 3 &&
    s4.owner == 4 && s4.aggregateStockBasis == 100
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Domestic traced stock-conduit (*Kuper*) redemptions compose cleanly with
disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across both the
direct-companion arm (80% vs <80% control) and the separate-steps arm. -/
theorem stockConduitRedemption_withCashUnderwriting_settled :
    conduitUnderwritingQualKey (conduitUnderwritingDirectCase 0) = true ∧
    conduitUnderwritingTaxKey (conduitUnderwritingDirectCase 1) = true ∧
    conduitUnderwritingSepKey conduitUnderwritingSeparateCase = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def courtDistributionUnderwritingCase (outside : Nat) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 90, cash := 10,
    issuedClasses := [⟨0, 90, 90⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨30, 25, false, true, none, some true⟩ }
  { date := 20250630, parties := [debtor],
    holdings := [⟨0, 0, 40, 1⟩, ⟨3, 0, 30, 1⟩, ⟨1, 0, 10, 1⟩, ⟨2, 0, 20 + outside, 1⟩],
    distributions := [⟨0, 3, 0, 30, none⟩],
    cashUnderwritings := [⟨1, 7, 8, 10, 0, 10, true, false, none⟩],
    bankruptcyStockForDebt := true, courtPayments := some [pay],
    courtRetainedConsideration := some [0] }

private def courtDistUnderwritingKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some false) [c] (.qualified [d, buyer])) =>
    c.assets.map (·.recognized) == [some 12] &&
    d.owner == 0 && d.lots.map (·.recognized) == [10] &&
    d.lots.map (·.corporateBasis) == [42] && d.aggregateStockBasis == 32 &&
    buyer.owner == 1 && buyer.lots.map (·.recognized) == [0] && buyer.aggregateStockBasis == 10
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Domestic ordinary §351(e)(2) court plans combining §351(c)(1) retained-share
distributions with disjoint Reg. §1.351-1(a)(3) qualified cash underwritings settle
cleanly across creditor slices, retained postings, and restored control. -/
theorem courtPlan_distributionAndCashUnderwriting_settled :
    courtDistUnderwritingKey (courtDistributionUnderwritingCase 0) = true := by
  cbv

private def successiveExpenseAvoidanceCase : Exchange :=
  let oblig : AssumedExpense := {
    id := 911, price := 20, expense := 20, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := true,
    allocation := .relativeValues, obligations := [oblig] }
  let p0 : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 80, deductibleDebt := 20,
    avoidance := true, expenseSchedule := some sched, issuedClasses := [⟨0, 80, 80⟩] }
  let s0 : Transferor := {
    id := 0, lots := [⟨10, .security 20 0, 80, 0, true, 20250630⟩],
    stockValue := 80, issuedClasses := [⟨0, 80, 80⟩] }
  let s2 : Transferor := {
    id := 2, lots := [asset 13 20 12], stockValue := 20, issuedClasses := [⟨0, 20, 20⟩] }
  let succ : SuccessiveIssue := {
    firstIssuer := 20, secondIssuer := 21, secondDate := 20250630,
    sequenceReference := "Rev. Rul. 2003-51 with Step 1 itemized §357(b) expense",
    stockDeliveries := [⟨0, 0, none, 10, 80⟩],
    parties := [s0, s2],
    holdings := [⟨0, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩] }
  { date := 20250630, integration := .qualifiedSuccessive, agreementDate := some 20250601,
    parties := [p0],
    holdings := [⟨0, 0, 80, 1⟩, ⟨4, 0, 20, 1⟩],
    successiveIssue := some succ }

private def successiveExpenseAvoidanceKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.successiveIssue _ none (.qualified [q0]) (.qualified [r0, _])) =>
    q0.owner == 0 && q0.lots.map (·.recognized) == [20] &&
    q0.lots.map (·.corporateBasis) == [60] && q0.aggregateStockBasis == 40 &&
    r0.owner == 0 && r0.lots.map (·.corporateBasis) == [40] && r0.aggregateStockBasis == 40
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Qualifying Rev. Rul. 2003-51 successive §351 transfers settle itemized
`expenseSchedule` deductible liabilities (including §357(b) `avoidanceDetermination = true`)
and carry the exact post-§358(a)/(h)/§357(b) stock basis into Step 2. -/
theorem successiveIssue_withExpenseScheduleAvoidance_settled :
    successiveExpenseAvoidanceKey successiveExpenseAvoidanceCase = true := by
  cbv

private def continuingCouponOnlyUnderwritingCase : Exchange :=
  let bond : DatedIssuerSecurity := {
    issuer := 9, instrument := 7, purchasedOn := 20250101, holdingPeriodStart := 20250102,
    openingBasis := 500, principal := .outstanding, accruals := [⟨20250102, 20⟩] }
  let p0 : Transferor := {
    id := 0, lots := [asset 0 60 25], stockValue := 60 }
  let p1 : Transferor := {
    id := 1, lots := [], stockValue := 0, accruedInterest := 20,
    issuerDebtFacts := some { datedSecurity := some bond, interestPreviouslyIncluded := some 5 } }
  { date := 20250630, parties := [p0, p1],
    holdings := [⟨0, 0, 60, 1⟩, ⟨1, 0, 20, 1⟩, ⟨2, 0, 20, 1⟩],
    cashUnderwritings := [⟨2, 9, 99, 20, 0, 20, true, false, none⟩] }

private def continuingCouponOnlyKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [q0, q1, q2]) =>
    q0.owner == 0 && q0.aggregateStockBasis == 25 &&
    q1.owner == 1 && q1.lots.isEmpty &&
    (q1.issuerDebt.bind (·.security)).any (fun s => s.currentInterest == some 15 && s.excludedInterestStock == 20) &&
    q2.owner == 2 && q2.aggregateStockBasis == 20
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Pure post-purchase continuing coupon-only creditors (§351(d)(3), zero property lots)
compose cleanly with disjoint Reg. §1.351-1(a)(3) qualified cash underwritings. -/
theorem continuingCouponOnly_withCashUnderwriting_settled :
    continuingCouponOnlyKey continuingCouponOnlyUnderwritingCase = true := by
  cbv

private def mergerDistributionCase (targetShares : Nat) : Exchange :=
  let cash := 100 - targetShares
  let t : Transferor := {
    id := 1, lots := [asset 1 100 40], stockValue := targetShares, cash := cash }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := targetShares, cash := cash, acquirerLots := [],
    targetProperty := [], blocks := [⟨1, 100, 35, none⟩] }
  let c : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 30, issuedClasses := [⟨0, 30, 30⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true, shareholders := [h] }
  { date := 20250630, reorganizationPlan := true, parties := [t, c],
    holdings := [⟨2, 0, targetShares, 1⟩, ⟨3, 0, 20, 1⟩, ⟨5, 0, 10, 1⟩, ⟨8, 0, 100 - targetShares - 30, 1⟩],
    distributions := [⟨3, 5, 0, 10, none⟩],
    assetPlan := some plan }

private def mergerDistQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization p (some (.qualified [q3]))) =>
    p.reorganizationType == "A" && q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

private def mergerDistTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization p (some (.taxable _ [t3]))) =>
    p.reorganizationType == "A" && t3.owner == 3
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic direct Type A reorganizations compose cleanly with disjoint
companion §351(c)(1) stock distributions across 80% and 79% restored control. -/
theorem merger_withCompanionDistribution_settled :
    mergerDistQualKey (mergerDistributionCase 50) = true ∧
    mergerDistTaxKey (mergerDistributionCase 49) = true := by
  constructor <;> cbv

private def inKindDistributionCase (holderShares : Nat) : Exchange :=
  let p0 : Transferor := {
    id := 0, lots := [⟨0, .security 20 2, 120, 20, true, 20200101⟩],
    stockValue := 120, issuedClasses := [⟨0, 1, 120⟩] }
  let c : Transferor := {
    id := 2, lots := [asset 2 400 50], stockValue := 400, issuedClasses := [⟨0, 8, 400⟩] }
  let r : InKindRedemption := {
    contributor := 0, departing := 1, acquirer := 10, sourceIssuer := 20, sourceIssue := 2,
    contributedLot := 0, redeemedBlock := 32, stockClass := 0, redeemedShares := 1,
    redeemedBasis := 50, redemptionDate := 20251231, propertyValueAtRedemption := 120,
    character := .unresolved, attributedSharesAfter := 0, qualifies355 := false,
    personalPurchaseObligation := false, equalizingCash := 0, companionIssueAfterSwap := some true }
  { date := 20250630, parties := [p0, c],
    holdings := [⟨0, 0, holderShares, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 4, 1⟩, ⟨5, 0, 4, 1⟩],
    distributions := [⟨2, 5, 0, 4, none⟩],
    inKindRedemption := some r }

private def inKindDistQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.inKindRedemption .unresolved (some direct) (some separate) (some (.qualified [_, _]))
      (some (.qualified [c2])) none none _) =>
    direct.contributorRecognized == some 100 && separate.corporateGain == some 100 &&
    c2.owner == 2 && c2.aggregateStockBasis == 50
  | _ => false

private def inKindDistTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.inKindRedemption .unresolved _ _ (some (.qualified [_, _]))
      (some (.taxable _ [t2])) none none _) =>
    t2.owner == 2 && t2.assetResults == [(2, 350, 400)]
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic traced in-kind redemptions compose cleanly with disjoint companion
§351(c)(1) stock distributions across direct-swap companions (80% vs <80%) and
the separate-steps formal issuance. -/
theorem inKindRedemption_withCompanionDistribution_settled :
    inKindDistQualKey (inKindDistributionCase 2) = true ∧
    inKindDistTaxKey (inKindDistributionCase 3) = true := by
  constructor <;> cbv

private def conduitDistributionDirectCase (extraShares : Nat) : Exchange :=
  let blocks : List ConduitStockBlock := [
    ⟨0, 0, 1, some 50, 1⟩,
    ⟨1, 1, 1, some 60, 1⟩,
    ⟨2, 2, 1, none, 0⟩]
  let p3 : Transferor := {
    id := 3, lots := [asset 3 400 150],
    stockValue := 400, issuedClasses := [⟨0, 16, 400⟩] }
  let r : StockConduitRedemption := {
    character := .shareholderExchange, acquirer := 40, stockClass := 0, sourceIssuer := 50,
    sourceIssue := 0, sourceSharesOutstanding := 3, departing := 2,
    redeemedBlock := 10, redeemedShares := 2, redemptionDate := 20250301,
    blocks := blocks, equalizingCash := 0, companionIssueAfterSwap := some true }
  let baseHoldings := [⟨0, 0, 1, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 2, 1⟩, ⟨3, 0, 10, 1⟩, ⟨6, 0, 6, 1⟩]
  let hs := if extraShares == 0 then baseHoldings else baseHoldings ++ [⟨5, 0, extraShares, 1⟩]
  { date := 20250228, parties := [p3],
    holdings := hs,
    distributions := [⟨3, 6, 0, 6, none⟩],
    stockConduitRedemption := some r }

private def conduitDistributionSeparateCase : Exchange :=
  let blocks : List ConduitStockBlock := [
    ⟨0, 0, 1, some 50, 1⟩,
    ⟨1, 1, 1, some 60, 1⟩,
    ⟨2, 2, 1, none, 0⟩]
  let p0 : Transferor := {
    id := 0, lots := [⟨0, .security 50 0, 100, 50, true, 20240101⟩],
    stockValue := 100, issuedClasses := [⟨0, 1, 100⟩] }
  let p1 : Transferor := {
    id := 1, lots := [⟨1, .security 50 0, 100, 60, true, 20240101⟩],
    stockValue := 100, issuedClasses := [⟨0, 1, 100⟩] }
  let p2 : Transferor := {
    id := 2, lots := [⟨2, .security 50 0, 100, 70, true, 20240101⟩],
    stockValue := 100, issuedClasses := [⟨0, 2, 100⟩] }
  let p3 : Transferor := {
    id := 3, lots := [asset 3 400 150],
    stockValue := 400, issuedClasses := [⟨0, 16, 400⟩] }
  let r : StockConduitRedemption := {
    character := .separateSteps, acquirer := 40, stockClass := 0, sourceIssuer := 50,
    sourceIssue := 0, sourceSharesOutstanding := 3, departing := 2,
    redeemedBlock := 10, redeemedShares := 2, redemptionDate := 20250301,
    blocks := blocks, equalizingCash := 0 }
  { date := 20250228, parties := [p0, p1, p2, p3],
    holdings := [⟨0, 0, 1, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 2, 1⟩, ⟨3, 0, 10, 1⟩, ⟨6, 0, 6, 1⟩],
    distributions := [⟨3, 6, 0, 6, none⟩],
    stockConduitRedemption := some r }

private def conduitDistQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockConduitRedemption red none (some (.qualified [c3])) none none) =>
    red.character == .shareholderExchange && c3.owner == 3 && c3.aggregateStockBasis == 150
  | _ => false

private def conduitDistTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockConduitRedemption red none (some (.taxable _ [t3])) none none) =>
    red.character == .shareholderExchange && t3.owner == 3 && t3.assetResults == [(3, 250, 400)]
  | _ => false

private def conduitDistSepKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockConduitRedemption red (some (.qualified [s0, s1, s2, s3])) none none none) =>
    red.character == .separateSteps &&
    s0.owner == 0 && s1.owner == 1 && s2.owner == 2 &&
    s3.owner == 3 && s3.aggregateStockBasis == 150
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Domestic traced stock-conduit (*Kuper*) redemptions compose cleanly with
disjoint companion §351(c)(1) stock distributions across direct-companion
(80% vs <80%) and separate-steps arms. -/
theorem stockConduitRedemption_withCompanionDistribution_settled :
    conduitDistQualKey (conduitDistributionDirectCase 0) = true ∧
    conduitDistTaxKey (conduitDistributionDirectCase 1) = true ∧
    conduitDistSepKey conduitDistributionSeparateCase = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def seriesDistributionCase (outside : Nat) : Exchange :=
  let base := pairedDividends304
  let snapHoldings := [⟨0, 0, 49, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 50, 1⟩]
  let comp : Transferor := {
    id := 3, lots := [asset 3 40000 3000], stockValue := 40000, issuedClasses := [⟨0, 400, 40000⟩] }
  let after := snapHoldings ++ [⟨3, 0, 300, 1⟩, ⟨4, 0, 100, 1⟩] ++
    (if outside == 0 then [] else [⟨5, 0, outside, 1⟩])
  { base with
    parties := base.parties ++ [comp]
    holdings := after
    distributions := [⟨3, 4, 0, 100, none⟩]
    stockSaleSeries := base.stockSaleSeries.map fun s =>
      let dated : SaleTimeline304 := {
        snapshots := [⟨0, 20250601, s.issuerBlocks, s.acquirerBlocks, snapHoldings⟩,
                      ⟨1, 20250602, s.issuerBlocks, s.acquirerBlocks, snapHoldings⟩]
        finalIssuer := s.issuerBlocks, finalAcquirer := s.acquirerBlocks, years := [⟨2025, 1000, 2000⟩] }
      { s with purchasesBeforeCompanion := some true, timeline := some dated } }

private def seriesDistQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [_, _]) (.qualified [q3])) =>
    q3.owner == 3 && q3.aggregateStockBasis == 3000
  | _ => false

private def seriesDistTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [_, _]) (.taxable _ [t3])) =>
    t3.owner == 3 && t3.assetResults == [(3, 37000, 40000)]
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic dated §304 stock-sale series preceding an independent companion
formation compose cleanly with disjoint companion §351(c)(1) stock
distributions across 80% and <80% restored control. -/
theorem stockSaleSeries_withCompanionDistribution_settled :
    seriesDistQualKey (seriesDistributionCase 0) = true ∧
    seriesDistTaxKey (seriesDistributionCase 1) = true := by
  constructor <;> cbv

private def seriesUnderwritingCase (outside : Nat) : Exchange :=
  let base := pairedDividends304
  let snapHoldings := [⟨0, 0, 49, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 50, 1⟩]
  let comp : Transferor := {
    id := 3, lots := [asset 3 30000 3000], stockValue := 30000, issuedClasses := [⟨0, 300, 30000⟩] }
  let after := snapHoldings ++ [⟨3, 0, 300, 1⟩, ⟨4, 0, 100, 1⟩] ++
    (if outside == 0 then [] else [⟨5, 0, outside, 1⟩])
  { base with
    parties := base.parties ++ [comp]
    holdings := after
    cashUnderwritings := [⟨4, 9, 99, 10000, 0, 100, true, false, none⟩]
    stockSaleSeries := base.stockSaleSeries.map fun s =>
      let dated : SaleTimeline304 := {
        snapshots := [⟨0, 20250601, s.issuerBlocks, s.acquirerBlocks, snapHoldings⟩,
                      ⟨1, 20250602, s.issuerBlocks, s.acquirerBlocks, snapHoldings⟩]
        finalIssuer := s.issuerBlocks, finalAcquirer := s.acquirerBlocks, years := [⟨2025, 1000, 2000⟩] }
      { s with purchasesBeforeCompanion := some true, timeline := some dated } }

private def seriesUnderwritingQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [_, _]) (.qualified [q3, q4])) =>
    q3.owner == 3 && q3.aggregateStockBasis == 3000 &&
    q4.owner == 4 && q4.aggregateStockBasis == 10000
  | _ => false

private def seriesUnderwritingTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [_, _]) (.taxable _ [t3, t4])) =>
    t3.owner == 3 && t3.assetResults == [(3, 27000, 30000)] && t4.owner == 4
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic dated §304 stock-sale series preceding an independent companion
formation compose cleanly with disjoint qualified cash underwritings across
80% and <80% control. -/
theorem stockSaleSeries_withCashUnderwriting_settled :
    seriesUnderwritingQualKey (seriesUnderwritingCase 0) = true ∧
    seriesUnderwritingTaxKey (seriesUnderwritingCase 1) = true := by
  constructor <;> cbv

private def linkedAwardExpenseCase (avoid : Bool) : Exchange :=
  let base := documentedFounderPrice false
  let oblig : AssumedExpense := {
    id := 911, price := 1000, expense := 1000, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := avoid,
    allocation := .relativeValues, obligations := [oblig] }
  let parties := base.parties.map fun p =>
    if p.id != 0 then p else
      { p with lots := [asset 0 9000 4000], deductibleDebt := 1000,
               avoidance := avoid, expenseSchedule := some sched }
  let ts := base.founderTransfers.map fun t =>
    { t with serviceFacts := t.serviceFacts.map fun f =>
      { f with restrictedIssuerAward := f.restrictedIssuerAward.map fun a =>
        { a with priceExchange := a.priceExchange.map fun e =>
          { e with independentClosingAfterFounderIssuance := false } } } }
  { base with parties, founderTransfers := ts }

private def linkedAwardExpenseKey (x : Exchange) (recog insideBasis stockBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.qualified [f, _]) =>
    match f.lots, f.founderServices with
    | [fl], [svc] =>
      match svc.restrictedAward with
      | some a =>
        fl.recognized == recog && fl.corporateBasis == insideBasis &&
        f.aggregateStockBasis == stockBasis &&
        svc.compensationIncome == 5000 && a.priceSection351 == some true
      | none => false
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Original founders in a common award closing settle cleanly with itemized
`expenseSchedule` deductible liabilities across §357(c)(3) exclusion (`avoid = false`)
and §357(b) avoidance determination (`avoid = true`). -/
theorem linkedAward_founderExpenseSchedule_settled :
    linkedAwardExpenseKey (linkedAwardExpenseCase false) 0 4000 4000 = true ∧
    linkedAwardExpenseKey (linkedAwardExpenseCase true) 1000 5000 4000 = true := by
  constructor <;> cbv

private def barterCashSubCase (s1 s2 : Nat) : Exchange :=
  let u : BarterUse := { relinquished := some true, replacement := some true, lossAllowed := some true }
  let barter : BarterFacts := {
    surrenderedLot := 1, receivedLot := 8,
    surrenderedKind := .equipment, receivedKind := .equipment,
    transferor := u, corporation := u, unrelated := some true,
    independentPrice := some ⟨"sep-1", [6]⟩ }
  let moneyLot : Lot := { id := 6, exposure := .money, value := 60, basis := 60, acquired := 20200101 }
  let p0 : Transferor := {
    id := 0, lots := [asset 1 100 40, moneyLot], stockValue := 60, otherBoot := 100,
    issuedClasses := [⟨0, 12, 60⟩],
    distributedAssets := some [⟨8, 100, 60⟩],
    propertyBarters := some [barter] }
  let p1 : Transferor := {
    id := 1, lots := [asset 2 (s1 * 5) 120], stockValue := s1 * 5,
    issuedClasses := [⟨0, s1, s1 * 5⟩] }
  { date := 20250630, parties := [p0, p1],
    holdings := [⟨0, 0, 12, 1⟩, ⟨1, 0, s1, 1⟩, ⟨2, 0, s2, 1⟩] }

private def barterCashSubQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.propertyBarters [swap] [] (some (.qualified [q0, q1]))) =>
    swap.transferor.recognized == some 60 && swap.corporation.recognized == some 40 &&
    q0.owner == 0 && q0.aggregateStockBasis == 60 &&
    q0.lots.map (fun l => (l.lot, l.recognized, l.corporateBasis)) == [(6, 0, 60)] &&
    q1.owner == 1
  | _ => false

private def barterCashSubTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.propertyBarters [swap] [] (some (.taxable _ [t0, t1]))) =>
    swap.transferor.recognized == some 60 && swap.corporation.recognized == some 40 &&
    t0.owner == 0 && t0.assetResults == [(6, 0, 60)] && t1.owner == 1
  | _ => false

set_option maxHeartbeats 1500000 in
/-- An independent documented equipment barter with a separate priced US-money stock
subscription settles cleanly across 80% and <80% control without treating the money
lot as zero-value shares. -/
theorem barterAndSeparateCashSubscription_settled :
    barterCashSubQualKey (barterCashSubCase 68 20) = true ∧
    barterCashSubTaxKey (barterCashSubCase 67 21) = true := by
  constructor <;> cbv

private def failedControlLandBarterUnderwritingCase : Exchange :=
  let u : BarterUse := { relinquished := some true, replacement := some true, lossAllowed := some true }
  let barter : BarterFacts := {
    surrenderedLot := 1, receivedLot := 8,
    surrenderedKind := .usLand, receivedKind := .usLand,
    transferor := u, corporation := u, unrelated := some true }
  let landLot : Lot := asset 1 100 20
  let p0 : Transferor := {
    id := 0, lots := [landLot], stockValue := 40, otherBoot := 60,
    issuedClasses := [⟨0, 8, 40⟩],
    distributedAssets := some [⟨8, 60, 20⟩],
    propertyBarters := some [barter] }
  let p1 : Transferor := {
    id := 1, lots := [asset 2 255 100], stockValue := 255,
    issuedClasses := [⟨0, 51, 255⟩] }
  { date := 20250630, parties := [p0, p1],
    holdings := [⟨0, 0, 8, 1⟩, ⟨1, 0, 51, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, 21, 1⟩],
    cashUnderwritings := [⟨2, 9, 99, 100, 0, 20, true, false, none⟩] }

private def failedControlLandBarterUnderwritingKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.propertyBarters [swap] [] (some (.taxable _ [t1, t2]))) =>
    swap.transferor.recognized == some 40 && swap.transferor.replacementBasis == some 20 &&
    swap.corporation.recognized == some 0 && swap.corporation.replacementBasis == some 60 &&
    t1.owner == 1 && t2.owner == 2
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A failed-control US-land barter composes cleanly with qualified cash
underwritings when total transferor-plus-underwriter voting control remains
below 80%. -/
theorem failedControlLandBarter_withCashUnderwriting_settled :
    failedControlLandBarterUnderwritingKey failedControlLandBarterUnderwritingCase = true := by
  cbv

private def cashNoncorporateDistCase (held1 : Nat) : Exchange :=
  let seller : Transferor := {
    id := 0,
    lots := [{ id := 0, exposure := .interest 91 10 (.otherEntity (some true)),
               value := 100, basis := 40, acquired := 20200101 }],
    cash := 100, stockValue := 0 }
  let comp : Transferor := {
    id := 1, lots := [asset 1 100 40], stockValue := 100, issuedClasses := [⟨0, held1 + 15, 100⟩] }
  let purchase : CashNoncorporateInterestPurchase := {
    seller := 0, lot := 0, buyer := 92, entity := 91, closing := 20250630,
    closingReference := "cash settlement",
    domesticNoncorporateInterest := true, separateCashOnlyNoStock := true,
    buyerForOwnAccount := true, retainedByFormation := some true }
  { date := 20250630,
    parties := [seller, comp],
    holdings := [⟨1, 0, held1, 1⟩, ⟨3, 0, 100 - held1, 1⟩],
    distributions := [⟨1, 3, 0, 15, none⟩],
    cashNoncorporateInterestPurchase := some purchase }

private def cashNoncorporateDistKey (x : Exchange) (qual : Bool) : Bool :=
  match assessFormation x with
  | .ok (.cashNoncorporateInterestPurchase _ _ _ companion none) =>
    match qual, companion with
    | true, .qualified [q1] => q1.owner == 1 && q1.aggregateStockBasis == 40
    | false, .taxable _ [t1] => t1.owner == 1 && t1.assetResults == [(1, 60, 100)]
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Domestic cash purchases of noncorporate equity interests compose cleanly
with disjoint corporate companion §351(c)(1) stock distributions across 80%
and 79% restored control. -/
theorem cashNoncorporatePurchase_withCompanionDistribution_settled :
    cashNoncorporateDistKey (cashNoncorporateDistCase 65) true = true ∧
    cashNoncorporateDistKey (cashNoncorporateDistCase 64) false = true := by
  constructor <;> cbv

private def linkedAwardMoneyLotCase (otherAssets : Nat) : Exchange :=
  let base := documentedFounderPrice false
  let moneyLot : Lot := { id := 77, exposure := .money, value := 2000, basis := 2000, acquired := 20250630 }
  let parties := base.parties.map fun p =>
    if p.id != 0 then p else { p with lots := [asset 0 6000 3000, moneyLot] }
  let ts := base.founderTransfers.map fun t =>
    { t with serviceFacts := t.serviceFacts.map fun f =>
      { f with restrictedIssuerAward := f.restrictedIssuerAward.map fun a =>
        { a with priceExchange := a.priceExchange.map fun e =>
          { e with independentClosingAfterFounderIssuance := false,
                   portfolioBeforePayment := some ⟨20250630, 0, otherAssets⟩ } } } }
  { base with parties, founderTransfers := ts }

private def linkedAwardMoneyQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [f, _]) =>
    match f.lots, f.founderServices with
    | [l0, l1], [svc] =>
      match svc.restrictedAward with
      | some a =>
        l0.lot == 0 && l0.recognized == 0 && l1.lot == 77 && l1.recognized == 0 &&
        svc.compensationIncome == 5000 && a.priceSection351 == some true
      | none => false
    | _, _ => false
  | _ => false

private def linkedAwardMoneyGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "awardPriceLinkedClosing"
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Original founders in a common award closing may contribute US-money lots
alongside operating property while counting the cash toward the §351(e)(1)
prepayment investment bound. -/
theorem linkedAward_founderMoneyLot_settled :
    linkedAwardMoneyQualKey (linkedAwardMoneyLotCase 29000) = true ∧
    linkedAwardMoneyGapKey (linkedAwardMoneyLotCase 29001) = true := by
  constructor <;> cbv

private def propSeriesOperatingCase (useDebt avoid : Bool) : Exchange :=
  let x := proprietarySeries304 true
  let oblig : AssumedExpense := {
    id := 911, price := 16, expense := 16, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250801,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := avoid,
    allocation := .relativeValues, obligations := [oblig] }
  let parties := x.parties.map fun p =>
    if p.id != 0 then p else
      { p with
        lots := [asset 10 40 8, asset 13 24 5],
        stockValue := 48,
        cash := if useDebt then 0 else 16,
        deductibleDebt := if useDebt then 16 else 0,
        avoidance := useDebt && avoid,
        expenseSchedule := if useDebt then some sched else none,
        issuedClasses := [⟨0, 80, 48⟩] }
  let series := x.stockSaleSeries.map fun s => { s with proprietaryOwners := some [1] }
  { x with parties, stockSaleSeries := series }

private def propSeriesOperatingKey (x : Exchange) (r0 r1 b0 b1 : Nat) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [(1, .ordinarySale b), (2, .ordinarySale c)]) (.qualified [a])) =>
    b.owner == 1 && b.assetResults == [(1, 6, 10)] &&
    c.owner == 2 && c.assetResults == [(2, 38, 50)] &&
    a.owner == 0 && a.aggregateStockBasis == 13 &&
    a.lots.map (fun l => (l.lot, l.recognized, l.corporateBasis)) == [(10, r0, b0), (13, r1, b1)]
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- A pure operating companion in an integrated §304 proprietary-group series
settles cleanly with ordinary cash boot and with itemized `expenseSchedule`
deductible liabilities (§357(c)(3) and §357(b)) without altering either
cash seller's ordinary-sale treatment. -/
theorem proprietarySeries_operatingCompanionBootAndDebt_settled :
    propSeriesOperatingKey (propSeriesOperatingCase false false) 10 6 18 11 = true ∧
    propSeriesOperatingKey (propSeriesOperatingCase true false) 0 0 8 5 = true ∧
    propSeriesOperatingKey (propSeriesOperatingCase true true) 10 6 18 11 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def failedControlLandBarterDistCase (held1 total1 : Nat) : Exchange :=
  let u : BarterUse := { relinquished := some true, replacement := some true, lossAllowed := some true }
  let barter : BarterFacts := {
    surrenderedLot := 1, receivedLot := 8,
    surrenderedKind := .usLand, receivedKind := .usLand,
    transferor := u, corporation := u, unrelated := some true }
  let p0 : Transferor := {
    id := 0, lots := [asset 1 100 20], stockValue := 40, otherBoot := 60,
    issuedClasses := [⟨0, 8, 40⟩],
    distributedAssets := some [⟨8, 60, 20⟩],
    propertyBarters := some [barter] }
  let p1 : Transferor := {
    id := 1, lots := [asset 2 (total1 * 5) 100], stockValue := total1 * 5,
    issuedClasses := [⟨0, total1, total1 * 5⟩] }
  { date := 20250630, parties := [p0, p1],
    holdings := [⟨0, 0, 8, 1⟩, ⟨1, 0, held1, 1⟩, ⟨2, 0, 15, 1⟩, ⟨3, 0, 77 - held1, 1⟩],
    distributions := [⟨1, 2, 0, 15, none⟩] }

private def failedControlLandBarterDistKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.propertyBarters [swap] [] (some (.taxable _ [t1]))) =>
    swap.transferor.recognized == some 40 && swap.transferor.replacementBasis == some 20 &&
    swap.corporation.recognized == some 0 && swap.corporation.replacementBasis == some 60 &&
    t1.owner == 1
  | _ => false

private def landBarterDistGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "barterInteraction"
  | _ => false

set_option maxHeartbeats 1500000 in
/-- A failed-control US-land barter composes cleanly with a corporate
co-transferor's §351(c)(1) stock distribution when restored voting control
remains below 80%, while reverting to the land-barter control review at 80%. -/
theorem failedControlLandBarter_withCompanionDistribution_settled :
    failedControlLandBarterDistKey (failedControlLandBarterDistCase 56 71) = true ∧
    landBarterDistGapKey (failedControlLandBarterDistCase 57 72) = true := by
  constructor <;> cbv

private def mergerExpenseCase (stat : Option Bool) (stock debt ded received : Nat)
    (acq : Option AcquisitiveTransfer := none)
    (div : Option MergerDivisiveDistributionFinding := none)
    (preHoldings : Option (List Holding) := none) : Exchange :=
  let base := mergerDeductibleCase stat stock debt ded received acq div preHoldings
  let oblig : AssumedExpense := {
    id := 911, price := ded, expense := ded, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := false,
    allocation := .relativeValues, obligations := [oblig] }
  { base with parties := base.parties.map fun p =>
      if p.id == 1 then { p with expenseSchedule := some sched } else p }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Target itemized `expenseSchedule` deductible liabilities settle cleanly in
qualifying direct Type A, C, and divisive Type D reorganizations. -/
theorem merger_targetExpenseSchedule_settled :
    mergerDeductibleKey (mergerExpenseCase (some true) 60 20 20 60) "A" 0 40 = true ∧
    mergerDeductibleKey (mergerExpenseCase (some false) 50 20 30 1 (some acq49)) "C" 0 40 = true ∧
    mergerDeductibleKey (mergerExpenseCase (some false) 50 30 20 80 (some acq80) (some divD)
      (some [⟨1, 0, 80, 1⟩, ⟨8, 0, 20, 1⟩])) "D" 0 40 = true ∧
    mergerDeductibleKey (mergerExpenseCase (some false) 40 45 15 80 (some acq80) (some divD)
      (some [⟨1, 0, 80, 1⟩, ⟨8, 0, 20, 1⟩])) "D" 5 45 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def cashNoncorporateUnderwritingCase (s1 : Nat) : Exchange :=
  let seller : Transferor := {
    id := 0,
    lots := [{ id := 0, exposure := .interest 91 10 (.otherEntity (some true)),
               value := 100, basis := 40, acquired := 20200101 }],
    cash := 100, stockValue := 0 }
  let comp : Transferor := {
    id := 1, lots := [asset 1 400 120], stockValue := 400, issuedClasses := [⟨0, s1, 400⟩] }
  let purchase : CashNoncorporateInterestPurchase := {
    seller := 0, lot := 0, buyer := 92, entity := 91, closing := 20250630,
    closingReference := "cash settlement",
    domesticNoncorporateInterest := true, separateCashOnlyNoStock := true,
    buyerForOwnAccount := true, retainedByFormation := some true }
  { date := 20250630,
    parties := [seller, comp],
    holdings := [⟨1, 0, s1, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, 80 - s1, 1⟩],
    cashUnderwritings := [⟨2, 9, 99, 100, 0, 20, true, false, none⟩],
    cashNoncorporateInterestPurchase := some purchase }

private def cashNoncorporateUnderwritingKey (x : Exchange) (qual : Bool) : Bool :=
  match assessFormation x with
  | .ok (.cashNoncorporateInterestPurchase _ _ _ companion none) =>
    match qual, companion with
    | true, .qualified [q1, q2] =>
      q1.owner == 1 && q1.aggregateStockBasis == 120 &&
      q2.owner == 2 && q2.aggregateStockBasis == 100
    | false, .taxable _ [t1, t2] =>
      t1.owner == 1 && t1.assetResults == [(1, 280, 400)] && t2.owner == 2
    | _, _ => false
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Domestic cash purchases of noncorporate equity interests compose cleanly
with disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across 80%
and 79% control. -/
theorem cashNoncorporatePurchase_withCashUnderwriting_settled :
    cashNoncorporateUnderwritingKey (cashNoncorporateUnderwritingCase 60) true = true ∧
    cashNoncorporateUnderwritingKey (cashNoncorporateUnderwritingCase 59) false = true := by
  constructor <;> cbv

private def pendingZeroUnderwritingCase (s1 : Nat) : Exchange :=
  let zero : Transferor := {
    id := 0,
    lots := [{ id := 0, exposure := .operating 0, value := 0, basis := 10, acquired := 20200101 }],
    stockValue := 0,
    zeroValueFacts := some [⟨0, .conveyed, none⟩] }
  let comp : Transferor := {
    id := 1, lots := [asset 1 400 120], stockValue := 400, issuedClasses := [⟨0, s1, 400⟩] }
  { date := 20250630,
    parties := [zero, comp],
    holdings := [⟨0, 0, 1, 1⟩, ⟨1, 0, s1, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, 79 - s1, 1⟩],
    cashUnderwritings := [⟨2, 9, 99, 100, 0, 20, true, false, none⟩] }

private def pendingZeroUnderwritingLowKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.pendingZeroOwners [0] _ (.taxable _ [t1, t2]) _) =>
    t1.owner == 1 && t1.assetResults == [(1, 280, 400)] && t2.owner == 2
  | _ => false

private def pendingZeroUnderwritingQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.pendingZeroOwners [0] _ (.qualified [q1, q2]) none) =>
    q1.owner == 1 && q1.aggregateStockBasis == 120 &&
    q2.owner == 2 && q2.aggregateStockBasis == 100
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Unresolved zero-value transferors compose cleanly with Reg. §1.351-1(a)(3)
qualified cash underwritings across both sides of the 80% control boundary. -/
theorem pendingZeroOwner_withCashUnderwriting_settled :
    pendingZeroUnderwritingLowKey (pendingZeroUnderwritingCase 59) = true ∧
    pendingZeroUnderwritingQualKey (pendingZeroUnderwritingCase 60) = true := by
  constructor <;> cbv

private def propGroupUnderwritingCase (s0 : Nat) : Exchange :=
  let stake (n d : Nat) : Control304 := ⟨⟨n, d⟩, ⟨n, d⟩⟩
  let a : Transferor := {
    id := 0, stockValue := 40,
    lots := [⟨10, .security 4 0, 40, 8, true, 20200101⟩],
    issuedClasses := [⟨0, s0, 40⟩] }
  let b : Transferor := {
    id := 1, cash := 60, stockValue := 0,
    lots := [⟨11, .security 4 0, 60, 10, true, 20200101⟩] }
  let group : ProprietaryGroup304 := {
    stockTransfers := [(0, 10), (1, 11)],
    proprietaryOwners := [0, 1],
    issuerBefore := [⟨0, 40, 40, [0]⟩, ⟨1, 60, 60, [1]⟩],
    acquirerAfter := [⟨0, s0, s0, [0]⟩, ⟨1, 1, 1, [1]⟩, ⟨2, 20, 20, [2]⟩, ⟨8, 79 - s0, 79 - s0, []⟩] }
  let rel : RelatedAcquisition := {
    owner := 1, lot := 11, acquirer := 9, issuer := 4,
    sellersInIssuer := stake 60 100, sellersInAcquirer := stake 1 100,
    issuerInAcquirer := stake 0 100, debts := [],
    acquiringAvailableEP := some 60, issuingAvailableEP := some 0,
    separateCashPrice := some 60, proprietaryGroup := some group,
    redemption := some ⟨⟨60, 100⟩, ⟨1, 100⟩, ⟨60, 100⟩, ⟨1, 100⟩, true, false, some false, none, none⟩ }
  { date := 20250630,
    parties := [a, b],
    holdings := [⟨0, 0, s0, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 20, 1⟩, ⟨8, 0, 79 - s0, 1⟩],
    existingAssets := [⟨8, .operating 20, 20⟩],
    investment := { existingPoolDiversifies := some false },
    cashUnderwritings := [⟨2, 9, 99, 20, 0, 20, true, false, none⟩],
    relatedAcquisition := some rel }

private def propGroupUnderwritingQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.qualified [q0, q2])) =>
    r.priority.route == .brotherSister && r.sellerRealizedGain == some 50 &&
    q0.owner == 0 && q0.aggregateStockBasis == 8 &&
    q2.owner == 2 && q2.aggregateStockBasis == 20
  | _ => false

private def propGroupUnderwritingTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.taxable _ [t0, t2])) =>
    r.priority.route == .brotherSister && r.sellerRealizedGain == some 50 &&
    t0.owner == 0 && t0.assetResults == [(10, 32, 40)] && t2.owner == 2
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- A single `relatedAcquisition` §304 `proprietaryGroup` composes cleanly with
disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across 80% and 79%
control. -/
theorem proprietaryGroup_withCashUnderwriting_settled :
    propGroupUnderwritingQualKey (propGroupUnderwritingCase 60) = true ∧
    propGroupUnderwritingTaxKey (propGroupUnderwritingCase 59) = true := by
  constructor <;> cbv

private def surrenderedSecurityUnderwritingCase (openerShares purchaser : Nat) : Exchange :=
  let bond : DatedIssuerSecurity := {
    issuer := 9, instrument := 7, purchasedOn := 20250101, holdingPeriodStart := 20250102,
    openingBasis := 40, principal := .surrendered 100 100 false,
    accruals := [⟨20250102, 20⟩],
    marketDiscount := some (.excluded "par") }
  let opener : Transferor := {
    id := 3, lots := [asset 0 60 25], stockValue := 60 }
  let holder : Transferor := {
    id := 0, lots := [], stockValue := 0, accruedInterest := 20,
    issuerDebtFacts := some { datedSecurity := some bond, interestPreviouslyIncluded := some 5 } }
  { date := 20250630,
    parties := [opener, holder],
    holdings := [⟨3, 0, openerShares, 1⟩, ⟨0, 0, 20, 1⟩, ⟨1, 0, 20, 1⟩, ⟨2, 0, 60 - openerShares, 1⟩],
    cashUnderwritings := [⟨purchaser, 9, 99, 50, 0, 20, true, false, none⟩] }

private def surrenderedSecurityUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [q3, q0, q1]) =>
    q3.owner == 3 && q3.aggregateStockBasis == 25 &&
    q0.owner == 0 &&
    q0.issuerDebt.any (fun d => d.security.any (fun sec =>
      sec.propertyStockBasis == 40 && sec.currentInterest == some 15)) &&
    q1.owner == 1 && q1.aggregateStockBasis == 50
  | _ => false

private def surrenderedSecurityUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxable _ [t3, t0, t1]) =>
    t3.owner == 3 && t3.assetResults == [(0, 35, 60)] &&
    t0.owner == 0 &&
    t0.issuerDebt.any (fun d => d.security.any (fun sec =>
      sec.recognizedOnProperty == some 60 && sec.propertyStockBasis == 100 &&
      sec.currentInterest == some 15)) &&
    t1.owner == 1
  | _ => false

private def surrenderedSecurityUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "issuerSecurityInteraction"
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Whole-bond surrendered issuer securities with settled market-discount scope
compose cleanly with disjoint Reg. §1.351-1(a)(3) qualified cash underwritings
across 80% and 79% control, while overlapping purchasers keep the gap review. -/
theorem surrenderedSecurity_withCashUnderwriting_settled :
    surrenderedSecurityUWQualKey (surrenderedSecurityUnderwritingCase 40 1) = true ∧
    surrenderedSecurityUWTaxKey (surrenderedSecurityUnderwritingCase 39 1) = true ∧
    surrenderedSecurityUWGapKey (surrenderedSecurityUnderwritingCase 40 0) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def successiveStep2NqpServiceCase : Exchange :=
  let p0 : Transferor := {
    id := 0, lots := [asset 0 80 30], stockValue := 80, issuedClasses := [⟨0, 80, 80⟩] }
  let s0 : Transferor := {
    id := 0, lots := [⟨10, .security 20 0, 80, 0, true, 20250630⟩],
    stockValue := 60, nonqualifiedPreferred := 20, issuedClasses := [⟨0, 60, 60⟩] }
  let s2 : Transferor := {
    id := 2, lots := [asset 13 20 12], stockValue := 20, services := 10,
    issuedClasses := [⟨0, 20, 20⟩] }
  let succ : SuccessiveIssue := {
    firstIssuer := 20, secondIssuer := 21, secondDate := 20250630,
    sequenceReference := "Rev. Rul. 2003-51 Step 2 NQP boot and vested services",
    stockDeliveries := [⟨0, 0, none, 10, 80⟩],
    parties := [s0, s2],
    holdings := [⟨0, 0, 60, 1⟩, ⟨2, 0, 30, 1⟩, ⟨3, 0, 20, 1⟩] }
  { date := 20250630, integration := .qualifiedSuccessive, agreementDate := some 20250601,
    parties := [p0],
    holdings := [⟨0, 0, 80, 1⟩, ⟨4, 0, 20, 1⟩],
    successiveIssue := some succ }

private def successiveStep2NqpOnlyCase (step1Nqp : Bool) : Exchange :=
  let p0 : Transferor := {
    id := 0, lots := [asset 0 80 30],
    stockValue := if step1Nqp then 60 else 80,
    nonqualifiedPreferred := if step1Nqp then 20 else 0,
    issuedClasses := [⟨0, if step1Nqp then 60 else 80, if step1Nqp then 60 else 80⟩] }
  let s0 : Transferor := {
    id := 0, lots := [⟨10, .security 20 0, 80, 0, true, 20250630⟩],
    stockValue := 80, issuedClasses := [⟨0, 80, 80⟩] }
  let s2 : Transferor := {
    id := 2, lots := [asset 13 20 12], stockValue := 0, nonqualifiedPreferred := 20 }
  let succ : SuccessiveIssue := {
    firstIssuer := 20, secondIssuer := 21, secondDate := 20250630,
    sequenceReference := "Rev. Rul. 2003-51 Step 2 NQP-only co-transferor",
    stockDeliveries := [⟨0, 0, none, 10, 80⟩],
    parties := [s0, s2],
    holdings := [⟨0, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩] }
  { date := 20250630, integration := .qualifiedSuccessive, agreementDate := some 20250601,
    parties := [p0],
    holdings := [⟨0, 0, if step1Nqp then 60 else 80, 1⟩, ⟨4, 0, if step1Nqp then 40 else 20, 1⟩],
    successiveIssue := some succ }

private def successiveStep2NqpServiceKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.successiveIssue _ none (.qualified [q0]) (.qualified [r0, r2])) =>
    q0.owner == 0 && q0.aggregateStockBasis == 30 &&
    r0.owner == 0 && r0.lots.map (·.recognized) == [20] && r0.aggregateStockBasis == 30 &&
    r2.owner == 2 && r2.serviceIncome == 10 && r2.aggregateStockBasis == 12
  | _ => false

private def successiveStep2NqpOnlyMixedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.successiveIssue _ none (.qualified [q0]) (.mixed [r0] [t2])) =>
    q0.owner == 0 && r0.owner == 0 && r0.aggregateStockBasis == 30 &&
    t2.owner == 2 && t2.assetResults == [(13, 8, 20)]
  | _ => false

private def successiveStep1NqpGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "successiveIssueInteraction"
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Rev. Rul. 2003-51 successive §351 transfers settle Step 2 §351(g) nonqualified
preferred stock (both boot alongside qualifying stock and an NQP-only Step 2
co-transferor producing `.mixed`) and Step 2 §351(d)(1) vested service stock,
while Step 1 delivering NQP keeps the `successiveIssueInteraction` review. -/
theorem successiveIssue_step2NonqualifiedPreferredAndServices_settled :
    successiveStep2NqpServiceKey successiveStep2NqpServiceCase = true ∧
    successiveStep2NqpOnlyMixedKey (successiveStep2NqpOnlyCase false) = true ∧
    successiveStep1NqpGapKey (successiveStep2NqpOnlyCase true) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def linkedAwardExistingUWCase (outsiderShares purchaser : Nat) : Exchange :=
  let p0 : Transferor := {
    id := 0, lots := [asset 0 6000 3000], stockValue := 5000,
    issuedClasses := [⟨0, 50, 5000⟩] }
  let p1 : Transferor := {
    id := 1, lots := [], stockValue := 1000,
    issuedClasses := [⟨0, 10, 1000⟩] }
  let facts : PayerCashFacts := {
    availableEP := some 1000,
    ownership := some ⟨⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,⟨1,1⟩,true,false,some false⟩ }
  let finalHoldings : List Holding :=
    [⟨0, 0, 50, 1⟩, ⟨1, 0, 10, 1⟩, ⟨2, 0, 20, 1⟩, ⟨8, 0, outsiderShares, 1⟩]
  let priceEx : AwardPriceExchange := {
    propertyShares := 6, independentClosingAfterFounderIssuance := false,
    domesticOperatingIssuer := true, noBindingStockDisposition := true,
    portfolioBeforePayment := some ⟨20250630, 10000, 0⟩,
    linkedRelativelySmallProperty := some false,
    postAwardTaxHoldings := some finalHoldings }
  let award : RestrictedFounderAward := {
    validElection := true,
    priceProperties := [⟨17, 600, 300, none, none, none, none⟩],
    providerYearEndMonth := some 12, issuerYearEndMonth := some 12,
    payerCashFacts := some facts, priceExchange := some priceEx }
  let tr : FounderShareTransfer := {
    payer := 0, recipient := 1, shares := 10, purpose := .compensation,
    serviceFacts := some { serviceRecipient := .issuer, expense := some .ordinaryCurrent,
                           restrictedIssuerAward := some award } }
  { date := 20250630, parties := [p0, p1],
    holdings := finalHoldings,
    existingAssets := [⟨9, .operating 77, 10000⟩],
    cashUnderwritings := [⟨purchaser, 9, 99, 2000, 0, 20, true, false, none⟩],
    founderTransfers := [tr] }

private def linkedAwardExistingUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.qualified [q0, q1, q2]) =>
    q0.owner == 0 && q0.lots.map (·.corporateBasis) == [3000] &&
    (q0.founderServices.findSome? fun s => s.restrictedAward.bind (·.priceSection351)) == some true &&
    q1.owner == 1 && q2.owner == 2 && q2.aggregateStockBasis == 2000
  | _ => false

private def linkedAwardExistingUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxable _ [t0, t1, t2]) =>
    t0.owner == 0 && t0.assetResults == [(0, 3000, 6000)] &&
    (t0.founderServices.findSome? fun s => s.restrictedAward.bind (·.priceSection351)) == some false &&
    t1.owner == 1 && t2.owner == 2
  | _ => false

private def linkedAwardExistingUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "awardPriceLinkedClosing"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Common award closings support documented preexisting corporate operating/money
`existingAssets` and disjoint Reg. §1.351-1(a)(3) qualified cash underwritings
across 80% and 79% control under the §351(e)(1) prepayment investment bound. -/
theorem awardPriceLinkedClosing_existingAssetsAndCashUnderwriting_settled :
    linkedAwardExistingUWQualKey (linkedAwardExistingUWCase 20 2) = true ∧
    linkedAwardExistingUWTaxKey (linkedAwardExistingUWCase 21 2) = true ∧
    linkedAwardExistingUWGapKey (linkedAwardExistingUWCase 20 0) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def barterExpenseCase (s0 priorDed debt : Nat) : Exchange :=
  let u : BarterUse := { relinquished := some true, replacement := some true, lossAllowed := some true }
  let barter : BarterFacts := {
    surrenderedLot := 1, receivedLot := 8,
    surrenderedKind := .equipment, receivedKind := .equipment,
    transferor := u, corporation := u, unrelated := some true,
    independentPrice := some ⟨"sep-exp", [6]⟩ }
  let oblig : AssumedExpense := {
    id := 701, price := 20, expense := 20, previouslyDeducted := priorDed,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := false,
    allocation := .relativeValues, obligations := [oblig] }
  let p0 : Transferor := {
    id := 0, lots := [asset 1 100 40, asset 6 100 90],
    stockValue := 80, otherBoot := 100, debt := debt, deductibleDebt := 20 - priorDed,
    debtAllocation := if debt == 0 then [] else [(6, debt)],
    transferredBusinessException := some false,
    expenseSchedule := some sched,
    issuedClasses := [⟨0, s0, 80⟩],
    distributedAssets := some [⟨8, 100, 60⟩],
    propertyBarters := some [barter] }
  { date := 20250630, parties := [p0],
    holdings := [⟨0, 0, s0, 1⟩, ⟨2, 0, 100 - s0, 1⟩] }

private def barterExpenseQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.propertyBarters [swap] [] (some (.qualified [q0]))) =>
    swap.transferor.recognized == some 60 && swap.corporation.recognized == some 40 &&
    q0.owner == 0 && q0.lots.map (fun l => (l.lot, l.recognized, l.corporateBasis)) == [(6, 0, 90)] &&
    q0.reduction358h == 10 && q0.aggregateStockBasis == 80
  | _ => false

private def barterExpenseTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.propertyBarters [swap] [] (some (.taxable _ [t0]))) =>
    swap.transferor.recognized == some 60 &&
    t0.owner == 0 && t0.assetResults == [(6, 10, 100)]
  | _ => false

private def barterExpenseTraceErrKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "barterTrace"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Same-owner two-price closings compose an independent equipment barter with a
separate stock subscription leg carrying §357(c)(3) deductible liabilities and an
itemized `expenseSchedule` (with §358(h) stock-basis reduction) across 80% and 79% control. -/
theorem barterSeparateIssue_withDeductibleExpenseSchedule_settled :
    barterExpenseQualKey (barterExpenseCase 80 0 0) = true ∧
    barterExpenseTaxKey (barterExpenseCase 79 0 0) = true ∧
    barterExpenseTraceErrKey (barterExpenseCase 80 5 5) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def directTypeGDebtExpenseCase (avoid : Bool) : Exchange :=
  let oblig : AssumedExpense := {
    id := 801, price := 10, expense := 10, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := avoid,
    allocation := .relativeValues, obligations := [oblig] }
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 50, debt := 40, deductibleDebt := 10,
    expenseSchedule := some sched, issuedClasses := [⟨0, 50, 50⟩] }
  let payment : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨20, 15, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 30, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 30, 12, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor],
    holdings := [⟨2, 0, 20, 1⟩, ⟨4, 0, 30, 1⟩, ⟨8, 0, 50, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true },
    courtPayments := some [payment],
    assetPlan := some plan }

private def directTypeGDebtExpenseKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m none)) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.targetExchangeGain == some 0 &&
    m.acquiredAssets == [⟨0, 32⟩]
  | _ => false

private def directTypeGGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "partialBankruptcy"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct Type G bankruptcy reorganizations settle debtor counted liabilities above
remaining basis and §357(c)(3) deductible liabilities with itemized closing
`expenseSchedule`, while avoidance schedules preserve `partialBankruptcy`. -/
theorem directTypeG_assumedDebtAndExpenseSchedule_settled :
    directTypeGDebtExpenseKey (directTypeGDebtExpenseCase false) = true ∧
    directTypeGGapKey (directTypeGDebtExpenseCase true) = true := by
  constructor <;> cbv

private def bareBindingZeroUWCase (dispClass0 purchaser : Nat) : Exchange :=
  let corp : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 60, 100⟩] }
  let disp : Transferor := {
    id := 1, lots := [asset 1 20 10, asset 11 0 0], stockValue := 20,
    issuedClasses := [⟨0, 10, 20⟩],
    zeroValueFacts := some [⟨11, .exchangedForStock 1 10, none⟩] }
  { date := 20250630, integration := .bindingSale, agreementDate := some 20250601,
    parties := [corp, disp],
    holdings := [⟨0, 0, 40, 1⟩, ⟨5, 0, 20, 1⟩, ⟨1, 0, dispClass0, 1⟩, ⟨1, 1, 10, 1⟩] ++
      (if purchaser == 2 then [⟨2, 0, 10, 1⟩] else []) ++ [⟨3, 0, 20, 1⟩],
    distributions := [⟨0, 5, 0, 20, none⟩],
    cashUnderwritings := [⟨purchaser, 9, 99, 100, 0, 10, true, false, none⟩] }

private def bareBindingZeroUWPendingKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.pendingZeroOwners [1] _ (.taxable _ [t0, t2]) (some (.qualified [q0, q2]))) =>
    t0.owner == 0 && t0.assetResults == [(0, 60, 100)] && t2.owner == 2 &&
    q0.owner == 0 && q0.aggregateStockBasis == 40 &&
    q2.owner == 2 && q2.aggregateStockBasis == 100
  | _ => false

private def bareBindingZeroUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "worthlessLot"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Unresolved binding-sale zero-FMV share deliveries compose cleanly with
disjoint corporate companion §351(c)(1) stock distributions and disjoint
Reg. §1.351-1(a)(3) qualified cash underwritings across both control views. -/
theorem bareBindingZero_withDistributionAndCashUnderwriting_settled :
    bareBindingZeroUWPendingKey (bareBindingZeroUWCase 10 2) = true ∧
    bareBindingZeroUWGapKey (bareBindingZeroUWCase 20 1) = true := by
  constructor <;> cbv

private def cashDebtDistUWCase (outsider : Nat) : Exchange :=
  let seller : Transferor := {
    id := 0, lots := [⟨10, .instrument .debt 91 0 .investment, 100, 40, true, 20240101⟩],
    cash := 100, stockValue := 0 }
  let comp : Transferor := {
    id := 1, lots := [asset 1 100 40], stockValue := 100, issuedClasses := [⟨0, 60, 100⟩] }
  let terms : CashDebtPurchase := {
    seller := 0, lot := 10, buyer := 92, obligor := 91, issuedOn := 20230101,
    closing := 20250630, closingReference := "sep-debt-1",
    continuesOutstanding := some true, domesticDollarDebt := some true,
    independentTaxableParties := some true, buyerUnrelatedToObligor := some true,
    buyerForOwnAccount := some true, buyerIsFormationCorporation := some false,
    excludesInterestAndArrears := some true, remainingMarketDiscount := some 0 }
  { date := 20250630,
    parties := [seller, comp],
    holdings := [⟨1, 0, 40, 1⟩, ⟨5, 0, 20, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, outsider, 1⟩],
    distributions := [⟨1, 5, 0, 20, none⟩],
    cashUnderwritings := [⟨2, 9, 99, 50, 0, 20, true, false, none⟩],
    cashDebtPurchase := some terms }

private def cashDebtDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.cashDebtInstrumentPurchase 0 10 91 (some sale) none none (.qualified [q1, q2]) none) =>
    sale.recognizedGain == 60 && sale.buyerBasis == 100 &&
    q1.owner == 1 && q1.aggregateStockBasis == 40 &&
    q2.owner == 2 && q2.aggregateStockBasis == 50
  | _ => false

private def cashDebtDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.cashDebtInstrumentPurchase 0 10 91 (some sale) none none (.taxable _ [t1, t2]) none) =>
    sale.recognizedGain == 60 && t1.owner == 1 && t1.assetResults == [(1, 60, 100)] && t2.owner == 2
  | _ => false

set_option maxHeartbeats 1500000 in
/-- Domestic cash debt-instrument purchases compose cleanly with disjoint corporate
companion §351(c)(1) stock distributions and disjoint Reg. §1.351-1(a)(3) qualified
cash underwritings across both sides of the 80% control threshold. -/
theorem cashDebtPurchase_withDistributionAndCashUnderwriting_settled :
    cashDebtDistUWQualKey (cashDebtDistUWCase 20) = true ∧
    cashDebtDistUWTaxKey (cashDebtDistUWCase 21) = true := by
  constructor <;> cbv

private def directCDPortfolioCase (opVal portVal groupVotes : Nat) : Exchange :=
  let target : Transferor := {
    id := 1,
    lots := [asset 1 opVal 30, ⟨2, .security 77 0, portVal, 10, true, 20200101⟩],
    stockValue := opVal + portVal }
  let acq : AcquisitiveTransfer := {
    votingStockFor368 := true, substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨groupVotes, 100⟩, ⟨groupVotes, 100⟩⟩ }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := groupVotes, cash := 0, acquirerLots := [],
    targetProperty := [], blocks := [⟨1, opVal + portVal, 35, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h], acquisitiveTransfer := some acq }
  { date := 20250630, reorganizationPlan := true,
    parties := [target],
    holdings := [⟨2, 0, groupVotes, 1⟩, ⟨8, 0, 100 - groupVotes, 1⟩],
    assetPlan := some plan }

private def directCDPortfolioKey (x : Exchange) (route : String) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m none) =>
    m.reorganizationType == route && m.targetExchangeGain == some 0 &&
    m.acquiredAssets == [⟨1, 30⟩, ⟨2, 10⟩]
  | _ => false

private def directCDPortfolioGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "reorganization"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Qualifying domestic direct Type C and acquisitive Type D reorganizations
support predominantly operating targets holding third-party `portfolioStock`
(`portfolioValue < operatingValue`), while preserving `reorganization` at ≥50%. -/
theorem directAcquisitiveCD_portfolioStock_settled :
    directCDPortfolioKey (directCDPortfolioCase 70 30 49) "C" = true ∧
    directCDPortfolioKey (directCDPortfolioCase 70 30 50) "D" = true ∧
    directCDPortfolioGapKey (directCDPortfolioCase 50 50 49) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def pendingMarketDiscountDistUWCase (outsider distRecipient : Nat) : Exchange :=
  let bond : DatedIssuerSecurity := {
    issuer := 9, instrument := 7, purchasedOn := 20250101, holdingPeriodStart := 20250102,
    openingBasis := 40, principal := .surrendered 100 100 false,
    accruals := [⟨20250601, 20⟩] }
  let comp : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 69, 100⟩] }
  let holder : Transferor := {
    id := 1, lots := [], stockValue := 0, accruedInterest := 20,
    issuerDebtFacts := some { datedSecurity := some bond, interestPreviouslyIncluded := some 5 } }
  { date := 20250630,
    parties := [comp, holder],
    holdings := [⟨0, 0, 49, 1⟩, ⟨distRecipient, 0, 20, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 10, 1⟩, ⟨3, 0, outsider, 1⟩],
    distributions := [⟨0, distRecipient, 0, 20, none⟩],
    cashUnderwritings := [⟨2, 9, 99, 10, 0, 10, true, false, none⟩] }

private def pendingMarketDiscountDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.pendingMarketDiscount [row] issue (some (.qualified [q0, q2]))) =>
    issue.code == "marketDiscountEvidence" &&
    row.owner == 1 && row.currentInterest == some 15 &&
    row.surrender == some ⟨.section351, 0, 60, 40, 100⟩ &&
    q0.owner == 0 && q0.aggregateStockBasis == 40 &&
    q2.owner == 2 && q2.aggregateStockBasis == 10
  | _ => false

private def pendingMarketDiscountDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.pendingMarketDiscount [row] issue (some (.taxable _ [t0, t2]))) =>
    issue.code == "marketDiscountEvidence" &&
    row.owner == 1 &&
    row.surrender == some ⟨.taxable, 60, 60, 100, 100⟩ &&
    t0.owner == 0 && t0.assetResults == [(0, 60, 100)] && t2.owner == 2
  | _ => false

private def pendingMarketDiscountDistBlockedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.pendingMarketDiscount _ _ none) => true
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Unsettled market-discount bonds compose cleanly with disjoint corporate
companion §351(c)(1) stock distributions and disjoint Reg. §1.351-1(a)(3)
qualified cash underwritings across 80% and 79% restored control. -/
theorem pendingMarketDiscount_withDistributionAndCashUnderwriting_settled :
    pendingMarketDiscountDistUWQualKey (pendingMarketDiscountDistUWCase 20 5) = true ∧
    pendingMarketDiscountDistUWTaxKey (pendingMarketDiscountDistUWCase 21 5) = true ∧
    pendingMarketDiscountDistBlockedKey
      (let base := pendingMarketDiscountDistUWCase 20 5
       {base with
         holdings := [⟨0, 0, 49, 1⟩, ⟨1, 0, 21, 1⟩, ⟨2, 0, 10, 1⟩, ⟨3, 0, 20, 1⟩],
         distributions := [⟨0, 1, 0, 20, none⟩]}) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def purchasedArrearsDistUWCase (distRecipient : Nat) : Exchange :=
  let bond : DatedIssuerSecurity := {
    issuer := 9, instrument := 7, purchasedOn := 20250101, holdingPeriodStart := 20250102,
    openingBasis := 30, principal := .outstanding,
    accruals := [⟨20250101, 40⟩, ⟨20250601, 60⟩] }
  let comp : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 69, 100⟩] }
  let holder : Transferor := {
    id := 1, lots := [], stockValue := 0, accruedInterest := 100,
    issuerDebtFacts := some { datedSecurity := some bond, interestPreviouslyIncluded := some 0 } }
  { date := 20250630, auditSection351 := some true,
    parties := [comp, holder],
    holdings :=
      if distRecipient == 5 then [⟨0, 0, 49, 1⟩, ⟨5, 0, 20, 1⟩, ⟨2, 0, 10, 1⟩, ⟨1, 0, 1, 1⟩, ⟨3, 0, 20, 1⟩]
      else [⟨0, 0, 49, 1⟩, ⟨2, 0, 30, 1⟩, ⟨1, 0, 1, 1⟩, ⟨3, 0, 20, 1⟩],
    distributions := [⟨0, distRecipient, 0, 20, none⟩],
    cashUnderwritings := [⟨2, 9, 99, 10, 0, 10, false, true, none⟩] }

private def purchasedArrearsDistUWKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.pendingPurchasedArrears 1 7 40 60 (some 60) _ (some (.taxable _ [t0, t2]))
      (some (.qualified [q0, q2])) _ none (some bounds)) =>
    t0.owner == 0 && t0.assetResults == [(0, 60, 100)] && t2.owner == 2 &&
    q0.owner == 0 && q0.aggregateStockBasis == 40 &&
    q2.owner == 2 && q2.aggregateStockBasis == 10 &&
    !bounds.passesWithoutPossible && bounds.passesWithPossible
  | _ => false

private def purchasedArrearsDistBlockedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.pendingPurchasedArrears _ _ _ _ _ _ none none _ (some issue) _) =>
    issue.code == "purchasedArrearsBasis"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Unresolved purchased-arrears coupon transfers compose cleanly with disjoint
non-holder companion §351(c)(1) stock distributions and disjoint Reg. §1.351-1(a)(3)
qualified cash underwritings across both §368(c) control bounds. -/
theorem purchasedArrears_withDistributionAndCashUnderwriting_settled :
    purchasedArrearsDistUWKey (purchasedArrearsDistUWCase 5) = true ∧
    purchasedArrearsDistBlockedKey (purchasedArrearsDistUWCase 2) = true := by
  constructor <;> cbv

private def seriesPropGroupUWCase (outsiderShares : Nat) (qualified : Bool) : Exchange :=
  let base := proprietarySeries304 true
  let comp : Transferor := {
    id := 0,
    lots := [⟨0, .security 4 0, 40, 8, true, 20200101⟩, asset 3 30 15],
    stockValue := 70, issuedClasses := [⟨0, 70, 70⟩] }
  let parties := base.parties.map fun p => if p.id == 0 then comp else p
  let uw : CashUnderwriting := ⟨3, 9, 99, 10, 0, 10, qualified, false, none⟩
  { base with
    date := 20250630,
    parties := parties,
    holdings := [⟨0, 0, 70, 1⟩, ⟨1, 0, 1, 1⟩, ⟨3, 0, 10, 1⟩, ⟨8, 0, outsiderShares, 1⟩],
    cashUnderwritings := [uw] }

private def seriesPropGroupUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [(1, .redemption b), (2, .ordinarySale _)])
      (.qualified [q0, q3])) =>
    b.exchangeTreatment == some true && b.sellerRealizedGain == some 6 &&
    q0.owner == 0 && q0.aggregateStockBasis == 23 &&
    q3.owner == 3 && q3.aggregateStockBasis == 10
  | _ => false

private def seriesPropGroupUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [(1, .redemption b), (2, .ordinarySale _)])
      (.taxable _ [t0, t3])) =>
    b.exchangeTreatment == some true &&
    t0.owner == 0 && t0.assetResults == [(0, 32, 40), (3, 15, 30)] && t3.owner == 3
  | _ => false

private def seriesPropGroupUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "combinedRelatedAcquisition"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Same-closing `StockSaleSeries304` `seriesProprietaryGroup` exchanges compose
cleanly with disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across
80% and 79% control, while non-qualified principal underwritings keep `combinedRelatedAcquisition`. -/
theorem seriesProprietaryGroup_withCashUnderwriting_settled :
    seriesPropGroupUWQualKey (seriesPropGroupUWCase 19 true) = true ∧
    seriesPropGroupUWTaxKey (seriesPropGroupUWCase 20 true) = true ∧
    seriesPropGroupUWGapKey (seriesPropGroupUWCase 19 false) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def directTypeGDistUWCase (outsiderShares distRecipient : Nat) (qualified : Bool) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 50, debt := 40, deductibleDebt := 10,
    issuedClasses := [⟨0, 50, 50⟩] }
  let comp : Transferor := {
    id := 3, lots := [asset 10 40 15], stockValue := 40, issuedClasses := [⟨0, 40, 40⟩] }
  let payment : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨20, 15, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 30, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 30, 12, none⟩] }] }
  let uw : CashUnderwriting := ⟨5, 7, 99, 10, 0, 10, qualified, false, none⟩
  let baseHoldings := [⟨2, 0, 20, 1⟩, ⟨4, 0, 30, 1⟩, ⟨6, 0, 40, 1⟩, ⟨5, 0, 10, 1⟩]
  let hs := if outsiderShares == 0 then baseHoldings else baseHoldings ++ [⟨8, 0, outsiderShares, 1⟩]
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor, comp],
    holdings := hs,
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [payment],
    assetPlan := some plan,
    distributions := [⟨3, distRecipient, 0, 40, none⟩],
    cashUnderwritings := [uw] }

private def directTypeGDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3, q5])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.targetExchangeGain == some 0 &&
    m.acquiredAssets == [⟨0, 32⟩] &&
    q3.owner == 3 && q3.aggregateStockBasis == 15 &&
    q5.owner == 5 && q5.aggregateStockBasis == 10
  | _ => false

private def directTypeGDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) _ (.directReorganization m (some (.taxable _ [t3, t5])))) =>
    m.reorganizationType == "G" && t3.owner == 3 && t3.assetResults == [(10, 25, 40)] && t5.owner == 5
  | _ => false

private def directTypeGDistUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "partialBankruptcy"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Qualifying non-§355 domestic direct Type G bankruptcy reorganizations compose
cleanly with disjoint non-debtor companion §351(c)(1) stock distributions and
disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across 80% and 79%
companion control, while creditor distributions or principal underwritings keep `partialBankruptcy`. -/
theorem directTypeG_withDistributionAndCashUnderwriting_settled :
    directTypeGDistUWQualKey (directTypeGDistUWCase 0 6 true) = true ∧
    directTypeGDistUWTaxKey (directTypeGDistUWCase 1 6 true) = true ∧
    directTypeGDistUWGapKey (directTypeGDistUWCase 0 6 false) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def stocklessCompanionDistUWCase (outsideShares distRecipient : Nat) : Exchange :=
  let seller : Transferor := {
    id := 0,
    lots := [{ id := 0, exposure := .interest 91 10 (.otherEntity (some true)),
               value := 400, basis := 100, acquired := 20200101 }],
    cash := 400, stockValue := 0 }
  let comp : Transferor := {
    id := 1, lots := [asset 1 100 40], stockValue := 100, issuedClasses := [⟨0, 70, 100⟩] }
  { date := 20250630,
    investment := { existingPoolDiversifies := some true },
    parties := [seller, comp],
    holdings :=
      if distRecipient == 5 then [⟨1, 0, 50, 1⟩, ⟨5, 0, 20, 1⟩, ⟨2, 0, 10, 1⟩, ⟨3, 0, outsideShares, 1⟩]
      else [⟨1, 0, 50, 1⟩, ⟨2, 0, 30, 1⟩, ⟨3, 0, outsideShares, 1⟩],
    distributions := [⟨1, distRecipient, 0, 20, none⟩],
    cashUnderwritings := [⟨2, 9, 99, 10, 0, 10, true, false, none⟩] }

private def stocklessCompTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stocklessReferral [⟨0, [0]⟩] _ (some (.taxable _ [t1, t2])) none none) =>
    t1.owner == 1 && t1.assetResults == [(1, 60, 100)] && t2.owner == 2
  | _ => false

private def stocklessCompSplitKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stocklessReferral [⟨0, [0]⟩] _ none (some (.qualified [q1, q2])) (some (.taxable _ [t1, t2]))) =>
    q1.owner == 1 && q1.aggregateStockBasis == 40 &&
    q2.owner == 2 && q2.aggregateStockBasis == 10 &&
    t1.owner == 1 && t2.owner == 2
  | _ => false

private def stocklessCompBlockedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stocklessReferral [⟨0, [0]⟩] _ none none none) => true
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Stockless noncorporate-interest transfers compose cleanly with disjoint
corporate companion §351(c)(1) stock distributions and disjoint Reg. §1.351-1(a)(3)
qualified cash underwritings across both maximum-failure (`<80%`) and dual-portfolio
(`>=80%`) branches, while overlapping distributions withhold companion projection. -/
theorem stocklessCompanion_withDistributionAndCashUnderwriting_settled :
    stocklessCompTaxKey (stocklessCompanionDistUWCase 21 5) = true ∧
    stocklessCompSplitKey (stocklessCompanionDistUWCase 20 5) = true ∧
    stocklessCompBlockedKey (stocklessCompanionDistUWCase 20 2) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def mergerStockPurchaseDistUWCase (outsideShares sellerId distRecipient : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 1 100 40], stockValue := 100, issuedClasses := [⟨0, 50, 100⟩] }
  let seller : Transferor := {
    id := sellerId, lots := [⟨0, .security 4 0, 10, 4, true, 20200101⟩],
    stockValue := 0, cash := 10 }
  let comp : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 30, issuedClasses := [⟨0, 20, 30⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := sellerId, acquirer := 9, issuer := 4, lot := 0,
    separateCashPrice := some 10,
    sellersInIssuer := stake304 10 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨10, 100⟩, ⟨60, 100⟩, ⟨10, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 50, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, seller, comp],
    holdings := [⟨2, 0, 50, 1⟩, ⟨3, 0, 10, 1⟩, ⟨distRecipient, 0, 10, 1⟩, ⟨6, 0, 10, 1⟩, ⟨8, 0, outsideShares, 1⟩],
    relatedAcquisition := some acq,
    assetPlan := some plan,
    distributions := [⟨3, distRecipient, 0, 10, none⟩],
    cashUnderwritings := [⟨6, 7, 99, 10, 0, 10, true, false, none⟩] }

private def mergerPurchaseDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.directReorganization m (some (.qualified [q3, q6])))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 6 &&
    m.reorganizationType == "A" && q3.owner == 3 && q3.aggregateStockBasis == 12 &&
    q6.owner == 6 && q6.aggregateStockBasis == 10
  | _ => false

private def mergerPurchaseDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.directReorganization m (some (.taxable _ [t3, t6])))) =>
    r.exchangeTreatment == some true && m.reorganizationType == "A" &&
    t3.owner == 3 && t3.assetResults == [(3, 18, 30)] && t6.owner == 6
  | _ => false

private def mergerPurchaseDistUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "reorganization"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct domestic reorganizations paired with a separate §304 cash stock
purchase compose cleanly with disjoint corporate companion §351(c)(1) stock
distributions and disjoint Reg. §1.351-1(a)(3) qualified cash underwritings
across 80% and 79% control, while seller overlap preserves `reorganization`. -/
theorem mergerAndStockPurchase_withDistributionAndCashUnderwriting_settled :
    mergerPurchaseDistUWQualKey (mergerStockPurchaseDistUWCase 20 0 5) = true ∧
    mergerPurchaseDistUWTaxKey (mergerStockPurchaseDistUWCase 21 0 5) = true ∧
    mergerPurchaseDistUWGapKey (mergerStockPurchaseDistUWCase 20 5 5) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def jointNoteDistUWCase (outsideShares distRecipient : Nat) : Exchange :=
  let n0 : FinancedLot := ⟨0, 30, 0, 0, 0, 0, .eligible, [⟨20270630, 30, 0⟩], none⟩
  let n1 : FinancedLot := ⟨1, 20, 0, 0, 0, 0, .eligible, [⟨20270630, 20, 0⟩], none⟩
  let seller : Transferor := {
    id := 0,
    lots := [⟨0, .security 4 0, 50, 10, true, 20200101⟩, asset 1 100 40],
    stockValue := 85, cash := 15, otherBoot := 50,
    issuedClasses := [⟨0, 50, 85⟩],
    purchaseNote := some ⟨20270630, true, [n0, n1], some true⟩ }
  let comp : Transferor := {
    id := 1, lots := [asset 2 40 15], stockValue := 40, issuedClasses := [⟨0, 20, 40⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 0, lot := 0, ratableCashExchange := some true,
    sellersInIssuer := stake304 100 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨100, 100⟩, ⟨60, 100⟩, ⟨100, 100⟩, ⟨60, 100⟩, true, true, some true, none, none⟩,
    issuerSaleSchedule := some .uniformIssue }
  { date := 20250630,
    parties := [seller, comp],
    holdings :=
      if distRecipient == 5 then [⟨0, 0, 50, 1⟩, ⟨1, 0, 10, 1⟩, ⟨5, 0, 10, 1⟩, ⟨2, 0, 10, 1⟩, ⟨8, 0, outsideShares, 1⟩]
      else [⟨0, 0, 60, 1⟩, ⟨1, 0, 10, 1⟩, ⟨2, 0, 10, 1⟩, ⟨8, 0, outsideShares, 1⟩],
    relatedAcquisition := some acq,
    distributions := [⟨1, distRecipient, 0, 10, none⟩],
    cashUnderwritings := [⟨2, 9, 99, 20, 0, 10, true, false, none⟩] }

private def jointNoteDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.qualified [q0, q1, q2])) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 28 &&
    q0.owner == 0 && q1.owner == 1 && q1.aggregateStockBasis == 15 &&
    q2.owner == 2 && q2.aggregateStockBasis == 20
  | _ => false

private def jointNoteDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.taxable _ [t0, t1, t2])) =>
    r.exchangeTreatment == some true && t0.owner == 0 &&
    t1.owner == 1 && t1.assetResults == [(2, 25, 40)] && t2.owner == 2
  | _ => false

private def jointNoteDistUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption _) (.undeterminedLeg issue)) =>
    issue.code == "splitInstallmentNote"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic §304 `jointTargetNote` exchanges compose cleanly with disjoint
corporate companion §351(c)(1) stock distributions and disjoint Reg. §1.351-1(a)(3)
qualified cash underwritings across 80% and 79% control, while distribution
overlap with the note seller preserves `splitInstallmentNote`. -/
theorem jointTargetNote_withDistributionAndCashUnderwriting_settled :
    jointNoteDistUWQualKey (jointNoteDistUWCase 20 5) = true ∧
    jointNoteDistUWTaxKey (jointNoteDistUWCase 21 5) = true ∧
    jointNoteDistUWGapKey (jointNoteDistUWCase 20 0) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def standaloneTargetDistUWCase (outsideShares : Nat) (qualified : Bool) : Exchange :=
  let seller : Transferor := {
    id := 0,
    lots := [⟨0, .security 4 0, 30, 5, true, 20200101⟩,
             ⟨1, .security 4 0, 20, 8, true, 20210101⟩],
    cash := 50, stockValue := 0 }
  let comp : Transferor := {
    id := 1, lots := [asset 10 100 40], stockValue := 100, issuedClasses := [⟨0, 70, 100⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 0, lot := 0, additionalTargetLots := some [1],
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 50 100,
    redemption := some ⟨⟨50, 100⟩, ⟨50, 100⟩, ⟨50, 100⟩, ⟨50, 100⟩, true, false, some true, none, none⟩ }
  { date := 20250630,
    parties := [seller, comp],
    holdings := [⟨0, 0, 20, 1⟩, ⟨1, 0, 50, 1⟩, ⟨5, 0, 20, 1⟩, ⟨2, 0, 10, 1⟩] ++
      (if outsideShares > 0 then [⟨8, 0, outsideShares, 1⟩] else []),
    relatedAcquisition := some acq,
    distributions := [⟨1, 5, 0, 20, none⟩],
    cashUnderwritings := [⟨2, 9, 99, 10, 0, 10, false, qualified, none⟩] }

private def standaloneDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.qualified [q1, q2])) =>
    r.exchangeTreatment == some true && r.purchasedTargetLotIds == some [0, 1] &&
    q1.owner == 1 && q1.aggregateStockBasis == 40 &&
    q2.owner == 2 && q2.aggregateStockBasis == 10
  | _ => false

private def standaloneDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.taxable _ [t1, t2])) =>
    r.exchangeTreatment == some true && r.purchasedTargetLotIds == some [0, 1] &&
    t1.owner == 1 && t1.assetResults == [(10, 60, 100)] && t2.owner == 2
  | _ => false

private def standaloneDistUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "combinedRelatedAcquisition"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Multi-block §304 `additionalTargetLots` stock sales compose cleanly with
companion §351 exchanges carrying disjoint §351(c)(1) stock distributions and
disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across 80% and 79% control,
while non-qualified principal underwritings preserve `combinedRelatedAcquisition`. -/
theorem standaloneTargetBlocks_withCompanionDistributionAndCashUnderwriting_settled :
    standaloneDistUWQualKey (standaloneTargetDistUWCase 0 true) = true ∧
    standaloneDistUWTaxKey (standaloneTargetDistUWCase 1 true) = true ∧
    standaloneDistUWGapKey (standaloneTargetDistUWCase 0 false) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def stocklessOperatingDistUWCase (outsideShares distRecipient : Nat) : Exchange :=
  let seller : Transferor := {
    id := 1, lots := [asset 1 9200 6900], cash := 0, stockValue := 0, debt := 9200 }
  let comp : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 70, 100⟩] }
  { date := 20250630,
    parties := [comp, seller],
    holdings :=
      if distRecipient == 5 then
        [⟨0, 0, 50, 1⟩, ⟨5, 0, 20, 1⟩, ⟨1, 0, 1, 1⟩, ⟨2, 0, 10, 1⟩, ⟨3, 0, outsideShares, 1⟩]
      else
        [⟨0, 0, 50, 1⟩, ⟨1, 0, 21, 1⟩, ⟨2, 0, 10, 1⟩, ⟨3, 0, outsideShares, 1⟩],
    distributions := [⟨0, distRecipient, 0, 20, none⟩],
    cashUnderwritings := [⟨2, 9, 99, 10, 0, 10, true, false, none⟩] }

private def stocklessOpDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stocklessOperatingTransfer [⟨1, [1], 9200⟩] issue (.qualified [q0, q2])) =>
    issue.code == "stocklessOperatingDebt" &&
    q0.owner == 0 && q0.aggregateStockBasis == 40 &&
    q2.owner == 2 && q2.aggregateStockBasis == 10
  | _ => false

private def stocklessOpDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stocklessOperatingTransfer [⟨1, [1], 9200⟩] issue (.taxable _ [t0, t2])) =>
    issue.code == "stocklessOperatingDebt" &&
    t0.owner == 0 && t0.assetResults == [(0, 60, 100)] && t2.owner == 2
  | _ => false

private def stocklessOpDistUWBlockedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stocklessReferral [⟨1, [1]⟩] _ _ _ _) => true
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Stockless operating-property transfers compose cleanly with disjoint
corporate companion §351(c)(1) stock distributions and disjoint Reg. §1.351-1(a)(3)
qualified cash underwritings across 80% and 79% control, while overlapping
distributions touching the pending owner preserve `stocklessReferral`. -/
theorem stocklessOperatingCompanion_withDistributionAndCashUnderwriting_settled :
    stocklessOpDistUWQualKey (stocklessOperatingDistUWCase 19 5) = true ∧
    stocklessOpDistUWTaxKey (stocklessOperatingDistUWCase 20 5) = true ∧
    stocklessOpDistUWBlockedKey (stocklessOperatingDistUWCase 19 1) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def poolAltDistUWCase (outsideShares distRecipient : Nat) : Exchange :=
  let comp : Transferor := {
    id := 0,
    lots := [⟨0, .security 12 0, 69, 40, true, 20200101⟩, asset 1 19 10],
    stockValue := 88, issuedClasses := [⟨0, 88, 88⟩] }
  let poolOwner : Transferor := {
    id := 1,
    lots := [⟨2, .interest 8 0 (.otherEntity (some false)), 2, 1, true, 20200101⟩],
    stockValue := 2, issuedClasses := [⟨0, 2, 2⟩] }
  let hs :=
    if distRecipient == 5 then
      [⟨0, 0, 68, 1⟩, ⟨5, 0, 20, 1⟩, ⟨1, 0, 2, 1⟩, ⟨2, 0, 10, 1⟩] ++
        (if outsideShares > 0 then [⟨8, 0, outsideShares, 1⟩] else [])
    else
      [⟨0, 0, 68, 1⟩, ⟨1, 0, 2, 1⟩, ⟨2, 0, 30, 1⟩] ++
        (if outsideShares > 0 then [⟨8, 0, outsideShares, 1⟩] else [])
  { date := 20250630,
    auditSection351 := some true,
    parties := [comp, poolOwner],
    holdings := hs,
    investment := {
      underlyingEntities := some [⟨8, [⟨.security 13 0, 60⟩, ⟨.operating 4, 40⟩]⟩],
      noncorporatePoolInterestTerms := some [⟨1, 2, 8, true, "OA s4"⟩] },
    distributions := [⟨0, distRecipient, 0, 20, none⟩],
    cashUnderwritings := [⟨2, 9, 99, 10, 0, 10, true, false, none⟩] }

private def poolAltDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.noncorporatePoolAlternatives values (.qualified [q0, q1, q2]) (.taxable _ [t0, t1, t2])) =>
    values.entity == 8 &&
    q0.owner == 0 && q0.aggregateStockBasis == 50 &&
    q1.owner == 1 && q1.aggregateStockBasis == 1 &&
    q2.owner == 2 && q2.aggregateStockBasis == 10 &&
    t0.owner == 0 && t1.owner == 1 && t2.owner == 2
  | _ => false

private def poolAltDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxable _ [t0, t1, t2]) => t0.owner == 0 && t1.owner == 1 && t2.owner == 2
  | _ => false

private def poolAltDistUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "investmentAssetUse"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Noncorporate-pool look-through alternatives (`noncorporatePoolAlternatives`)
compose cleanly with disjoint corporate companion §351(c)(1) stock distributions
and disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across 80% and 79%
control, while distribution overlap with an underwriter leaves `investmentAssetUse`. -/
theorem poolAlternatives_withDistributionAndCashUnderwriting_settled :
    poolAltDistUWQualKey (poolAltDistUWCase 25 5) = true ∧
    poolAltDistUWTaxKey (poolAltDistUWCase 26 5) = true ∧
    poolAltDistUWGapKey (poolAltDistUWCase 25 2) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def seriesPropGroupDistUWCase (outsiderShares distRecipient : Nat) (joint : Bool) : Exchange :=
  let base := proprietarySeries304 true
  let comp : Transferor := {
    id := 6, lots := [asset 6 30 15], stockValue := 30, issuedClasses := [⟨0, 30, 30⟩] }
  let sellerShare := if joint then 10 else 1
  let baseHs :=
    [⟨0, 0, 40, 1⟩, ⟨6, 0, 10, 1⟩, ⟨1, 0, sellerShare, 1⟩, ⟨3, 0, 10, 1⟩, ⟨8, 0, outsiderShares, 1⟩]
  let hs := if distRecipient == 7 then baseHs ++ [⟨7, 0, 20, 1⟩]
    else baseHs.map fun h => if h.owner == distRecipient then {h with shares := h.shares + 20} else h
  let series := base.stockSaleSeries.map fun s => {s with
    acquirerBlocks := if joint then
      [⟨0, 40, 40, [0]⟩, ⟨6, 10, 10, []⟩, ⟨7, 20, 20, []⟩, ⟨1, 10, 10, [1]⟩, ⟨3, 10, 10, []⟩,
        ⟨8, outsiderShares, outsiderShares, []⟩]
      else s.acquirerBlocks,
    jointFormationIssue := if joint then some (.atIssuePrice 0) else none,
    sales := if !joint then s.sales else s.sales.map fun a =>
      if a.owner != 1 then a else {a with
        sellersInAcquirer := stake304 10 10,
        redemption := some ⟨⟨10, 100⟩, ⟨10, 100⟩, ⟨10, 100⟩, ⟨10, 100⟩, true, false, some false, none, none⟩} }
  { base with
    date := 20250630,
    parties := (base.parties.map fun p => if p.id == 0 then {p with issuedClasses := [⟨0, 40, 40⟩]} else p) ++ [comp],
    holdings := hs,
    stockSaleSeries := series,
    distributions := [⟨6, distRecipient, 0, 20, none⟩],
    cashUnderwritings := [⟨3, 9, 99, 10, 0, 10, true, false, none⟩] }

private def seriesPropGroupDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [(1, .redemption b), (2, .ordinarySale _)])
      (.qualified [q0, q6, q3])) =>
    b.exchangeTreatment == some true &&
    q0.owner == 0 && q0.aggregateStockBasis == 8 &&
    q6.owner == 6 && q6.aggregateStockBasis == 15 &&
    q3.owner == 3 && q3.aggregateStockBasis == 10
  | _ => false

private def seriesPropGroupDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [(1, .redemption b), (2, .ordinarySale _)])
      (.taxable _ [t0, t6, t3])) =>
    b.exchangeTreatment == some true &&
    t0.owner == 0 && t6.owner == 6 && t6.assetResults == [(6, 15, 30)] && t3.owner == 3
  | _ => false

private def seriesPropGroupDistUWJointKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.stockSaleSeries [(1, .redemption b), (2, .ordinarySale _)])
      (.qualified [q0, q6, q3])) =>
    b.exchangeTreatment == some false && b.acquiredLotBasis == some 4 &&
    q0.owner == 0 &&
    q6.owner == 6 && q6.aggregateStockBasis == 15 &&
    q3.owner == 3 && q3.aggregateStockBasis == 10
  | _ => false

private def seriesPropGroupDistUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "combinedRelatedAcquisition"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Same-closing `StockSaleSeries304` `seriesProprietaryGroup` exchanges compose
cleanly with BOTH disjoint corporate companion §351(c)(1) stock distributions and
disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across §302(a)
(80%/79%) and `jointFormationIssue` deemed §301 closings, while seller-overlapping
distributions keep `combinedRelatedAcquisition`. -/
theorem seriesProprietaryGroup_withDistributionAndCashUnderwriting_settled :
    seriesPropGroupDistUWQualKey (seriesPropGroupDistUWCase 19 7 false) = true ∧
    seriesPropGroupDistUWTaxKey (seriesPropGroupDistUWCase 20 7 false) = true ∧
    seriesPropGroupDistUWJointKey (seriesPropGroupDistUWCase 10 7 true) = true ∧
    seriesPropGroupDistUWGapKey (seriesPropGroupDistUWCase 19 1 false) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def earnoutRangeDistUWCase (outsideShares : Nat) (qualified : Bool) : Exchange :=
  let e : Earnout := {
    lot := 0, rightValue := some 10, qualifyingDebt := 0, sellingCosts := 0, recapture := 0,
    terms := .fixedTerm 2026 [1, 1], ended := false, years := [],
    rightValueLower := some 6 }
  let holder : Transferor := {
    id := 0, lots := [asset 0 100 30], stockValue := 90, otherBoot := 10,
    issuedClasses := [⟨0, 90, 90⟩], earnouts := some [e] }
  let comp : Transferor := {
    id := 1, lots := [asset 1 50 20], stockValue := 50, issuedClasses := [⟨0, 50, 50⟩] }
  { date := 20250630,
    parties := [holder, comp],
    holdings := [⟨0, 0, 90, 1⟩, ⟨1, 0, 30, 1⟩, ⟨5, 0, 20, 1⟩, ⟨2, 0, 10, 1⟩, ⟨8, 0, outsideShares, 1⟩],
    distributions := [⟨1, 5, 0, 20, none⟩],
    cashUnderwritings := [⟨2, 9, 99, 10, 0, 10, qualified, false, none⟩] }

private def earnoutRangeDistUWQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.contingentRightValueRange 0 0 6 10
      (.qualifiedGainPending [gLow] (.qualified [q1Low, q2Low]))
      (.qualifiedGainPending [gHigh] (.qualified [q1High, q2High]))) =>
    gLow.owner == 0 && gHigh.owner == 0 &&
    q1Low.owner == 1 && q1Low.aggregateStockBasis == 20 &&
    q2Low.owner == 2 && q2Low.aggregateStockBasis == 10 &&
    q1High.owner == 1 && q2High.owner == 2
  | _ => false

private def earnoutRangeDistUWTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.contingentRightValueRange 0 0 6 10
      (.taxable _ [t0Low, t1Low, t2Low])
      (.taxable _ [t0High, t1High, t2High])) =>
    t0Low.owner == 0 && t1Low.owner == 1 && t1Low.assetResults == [(1, 30, 50)] && t2Low.owner == 2 &&
    t0High.owner == 0 && t1High.owner == 1 && t2High.owner == 2
  | _ => false

private def earnoutRangeDistUWInvalidKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "earnoutValueRange"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Single-parcel earnout valuation ranges (`contingentRightValueRange`) compose
cleanly with disjoint corporate companion §351(c)(1) stock distributions and
disjoint Reg. §1.351-1(a)(3) qualified cash underwritings across 80% and 79% control,
while non-qualified principal underwritings preserve `earnoutValueRange`. -/
theorem earnoutValueRange_withDistributionAndCashUnderwriting_settled :
    earnoutRangeDistUWQualKey (earnoutRangeDistUWCase 37 true) = true ∧
    earnoutRangeDistUWTaxKey (earnoutRangeDistUWCase 38 true) = true ∧
    earnoutRangeDistUWInvalidKey (earnoutRangeDistUWCase 37 false) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

end Legal.USTax.Corporate.FormationTests
