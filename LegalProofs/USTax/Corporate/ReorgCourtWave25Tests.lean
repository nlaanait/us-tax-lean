import LegalProofs.USTax.Corporate.Formation
import LegalProofs.USTax.Corporate.FormationReporting

namespace Legal.USTax.Corporate.ReorgCourtWave25Tests

private def asset (i value basis : Nat) : Lot := ⟨i,.operating i,value,basis,true,20200101⟩
private def stake304 (vote value : Nat) : Control304 := ⟨⟨vote,100⟩,⟨value,100⟩⟩
private def sale304Facts : RelatedAcquisition := {
  owner := 0, lot := 0, issuer := 4, acquirer := 5,
  issuerInAcquirer := stake304 0 0, sellersInIssuer := stake304 50 50, sellersInAcquirer := stake304 50 50,
  debts := [], acquiringAvailableEP := some 35000, issuingAvailableEP := some 15000,
  redemption := some ⟨⟨100,200⟩,⟨85,200⟩,⟨100,200⟩,⟨85,200⟩,true,false,some false,none,none⟩}

private def courtG355DebtBootDistCase (debtAmt : Nat) : Exchange :=
  let oblig : AssumedExpense := {
    id := 802, price := 20, expense := 20, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := false,
    allocation := .relativeValues, obligations := [oblig] }
  let debtor : Transferor := {
    id := 0, lots := [asset 0 (250 + debtAmt) 200], stockValue := 220, cash := 10,
    debt := debtAmt, deductibleDebt := 20,
    expenseSchedule := some sched, issuedClasses := [⟨0, 220, 220⟩] }
  let comp : Transferor := {
    id := 3, lots := [asset 10 30 12], stockValue := 30, issuedClasses := [⟨0, 30, 30⟩] }
  let payment : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨20, 15, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    courtGCompanionGroup := some true,
    shareholders := [{ owner := 4, sharesReceived := 200, cash := 10, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 210, 100, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor, comp],
    holdings := [⟨2, 0, 20, 1⟩, ⟨4, 0, 200, 1⟩, ⟨6, 0, 30, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [payment],
    assetPlan := some plan,
    distributions := [⟨3, 6, 0, 30, none⟩],
    distributor355 := some 0,
    qualified355ControlTable := some [⟨0, 0, 200, 1⟩, ⟨3, 0, 30, 1⟩, ⟨2, 0, 20, 1⟩] }

private def court304Case (typeG : Bool) (creditorId : Nat) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let seller : Transferor := {
    id := 3, lots := [⟨10, .security 4 0, 10, 4, true, 20200101⟩],
    stockValue := 0, cash := 10 }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10,
    separateCashPrice := some 10,
    sellersInIssuer := stake304 10 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨10, 100⟩, ⟨60, 100⟩, ⟨10, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := creditorId, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨25, 15, typeG, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 80, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 80, 30, none⟩] }] }
  { date := 20250630, reorganizationPlan := typeG,
    parties := [debtor, seller],
    holdings := if typeG then [⟨creditorId, 0, 20, 1⟩, ⟨4, 0, 80, 1⟩]
      else [⟨0, 0, 80, 1⟩, ⟨creditorId, 0, 20, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := if typeG then some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 } else none,
    courtPayments := some [pay],
    assetPlan := if typeG then some plan else none,
    relatedAcquisition := some acq }

private def courtG355TwoLotExcessDebtCase : Exchange :=
  let base := courtG355DebtBootDistCase 210
  { base with
    parties := match base.parties with
      | debtor :: rest => { debtor with
          lots := [asset 0 260 100, asset 1 200 100] } :: rest
      | [] => [] }

private def courtPartialBankruptcyKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "partialBankruptcy"
  | _ => false

private def courtG355TargetAvoidanceCase : Exchange :=
  let base := courtG355DebtBootDistCase 0
  { base with
    parties := match base.parties with
      | debtor :: rest => { debtor with
          lots := [asset 0 180 100, asset 1 100 100]
          debt := 50
          deductibleDebt := 0
          expenseSchedule := none
          avoidance := true } :: rest
      | [] => [] }

private def errorCodeKey (x : Exchange) (expectedCode : String) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == expectedCode
  | _ => false

private def triangularTypeCNoBootHighDebtCase : Exchange :=
  let m : TriangularTypeCMerger := {
    target := 11, acquiringSubsidiary := 12, parent := 13, date := 20250530,
    targetGrossAssetValue := 100,
    targetLots := [asset 0 60 25, asset 1 40 15],
    parentHoldingsInSubsidiary := [⟨13, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩],
    parentSharesIssued := 10, parentVotesPerShare := 1, parentStockValue := 10,
    bootValue := none, assumedLiabilities := some 90,
    domesticParties := some true, completeTargetDistribution := some true,
    noSubsidiaryStockIssued := some true }
  { date := 20250630, parties := [], holdings := [], triangularTypeCMerger := some m }

-- ============================================================================
-- Wave 25: Triangular Type C Shareholders/Over-the-Top Basis, Triangular B/A,
-- Type F Separate Dist/Nominal Share, Type E Warrants/NQP/AI, Consolidated §1.1502-34,
-- and Court Plan Warrants/Replacement Security & Type G Closures
-- ============================================================================

private def tcShAndBasisCase (bootFromParent : Option Bool) : Exchange :=
  let sh2 : TriangularTypeCShareholder := {
    owner := 2,
    parentSharesReceived := 80,
    cash := some 4,
    nonqualifiedPreferred := some 2,
    dividendEffect := some true,
    ratableEP := some 5,
    blocks := [⟨1, 43, 15, 20210101, true⟩, ⟨3, 43, 15, 20220202, false⟩] }
  let sh3 : TriangularTypeCShareholder := {
    owner := 3,
    parentSharesReceived := 0,
    cash := some 4,
    blocks := [⟨2, 4, 1, 20210101, true⟩] }
  let m : TriangularTypeCMerger := {
    target := 11,
    acquiringSubsidiary := 12,
    parent := 13,
    date := 20250530,
    targetGrossAssetValue := 100,
    targetLots := [asset 1 100 50],
    parentHoldingsInSubsidiary := [⟨13, 0, 80, 1⟩, ⟨14, 0, 20, 1⟩],
    parentSharesIssued := 80,
    parentVotesPerShare := 1,
    parentStockValue := 80,
    bootValue := some 10,
    assumedLiabilities := some 10,
    domesticParties := some true,
    substantiallyAllTargetProperties := some true,
    completeTargetDistribution := some true,
    noSubsidiaryStockIssued := some true,
    shareholders := some [sh2, sh3],
    parentBasisInSubsidiaryBefore := some 100,
    bootProvidedByParent := bootFromParent }
  { date := 20250630, parties := [], holdings := [], triangularTypeCMerger := some m }

private def tcExcessDebtFloorCase : Exchange :=
  { triangularTypeCNoBootHighDebtCase with
    triangularTypeCMerger := triangularTypeCNoBootHighDebtCase.triangularTypeCMerger.map fun m =>
      { m with parentBasisInSubsidiaryBefore := some 50 } }

private def tcShAndBasisKey (x : Exchange) (expectedParentBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.triangularTypeC 11 12 13 (some p) none none) =>
    p.parentBasisInSubsidiaryAfter == some expectedParentBasis &&
    match p.shareholders with
    | some [s2, s3] =>
      s2.owner == 2 && s2.recognized == some 6 && s2.dividend == some 5 &&
      s2.exchangeGain == some 1 && s2.aggregateReplacementBasis == some 30 &&
      s2.aggregateBootBasis == some 6 && s2.pendingBlocks.isEmpty &&
      s2.blockPostings == [
        ⟨1, 28, 40, 3, 3, 15, 3, 20210101⟩,
        ⟨3, 28, 40, 3, 3, 15, 3, 20250530⟩
      ] &&
      s3.owner == 3 && s3.recognized == none && s3.blockPostings.isEmpty &&
      s3.pendingBlocks == [⟨2, 0, 4, 1, 3⟩]
    | _ => false
  | _ => false

private def tcBasisOnlyKey (x : Exchange) (expectedParentBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.triangularTypeC 11 12 13 (some p) none none) =>
    p.parentBasisInSubsidiaryAfter == some expectedParentBasis && p.shareholders.isNone
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Triangular Type C reorganizations settle shareholder §354/§356/§358/§1223 postings
(including tackable vs. non-tackable blocks and boot-only `pendingBlocks`), compute
Reg. §1.358-6(c)(1)/(d) over-the-top subsidiary basis for parent- vs. subsidiary-provided
boot and zero-floor excess debt, and reject missing `bootProvidedByParent` when
`parentBasisInSubsidiaryBefore` is supplied with positive boot (`triangularTypeCTrace`). -/
theorem triangularTypeC_shareholdersAndOverTheTopBasis_settled :
    tcShAndBasisKey (tcShAndBasisCase (some true)) 140 = true ∧
    tcShAndBasisKey (tcShAndBasisCase (some false)) 130 = true ∧
    tcBasisOnlyKey tcExcessDebtFloorCase 50 = true ∧
    errorCodeKey (tcShAndBasisCase none) "triangularTypeCTrace" = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def tbTriangularCase (parentVotes : Nat) : Exchange :=
  let b : TypeBReorganization := {
    target := 1,
    acquirer := 9,
    date := 20250530,
    targetHoldingsBefore := [⟨2, 0, 100, 1⟩],
    targetHoldingsAfter := [⟨9, 0, 100, 1⟩],
    shareholders := [{
      owner := 2,
      acquirerSharesReceived := 100,
      acquirerStockClass := 0,
      blocks := [⟨1, 0, 100, 1, 200, 75, 20210101, true⟩] }],
    acquirerSharesIssued := 100,
    acquirerVotesPerShare := 1,
    acquirerStockValue := 200,
    domesticParties := some true,
    solelyVotingPlanRequirements := some true,
    parent := some 13,
    parentHoldingsInAcquirer := some [⟨13, 0, parentVotes, 1⟩, ⟨14, 0, 100 - parentVotes, 1⟩],
    parentBasisInAcquirerBefore := some 50 }
  { date := 20250630, parties := [], holdings := [], typeBReorganization := some b }

private def ftmOverTheTopCase (bootFromParent : Bool) : Exchange :=
  let companion : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 20, 100⟩] }
  let m : ForwardTriangularMerger := {
    target := 11,
    survivor := 12,
    parent := 13,
    date := 20250530,
    targetGrossAssetValue := 140,
    targetLots := [asset 20 140 100],
    parentHoldingsInSurvivor := [⟨13, 0, 100, 1⟩],
    parentSharesIssued := 20,
    parentVotesPerShare := 1,
    parentStockValue := 100,
    domesticParties := some true,
    statutorySuccession := some true,
    hypotheticalParentMerger := some true,
    independentlyNegotiated := some true,
    assumedLiabilities := some 15,
    bootValue := some 25,
    bootProvidedByParent := some bootFromParent,
    parentBasisInSurvivorBefore := some 50 }
  { date := 20250630, parties := [companion],
    holdings := [⟨0, 0, 80, 1⟩, ⟨9, 0, 20, 1⟩],
    forwardTriangularMerger := some m }

private def rtmOverTheTopCase (carryover : Bool) (bootFromParent : Bool := true)
    (bootAmt : Option Nat := some 20) : Exchange :=
  let companion : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 20, 100⟩] }
  let tAfter := [⟨13, 0, 100, 1⟩]
  let m : ReverseTriangularMerger := {
    target := 11,
    mergedSubsidiary := 12,
    parent := 13,
    date := 20250530,
    targetGrossAssetValue := 140,
    targetLots := [asset 20 140 100],
    targetHoldingsAfter := tAfter,
    targetSharesAcquiredForVotingStock := tAfter,
    parentSharesIssued := 20,
    parentVotesPerShare := 1,
    parentStockValue := if carryover then (if bootAmt.isSome then 130 else 140) else 110,
    bootValue := if carryover then bootAmt else some 20,
    domesticParties := some true,
    statutorySuccession := some true,
    substantiallyAllSubsidiaryProperties := some true,
    independentlyNegotiated := some true,
    assumedLiabilities := if carryover then none else some 10,
    bootProvidedByParent := if carryover then none else some bootFromParent,
    parentBasisInSubsidiaryBefore := some 50,
    targetShareholderAggregateBasis := if carryover then some 65 else none,
    useShareholderCarryoverBasis := if carryover then some true else none }
  { date := 20250630, parties := [companion],
    holdings := [⟨0, 0, 80, 1⟩, ⟨9, 0, 20, 1⟩],
    reverseTriangularMerger := some m }

private def tbTriangularKey (x : Exchange) (expectedParentBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.typeBReorganization 1 9 (some p) none none) =>
    p.parent == some 13 && p.acquiredTargetBasis == 75 &&
    p.parentBasisInAcquirerAfter == some expectedParentBasis
  | _ => false

private def tbIssueKey (x : Exchange) (expectedCode : String) : Bool :=
  match assessFormation x with
  | .ok (.typeBReorganization 1 9 none (some issue) none) => issue.code == expectedCode
  | _ => false

private def ftmOverTheTopKey (x : Exchange) (expectedBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.forwardTriangular 11 12 13 [20] none (.qualified [q]) (some b)) =>
    b == expectedBasis && q.owner == 0 && q.aggregateStockBasis == 40
  | _ => false

private def rtmOverTheTopKey (x : Exchange) (expectedBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.reverseTriangular 11 12 13 [20] none (.qualified [q]) (some b)) =>
    b == expectedBasis && q.owner == 0 && q.aggregateStockBasis == 40
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Triangular Type B (§368(a)(1)(B), Reg. §1.358-6(c)(3)) and forward/reverse
triangular Type A (§368(a)(2)(D)/(E), Reg. §1.358-6(c)(1)–(2)/(d)) settle over-the-top
parent basis across parent- vs. subsidiary-provided boot and the Reg. §1.358-6(c)(2)(ii)
shareholder-carryover election, while 79% parent control triggers `typeBRouteUnavailable`
and boot with `useShareholderCarryoverBasis = some true` throws `reverseTriangularTrace`. -/
theorem triangularTypeBAndTriangularA_overTheTopBasis_settled :
    tbTriangularKey (tbTriangularCase 80) 125 = true ∧
    tbIssueKey (tbTriangularCase 79) "typeBRouteUnavailable" = true ∧
    ftmOverTheTopKey (ftmOverTheTopCase true) 135 = true ∧
    ftmOverTheTopKey (ftmOverTheTopCase false) 110 = true ∧
    rtmOverTheTopKey (rtmOverTheTopCase false true) 140 = true ∧
    rtmOverTheTopKey (rtmOverTheTopCase false false) 120 = true ∧
    rtmOverTheTopKey (rtmOverTheTopCase true true none) 115 = true ∧
    errorCodeKey (rtmOverTheTopCase true true (some 10)) "reverseTriangularTrace" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def tfSepDistNominalCase (nomShares : Nat) : Exchange :=
  let nom : Holding := ⟨99, 0, nomShares, 1⟩
  let f : TypeFReorganization := {
    target := 1,
    acquirer := 9,
    date := 20250530,
    targetLots := [asset 1 200 70],
    targetHoldingsBefore := [⟨2, 0, 60, 1⟩, ⟨3, 0, 40, 1⟩],
    acquirerHoldingsAfter := [⟨2, 0, 120, 1⟩, ⟨3, 0, 80, 1⟩, nom],
    shareholders := [
      { owner := 2, acquirerSharesReceived := 120,
        blocks := [⟨1, 0, 60, 1, 120, 50, 20210101, true⟩] },
      { owner := 3, acquirerSharesReceived := 80,
        blocks := [⟨2, 0, 40, 1, 80, 30, 20220315, true⟩] }
    ],
    acquirerSharesIssued := 200,
    acquirerStockValue := 200,
    domesticParties := some true,
    noPriorAcquirerAttributes := some true,
    targetLiquidates := some true,
    singleAcquiringCorporation := some true,
    singleAcquiredCorporation := some true,
    separateDistributions := some [⟨2, 15⟩, ⟨3, 10⟩],
    nominalFacilitatingShare := some nom }
  { date := 20250630, parties := [], holdings := [], typeFReorganization := some f }

private def tfSepDistNominalKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeFReorganization 1 9 (some p) none none) =>
    !p.taxYearCloses && p.targetExchangeGain == 0 &&
    p.separateDistributions == some [⟨2, 15⟩, ⟨3, 10⟩] &&
    p.totalSeparateDistribution == some 25
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Type F reorganizations under Reg. §1.368-2(m)(1)(i)/(iv) and (m)(3)(iii) settle
functionally unrelated `separateDistributions` and a single `nominalFacilitatingShare`
(`shares = 1`) without triggering `typeFRouteUnavailable`, while `shares = 2` on the
nominal facilitating share throws `typeFTrace`. -/
theorem typeFReorganization_separateDistributionAndNominalShare_settled :
    tfSepDistNominalKey (tfSepDistNominalCase 1) = true ∧
    errorCodeKey (tfSepDistNominalCase 2) "typeFTrace" = true := by
  refine ⟨?_, ?_⟩ <;> cbv

private def teWarrantsCase : Exchange :=
  let h2 : TypeEHolder := {
    owner := 2,
    stockValue := 80,
    acquirerWarrants := some 20,
    blocks := [⟨1, false, none, 100, 50, 20210101, true, none⟩] }
  let h3 : TypeEHolder := {
    owner := 3,
    stockValue := 0,
    acquirerWarrants := some 20,
    blocks := [⟨2, true, some 20, 20, 12, 20210101, true, none⟩] }
  let e : TypeERecapitalization := {
    issuer := 10,
    date := 20250530,
    holders := [h2, h3],
    domesticIssuer := some true,
    recapitalizationPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeERecapitalization := some e }

private def teNqpForNqpCase : Exchange :=
  let h2 : TypeEHolder := {
    owner := 2,
    stockValue := 0,
    nonqualifiedPreferred := some 30,
    blocks := [⟨1, false, none, 30, 15, 20210101, true, some true⟩] }
  let h3 : TypeEHolder := {
    owner := 3,
    stockValue := 10,
    nonqualifiedPreferred := some 50,
    blocks := [
      ⟨2, false, none, 30, 15, 20210101, true, some true⟩,
      ⟨3, false, none, 30, 15, 20210101, true, some false⟩
    ] }
  let e : TypeERecapitalization := {
    issuer := 10,
    date := 20250530,
    holders := [h2, h3],
    domesticIssuer := some true,
    recapitalizationPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeERecapitalization := some e }

private def teAccruedInterestCase : Exchange :=
  let h2 : TypeEHolder := {
    owner := 2,
    stockValue := 100,
    accruedInterestAttributable := some 10,
    blocks := [⟨1, true, some 100, 110, 60, 20210101, true, none⟩] }
  let e : TypeERecapitalization := {
    issuer := 10,
    date := 20250530,
    holders := [h2],
    domesticIssuer := some true,
    recapitalizationPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeERecapitalization := some e }

private def teAiNoSecurityCase : Exchange :=
  let h2 : TypeEHolder := {
    owner := 2,
    stockValue := 100,
    accruedInterestAttributable := some 10,
    blocks := [⟨1, false, none, 110, 60, 20210101, true, none⟩] }
  let e : TypeERecapitalization := {
    issuer := 10,
    date := 20250530,
    holders := [h2],
    domesticIssuer := some true,
    recapitalizationPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeERecapitalization := some e }

private def teSecurityWithNqpFlagCase : Exchange :=
  let h2 : TypeEHolder := {
    owner := 2,
    stockValue := 100,
    blocks := [⟨1, true, some 100, 100, 60, 20210101, true, some true⟩] }
  let e : TypeERecapitalization := {
    issuer := 10,
    date := 20250530,
    holders := [h2],
    domesticIssuer := some true,
    recapitalizationPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeERecapitalization := some e }

private def teWarrantsKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeERecapitalization 10 (some p) none none) =>
    p.totalBoot == 0 && p.totalRecognized == some 0 &&
    match p.shareholders with
    | [s2, s3] =>
      s2.owner == 2 && s2.acquirerWarrants == some 20 && s2.pendingBlocks.isEmpty &&
      s2.blockPostings == [⟨1, 50, 100, 0, 0, 50, 0, 20210101, some 20, some 10⟩] &&
      s3.owner == 3 && s3.acquirerWarrants == some 20 && s3.recognized == some 0 &&
      s3.pendingBlocks.isEmpty &&
      s3.blockPostings == [⟨2, 8, 20, 0, 0, 12, 0, 20210101, some 20, some 12⟩]
    | _ => false
  | _ => false

private def teNqpForNqpKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeERecapitalization 10 (some p) none none) =>
    p.totalBoot == 20 && p.totalRecognized == some 20 &&
    match p.shareholders with
    | [s2, s3] =>
      s2.owner == 2 && s2.nonqualifiedPreferredNonrecognition == some 30 &&
      s2.boot == 0 && s2.recognized == some 0 && s2.aggregateReplacementBasis == some 15 &&
      s3.owner == 3 && s3.nonqualifiedPreferredNonrecognition == some 30 &&
      s3.boot == 20 && s3.recognized == some 20 &&
      s3.aggregateReplacementBasis == some 30 && s3.aggregateBootBasis == some 20
    | _ => false
  | _ => false

private def teAccruedInterestKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeERecapitalization 10 (some p) none none) =>
    p.totalBoot == 0 && p.totalRecognized == some 0 &&
    match p.shareholders with
    | [s2] =>
      s2.owner == 2 && s2.accruedInterestIncome == some 10 &&
      s2.accruedInterestBasis == some 10 && s2.recognized == some 0 &&
      s2.blockPostings == [⟨1, 40, 100, 0, 0, 60, 0, 20210101, none, none⟩]
    | _ => false
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Type E recapitalizations settle Reg. §1.354-1(e) `acquirerWarrants` (including
warrant-for-security-only exchanges outside `pendingBlocks`), §354(a)(2)(C)(i)/§356(e)(2)
NQP-for-NQP nonrecognition vs. excess NQP boot, and §354(a)(2)(B)
`accruedInterestAttributable` carve-outs, while rejecting accrued interest without a
security block or `isSecurity = true` combined with `isNonqualifiedPreferred = some true`
as `typeETrace`. -/
theorem typeERecapitalization_warrantsNqpForNqpAndAccruedInterest_settled :
    teWarrantsKey teWarrantsCase = true ∧
    teNqpForNqpKey teNqpForNqpCase = true ∧
    teAccruedInterestKey teAccruedInterestCase = true ∧
    errorCodeKey teAiNoSecurityCase "typeETrace" = true ∧
    errorCodeKey teSecurityWithNqpFlagCase "typeETrace" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def failedAcqConsolidatedCase (v2 v3 stockDist : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 1 100 40], stockValue := 80, cash := 10, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true,
    completeDistribution := some true,
    targetGroupAfter := ⟨⟨49, 100⟩, ⟨49, 100⟩⟩,
    votingStockFor368 := false }
  let members : List ConsolidatedMemberLiquidation := [
    { member := 2, votesOwned := v2, valueOwned := v2,
      continuousFromPlan := true, timelyCompleteCancellation := true, paymentForStock := true },
    { member := 3, votesOwned := v3, valueOwned := v3,
      continuousFromPlan := true, timelyCompleteCancellation := true, paymentForStock := true }
  ]
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-cons",
    liquidationReference := "liq-cons",
    liquidationDate := 20250630,
    stockValueAtDistribution := stockDist,
    targetSolventDomesticCCorporation := true,
    ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 100, 1⟩, ⟨8, 0, 105, 1⟩],
    debtTreatedAsSaleProceeds := true,
    consolidatedMembers := some members,
    consolidatedVotesOutstanding := some 100,
    consolidatedValueOutstanding := some 100 }
  let h2 : MergerShareholder := {
    owner := 2,
    sharesReceived := v2,
    cash := v2 / 10,
    acquirerLots := [],
    targetProperty := [],
    blocks := [⟨5, v2 / 10 + stockDist * v2 / 100, 30, none⟩] }
  let h3 : MergerShareholder := {
    owner := 3,
    sharesReceived := v3,
    cash := v3 / 10,
    acquirerLots := [],
    targetProperty := [],
    blocks := [⟨6, v3 / 10 + stockDist * v3 / 100, 5, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1,
    acquirer := 9,
    stockClass := 0,
    statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [h2, h3],
    acquisitiveTransfer := some acq,
    failedAcquisitiveLiquidation := some liq }
  { date := 20250630,
    reorganizationPlan := true,
    parties := [target],
    holdings := [⟨2, 0, v2, 1⟩, ⟨3, 0, v3, 1⟩, ⟨8, 0, 105, 1⟩],
    assetPlan := some plan }

private def failedAcqMixedConsiderationCase : Exchange :=
  let target : Transferor := {
    id := 1,
    lots := [asset 1 120 40],
    stockValue := 60,
    cash := 10,
    otherBoot := 20,
    nonqualifiedPreferred := 10,
    debt := 10,
    deductibleDebt := 10,
    distributedAssets := some [⟨95, 20, 12⟩] }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true,
    completeDistribution := some true,
    targetGroupAfter := ⟨⟨49, 100⟩, ⟨49, 100⟩⟩,
    votingStockFor368 := false }
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-mix",
    liquidationReference := "liq-mix",
    liquidationDate := 20250630,
    stockValueAtDistribution := 60,
    soleIndividualShareholder := some 2,
    targetSolventDomesticCCorporation := true,
    ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 100, 1⟩, ⟨8, 0, 105, 1⟩],
    debtTreatedAsSaleProceeds := true }
  let h : MergerShareholder := {
    owner := 2,
    sharesReceived := 100,
    cash := 10,
    acquirerLots := [95],
    targetProperty := [],
    nonqualifiedPreferred := some 10,
    blocks := [⟨5, 100, 35, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1,
    acquirer := 9,
    stockClass := 0,
    statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [h],
    acquisitiveTransfer := some acq,
    failedAcquisitiveLiquidation := some liq }
  { date := 20250630,
    reorganizationPlan := true,
    parties := [target],
    holdings := [⟨2, 0, 100, 1⟩, ⟨8, 0, 105, 1⟩],
    assetPlan := some plan }

private def failedAcqConsolidatedKey (x : Exchange)
    (expectedS332Parent : Option Nat) (expectedDistGain : Int)
    (expectedDeferred : Nat) (expectedBases : List Nat) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.section332Parent == expectedS332Parent &&
    p.section332Members == some [2, 3] &&
    p.targetDistributionRecognized == expectedDistGain &&
    p.deferredIntercompanyGain == some expectedDeferred &&
    p.shareholderRecognized == 0 &&
    p.shareholderStockBasis == 80 &&
    p.shareholderPostings.all (·.section332Parent) &&
    p.shareholderPostings.map (·.stockBasis) == expectedBases
  | _ => false

private def failedAcqMixedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.targetSaleRecognized == some 80 &&
    p.targetDistributionRecognized == 0 &&
    p.targetDeductibleDebtDeduction == some 10 &&
    p.otherPropertyDistributed == some 30 &&
    p.shareholderRecognized == 65 &&
    p.shareholderStockBasis == 60 &&
    match p.shareholderPostings with
    | [h] =>
      h.owner == 2 && h.otherPropertyDistributed == some 30 && h.otherPropertyBasis == some 30
    | _ => false
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem failedAcq_consolidated5050Gain_settled :
    failedAcqConsolidatedKey (failedAcqConsolidatedCase 50 50 90) none 10 10 [40, 40] = true := by
  cbv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem failedAcq_consolidated5050Loss_settled :
    failedAcqConsolidatedKey (failedAcqConsolidatedCase 50 50 70) none 0 0 [40, 40] = true := by
  cbv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem failedAcq_consolidated8020Gain_settled :
    failedAcqConsolidatedKey (failedAcqConsolidatedCase 80 20 90) (some 2) 2 2 [64, 16] = true := by
  cbv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem failedAcq_mixedConsideration_settled :
    failedAcqMixedKey failedAcqMixedConsiderationCase = true := by
  cbv

/-- Failed acquisitive C/D complete liquidations settle consolidated corporate groups
under Reg. §1.1502-34 and §337(c) across both 50%/50% groups (deferred intercompany
gain, §336(d)(3) disallowed loss, and `section332Parent = none`) and 80%/20% groups
(§337(a) tax-free direct 80% member vs. deferred gain on the 20% member), as well as
mixed consideration (`nonqualifiedPreferred`, `deductibleDebt`, and `otherBoot` /
`distributedAssets` / `acquirerLots`). -/
theorem failedAcquisitive_consolidated1502_34AndMixedConsideration_settled :
    failedAcqConsolidatedKey (failedAcqConsolidatedCase 50 50 90) none 10 10 [40, 40] = true ∧
    failedAcqConsolidatedKey (failedAcqConsolidatedCase 50 50 70) none 0 0 [40, 40] = true ∧
    failedAcqConsolidatedKey (failedAcqConsolidatedCase 80 20 90) (some 2) 2 2 [64, 16] = true ∧
    failedAcqMixedKey failedAcqMixedConsiderationCase = true :=
  ⟨failedAcq_consolidated5050Gain_settled, failedAcq_consolidated5050Loss_settled,
   failedAcq_consolidated8020Gain_settled, failedAcq_mixedConsideration_settled⟩

private def courtWarrantsReplacementSecDeemedCase : Exchange :=
  let debtor : Transferor := {
    id := 0,
    lots := [asset 0 50 20, asset 1 10 5],
    stockValue := 30,
    otherBoot := 20,
    distributedAssets := some [⟨22, 20, 20⟩],
    issuerPurchaseRights := some ⟨0, 10⟩,
    issuedClasses := [⟨0, 30, 30⟩] }
  let pay : CourtPayment := {
    claimId := 1,
    debtor := 0,
    creditor := 2,
    stockClass := 0,
    shares := 30,
    assets := [⟨0, 50, 20⟩],
    propertyLots := some [22],
    commonWarrantAssets := some [⟨1, 10, 5⟩],
    noteAssetSources := some [(22, 0)],
    claim := some ⟨70, 30, true, true, none, none⟩,
    replacementSecurity := some {
      lot := 22,
      oldStatedPrincipal := 10,
      newStatedPrincipal := 20,
      surrenderedFairValue := 70,
      deemedStockRecapitalization := some {
        noDeemedTransferToOtherParty := true,
        priorEligibleBlocks := some [⟨50, 0, 20, 20, 10⟩] } } }
  { date := 20250630,
    reorganizationPlan := true,
    parties := [debtor],
    holdings := [⟨2, 0, 50, 1⟩],
    bankruptcyStockForDebt := true,
    bankruptcyStockUsed := some 30,
    courtG := some {
      corporatePartiesAndContinuity := true,
      courtApprovedPlan := true,
      substantiallyAllAssets := true,
      distributesAllProperties := true },
    courtPayments := some [pay] }

private def courtG355AvoidanceSingleCase : Exchange :=
  let base := courtG355DebtBootDistCase 0
  { base with
    parties := match base.parties with
      | debtor :: rest => { debtor with
          lots := [asset 0 280 200],
          debt := 50,
          deductibleDebt := 0,
          expenseSchedule := none,
          avoidance := true } :: rest
      | [] => [] }

private def courtGEquityNqpAndWarrantsCase : Exchange :=
  let debtor : Transferor := {
    id := 0,
    lots := [asset 0 230 100, asset 1 20 10],
    stockValue := 200,
    nonqualifiedPreferred := 10,
    otherBoot := 0,
    issuerPurchaseRights := some ⟨0, 40⟩,
    issuedClasses := [⟨0, 200, 200⟩] }
  let pay : CourtPayment := {
    claimId := 1,
    debtor := 0,
    creditor := 2,
    stockClass := 0,
    shares := 20,
    assets := [⟨0, 20, 8⟩],
    commonWarrantAssets := some [⟨1, 20, 10⟩],
    claim := some ⟨45, 30, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0,
    acquirer := 9,
    stockClass := 0,
    statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{
      owner := 4,
      sharesReceived := 180,
      cash := 0,
      acquirerLots := [],
      targetProperty := [],
      nonqualifiedPreferred := some 10,
      acquirerWarrants := some 20,
      blocks := [⟨1, 210, 100, none⟩] }] }
  { date := 20250630,
    reorganizationPlan := true,
    parties := [debtor],
    holdings := [⟨2, 0, 20, 1⟩, ⟨4, 0, 180, 1⟩],
    bankruptcyStockForDebt := true,
    bankruptcyStockUsed := some 20,
    courtG := some {
      corporatePartiesAndContinuity := true,
      courtApprovedPlan := true,
      substantiallyAllAssets := true,
      distributesAllProperties := true,
      debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan }

private def court304Distributor355OverlapCase : Exchange :=
  let base := court304Case false 2
  let comp : Transferor := {
    id := 5, lots := [asset 5 30 12], stockValue := 30, issuedClasses := [⟨0, 30, 30⟩] }
  { base with
    parties := base.parties ++ [comp],
    holdings := [⟨0, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩, ⟨6, 0, 30, 1⟩],
    distributions := [⟨5, 6, 0, 30, none⟩],
    distributor355 := some 3,
    qualified355ControlTable := some [⟨0, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩, ⟨5, 0, 30, 1⟩] }

private def courtWarrantsReplacementSecDeemedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.otherTreatment _)) =>
    c.creditorRecognized == some 10 &&
    c.creditorStockBasis == some 18 &&
    c.creditorWarrantBasis == some 5 &&
    c.initialDeemedStockBasis == some ⟨15, 10, 5, 15, some 5⟩ &&
    match c.finalDeemedStockBasis with
    | some fin =>
      fin == ⟨false, 0, 0, 3, 18, 15, [⟨50, 0, 20, 20, 10, 2, 12⟩], 30, some 5⟩ &&
      fin.totalFinalStockBasis + fin.finalWarrantBasis.getD 0 + fin.finalReplacementSecurityBasis == 50 &&
      c.replacementSecurity.any (·.basis == some 15)
    | none => false
  | _ => false

private def courtG355SettledDebtKey (x : Exchange)
    (expectedGain : Nat) (expectedBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.targetExchangeGain == some expectedGain &&
    m.acquiredAssets == [⟨0, expectedBasis⟩] &&
    q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

private def courtGEquityNqpAndWarrantsKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m none)) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    c.creditorWarrantBasis == some 15 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 92⟩] &&
    match m.shareholders with
    | [sh] =>
      sh.owner == 4 && sh.nonqualifiedPreferred == some 10 &&
      sh.acquirerWarrants == some 20 && sh.recognized == some 10 &&
      sh.blocks == [⟨1, 110, 180, 10, 10, 100, some 20, some 90, some 10⟩]
    | _ => false
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Court-plan Wave 25 closures settle: creditor stock + common warrants + replacement
security under Reg. §1.358-2(a)(2)(iii)(A)(2) with exact basis conservation across
stock, warrants, and security; Type G + §355 single-lot §357(c)(1)(B)/(c)(2)(B) excess
debt and §357(b) `avoidance = true` (while preserving `partialBankruptcy` on 2-lot
inputs); direct Type G with equity `nonqualifiedPreferred` (§356(e)) and equity
`acquirerWarrants` alongside creditor warrants; and the `assessCourtAndStockPurchase`
`distributor355 == seller.id` overlap guard (`partialBankruptcy`). -/
theorem courtPlan_warrantsReplacementSecurityAndTypeGClosures_settled :
    courtWarrantsReplacementSecDeemedKey courtWarrantsReplacementSecDeemedCase = true ∧
    courtG355SettledDebtKey (courtG355DebtBootDistCase 210) 18 210 = true ∧
    courtPartialBankruptcyKey courtG355TwoLotExcessDebtCase = true ∧
    courtG355SettledDebtKey courtG355AvoidanceSingleCase 50 242 = true ∧
    courtPartialBankruptcyKey courtG355TargetAvoidanceCase = true ∧
    courtGEquityNqpAndWarrantsKey courtGEquityNqpAndWarrantsCase = true ∧
    courtPartialBankruptcyKey court304Distributor355OverlapCase = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

end Legal.USTax.Corporate.ReorgCourtWave25Tests
