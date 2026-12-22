import LegalProofs.USTax.Corporate.Formation
import LegalProofs.USTax.Corporate.FormationReporting

namespace Legal.USTax.Corporate.ReorgCourtTests

private def asset (i value basis : Nat) : Lot := ⟨i,.operating i,value,basis,true,20200101⟩
private def founder (i value basis : Nat) : Transferor :=
  { id := i, lots := [asset i value basis], stockValue := value }
private def stake304 (vote value : Nat) : Control304 := ⟨⟨vote,100⟩,⟨value,100⟩⟩
private def sale304Facts : RelatedAcquisition := {
  owner := 0, lot := 0, issuer := 4, acquirer := 5,
  issuerInAcquirer := stake304 0 0, sellersInIssuer := stake304 50 50, sellersInAcquirer := stake304 50 50,
  debts := [], acquiringAvailableEP := some 35000, issuingAvailableEP := some 15000,
  redemption := some ⟨⟨100,200⟩,⟨85,200⟩,⟨100,200⟩,⟨85,200⟩,true,false,some false,none,none⟩}

private def failedAcqMultiBlockCase : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 79, cash := 11, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨49, 100⟩, ⟨49, 100⟩⟩, votingStockFor368 := false }
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-1", liquidationReference := "liq-1", liquidationDate := 20250701,
    stockValueAtDistribution := 79, soleIndividualShareholder := some 2,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 49, 1⟩, ⟨8, 0, 51, 1⟩],
    debtTreatedAsSaleProceeds := true }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := 49, cash := 11, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 50, 20, none⟩, ⟨6, 40, 15, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 49, 1⟩, ⟨8, 0, 51, 1⟩], assetPlan := some plan }

private def failedAcqTwoHolderCase (stockDist cash2 : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 80, cash := 10, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨100, 201⟩, ⟨100, 201⟩⟩, votingStockFor368 := false }
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-2", liquidationReference := "liq-2", liquidationDate := 20250701,
    stockValueAtDistribution := stockDist, allIndividualShareholders := some true,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 100, 1⟩, ⟨8, 0, 101, 1⟩],
    debtTreatedAsSaleProceeds := true }
  let h2 : MergerShareholder := {
    owner := 2, sharesReceived := 80, cash := cash2, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, cash2 + stockDist * 80 / 100, 30, none⟩] }
  let h3 : MergerShareholder := {
    owner := 3, sharesReceived := 20, cash := 10 - cash2, acquirerLots := [], targetProperty := [],
    blocks := [⟨6, (10 - cash2) + stockDist * 20 / 100, 5, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h2, h3],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 80, 1⟩, ⟨3, 0, 20, 1⟩, ⟨8, 0, 101, 1⟩], assetPlan := some plan }

private def failedAcqMultiBlockKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.targetSaleRecognized == some 60 && p.targetDistributionRecognized == 0 &&
    p.shareholderRecognized == 55 && p.shareholderStockBasis == 79 &&
    p.shareholderPostings.length == 1 &&
    match p.shareholderPostings with
    | [h] => h.owner == 2 && h.blocks.length == 2 &&
      h.blocks.map (·.recognized) == [30, 25]
    | _ => false
  | _ => false

private def failedAcqTwoHolderKey (x : Exchange)
    (distGain : Int) (rec2 rec3 : Int) (basis2 basis3 : Nat) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.targetSaleRecognized == some 60 &&
    p.targetDistributionRecognized == distGain &&
    p.shareholderRecognized == rec2 + rec3 &&
    p.shareholderStockBasis == basis2 + basis3 &&
    match p.shareholderPostings with
    | [h2, h3] =>
      h2.owner == 2 && h2.recognized == rec2 && h2.stockBasis == basis2 &&
      h3.owner == 3 && h3.recognized == rec3 && h3.stockBasis == basis3
    | _ => false
  | _ => false

private def failedAcqNonProRataLossGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "reorganization"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Failed acquisitive C/D liquidations settle multi-block single-holder
distributions and pro-rata two-individual gain and loss distributions (taking
FMV basis under §334(a)), while non-pro-rata multi-holder losses preserve `reorganization`. -/
theorem failedAcquisitive_multiBlockAndMultiHolder_settled :
    failedAcqMultiBlockKey failedAcqMultiBlockCase = true ∧
    failedAcqTwoHolderKey (failedAcqTwoHolderCase 90 8) 10 50 15 72 18 = true ∧
    failedAcqTwoHolderKey (failedAcqTwoHolderCase 70 8) (-10) 34 11 56 14 = true ∧
    failedAcqNonProRataLossGapKey (failedAcqTwoHolderCase 70 0) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def failedAcq332SoleParentCase (stockDist : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 79, cash := 11, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨100, 201⟩, ⟨100, 201⟩⟩, votingStockFor368 := false }
  let parent : ParentLiquidation := ⟨2, 100, 100, 100, 100, true, true, true⟩
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-332-1", liquidationReference := "liq-332-1", liquidationDate := 20250701,
    stockValueAtDistribution := stockDist,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 100, 1⟩, ⟨8, 0, 101, 1⟩],
    debtTreatedAsSaleProceeds := true, parentLiquidation := some parent }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := 100, cash := 11, acquirerLots := [], targetProperty := [],
    blocks := [⟨1, 11 + stockDist, 35, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 100, 1⟩, ⟨8, 0, 101, 1⟩], assetPlan := some plan }

private def failedAcq332MinorityCase (stockDist : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 80, cash := 10, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨100, 201⟩, ⟨100, 201⟩⟩, votingStockFor368 := false }
  let parent : ParentLiquidation := ⟨2, 80, 100, 80, 100, true, true, true⟩
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-332-2", liquidationReference := "liq-332-2", liquidationDate := 20250701,
    stockValueAtDistribution := stockDist, allIndividualShareholders := some true,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 100, 1⟩, ⟨8, 0, 101, 1⟩],
    debtTreatedAsSaleProceeds := true, parentLiquidation := some parent }
  let hParent : MergerShareholder := {
    owner := 2, sharesReceived := 80, cash := 8, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 8 + stockDist * 80 / 100, 30, none⟩] }
  let hMinority : MergerShareholder := {
    owner := 3, sharesReceived := 20, cash := 2, acquirerLots := [], targetProperty := [],
    blocks := [⟨6, 2 + stockDist * 20 / 100, 5, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [hParent, hMinority],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 80, 1⟩, ⟨3, 0, 20, 1⟩, ⟨8, 0, 101, 1⟩], assetPlan := some plan }

private def failedAcq332SoleKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.section332Parent == some 2 && p.targetSaleRecognized == some 60 &&
    p.targetDistributionRecognized == 0 && p.shareholderRecognized == 0 &&
    p.shareholderStockBasis == 79
  | _ => false

private def failedAcq332MinorityKey (x : Exchange)
    (distGain : Int) (mRec : Int) (mBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.section332Parent == some 2 && p.targetSaleRecognized == some 60 &&
    p.targetDistributionRecognized == distGain &&
    p.shareholderRecognized == mRec && p.shareholderStockBasis == 64 + mBasis &&
    match p.shareholderPostings with
    | [hp, hm] =>
      hp.owner == 2 && hp.section332Parent && hp.recognized == 0 && hp.stockBasis == 64 &&
      hm.owner == 3 && !hm.section332Parent && hm.recognized == mRec && hm.stockBasis == mBasis
    | _ => false
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Qualifying §332 failed-acquisitive parent liquidations give zero corporate and
parent recognition with §334(b)(1) carryover basis, while 80/20 parent-and-minority
liquidations recognize minority gain (§336(a)), disallow minority loss (§336(d)(3)),
and assign FMV basis to the minority holder (§334(a)). -/
theorem failedAcquisitive_section332ParentAndMinority_settled :
    failedAcq332SoleKey (failedAcq332SoleParentCase 89) = true ∧
    failedAcq332SoleKey (failedAcq332SoleParentCase 69) = true ∧
    failedAcq332MinorityKey (failedAcq332MinorityCase 90) 2 15 18 = true ∧
    failedAcq332MinorityKey (failedAcq332MinorityCase 70) 0 11 14 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def mergerMultiBlock304Case (issuerId : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 10 100 40], stockValue := 100, issuedClasses := [⟨0, 50, 100⟩] }
  let seller : Transferor := {
    id := 0,
    lots := [⟨0, .security issuerId 0, 30, 5, true, 20200101⟩,
             ⟨1, .security issuerId 0, 20, 8, true, 20210101⟩],
    stockValue := 0, cash := 50 }
  let comp : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 30, issuedClasses := [⟨0, 20, 30⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 0, acquirer := 9, issuer := issuerId, lot := 0, additionalTargetLots := some [1],
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 50, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, seller, comp],
    holdings := [⟨2, 0, 50, 1⟩, ⟨3, 0, 10, 1⟩, ⟨5, 0, 10, 1⟩, ⟨6, 0, 10, 1⟩, ⟨8, 0, 20, 1⟩],
    relatedAcquisition := some acq,
    assetPlan := some plan,
    distributions := [⟨3, 5, 0, 10, none⟩],
    cashUnderwritings := [⟨6, 7, 99, 10, 0, 10, true, false, none⟩] }

private def mergerNote304Case : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 10 100 40], stockValue := 100, issuedClasses := [⟨0, 50, 100⟩] }
  let n0 : FinancedLot := ⟨0, 30, 0, 0, 0, 0, .eligible, [⟨20270630, 30, 0⟩], none⟩
  let seller : Transferor := {
    id := 0,
    lots := [⟨0, .security 4 0, 50, 10, true, 20200101⟩],
    stockValue := 0, cash := 20, otherBoot := 30,
    purchaseNote := some ⟨20270630, false, [n0], none⟩ }
  let comp : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 30, issuedClasses := [⟨0, 20, 30⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 0, acquirer := 9, issuer := 4, lot := 0, separateNotePrice := some 50,
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 50, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, seller, comp],
    holdings := [⟨2, 0, 50, 1⟩, ⟨3, 0, 10, 1⟩, ⟨5, 0, 10, 1⟩, ⟨6, 0, 10, 1⟩, ⟨8, 0, 20, 1⟩],
    relatedAcquisition := some acq,
    assetPlan := some plan,
    distributions := [⟨3, 5, 0, 10, none⟩],
    cashUnderwritings := [⟨6, 7, 99, 10, 0, 10, true, false, none⟩] }

private def mergerMultiBlock304Key (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.directReorganization m (some (.qualified [q3, q6])))) =>
    r.exchangeTreatment == some true && r.purchasedTargetLotIds == some [0, 1] &&
    m.reorganizationType == "A" && q3.owner == 3 && q3.aggregateStockBasis == 12 &&
    q6.owner == 6 && q6.aggregateStockBasis == 10
  | _ => false

private def mergerNote304Key (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.directReorganization m (some (.qualified [q3, q6])))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 40 &&
    r.redemptionNote.any (fun n => n.closingGain == 16 && n.years.map (·.gain) == [16, 24]) &&
    m.reorganizationType == "A" && q3.owner == 3 && q3.aggregateStockBasis == 12 &&
    q6.owner == 6 && q6.aggregateStockBasis == 10
  | _ => false

private def mergerOverlap304Key (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "reorganization"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Multi-block cash §304 (`additionalTargetLots`) and financed-note §304
(`separateNotePrice`) stock purchases compose cleanly with direct Type A mergers
and companion distributions/underwritings, while selling merger-target stock
preserves `reorganization`. -/
theorem mergerAndStockPurchase_multiBlockAndNote_settled :
    mergerMultiBlock304Key (mergerMultiBlock304Case 4) = true ∧
    mergerNote304Key mergerNote304Case = true ∧
    mergerOverlap304Key (mergerMultiBlock304Case 1) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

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

private def courtFounderUWCase (purchaser : Nat) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 80 40], stockValue := 80, issuedClasses := [⟨0, 80, 80⟩] }
  let founder : Transferor := {
    id := 1, lots := [asset 1 20 10], stockValue := 20, issuedClasses := [⟨0, 20, 20⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 10⟩], claim := some ⟨25, 15, false, true, none, none⟩ }
  { date := 20250630,
    parties := [debtor, founder],
    holdings := [⟨0, 0, 50, 1⟩, ⟨1, 0, 30, 1⟩, ⟨2, 0, 20, 1⟩] ++
      (if purchaser == 5 then [⟨5, 0, 10, 1⟩] else []),
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtPayments := some [pay],
    founderTransfers := [{ payer := 0, recipient := 1, shares := 10, purpose := .gift }],
    cashUnderwritings := [⟨purchaser, 7, 99, 10, 0, 10, true, false, none⟩] }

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

private def courtG355DebtBootDistKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.targetExchangeGain == some 0 &&
    m.acquiredAssets == [⟨0, 192⟩] &&
    m.shareholders.map (·.recognized) == [some 10] &&
    q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

private def courtPartialBankruptcyKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "partialBankruptcy"
  | _ => false

private def courtFounderUWKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some false) [c] (.qualified [q0, q1, q5])) =>
    c.assets.map (·.recognized) == [some 10] &&
    q0.owner == 0 && q0.aggregateStockBasis == 25 &&
    q1.owner == 1 && q1.aggregateStockBasis == 15 &&
    q5.owner == 5 && q5.aggregateStockBasis == 10
  | _ => false

private def court304OrdinaryKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.courtPlan (some false) [c] (.qualified [q0]))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 6 &&
    c.assets.map (·.recognized) == [some 12] && q0.owner == 0 && q0.aggregateStockBasis == 32
  | _ => false

private def court304TypeGKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.courtPlan (some true) [c] (.directReorganization m none))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 6 &&
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 32⟩]
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Type G + §355 bankruptcy reorganizations settle non-excess assumed debt with
expense schedules, §356(a) shareholder cash boot, and companion distributions (while
excess debt preserves `partialBankruptcy`); ordinary court plans compose with founder
gifts and disjoint cash underwritings; and disjoint §304 cash purchases compose with
ordinary and Type G court plans. -/
theorem courtPlan_g355DebtBootDist_founderUW_related304_settled :
    courtG355DebtBootDistKey (courtG355DebtBootDistCase 50) = true ∧
    courtPartialBankruptcyKey courtG355TwoLotExcessDebtCase = true ∧
    courtFounderUWKey (courtFounderUWCase 5) = true ∧
    courtPartialBankruptcyKey (courtFounderUWCase 1) = true ∧
    court304OrdinaryKey (court304Case false 2) = true ∧
    court304TypeGKey (court304Case true 2) = true ∧
    courtPartialBankruptcyKey (court304Case false 3) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def failedAcqInvalidKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "failedAcquisitiveLiquidation"
  | _ => false

private def failedAcqWorthlessStockNonProRataCase : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 200 40], stockValue := 100, cash := 100, debt := 0 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨100, 201⟩, ⟨100, 201⟩⟩, votingStockFor368 := false }
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-wl", liquidationReference := "liq-wl", liquidationDate := 20250701,
    stockValueAtDistribution := 0, allIndividualShareholders := some true,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 100, 1⟩, ⟨8, 0, 101, 1⟩],
    debtTreatedAsSaleProceeds := true }
  let h2 : MergerShareholder := {
    owner := 2, sharesReceived := 99, cash := 1, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 1, 30, none⟩] }
  let h3 : MergerShareholder := {
    owner := 3, sharesReceived := 1, cash := 99, acquirerLots := [], targetProperty := [],
    blocks := [⟨6, 99, 5, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h2, h3],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 99, 1⟩, ⟨3, 0, 1, 1⟩, ⟨8, 0, 101, 1⟩], assetPlan := some plan }

private def failedAcqBadParentCase (paymentForStock : Bool) (soleId : Option Nat) : Exchange :=
  let base := failedAcq332SoleParentCase 89
  { base with assetPlan := base.assetPlan.map fun plan =>
      { plan with failedAcquisitiveLiquidation := plan.failedAcquisitiveLiquidation.map fun liq =>
          { liq with
            parentLiquidation := liq.parentLiquidation.map fun p => { p with paymentForStock := paymentForStock }
            soleIndividualShareholder := soleId } } }

private def failedAcqSub80ParentCase : Exchange :=
  let base := failedAcq332MinorityCase 90
  let p : ParentLiquidation := ⟨2, 70, 100, 70, 100, true, true, true⟩
  let h2 : MergerShareholder := {
    owner := 2, sharesReceived := 70, cash := 7, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 70, 30, none⟩] }
  let h3 : MergerShareholder := {
    owner := 3, sharesReceived := 30, cash := 3, acquirerLots := [], targetProperty := [],
    blocks := [⟨6, 30, 5, none⟩] }
  { base with
    holdings := [⟨2, 0, 70, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, 101, 1⟩],
    assetPlan := base.assetPlan.map fun plan =>
      { plan with
        shareholders := [h2, h3]
        failedAcquisitiveLiquidation := plan.failedAcquisitiveLiquidation.map fun liq =>
          { liq with parentLiquidation := some p } } }

private def failedAcqParentProceedsMismatchCase : Exchange :=
  let base := failedAcq332MinorityCase 90
  let h2 : MergerShareholder := {
    owner := 2, sharesReceived := 80, cash := 9, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 81, 30, none⟩] }
  let h3 : MergerShareholder := {
    owner := 3, sharesReceived := 20, cash := 1, acquirerLots := [], targetProperty := [],
    blocks := [⟨6, 19, 5, none⟩] }
  { base with assetPlan := base.assetPlan.map fun plan => { plan with shareholders := [h2, h3] } }

private def courtG355OtherBootCase : Exchange :=
  let base := courtG355DebtBootDistCase 50
  { base with
    parties := match base.parties with
      | debtor :: rest => { debtor with
          otherBoot := 10, cash := 0,
          distributedAssets := some [⟨95, 10, 4⟩] } :: rest
      | [] => []
    assetPlan := base.assetPlan.map fun plan =>
      { plan with shareholders := plan.shareholders.map fun h =>
          { h with cash := 0, acquirerLots := [95] } } }

private def failedAcqSub80ParentNonProRataLossCase : Exchange :=
  let base := failedAcq332MinorityCase 50
  let p : ParentLiquidation := ⟨2, 70, 100, 70, 100, true, true, true⟩
  let h2 : MergerShareholder := {
    owner := 2, sharesReceived := 80, cash := 9, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 49, 30, none⟩] }
  let h3 : MergerShareholder := {
    owner := 3, sharesReceived := 20, cash := 11, acquirerLots := [], targetProperty := [],
    blocks := [⟨6, 21, 5, none⟩] }
  { base with
    parties := base.parties.map (fun t => { t with stockValue := 70, cash := 20 }),
    holdings := [⟨2, 0, 80, 1⟩, ⟨3, 0, 20, 1⟩, ⟨8, 0, 101, 1⟩],
    assetPlan := base.assetPlan.map fun plan =>
      { plan with
        shareholders := [h2, h3]
        failedAcquisitiveLiquidation := plan.failedAcquisitiveLiquidation.map fun liq =>
          { liq with parentLiquidation := some p } } }

private def distributedAssetTotalsInvalidKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "distributedAssetTotals"
  | _ => false

private def courtG355BootMismatchCase : Exchange :=
  let base := courtG355OtherBootCase
  { base with
    parties := match base.parties with
      | debtor :: rest => { debtor with distributedAssets := some [⟨95, 9, 4⟩] } :: rest
      | [] => [] }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem wave18_soundnessRegressions_settled :
    failedAcqNonProRataLossGapKey failedAcqWorthlessStockNonProRataCase = true ∧
    failedAcqInvalidKey (failedAcqBadParentCase false none) = true ∧
    failedAcqInvalidKey (failedAcqBadParentCase true (some 2)) = true ∧
    failedAcqInvalidKey failedAcqParentProceedsMismatchCase = true ∧
    failedAcqNonProRataLossGapKey failedAcqSub80ParentNonProRataLossCase = true ∧
    distributedAssetTotalsInvalidKey courtG355BootMismatchCase = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def failedAcqMultiLotCase (histories : Option (List LiquidatingLotHistoryEntry))
    (singleHistory : Option LiquidatingLotHistory := none) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 60 20, asset 1 40 70], stockValue := 79, cash := 11, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨49, 100⟩, ⟨49, 100⟩⟩, votingStockFor368 := false }
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-ml-1", liquidationReference := "liq-ml-1", liquidationDate := 20250701,
    stockValueAtDistribution := 79, soleIndividualShareholder := some 2,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 49, 1⟩, ⟨8, 0, 51, 1⟩],
    debtTreatedAsSaleProceeds := true,
    soldLotHistory := singleHistory, soldLotHistories := histories }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := 49, cash := 11, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 90, 35, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 49, 1⟩, ⟨8, 0, 51, 1⟩], assetPlan := some plan }

private def failedAcqMultiLotSettledKey (x : Exchange) (lossRec aggRec : Int) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.targetSaleRealized == 10 && p.targetSaleRecognized == some aggRec &&
    p.saleLossReview == none && p.acquirerCostBasis == 100 &&
    p.targetDistributionRecognized == 0 && p.shareholderRecognized == 55 &&
    p.lotPostings.length == 2 &&
    match p.lotPostings with
    | [l0, l1] =>
      l0.lot == 0 && l0.saleRealized == 40 && l0.saleRecognized == some 40 &&
      l0.saleLossReview == none && l0.acquirerCostBasis == 60 &&
      l1.lot == 1 && l1.saleRealized == (-30) && l1.saleRecognized == some lossRec &&
      l1.saleLossReview == none && l1.acquirerCostBasis == 40
    | _ => false
  | _ => false

private def failedAcqMultiLotMissingLossKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.targetSaleRealized == 10 && p.targetSaleRecognized == none &&
    p.saleLossReview.any (·.code == "liquidationSaleLossHistory") &&
    p.acquirerCostBasis == 100 && p.lotPostings.length == 2 &&
    match p.lotPostings with
    | [l0, l1] =>
      l0.lot == 0 && l0.saleRealized == 40 && l0.saleRecognized == some 40 &&
      l0.saleLossReview == none && l0.acquirerCostBasis == 60 &&
      l1.lot == 1 && l1.saleRealized == (-30) && l1.saleRecognized == none &&
      l1.saleLossReview.isSome && l1.acquirerCostBasis == 40
    | _ => false
  | _ => false

private def failedAcqMultiLotInvalidKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "failedAcquisitiveLiquidation"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Multi-lot failed acquisitive C/D liquidations settle per-lot gain and loss
histories via `soldLotHistories` (`.taxableCost` and §336(d)(2) `.contribution`),
keep gain-lot recognition and acquirer cost bases when a loss lot's history is
omitted, and reject singular `soldLotHistory` on multi-lot transfers. -/
theorem failedAcquisitive_multiLotGainAndLoss_settled :
    failedAcqMultiLotSettledKey (failedAcqMultiLotCase (some [
      ⟨1, { kind := .taxableCost, reference := "cost-1", acquisitionDate := 20200101 }⟩])) (-30) 10 = true ∧
    failedAcqMultiLotSettledKey (failedAcqMultiLotCase (some [
      ⟨1, { kind := .contribution, reference := "contrib-1", acquisitionDate := 20240101,
            acquisitionBasis := some 70, acquisitionValue := some 50,
            planAdopted := some 20250601, principalLossPurpose := some false }⟩])) (-10) 30 = true ∧
    failedAcqMultiLotMissingLossKey (failedAcqMultiLotCase none) = true ∧
    failedAcqMultiLotInvalidKey (failedAcqMultiLotCase none (some {
      kind := .taxableCost, reference := "cost-1", acquisitionDate := 20200101 })) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def mergerFounderTransferCase : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 50, 100⟩] }
  let comp2 : Transferor := {
    id := 2, lots := [asset 2 40 16], stockValue := 30, issuedClasses := [⟨0, 15, 30⟩] }
  let comp3 : Transferor := {
    id := 3, lots := [asset 3 20 8], stockValue := 30, issuedClasses := [⟨0, 15, 30⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 50, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, comp2, comp3],
    holdings := [⟨4, 0, 50, 1⟩, ⟨2, 0, 15, 1⟩, ⟨3, 0, 15, 1⟩, ⟨8, 0, 20, 1⟩],
    assetPlan := some plan,
    founderTransfers := [{ payer := 2, recipient := 3, shares := 5, purpose := .gift }] }

private def courtGFounderTransferCase : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 50 20], stockValue := 50, issuedClasses := [⟨0, 50, 50⟩] }
  let comp2 : Transferor := {
    id := 2, lots := [asset 2 20 8], stockValue := 15, issuedClasses := [⟨0, 15, 15⟩] }
  let comp3 : Transferor := {
    id := 3, lots := [asset 3 5 2], stockValue := 10, issuedClasses := [⟨0, 10, 10⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 5, stockClass := 0, shares := 10,
    assets := [⟨0, 10, 4⟩], claim := some ⟨15, 10, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 40, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 40, 15, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor, comp2, comp3],
    holdings := [⟨5, 0, 10, 1⟩, ⟨4, 0, 40, 1⟩, ⟨2, 0, 15, 1⟩, ⟨3, 0, 10, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 10,
    courtG := some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan,
    founderTransfers := [{ payer := 2, recipient := 3, shares := 5, purpose := .gift }] }

private def mergerFounderTransferKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m (some (.qualified [q2, q3]))) =>
    m.reorganizationType == "A" && m.acquiredAssets == [⟨0, 40⟩] &&
    q2.owner == 2 && q2.aggregateStockBasis == 12 && q2.outgoingFounderTransfers.length == 1 &&
    q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

private def courtGFounderTransferKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q2, q3])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 10 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 16⟩] &&
    q2.owner == 2 && q2.aggregateStockBasis == 6 && q2.outgoingFounderTransfers.length == 1 &&
    q3.owner == 3 && q3.aggregateStockBasis == 4
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct Type A mergers and direct Type G court reorganizations both compose
cleanly with disjoint companion `FounderShareTransfer` gifts without triggering
`mergerGap` or `courtPlanGap`. -/
theorem mergerAndCourtG_disjointFounderTransfers_settled :
    mergerFounderTransferKey mergerFounderTransferCase = true ∧
    courtGFounderTransferKey courtGFounderTransferCase = true := by
  constructor <;> cbv

private def courtMultiBlock304Case : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let seller : Transferor := {
    id := 3,
    lots := [⟨10, .security 4 0, 30, 5, true, 20200101⟩,
             ⟨11, .security 4 0, 20, 8, true, 20210101⟩],
    stockValue := 0, cash := 50 }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10, additionalTargetLots := some [11],
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨25, 15, false, true, none, none⟩ }
  { date := 20250630,
    parties := [debtor, seller],
    holdings := [⟨0, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtPayments := some [pay],
    relatedAcquisition := some acq }

private def courtNote304Case (typeG : Bool) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let n0 : FinancedLot := ⟨10, 30, 0, 0, 0, 0, .eligible, [⟨20270630, 30, 0⟩], none⟩
  let seller : Transferor := {
    id := 3,
    lots := [⟨10, .security 4 0, 50, 10, true, 20200101⟩],
    stockValue := 0, cash := 20, otherBoot := 30,
    purchaseNote := some ⟨20270630, false, [n0], none⟩ }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10, separateNotePrice := some 50,
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨25, 15, typeG, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 80, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 80, 30, none⟩] }] }
  { date := 20250630, reorganizationPlan := typeG,
    parties := [debtor, seller],
    holdings := if typeG then [⟨2, 0, 20, 1⟩, ⟨4, 0, 80, 1⟩] else [⟨0, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := if typeG then some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 } else none,
    courtPayments := some [pay],
    assetPlan := if typeG then some plan else none,
    relatedAcquisition := some acq }

private def courtMultiBlock304Key (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.courtPlan (some false) [c] (.qualified [q0]))) =>
    r.exchangeTreatment == some true && r.purchasedTargetLotIds == some [10, 11] &&
    c.assets.map (·.recognized) == [some 12] && q0.owner == 0 && q0.aggregateStockBasis == 32
  | _ => false

private def courtNote304OrdinaryKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.courtPlan (some false) [c] (.qualified [q0]))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 40 &&
    r.redemptionNote.any (fun n => n.closingGain == 16 && n.years.map (·.gain) == [16, 24]) &&
    c.assets.map (·.recognized) == [some 12] && q0.owner == 0 && q0.aggregateStockBasis == 32
  | _ => false

private def courtNote304TypeGKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.courtPlan (some true) [c] (.directReorganization m none))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 40 &&
    r.redemptionNote.any (fun n => n.closingGain == 16 && n.years.map (·.gain) == [16, 24]) &&
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 32⟩]
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Ordinary and direct Type G court plans compose cleanly with disjoint
multi-block cash §304 (`additionalTargetLots`) and financed-note §304
(`separateNotePrice`) stock purchases via `assessCourtAndStockPurchase`. -/
theorem courtPlan_multiBlockAndNote304_settled :
    courtMultiBlock304Key courtMultiBlock304Case = true ∧
    courtNote304OrdinaryKey (courtNote304Case false) = true ∧
    courtNote304TypeGKey (courtNote304Case true) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def courtOrdinary355UWCase : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨25, 15, false, true, none, none⟩ }
  { date := 20250630,
    parties := [debtor],
    holdings := [⟨0, 0, 50, 1⟩, ⟨2, 0, 20, 1⟩, ⟨5, 0, 10, 1⟩, ⟨8, 0, 30, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtPayments := some [pay],
    qualified355ControlTable := some [⟨0, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩, ⟨5, 0, 10, 1⟩],
    cashUnderwritings := [⟨5, 7, 99, 10, 0, 10, true, false, none⟩] }

private def courtG355UWCase : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 90 36], stockValue := 90, issuedClasses := [⟨0, 90, 90⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 10,
    assets := [⟨0, 10, 4⟩], claim := some ⟨15, 10, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    courtGCompanionGroup := some true,
    shareholders := [{ owner := 4, sharesReceived := 80, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 80, 30, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor],
    holdings := [⟨2, 0, 10, 1⟩, ⟨4, 0, 80, 1⟩, ⟨5, 0, 10, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 10,
    courtG := some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan,
    qualified355ControlTable := some [⟨0, 0, 80, 1⟩, ⟨2, 0, 10, 1⟩, ⟨5, 0, 10, 1⟩],
    cashUnderwritings := [⟨5, 7, 99, 10, 0, 10, true, false, none⟩] }

private def courtOrdinary355UWKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some false) [c] (.qualified [q0, q5])) =>
    c.assets.map (·.recognized) == [some 12] &&
    q0.owner == 0 && q0.aggregateStockBasis == 32 &&
    q5.owner == 5 && q5.aggregateStockBasis == 10
  | _ => false

private def courtG355UWKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q5])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 10 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 32⟩] &&
    q5.owner == 5 && q5.aggregateStockBasis == 10
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Both ordinary §355 court plans (with inferred `distributor355`) and direct
Type G + §355 court plans (with `moneySum ≤ 4 * opSum`) compose cleanly with
disjoint Reg. §1.351-1(a)(3) qualified cash underwritings (`agent := true`). -/
theorem courtPlan_ordinaryAndG355_withQualifiedUnderwriting_settled :
    courtOrdinary355UWKey courtOrdinary355UWCase = true ∧
    courtG355UWKey courtG355UWCase = true := by
  constructor <;> cbv

private def failedAcqAllCashSingleCase (substAll : Option Bool) (groupCtrl : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 0, cash := 90, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := substAll, completeDistribution := some true,
    targetGroupAfter := ⟨⟨groupCtrl, 100⟩, ⟨groupCtrl, 100⟩⟩, votingStockFor368 := false }
  let hs : List Holding :=
    if groupCtrl == 0 then [⟨8, 0, 100, 1⟩]
    else [⟨2, 0, groupCtrl, 1⟩, ⟨8, 0, 100 - groupCtrl, 1⟩]
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-ac-1", liquidationReference := "liq-ac-1", liquidationDate := 20250701,
    stockValueAtDistribution := 0, soleIndividualShareholder := some 2,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := hs,
    debtTreatedAsSaleProceeds := true }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := 0, cash := 90, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 90, 35, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := hs, assetPlan := some plan }

private def failedAcqAllCash332MultiLotCase : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 60 20, asset 1 40 70], stockValue := 0, cash := 90, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨49, 100⟩, ⟨49, 100⟩⟩, votingStockFor368 := false }
  let parent : ParentLiquidation := ⟨2, 80, 100, 80, 100, true, true, true⟩
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-ac-2", liquidationReference := "liq-ac-2", liquidationDate := 20250701,
    stockValueAtDistribution := 0, allIndividualShareholders := some true,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨2, 0, 49, 1⟩, ⟨8, 0, 51, 1⟩],
    debtTreatedAsSaleProceeds := true, parentLiquidation := some parent,
    soldLotHistories := some [⟨1, { kind := .taxableCost, reference := "cost-1", acquisitionDate := 20200101 }⟩] }
  let hParent : MergerShareholder := {
    owner := 2, sharesReceived := 0, cash := 72, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 72, 30, none⟩] }
  let hMinority : MergerShareholder := {
    owner := 3, sharesReceived := 0, cash := 18, acquirerLots := [], targetProperty := [],
    blocks := [⟨6, 18, 5, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [hParent, hMinority],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 49, 1⟩, ⟨8, 0, 51, 1⟩], assetPlan := some plan }

private def failedAcqAllCashSingleKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.targetSaleRecognized == some 60 && p.targetDistributionRecognized == 0 &&
    p.shareholderRecognized == 55 && p.shareholderStockBasis == 0 &&
    p.issuerSharesDistributed == 0 && p.issuerStockDistributed == 0 &&
    p.lotPostings.length == 1
  | _ => false

private def failedAcqAllCash332Key (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.section332Parent == some 2 && p.targetSaleRealized == 10 &&
    p.targetSaleRecognized == some 10 && p.targetDistributionRecognized == 0 &&
    p.shareholderRecognized == 13 && p.shareholderStockBasis == 0 &&
    p.lotPostings.length == 2
  | _ => false

private def failedAcqMeaninglessDKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "liquidationWithReorganization"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- All-cash and not-substantially-all (`substantiallyAll := some false`) failed
acquisitive C/D liquidations settle single-lot and multi-lot §332 parent-plus-minority
taxable asset sales and liquidations, while all-cash transfers meeting Type D
(`substantiallyAll := some true`, `targetGroupAfter.controls = true`) reject as
`liquidationWithReorganization`. -/
theorem failedAcquisitive_allCashAndNotSubstantiallyAll_settled :
    failedAcqAllCashSingleKey (failedAcqAllCashSingleCase (some false) 0) = true ∧
    failedAcqAllCashSingleKey (failedAcqAllCashSingleCase (some false) 50) = true ∧
    failedAcqAllCash332Key failedAcqAllCash332MultiLotCase = true ∧
    failedAcqMeaninglessDKey (failedAcqAllCashSingleCase (some true) 50) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def mergerDualRole304Case : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let n0 : FinancedLot := ⟨10, 10, 0, 0, 0, 0, .eligible, [⟨20270630, 10, 0⟩], none⟩
  let dual : Transferor := {
    id := 3,
    lots := [⟨10, .security 4 0, 20, 10, true, 20200101⟩, asset 11 30 12],
    stockValue := 30, cash := 10, otherBoot := 10,
    issuedClasses := [⟨0, 30, 30⟩],
    purchaseNote := some ⟨20270630, false, [n0, FinancedLot.unfinanced 11], none⟩ }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10, separateNotePrice := some 20,
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 100, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, dual],
    holdings := [⟨2, 0, 100, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩],
    relatedAcquisition := some acq,
    assetPlan := some plan }

private def courtDualRole304Case (typeG : Bool) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let dual : Transferor := {
    id := 3,
    lots := [⟨10, .security 4 0, 20, 8, true, 20200101⟩, asset 11 30 12],
    stockValue := 30, cash := 20,
    issuedClasses := [⟨0, 30, 30⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10, separateCashPrice := some 20,
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨25, 15, typeG, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 80, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 80, 30, none⟩] }] }
  { date := 20250630, reorganizationPlan := typeG,
    parties := [debtor, dual],
    holdings := if typeG then [⟨2, 0, 20, 1⟩, ⟨4, 0, 80, 1⟩, ⟨3, 0, 30, 1⟩]
      else [⟨0, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, 30, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := if typeG then some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 } else none,
    courtPayments := some [pay],
    assetPlan := if typeG then some plan else none,
    relatedAcquisition := some acq }

private def mergerDualRole304Key (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.directReorganization m (some (.qualified [q])))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 10 &&
    r.redemptionNote.any (fun n => n.closingGain == 5 && n.years.map (·.gain) == [5, 5]) &&
    m.reorganizationType == "A" && q.owner == 3 && q.aggregateStockBasis == 12
  | _ => false

private def courtDualRoleOrdKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.courtPlan (some false) [c] (.qualified [q0, q3]))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 12 &&
    c.assets.map (·.recognized) == [some 12] &&
    q0.owner == 0 && q0.aggregateStockBasis == 32 &&
    q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

private def courtDualRoleTypeGKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3]))))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 12 &&
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 32⟩] &&
    q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Dual-role §304 companions selling third-party stock via `separateNotePrice` or
`separateCashPrice` while contributing a separate operating lot settle cleanly across
direct Type A mergers, ordinary court plans, and direct Type G court plans via
`splitMergerRelatedStockSeller`. -/
theorem mergerAndCourt_dualRoleRelated304Companion_settled :
    mergerDualRole304Key mergerDualRole304Case = true ∧
    courtDualRoleOrdKey (courtDualRole304Case false) = true ∧
    courtDualRoleTypeGKey (courtDualRole304Case true) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def mergerCompanionRightsCase (outsiderShares rightsOwner : Nat) : Exchange :=
  let target : Transferor := {
    id := 1,
    lots := [asset 0 100 40],
    stockValue := if rightsOwner == 1 then 90 else 100,
    issuerPurchaseRights := if rightsOwner == 1 then some ⟨0, 10⟩ else none,
    issuedClasses := if rightsOwner == 1 then [⟨0, 60, 90⟩] else [⟨0, 60, 100⟩] }
  let comp : Transferor := {
    id := 3,
    lots := [asset 3 30 12],
    stockValue := 20,
    issuerPurchaseRights := if rightsOwner == 3 then some ⟨5, 5⟩ else none,
    issuedClasses := [⟨0, 20, 20⟩] }
  let holder : Transferor := {
    id := 2,
    lots := [asset 2 20 8],
    stockValue := 10,
    issuerPurchaseRights := if rightsOwner == 2 then some ⟨0, 10⟩ else none,
    issuedClasses := [⟨0, 10, 10⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 60, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := if rightsOwner == 2 then [target, holder] else [target, comp],
    holdings := if rightsOwner == 2 then [⟨2, 0, 70, 1⟩, ⟨8, 0, outsiderShares, 1⟩]
      else [⟨2, 0, 60, 1⟩, ⟨3, 0, 20, 1⟩, ⟨8, 0, outsiderShares, 1⟩],
    assetPlan := some plan }

private def mergerCompanionRightsQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m (some (.qualified [q]))) =>
    m.reorganizationType == "A" && q.owner == 3 &&
    q.lots.map (·.recognized) == [10] && q.aggregateStockBasis == 12 &&
    q.corporateBootGain == some 0
  | _ => false

private def mergerCompanionRightsTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m (some (.taxable _ [t]))) =>
    m.reorganizationType == "A" && t.owner == 3 &&
    t.assetResults == [(3, 18, 30)] && t.stockCost == 20 &&
    t.bootPropertyBasis == some 10 && t.corporateBootRealized == some 0
  | _ => false

private def mergerRightsGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "reorganization"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct Type A mergers settle disjoint companion `issuerPurchaseRights` as
§351(b) boot at 80% control (`qualified`) and §1001 at 79% control (`taxable`),
while target or merger-shareholder purchase rights preserve `reorganization`. -/
theorem directMerger_disjointCompanionIssuerPurchaseRights_settled :
    mergerCompanionRightsQualKey (mergerCompanionRightsCase 20 3) = true ∧
    mergerCompanionRightsTaxKey (mergerCompanionRightsCase 21 3) = true ∧
    mergerRightsGapKey (mergerCompanionRightsCase 20 1) = true ∧
    mergerRightsGapKey (mergerCompanionRightsCase 20 2) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def mergerCompanion355SingleCase (distId : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 50, 100⟩] }
  let comp : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 30, issuedClasses := [⟨0, 30, 30⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 50, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, comp],
    holdings := [⟨2, 0, 50, 1⟩, ⟨5, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩],
    assetPlan := some plan,
    distributor355 := some distId,
    qualified355ControlTable := some [⟨1, 0, 50, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩] }

private def mergerCompanion355MixedCase : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 50, 100⟩] }
  let comp3 : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 30, issuedClasses := [⟨0, 30, 30⟩] }
  let comp4 : Transferor := {
    id := 4, lots := [asset 4 20 8], stockValue := 20, issuedClasses := [⟨0, 20, 20⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 50, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, comp3, comp4],
    holdings := [⟨2, 0, 50, 1⟩, ⟨5, 0, 30, 1⟩, ⟨4, 0, 20, 1⟩, ⟨8, 0, 20, 1⟩],
    assetPlan := some plan,
    distributor355 := some 3,
    qualified355ControlTable := some [⟨1, 0, 50, 1⟩, ⟨3, 0, 30, 1⟩, ⟨4, 0, 20, 1⟩, ⟨8, 0, 20, 1⟩],
    ordinary355ControlTable := some [⟨1, 0, 50, 1⟩, ⟨5, 0, 30, 1⟩, ⟨4, 0, 20, 1⟩, ⟨8, 0, 20, 1⟩] }

private def merger355QualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m (some (.qualified [q3]))) =>
    m.reorganizationType == "A" && q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

private def merger355MixedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m (some (.mixed [q3] [t4]))) =>
    m.reorganizationType == "A" &&
    q3.owner == 3 && q3.aggregateStockBasis == 12 &&
    t4.owner == 4 && t4.assetResults == [(4, 12, 20)] && t4.stockCost == 20
  | _ => false

private def merger355GapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "reorganization"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct Type A mergers compose cleanly with disjoint corporate companion
§351(c)(2)/§355 distributions for both single-companion `.qualified` and
two-companion `.mixed` (distributor vs. non-distributor) outcomes, while
`distributor355 == m.target` preserves `reorganization`. -/
theorem directMerger_disjointCompanionSection355_settled :
    merger355QualKey (mergerCompanion355SingleCase 3) = true ∧
    merger355MixedKey mergerCompanion355MixedCase = true ∧
    merger355GapKey (mergerCompanion355SingleCase 1) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def invalidOrdinaryKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "invalidOrdinaryTable"
  | _ => false

private def merger355BogusTableCase (q : List Holding) (ord : Option (List Holding) := none) : Exchange :=
  let base := mergerCompanion355SingleCase 3
  { base with qualified355ControlTable := some q, ordinary355ControlTable := ord }

private def dualRoleLoss304Case (elect : Bool) : Exchange :=
  let base := mergerDualRole304Case
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let dual : Transferor := {
    id := 3,
    lots := [⟨10, .security 4 0, 10, 25, true, 20200101⟩, asset 11 30 12],
    stockValue := 30, cash := 10, reduceStock := !elect,
    issuedClasses := [⟨0, 30, 30⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10, separateCashPrice := some 10,
    reduceDeemedStock := some elect,
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some false, none, none⟩ }
  { base with parties := [target, dual], relatedAcquisition := some acq }

private def dualRoleLossBasisKey (x : Exchange) (expected : Nat) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.directReorganization _ (some (.qualified _)))) =>
    r.acquiredLotBasis == some expected
  | _ => false

private def dualRoleOverlapExpenseCase : Exchange :=
  let base := dualRoleLoss304Case false
  let oblig : AssumedExpense := {
    id := 901, price := 10, expense := 10, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := false,
    allocation := .relativeValues, obligations := [oblig] }
  { base with
    holdings := [⟨2, 0, 100, 1⟩, ⟨3, 0, 20, 1⟩, ⟨8, 0, 20, 1⟩]
    parties := base.parties.map fun p =>
      if p.id == 3 then
        { p with stockValue := 20, deductibleDebt := 10, issuedClasses := [⟨0, 20, 20⟩],
                 expenseSchedule := some sched }
      else p }

private def failedAcqRelatedLossCase (basisVal : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 basisVal], stockValue := 0, cash := 90, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some false, completeDistribution := some true,
    targetGroupAfter := ⟨⟨51, 100⟩, ⟨51, 100⟩⟩, votingStockFor368 := false }
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-rel", liquidationReference := "liq-rel", liquidationDate := 20250701,
    stockValueAtDistribution := 0, soleIndividualShareholder := some 2,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨2, 0, 51, 1⟩, ⟨8, 0, 49, 1⟩],
    debtTreatedAsSaleProceeds := true,
    soldLotHistory := some { kind := .taxableCost, reference := "cost-rel", acquisitionDate := 20200101 } }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := 0, cash := 90, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 90, 35, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 51, 1⟩, ⟨8, 0, 49, 1⟩], assetPlan := some plan }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem wave20_soundnessRegressions_settled :
    invalidOrdinaryKey (merger355BogusTableCase [⟨1, 0, 20, 1⟩, ⟨3, 0, 60, 1⟩, ⟨8, 0, 20, 1⟩]) = true ∧
    invalidOrdinaryKey (merger355BogusTableCase [⟨1, 0, 50, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩]
      (some [⟨1, 0, 50, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩])) = true ∧
    dualRoleLossBasisKey (dualRoleLoss304Case true) 25 = true ∧
    dualRoleLossBasisKey (dualRoleLoss304Case false) 10 = true ∧
    mergerRightsGapKey dualRoleOverlapExpenseCase = true ∧
    mergerRightsGapKey (failedAcqRelatedLossCase 140) = true ∧
    failedAcqAllCashSingleKey (failedAcqRelatedLossCase 40) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def courtTypeGBootRightsCase (outsiderShares rightsOwner : Nat)
    (withDistAsset : Bool) (outsidePlanOpt : Option (List (Date × Bool))) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let comp : Transferor := {
    id := 3, lots := [asset 3 40 16], stockValue := 30,
    otherBoot := if withDistAsset then 10 else 0,
    issuerPurchaseRights := if rightsOwner == 3 then some ⟨5, 5⟩ else none,
    distributedAssets := if withDistAsset then some [⟨31, 10, 4⟩] else none,
    issuedClasses := [⟨0, 30, 30⟩] }
  let credComp : Transferor := {
    id := 2, lots := [asset 2 20 8], stockValue := 10,
    otherBoot := if rightsOwner == 20 then 10 else 0,
    issuerPurchaseRights := if rightsOwner == 2 then some ⟨5, 5⟩ else none,
    issuedClasses := [⟨0, 10, 10⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 10,
    assets := [⟨0, 10, 4⟩], claim := some ⟨15, 10, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 90, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 90, 35, none⟩] }],
    companionBootOutsidePlan := outsidePlanOpt }
  { date := 20250630, reorganizationPlan := true,
    parties := if rightsOwner == 2 || rightsOwner == 20 then [debtor, credComp] else [debtor, comp],
    holdings := if rightsOwner == 2 || rightsOwner == 20
      then [⟨2, 0, 20, 1⟩, ⟨4, 0, 90, 1⟩, ⟨8, 0, outsiderShares, 1⟩]
      else [⟨2, 0, 10, 1⟩, ⟨4, 0, 90, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, outsiderShares, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 10,
    courtG := some { corporatePartiesAndContinuity := true, courtApprovedPlan := true,
                     substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan }

private def courtTypeGBootRightsQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 10 &&
    m.reorganizationType == "G" && q.owner == 3 &&
    q.lots.map (·.recognized) == [10] && q.aggregateStockBasis == 16 &&
    q.corporateBootGain == some 0 && q.corporateBootGainReview.isNone
  | _ => false

private def courtTypeGBootRightsTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.taxable _ [t])))) =>
    c.creditorRecognized == some 0 && m.reorganizationType == "G" &&
    t.owner == 3 && t.assetResults == [(3, 24, 40)] && t.stockCost == 30 &&
    t.bootPropertyBasis == some 10 && t.corporateBootRealized == some 0
  | _ => false

private def courtTypeGBootDistSettledKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [_] (.directReorganization m (some (.qualified [q])))) =>
    m.reorganizationType == "G" && q.owner == 3 &&
    q.lots.map (·.recognized) == [10] && q.aggregateStockBasis == 16 &&
    q.corporateBootGain == some 6 && q.corporateBootGainReview.isNone
  | _ => false

private def courtTypeGBootDistReviewKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [_] (.directReorganization m (some (.qualified [q])))) =>
    m.reorganizationType == "G" && q.owner == 3 &&
    q.lots.map (·.recognized) == [10] && q.aggregateStockBasis == 16 &&
    q.corporateBootGain.isNone &&
    q.corporateBootGainReview.any (·.code == "mergerCompanionBootRegime")
  | _ => false

private def courtTypeGCreditorRightsGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "reorganization"
  | _ => false

private def courtTypeGCreditorBootGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "partialBankruptcy"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct Type G court plans settle disjoint companion `issuerPurchaseRights` as
§351(b) boot at 80% control (`qualified`) and §1001 at <80% (`taxable`), settle
disjoint companion tangible boot when `companionBootOutsidePlan` flags outside-plan
§351(f)/§311(b) treatment while leaving `mergerCompanionBootRegime` review when omitted,
and reject non-debtor creditor boot/rights companions. -/
theorem courtTypeG_disjointCompanionBootAndRights_settled :
    courtTypeGBootRightsQualKey (courtTypeGBootRightsCase 20 3 false none) = true ∧
    courtTypeGBootRightsTaxKey (courtTypeGBootRightsCase 21 3 false none) = true ∧
    courtTypeGBootDistSettledKey (courtTypeGBootRightsCase 20 0 true (some [(3, true)])) = true ∧
    courtTypeGBootDistReviewKey (courtTypeGBootRightsCase 20 0 true none) = true ∧
    courtTypeGCreditorRightsGapKey (courtTypeGBootRightsCase 20 2 false none) = true ∧
    courtTypeGCreditorBootGapKey (courtTypeGBootRightsCase 20 20 false none) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def courtTypeG355SingleCase (distId : Nat) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let comp : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 30, issuedClasses := [⟨0, 30, 30⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 10,
    assets := [⟨0, 10, 4⟩], claim := some ⟨15, 10, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 90, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 90, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor, comp],
    holdings := [⟨2, 0, 10, 1⟩, ⟨4, 0, 90, 1⟩, ⟨6, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 10,
    courtG := some { corporatePartiesAndContinuity := true, courtApprovedPlan := true,
                     substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan,
    distributor355 := some distId,
    qualified355ControlTable := some [⟨0, 0, 90, 1⟩, ⟨2, 0, 10, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩] }

private def courtTypeG355MixedCase : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let comp3 : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 30, issuedClasses := [⟨0, 30, 30⟩] }
  let comp5 : Transferor := {
    id := 5, lots := [asset 5 20 8], stockValue := 20, issuedClasses := [⟨0, 20, 20⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 10,
    assets := [⟨0, 10, 4⟩], claim := some ⟨15, 10, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 90, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 90, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor, comp3, comp5],
    holdings := [⟨2, 0, 10, 1⟩, ⟨4, 0, 90, 1⟩, ⟨6, 0, 30, 1⟩, ⟨5, 0, 20, 1⟩, ⟨8, 0, 20, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 10,
    courtG := some { corporatePartiesAndContinuity := true, courtApprovedPlan := true,
                     substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan,
    distributor355 := some 3,
    qualified355ControlTable := some [⟨0, 0, 90, 1⟩, ⟨2, 0, 10, 1⟩, ⟨3, 0, 30, 1⟩, ⟨5, 0, 20, 1⟩, ⟨8, 0, 20, 1⟩],
    ordinary355ControlTable := some [⟨0, 0, 90, 1⟩, ⟨2, 0, 10, 1⟩, ⟨6, 0, 30, 1⟩, ⟨5, 0, 20, 1⟩, ⟨8, 0, 20, 1⟩] }

private def courtTypeG355QualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3])))) =>
    c.creditorRecognized == some 0 && m.reorganizationType == "G" &&
    q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

private def courtTypeG355MixedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.mixed [q3] [t5])))) =>
    c.creditorRecognized == some 0 && m.reorganizationType == "G" &&
    q3.owner == 3 && q3.aggregateStockBasis == 12 &&
    t5.owner == 5 && t5.assetResults == [(5, 12, 20)] && t5.stockCost == 20
  | _ => false

private def courtTypeG355GapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "partialBankruptcy"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct Type G court plans compose cleanly with disjoint corporate companion
§351(c)(2)/§355 distributions for both single-companion `.qualified` and
two-companion `.mixed` (distributor vs. non-distributor) outcomes, while setting
`distributor355` to a creditor or merger shareholder throws `partialBankruptcy`. -/
theorem courtTypeG_disjointCompanionSection355_settled :
    courtTypeG355QualKey (courtTypeG355SingleCase 3) = true ∧
    courtTypeG355MixedKey courtTypeG355MixedCase = true ∧
    courtTypeG355GapKey (courtTypeG355SingleCase 2) = true ∧
    courtTypeG355GapKey (courtTypeG355SingleCase 4) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def courtTypeGFounderUWCase (recipientId purchaserId : Nat) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let comp3 : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 25, issuedClasses := [⟨0, 25, 25⟩] }
  let comp5 : Transferor := {
    id := 5, lots := [asset 5 20 8], stockValue := 25, issuedClasses := [⟨0, 25, 25⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨25, 15, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 80, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 80, 30, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor, comp3, comp5],
    holdings := [⟨2, 0, 20, 1⟩, ⟨4, 0, 80, 1⟩, ⟨3, 0, 25, 1⟩, ⟨5, 0, 25, 1⟩, ⟨purchaserId, 0, 20, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := some { corporatePartiesAndContinuity := true, courtApprovedPlan := true,
                     substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan,
    founderTransfers := [{ payer := 3, recipient := recipientId, shares := 5, purpose := .gift }],
    cashUnderwritings := [{ purchaser := purchaserId, underwriter := 7, cashLot := 60, cash := 20,
                            stockClass := 0, shares := 20, agent := true, transitory := false }] }

private def courtTypeGFounderUWKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3, q5, q6])))) =>
    c.creditorRecognized == some 0 && m.reorganizationType == "G" &&
    q3.owner == 3 && q3.aggregateStockBasis == 10 &&
    q3.outgoingFounderTransfers.map (·.grossGift) == [5] &&
    q5.owner == 5 && q5.aggregateStockBasis == 10 &&
    q6.owner == 6 && q6.aggregateStockBasis == 20
  | _ => false

private def courtTypeGFounderUWGapKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == "partialBankruptcy"
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct Type G court plans compose cleanly with disjoint companion
`founderTransfers` alongside disjoint Reg. §1.351-1(a)(3) qualified
`cashUnderwritings`, while overlapping a `founderTransfers` participant with the
underwriter's `purchaser` or a merger shareholder throws `partialBankruptcy`. -/
theorem courtTypeG_founderTransfersWithQualifiedUnderwriting_settled :
    courtTypeGFounderUWKey (courtTypeGFounderUWCase 5 6) = true ∧
    courtTypeGFounderUWGapKey (courtTypeGFounderUWCase 6 6) = true ∧
    courtTypeGFounderUWGapKey (courtTypeGFounderUWCase 4 6) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def mergerMultiBlockDual304Case : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let dual : Transferor := {
    id := 3,
    lots := [⟨10, .security 4 0, 18, 7, true, 20200101⟩,
             ⟨11, .security 4 0, 12, 5, true, 20210101⟩,
             asset 12 30 12],
    stockValue := 30, cash := 30,
    issuedClasses := [⟨0, 30, 30⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10,
    additionalTargetLots := some [11], separateCashPrice := some 30,
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 100, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, dual],
    holdings := [⟨2, 0, 100, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩],
    relatedAcquisition := some acq,
    assetPlan := some plan }

private def courtMultiBlockDual304Case (typeG : Bool) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let dual : Transferor := {
    id := 3,
    lots := [⟨10, .security 4 0, 18, 7, true, 20200101⟩,
             ⟨11, .security 4 0, 12, 5, true, 20210101⟩,
             asset 12 30 12],
    stockValue := 30, cash := 30,
    issuedClasses := [⟨0, 30, 30⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10,
    additionalTargetLots := some [11], separateCashPrice := some 30,
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨25, 15, typeG, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 80, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 80, 30, none⟩] }] }
  { date := 20250630, reorganizationPlan := typeG,
    parties := [debtor, dual],
    holdings := if typeG then [⟨2, 0, 20, 1⟩, ⟨4, 0, 80, 1⟩, ⟨3, 0, 30, 1⟩]
      else [⟨0, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, 30, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := if typeG then some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 } else none,
    courtPayments := some [pay],
    assetPlan := if typeG then some plan else none,
    relatedAcquisition := some acq }

private def mergerMultiBlockDual304Key (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.directReorganization m (some (.qualified [q])))) =>
    r.purchasedTargetLotIds == some [10, 11] && r.exchangeTreatment == some true &&
    r.sellerRealizedGain == some 18 &&
    m.reorganizationType == "A" && q.owner == 3 &&
    q.lots.map (fun l => (l.lot, l.stockBasis)) == [(12, 12)] && q.aggregateStockBasis == 12
  | _ => false

private def courtMultiBlockDual304OrdKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.courtPlan (some false) [c] (.qualified [q0, q3]))) =>
    r.purchasedTargetLotIds == some [10, 11] && r.exchangeTreatment == some true &&
    r.sellerRealizedGain == some 18 &&
    c.creditorRecognized == some 5 && c.creditorStockBasis == some 20 &&
    c.assets.map (·.recognized) == [some 12] &&
    q0.owner == 0 && q0.aggregateStockBasis == 32 &&
    q3.owner == 3 && q3.lots.map (fun l => (l.lot, l.stockBasis)) == [(12, 12)] &&
    q3.aggregateStockBasis == 12
  | _ => false

private def courtMultiBlockDual304TypeGKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3]))))) =>
    r.purchasedTargetLotIds == some [10, 11] && r.exchangeTreatment == some true &&
    r.sellerRealizedGain == some 18 &&
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 32⟩] &&
    q3.owner == 3 && q3.lots.map (fun l => (l.lot, l.stockBasis)) == [(12, 12)] &&
    q3.aggregateStockBasis == 12
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Multi-block (`additionalTargetLots := some [11]`, `separateCashPrice := some 30`)
dual-role §304 companions selling two target stock blocks while contributing a
residual operating lot settle cleanly across direct Type A mergers, ordinary
court plans, and direct Type G court plans. -/
theorem mergerAndCourt_multiBlockDualRole304Companion_settled :
    mergerMultiBlockDual304Key mergerMultiBlockDual304Case = true ∧
    courtMultiBlockDual304OrdKey (courtMultiBlockDual304Case false) = true ∧
    courtMultiBlockDual304TypeGKey (courtMultiBlockDual304Case true) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def courtTypeG355BogusCreditorTableCase : Exchange :=
  let base := courtTypeG355SingleCase 3
  { base with qualified355ControlTable := some [⟨0, 0, 80, 1⟩, ⟨3, 0, 70, 1⟩] }

private def mergerMultiBlockDualLoss304Case (elect : Bool) : Exchange :=
  let base := mergerMultiBlockDual304Case
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let dual : Transferor := {
    id := 3,
    lots := [⟨10, .security 4 0, 20, 30, true, 20200101⟩,
             ⟨11, .security 4 0, 10, 15, true, 20210101⟩,
             asset 20 30 12],
    stockValue := 30, cash := 30, reduceStock := !elect,
    issuedClasses := [⟨0, 30, 30⟩] }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10,
    additionalTargetLots := some [11], separateCashPrice := some 30,
    reduceDeemedStock := some elect,
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some false, none, none⟩ }
  { base with parties := [target, dual], relatedAcquisition := some acq }

private def mergerMultiBlockDualOverlapExpenseCase : Exchange :=
  let base := mergerMultiBlockDualLoss304Case false
  let oblig : AssumedExpense := {
    id := 902, price := 10, expense := 10, previouslyDeducted := 0,
    sellerPrice := .closing, sellerMethod := .cash (some true),
    buyerMethod := .cashPayment, payment := .dated 20250630,
    expresslyAssumed := true, businessExpense := true }
  let sched : ExpenseSchedule := {
    throughDate := 20251231, tradeOrBusiness := false, avoidanceDetermination := false,
    allocation := .relativeValues, obligations := [oblig] }
  { base with
    holdings := [⟨2, 0, 100, 1⟩, ⟨3, 0, 20, 1⟩, ⟨8, 0, 20, 1⟩]
    parties := base.parties.map fun p =>
      if p.id == 3 then
        { p with stockValue := 20, deductibleDebt := 10, issuedClasses := [⟨0, 20, 20⟩],
                 expenseSchedule := some sched }
      else p }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem wave21_soundnessRegressions_settled :
    invalidOrdinaryKey courtTypeG355BogusCreditorTableCase = true ∧
    dualRoleLossBasisKey (mergerMultiBlockDualLoss304Case true) 45 = true ∧
    dualRoleLossBasisKey (mergerMultiBlockDualLoss304Case false) 30 = true ∧
    mergerRightsGapKey mergerMultiBlockDualOverlapExpenseCase = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def courtG355OtherBootTargetPropCase : Exchange :=
  let base := courtG355OtherBootCase
  { base with
    assetPlan := base.assetPlan.map fun plan =>
      { plan with shareholders := plan.shareholders.map fun h =>
          { h with
            targetProperty := [⟨96, 4, 1⟩]
            blocks := [⟨1, 214, 100, none⟩] } } }

private def courtG355OtherBootTargetPropTwoBlockCase : Exchange :=
  let base := courtG355OtherBootTargetPropCase
  { base with
    assetPlan := base.assetPlan.map fun plan =>
      { plan with shareholders := plan.shareholders.map fun h =>
          { h with blocks := [⟨1, 204, 100, some 4⟩, ⟨2, 10, 15, some 10⟩] } } }

private def courtG355OtherBootTargetPropKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.targetExchangeGain == some 0 &&
    m.targetDistributionGain == 3 && m.acquiredAssets == [⟨0, 192⟩] &&
    (match m.shareholders with
    | [h] =>
      h.owner == 4 && h.recognized == some 14 &&
      h.blocks.map (fun b => (b.block, b.recognized, b.replacementBasis)) == [(1, 14, 100)] &&
      h.pendingBlocks.isEmpty &&
      h.property.map (fun p => (p.lot, p.sourceCorporation, p.shareholderBasis, p.acquirerRealized, p.targetDistributionGain)) ==
        [(95, 9, 10, 6, 0), (96, 0, 4, 0, 3)]
    | _ => false) &&
    q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

private def courtG355OtherBootTargetPropTwoBlockKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.targetExchangeGain == some 0 &&
    m.targetDistributionGain == 3 && m.acquiredAssets == [⟨0, 192⟩] &&
    (match m.shareholders with
    | [h] =>
      h.owner == 4 && h.recognized == some 4 &&
      h.blocks.map (fun b => (b.block, b.recognized, b.replacementBasis)) == [(1, 4, 100)] &&
      h.pendingBlocks.map (fun pb => (pb.block, pb.recognized356)) == [(2, some 0)] &&
      h.property.map (fun p => (p.lot, p.sourceCorporation, p.shareholderBasis, p.acquirerRealized, p.targetDistributionGain)) ==
        [(95, 9, 10, 6, 0), (96, 0, 4, 0, 3)]
    | _ => false) &&
    q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Type G + §355 bankruptcy reorganizations settle debtor `otherBoot > 0`
(`distributedAssets` passed to shareholders via `acquirerLots`) alongside
appreciated `targetProperty`, verifying `targetDistributionGain`, §356
recognition (`recognized` / `recognized356`), `replacementBasis`,
`shareholderBasis`, and carryover `acquiredAssets`. -/
theorem courtG355_debtorOtherBootAndTargetProperty_settled :
    courtG355OtherBootTargetPropKey courtG355OtherBootTargetPropCase = true ∧
    courtG355OtherBootTargetPropTwoBlockKey courtG355OtherBootTargetPropTwoBlockCase = true := by
  constructor <;> cbv

private def failedAcqSub80ParentDistCase (stockDist : Nat) : Exchange :=
  let base := failedAcq332MinorityCase stockDist
  let p : ParentLiquidation := ⟨2, 70, 100, 70, 100, true, true, true⟩
  let h2 : MergerShareholder := {
    owner := 2, sharesReceived := 70, cash := 7, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 7 + stockDist * 70 / 100, 30, none⟩] }
  let h3 : MergerShareholder := {
    owner := 3, sharesReceived := 30, cash := 3, acquirerLots := [], targetProperty := [],
    blocks := [⟨6, 3 + stockDist * 30 / 100, 5, none⟩] }
  { base with
    holdings := [⟨2, 0, 70, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, 101, 1⟩],
    assetPlan := base.assetPlan.map fun plan =>
      { plan with
        shareholders := [h2, h3]
        failedAcquisitiveLiquidation := plan.failedAcquisitiveLiquidation.map fun liq =>
          { liq with parentLiquidation := some p } } }

private def failedAcqDiscontinuousParentCase (stockDist : Nat) : Exchange :=
  let base := failedAcq332SoleParentCase stockDist
  { base with assetPlan := base.assetPlan.map fun plan =>
      { plan with failedAcquisitiveLiquidation := plan.failedAcquisitiveLiquidation.map fun liq =>
          { liq with parentLiquidation := liq.parentLiquidation.map fun p =>
              { p with continuousFromPlan := false } } } }

private def failedAcqMultiClassAcquirerCase : Exchange :=
  let base := failedAcq332MinorityCase 90
  { base with
    holdings := [⟨2, 0, 80, 1⟩, ⟨3, 0, 20, 1⟩, ⟨8, 0, 101, 1⟩, ⟨8, 1, 50, 0⟩]
    assetPlan := base.assetPlan.map fun plan =>
      { plan with failedAcquisitiveLiquidation := plan.failedAcquisitiveLiquidation.map fun liq =>
          { liq with ownershipAfterSale := [⟨1, 0, 100, 1⟩, ⟨8, 0, 101, 1⟩, ⟨8, 1, 50, 0⟩] } } }

private def failedAcqNon332ParentMinorityKey (x : Exchange)
    (distGain : Int) (pRec mRec : Int) (pBasis mBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.section332Parent.isNone && p.targetSaleRecognized == some 60 &&
    p.targetDistributionRecognized == distGain &&
    p.shareholderRecognized == pRec + mRec &&
    p.shareholderStockBasis == pBasis + mBasis &&
    match p.shareholderPostings with
    | [hp, hm] =>
      hp.owner == 2 && !hp.section332Parent && hp.recognized == pRec && hp.stockBasis == pBasis &&
      hm.owner == 3 && !hm.section332Parent && hm.recognized == mRec && hm.stockBasis == mBasis
    | _ => false
  | _ => false

private def failedAcqNon332SoleParentKey (x : Exchange)
    (distGain sRec : Int) (sBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.section332Parent.isNone && p.targetSaleRecognized == some 60 &&
    p.targetDistributionRecognized == distGain &&
    p.shareholderRecognized == sRec && p.shareholderStockBasis == sBasis &&
    match p.shareholderPostings with
    | [hp] => hp.owner == 2 && !hp.section332Parent && hp.recognized == sRec && hp.stockBasis == sBasis
    | _ => false
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Failed acquisitive C/D liquidations settle non-§332 corporate parents—both
70%/30% parent-and-minority liquidations at gain and pro-rata loss and 100%
parents with `continuousFromPlan = false` (`section332Parent.isNone`)—as well as
multi-class Acquirer cap tables carrying nonvoting shares held by outsiders. -/
theorem failedAcquisitive_sub80ParentAndMultiClassAcquirer_settled :
    failedAcqNon332ParentMinorityKey failedAcqSub80ParentCase 10 40 25 63 27 = true ∧
    failedAcqNon332ParentMinorityKey (failedAcqSub80ParentDistCase 70) (-10) 26 19 49 21 = true ∧
    failedAcqNon332SoleParentKey (failedAcqDiscontinuousParentCase 89) 10 65 89 = true ∧
    failedAcqNon332SoleParentKey (failedAcqDiscontinuousParentCase 69) (-10) 45 69 = true ∧
    failedAcq332MinorityKey failedAcqMultiClassAcquirerCase 2 15 18 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def reverseTriangularCase (companionShares : Nat)
    (tAfter acq : List Holding) (subProp : Option Bool := some true) : Exchange :=
  let companion : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 20, 100⟩] }
  let merger : ReverseTriangularMerger := {
    target := 11, mergedSubsidiary := 12, parent := 13, date := 20250530,
    targetGrossAssetValue := 140,
    targetLots := [⟨10, .operating 10, 140, 100, true, 20200101⟩],
    targetHoldingsAfter := tAfter,
    targetSharesAcquiredForVotingStock := acq,
    parentSharesIssued := 20, parentVotesPerShare := 1, parentStockValue := 112, bootValue := some 28,
    domesticParties := some true, statutorySuccession := some true,
    substantiallyAllTargetProperties := some true,
    substantiallyAllSubsidiaryProperties := subProp,
    independentlyNegotiated := some true }
  { date := 20250630, parties := [companion],
    holdings := [⟨0, 0, companionShares, 1⟩, ⟨9, 0, 100 - companionShares, 1⟩],
    reverseTriangularMerger := some merger }

private def reverseTriangularQualKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.reverseTriangular 11 12 13 [10] none (.qualified [q]) none) =>
    q.owner == 0 && q.lots.map (·.recognized) == [0] && q.aggregateStockBasis == 40
  | _ => false

private def reverseTriangularTaxKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.reverseTriangular 11 12 13 [10] none (.taxable _ [t]) none) =>
    t.owner == 0 && t.assetResults == [(0, 60, 100)] && t.stockCost == 100
  | _ => false

private def reverseTriangularIssueKey (x : Exchange) (expectedCode : String) : Bool :=
  match assessFormation x with
  | .ok (.reverseTriangular 11 12 13 [10] (some issue) (.qualified [q]) none) =>
    issue.code == expectedCode && q.owner == 0 && q.aggregateStockBasis == 40
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic reverse triangular mergers under §368(a)(1)(A), (a)(2)(E) settle
80%-voting-stock acquisitions alongside 20% minority/boot with independent §351
companions at 80% (`qualified`) and 79% (`taxable`), flag creeping 25%-old /
75%-acquired acquisitions as `reverseTriangularRouteUnavailable`, and report
missing `substantiallyAllSubsidiaryProperties` as `reverseTriangularRequirements`. -/
theorem reverseTriangularMerger_controlForVotingStockAndCompanion_settled :
    reverseTriangularQualKey
      (reverseTriangularCase 80 [⟨13, 0, 80, 1⟩, ⟨14, 0, 20, 1⟩] [⟨13, 0, 80, 1⟩]) = true ∧
    reverseTriangularTaxKey
      (reverseTriangularCase 79 [⟨13, 0, 80, 1⟩, ⟨14, 0, 20, 1⟩] [⟨13, 0, 80, 1⟩]) = true ∧
    reverseTriangularIssueKey
      (reverseTriangularCase 80 [⟨13, 0, 100, 1⟩] [⟨13, 0, 75, 1⟩])
      "reverseTriangularRouteUnavailable" = true ∧
    reverseTriangularIssueKey
      (reverseTriangularCase 80 [⟨13, 0, 80, 1⟩, ⟨14, 0, 20, 1⟩] [⟨13, 0, 80, 1⟩] none)
      "reverseTriangularRequirements" = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

private def mergerFounderDistBootCase : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let comp3 : Transferor := {
    id := 3, lots := [asset 3 40 20], stockValue := 20, otherBoot := 10,
    issuerPurchaseRights := some ⟨0, 5⟩,
    distributedAssets := some [⟨31, 10, 4⟩],
    issuedClasses := [⟨0, 20, 20⟩] }
  let comp4 : Transferor := {
    id := 4, lots := [asset 4 20 8], stockValue := 25, issuedClasses := [⟨0, 25, 25⟩] }
  let comp5 : Transferor := {
    id := 5, lots := [asset 5 15 6], stockValue := 15, issuedClasses := [⟨0, 15, 15⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 100, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }],
    companionBootOutsidePlan := some [(3, true)] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, comp3, comp4, comp5],
    holdings := [⟨2, 0, 100, 1⟩, ⟨3, 0, 20, 1⟩, ⟨4, 0, 25, 1⟩, ⟨5, 0, 15, 1⟩, ⟨6, 0, 5, 1⟩],
    assetPlan := some plan,
    founderTransfers := [{ payer := 3, recipient := 4, shares := 5, purpose := .gift }],
    distributions := [⟨5, 6, 0, 5, none⟩] }

private def courtTypeGFounderDistUWCase : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let comp3 : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 25, issuedClasses := [⟨0, 25, 25⟩] }
  let comp5 : Transferor := {
    id := 5, lots := [asset 5 20 8], stockValue := 25, issuedClasses := [⟨0, 25, 25⟩] }
  let comp7 : Transferor := {
    id := 7, lots := [asset 7 15 6], stockValue := 15, issuedClasses := [⟨0, 15, 15⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨25, 15, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 4, sharesReceived := 80, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 80, 30, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor, comp3, comp5, comp7],
    holdings := [⟨2, 0, 20, 1⟩, ⟨4, 0, 80, 1⟩, ⟨3, 0, 25, 1⟩, ⟨5, 0, 25, 1⟩,
                 ⟨7, 0, 15, 1⟩, ⟨8, 0, 5, 1⟩, ⟨6, 0, 20, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := some { corporatePartiesAndContinuity := true, courtApprovedPlan := true,
                     substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan,
    founderTransfers := [{ payer := 3, recipient := 5, shares := 5, purpose := .gift }],
    distributions := [⟨7, 8, 0, 5, none⟩],
    cashUnderwritings := [{ purchaser := 6, underwriter := 10, cashLot := 60, cash := 20,
                            stockClass := 0, shares := 20, agent := true, transitory := false }] }

private def mergerMultiBlockNote304Case : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 100, 100⟩] }
  let n12 : FinancedLot := ⟨12, 10, 0, 0, 0, 0, .eligible, [⟨20270630, 10, 0⟩], none⟩
  let dual : Transferor := {
    id := 3,
    lots := [⟨10, .security 4 0, 18, 7, true, 20200101⟩,
             ⟨11, .security 4 0, 12, 5, true, 20210101⟩,
             asset 12 30 12],
    stockValue := 20, cash := 30, otherBoot := 10,
    issuedClasses := [⟨0, 20, 20⟩],
    purchaseNote := some ⟨20270630, true,
      [FinancedLot.unfinanced 10, FinancedLot.unfinanced 11, n12], none⟩ }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 3, acquirer := 9, issuer := 4, lot := 10,
    additionalTargetLots := some [11], separateCashPrice := some 30,
    sellersInIssuer := stake304 50 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨50, 100⟩, ⟨60, 100⟩, ⟨50, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 100, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, dual],
    holdings := [⟨2, 0, 100, 1⟩, ⟨3, 0, 20, 1⟩],
    relatedAcquisition := some acq,
    assetPlan := some plan }

private def mergerFounderDistBootKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m (some (.qualified [q3, q4, q5]))) =>
    m.reorganizationType == "A" &&
    q3.owner == 3 && q3.lots.map (·.recognized) == [15] && q3.aggregateStockBasis == 16 &&
    q3.corporateBootGain == some 6 && q3.outgoingFounderTransfers.map (·.grossGift) == [5] &&
    q4.owner == 4 && q4.aggregateStockBasis == 12 &&
    q5.owner == 5 && q5.aggregateStockBasis == 6
  | _ => false

private def courtTypeGFounderDistUWKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3, q5, q7, q6])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 32⟩] &&
    q3.owner == 3 && q3.aggregateStockBasis == 10 &&
    q3.outgoingFounderTransfers.map (·.grossGift) == [5] &&
    q5.owner == 5 && q5.aggregateStockBasis == 10 &&
    q7.owner == 7 && q7.aggregateStockBasis == 6 &&
    q6.owner == 6 && q6.aggregateStockBasis == 20
  | _ => false

private def mergerMultiBlockNote304Key (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.directReorganization m (some (.qualified [q])))) =>
    r.purchasedTargetLotIds == some [10, 11] && r.exchangeTreatment == some true &&
    r.sellerRealizedGain == some 18 &&
    m.reorganizationType == "A" && q.owner == 3 && q.aggregateStockBasis == 12 &&
    q.lots.map (fun l => (l.lot, l.recognized, l.corporateBasis, l.stockBasis)) == [(12, 0, 12, 12)] &&
    q.installment.any (fun n => n.lot == 12 && n.closingGain == 0 && n.issueNoteBasis == 0 &&
      n.years.map (·.gain) == [0, 10])
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct Type A mergers compose cleanly with disjoint `founderTransfers`,
disjoint `distributions`, and companion `issuerPurchaseRights` with `tangibleBoot > 0`;
Type G court plans compose cleanly with disjoint `founderTransfers`, disjoint
`distributions`, and `cashUnderwritings`; and multi-block §304 cash sales
(`additionalTargetLots`) compose cleanly with a residual §453 `purchaseNote`. -/
theorem disjointCompanions_founderDistBootAndMultiBlockNote304_settled :
    mergerFounderDistBootKey mergerFounderDistBootCase = true ∧
    courtTypeGFounderDistUWKey courtTypeGFounderDistUWCase = true ∧
    mergerMultiBlockNote304Key mergerMultiBlockNote304Case = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

private def mergerOtherBootMismatchCase : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 90, otherBoot := 10,
    distributedAssets := some [⟨95, 9, 4⟩], issuedClasses := [⟨0, 90, 90⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 90, cash := 0, acquirerLots := [95],
                       targetProperty := [], blocks := [⟨20, 99, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target], holdings := [⟨2, 0, 90, 1⟩], assetPlan := some plan }

private def courtPropertyTraceOverflowCase : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 90, otherBoot := 5,
    distributedAssets := some [⟨95, 5, 3⟩],
    issuedClasses := [⟨0, 90, 90⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 10,
    assets := [⟨0, 15, 8⟩], propertyLots := some [999],
    claim := some ⟨25, 15, true, true, none, none⟩ }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor], holdings := [⟨0, 0, 80, 1⟩, ⟨2, 0, 10, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 10,
    courtPayments := some [pay] }

private def courtG355TargetRightsCase : Exchange :=
  let base := courtG355DebtBootDistCase 50
  { base with
    parties := match base.parties with
      | debtor :: rest => { debtor with
          lots := [asset 0 305 200]
          issuerPurchaseRights := some ⟨0, 5⟩ } :: rest
      | [] => [] }

private def courtG355TargetEarnoutCase : Exchange :=
  let base := courtG355DebtBootDistCase 0
  let e : Earnout := {
    lot := 0, rightValue := some 5, qualifyingDebt := 0, sellingCosts := 0, recapture := 0,
    terms := .maximum 10, years := [⟨2026, 5, 0, none⟩], ended := false }
  { base with
    parties := match base.parties with
      | debtor :: rest => { debtor with
          lots := [asset 0 235 200]
          deductibleDebt := 0
          expenseSchedule := none
          otherBoot := 5
          earnouts := some [e] } :: rest
      | [] => [] }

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

private def mergerOverlapFounderDistCase : Exchange :=
  let base := mergerFounderDistBootCase
  { base with founderTransfers := [{ payer := 3, recipient := 5, shares := 5, purpose := .gift }] }

private def courtOverlapFounderDistCase : Exchange :=
  let base := courtTypeGFounderDistUWCase
  { base with founderTransfers := [{ payer := 3, recipient := 7, shares := 5, purpose := .gift }] }

private def mergerMultiBlockSoldLotNoteCase : Exchange :=
  let base := mergerMultiBlockNote304Case
  let n11 : FinancedLot := ⟨11, 5, 0, 0, 0, 0, .eligible, [⟨20270630, 5, 0⟩], none⟩
  let n12 : FinancedLot := ⟨12, 5, 0, 0, 0, 0, .eligible, [⟨20270630, 5, 0⟩], none⟩
  { base with
    parties := base.parties.map fun p =>
      if p.id == 3 then
        { p with purchaseNote := some ⟨20270630, true, [FinancedLot.unfinanced 10, n11, n12], none⟩ }
      else p }

private def errorCodeKey (x : Exchange) (expectedCode : String) : Bool :=
  match assessFormation x with
  | .error issue => issue.code == expectedCode
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Wave 22 soundness regressions: `otherBoot != distributedAssets.sum` returns
`mergerDistribution`; creditor `propertyValue + gWarrants > p.otherBoot` returns
`courtPropertyTrace`; Type G + §355 target `issuerPurchaseRights` / `earnouts` /
`avoidance` preserve gap reviews (`reorganization`, `contingentInstallment`,
`partialBankruptcy`); reverse triangular 79%-acquired nonvoting stock returns
`reverseTriangularRouteUnavailable`; overlapping `founderTransfers` and
`distributions` return `reorganization` / `partialBankruptcy`; and a multi-block
§304 sale whose `purchaseNote` covers a sold lot returns `reorganization`. -/
theorem wave22_soundnessRegressions_settled :
    errorCodeKey mergerOtherBootMismatchCase "distributedAssetTotals" = true ∧
    errorCodeKey courtPropertyTraceOverflowCase "courtPropertyTrace" = true ∧
    errorCodeKey courtG355TargetRightsCase "reorganization" = true ∧
    errorCodeKey courtG355TargetEarnoutCase "contingentInstallment" = true ∧
    errorCodeKey courtG355TargetAvoidanceCase "partialBankruptcy" = true ∧
    reverseTriangularIssueKey
      (reverseTriangularCase 80
        [⟨13, 0, 80, 1⟩, ⟨14, 0, 20, 1⟩, ⟨13, 1, 80, 0⟩, ⟨14, 1, 20, 0⟩]
        [⟨13, 0, 80, 1⟩, ⟨13, 1, 79, 0⟩])
      "reverseTriangularRouteUnavailable" = true ∧
    errorCodeKey mergerOverlapFounderDistCase "reorganization" = true ∧
    errorCodeKey courtOverlapFounderDistCase "partialBankruptcy" = true ∧
    errorCodeKey mergerMultiBlockSoldLotNoteCase "reorganization" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

-- ============================================================================
-- Wave 23: Type B, Direct A/C/D NQP & §357(b), Failed Acquisitive §336(d)(1)/§1504(a)(4), Court Plan Closures
-- ============================================================================

private def typeBStandaloneMultiBlockCase : Exchange :=
  let b : TypeBReorganization := {
    target := 11, acquirer := 12, date := 20250530,
    targetHoldingsBefore := [⟨1, 0, 100, 1⟩],
    targetHoldingsAfter := [⟨12, 0, 100, 1⟩],
    shareholders := [{
      owner := 1, acquirerSharesReceived := 100, acquirerStockClass := 0,
      blocks := [
        ⟨10, 0, 60, 1, 60, 25, 20200101, true⟩,
        ⟨11, 0, 40, 1, 40, 55, 20220202, false⟩
      ] }],
    acquirerSharesIssued := 100, acquirerVotesPerShare := 1, acquirerStockValue := 100,
    domesticParties := some true, solelyVotingPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeBReorganization := some b }

private def typeBCreepingCase : Exchange :=
  let b : TypeBReorganization := {
    target := 11, acquirer := 12, date := 20250530,
    targetHoldingsBefore := [⟨12, 0, 30, 1⟩, ⟨1, 0, 50, 1⟩, ⟨2, 0, 20, 1⟩],
    targetHoldingsAfter := [⟨12, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩],
    shareholders := [{
      owner := 1, acquirerSharesReceived := 50, acquirerStockClass := 0,
      blocks := [⟨10, 0, 50, 1, 50, 20, 20210101, true⟩] }],
    acquirerSharesIssued := 50, acquirerVotesPerShare := 1, acquirerStockValue := 50,
    domesticParties := some true, solelyVotingPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeBReorganization := some b }

private def typeBWithCompanionCase (indep : Option Bool := some true) : Exchange :=
  let companion : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 80, 100⟩] }
  let b : TypeBReorganization := {
    target := 11, acquirer := 12, date := 20250530,
    targetHoldingsBefore := [⟨1, 0, 100, 1⟩],
    targetHoldingsAfter := [⟨12, 0, 100, 1⟩],
    shareholders := [{
      owner := 1, acquirerSharesReceived := 100, acquirerStockClass := 0,
      blocks := [⟨10, 0, 100, 1, 100, 35, 20210101, true⟩] }],
    acquirerSharesIssued := 100, acquirerVotesPerShare := 1, acquirerStockValue := 100,
    domesticParties := some true, solelyVotingPlanRequirements := some true,
    independentlyNegotiated := indep }
  { date := 20250630, parties := [companion],
    holdings := [⟨0, 0, 80, 1⟩, ⟨9, 0, 20, 1⟩],
    typeBReorganization := some b }

private def typeBBootCase : Exchange :=
  let b : TypeBReorganization := {
    target := 11, acquirer := 12, date := 20250530,
    targetHoldingsBefore := [⟨1, 0, 100, 1⟩],
    targetHoldingsAfter := [⟨12, 0, 100, 1⟩],
    shareholders := [{
      owner := 1, acquirerSharesReceived := 100, acquirerStockClass := 0,
      blocks := [⟨10, 0, 100, 1, 100, 35, 20210101, true⟩] }],
    acquirerSharesIssued := 100, acquirerVotesPerShare := 1, acquirerStockValue := 90,
    bootValue := some 10,
    domesticParties := some true, solelyVotingPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeBReorganization := some b }

private def typeBSub80VotingCase : Exchange :=
  let b : TypeBReorganization := {
    target := 11, acquirer := 12, date := 20250530,
    targetHoldingsBefore := [⟨1, 0, 79, 1⟩, ⟨2, 0, 21, 1⟩],
    targetHoldingsAfter := [⟨12, 0, 79, 1⟩, ⟨2, 0, 21, 1⟩],
    shareholders := [{
      owner := 1, acquirerSharesReceived := 79, acquirerStockClass := 0,
      blocks := [⟨10, 0, 79, 1, 79, 30, 20210101, true⟩] }],
    acquirerSharesIssued := 79, acquirerVotesPerShare := 1, acquirerStockValue := 79,
    domesticParties := some true, solelyVotingPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeBReorganization := some b }

private def typeBSub80NonvotingCase : Exchange :=
  let b : TypeBReorganization := {
    target := 11, acquirer := 12, date := 20250530,
    targetHoldingsBefore := [⟨1, 0, 100, 1⟩, ⟨1, 1, 79, 0⟩, ⟨2, 1, 21, 0⟩],
    targetHoldingsAfter := [⟨12, 0, 100, 1⟩, ⟨12, 1, 79, 0⟩, ⟨2, 1, 21, 0⟩],
    shareholders := [{
      owner := 1, acquirerSharesReceived := 100, acquirerStockClass := 0,
      blocks := [
        ⟨10, 0, 100, 1, 60, 25, 20210101, true⟩,
        ⟨11, 1, 79, 0, 40, 15, 20210101, true⟩
      ] }],
    acquirerSharesIssued := 100, acquirerVotesPerShare := 1, acquirerStockValue := 100,
    domesticParties := some true, solelyVotingPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeBReorganization := some b }

private def typeBMissingDomesticCase : Exchange :=
  { typeBStandaloneMultiBlockCase with
    typeBReorganization := typeBStandaloneMultiBlockCase.typeBReorganization.map fun b =>
      { b with domesticParties := none } }

private def typeBBrokenRegisterCase : Exchange :=
  { typeBStandaloneMultiBlockCase with
    typeBReorganization := typeBStandaloneMultiBlockCase.typeBReorganization.map fun b =>
      { b with targetHoldingsAfter := [⟨12, 0, 99, 1⟩, ⟨2, 0, 1, 1⟩] } }

private def typeBStandaloneMultiBlockKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeBReorganization 11 12 (some p) none none) =>
    p.date == 20250530 && p.bootValue == 0 && p.acquiredTargetBasis == 80 &&
    p.acquirerControlVotesOwned == 100 && p.acquirerControlVotesTotal == 100 &&
    match p.targetHolders with
    | [h] =>
      h.owner == 1 && h.recognized == 0 && h.aggregateStockBasis == 80 &&
      h.blockPostings == [
        ⟨10, 35, 0, 60, 25, 25, 20200101, 20200101⟩,
        ⟨11, -15, 0, 40, 55, 55, 20250530, 20220202⟩
      ]
    | _ => false
  | _ => false

private def typeBCreepingKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeBReorganization 11 12 (some p) none none) =>
    p.acquiredTargetBasis == 20 &&
    p.acquirerControlVotesOwned == 80 && p.acquirerControlVotesTotal == 100 &&
    p.targetHolders.map (fun h => (h.owner, h.recognized, h.aggregateStockBasis)) == [(1, 0, 20)]
  | _ => false

private def typeBCompanionKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeBReorganization 11 12 (some p) none (some (.qualified [q]))) =>
    p.date == 20250530 && p.acquiredTargetBasis == 35 &&
    p.acquirerControlVotesOwned == 100 && p.acquirerControlVotesTotal == 100 &&
    q.owner == 0 && q.lots.map (·.recognized) == [0] && q.aggregateStockBasis == 40
  | _ => false

private def typeBIssueKey (x : Exchange) (expectedCode : String) : Bool :=
  match assessFormation x with
  | .ok (.typeBReorganization 11 12 none (some issue) none) => issue.code == expectedCode
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic Type B stock-for-stock reorganizations under §368(a)(1)(B) settle
standalone multi-block gain/loss and tackable/non-tackable §1223(1)/(2) exchanges,
creeping 30% + 50% control acquisitions, and earlier Type B closings paired with
independent later §351 companions, while flagging boot or sub-80% control as
`typeBRouteUnavailable`, missing domestic findings as `typeBRequirements`,
missing integration findings as `typeBExchangeIntegration`, and unconserved
registers as `typeBTrace`. -/
theorem typeBReorganization_standaloneCreepingCompanionAndBounds_settled :
    typeBStandaloneMultiBlockKey typeBStandaloneMultiBlockCase = true ∧
    typeBCreepingKey typeBCreepingCase = true ∧
    typeBCompanionKey (typeBWithCompanionCase (some true)) = true ∧
    typeBIssueKey typeBBootCase "typeBRouteUnavailable" = true ∧
    typeBIssueKey typeBSub80VotingCase "typeBRouteUnavailable" = true ∧
    typeBIssueKey typeBSub80NonvotingCase "typeBRouteUnavailable" = true ∧
    typeBIssueKey typeBMissingDomesticCase "typeBRequirements" = true ∧
    errorCodeKey (typeBWithCompanionCase none) "typeBExchangeIntegration" = true ∧
    errorCodeKey typeBBrokenRegisterCase "typeBTrace" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def mergerTypeANqpCase : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 130 50], stockValue := 70, cash := 10,
    nonqualifiedPreferred := 50, issuedClasses := [⟨0, 70, 70⟩] }
  let hMixed : MergerShareholder := {
    owner := 2, sharesReceived := 70, cash := 10, acquirerLots := [], targetProperty := [],
    nonqualifiedPreferred := some 20, blocks := [⟨20, 100, 35, none⟩] }
  let hNqpOnly : MergerShareholder := {
    owner := 3, sharesReceived := 0, cash := 0, acquirerLots := [], targetProperty := [],
    nonqualifiedPreferred := some 30, blocks := [⟨21, 30, 12, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true, shareholders := [hMixed, hNqpOnly] }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 70, 1⟩], assetPlan := some plan }

private def mergerCDNqpCase (isD : Bool) (stockVal : Nat) : Exchange :=
  let nqp := 100 - stockVal
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := stockVal,
    nonqualifiedPreferred := nqp, issuedClasses := [⟨0, stockVal, stockVal⟩] }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := if isD then ⟨⟨80, 100⟩, ⟨80, 100⟩⟩ else ⟨⟨49, 100⟩, ⟨49, 100⟩⟩,
    votingStockFor368 := !isD }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := stockVal, cash := 0, acquirerLots := [], targetProperty := [],
    nonqualifiedPreferred := some nqp, blocks := [⟨20, 100, 35, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h], acquisitiveTransfer := some acq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := if isD then [⟨2, 0, stockVal, 1⟩, ⟨8, 0, nqp, 1⟩]
      else [⟨2, 0, stockVal, 1⟩, ⟨8, 0, 200 - stockVal, 1⟩],
    assetPlan := some plan }

private def mergerAvoidanceACase (lots : List Lot) (stockVal debtAmt dedDebtAmt : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := lots, stockValue := stockVal, debt := debtAmt,
    deductibleDebt := dedDebtAmt, avoidance := true, issuedClasses := [⟨0, stockVal, stockVal⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := stockVal, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, stockVal, 20, none⟩] }] }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, stockVal, 1⟩], assetPlan := some plan }

private def mergerAvoidanceCDCase (isD divisive : Bool)
    (stockVal debtAmt dedDebtAmt : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 30], stockValue := stockVal, debt := debtAmt,
    deductibleDebt := dedDebtAmt, avoidance := true, issuedClasses := [⟨0, stockVal, stockVal⟩] }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := if isD then ⟨⟨100, 100⟩, ⟨100, 100⟩⟩ else ⟨⟨49, 100⟩, ⟨49, 100⟩⟩,
    votingStockFor368 := !isD }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := stockVal, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, stockVal, 20, none⟩] }],
    acquisitiveTransfer := some acq,
    targetDivisiveDistribution := if divisive then some ⟨1, 9, 20250701, "div-d-avoid", true⟩ else none,
    targetPreDistributionHoldings := if divisive then some [⟨1, 0, stockVal, 1⟩] else none }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := if isD && divisive then [⟨2, 0, stockVal, 1⟩]
      else [⟨2, 0, stockVal, 1⟩, ⟨8, 0, 200 - stockVal, 1⟩],
    assetPlan := some plan }

private def mergerTypeANqpKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m none) =>
    m.reorganizationType == "A" && m.targetExchangeGain == some 0 &&
    m.acquiredAssets == [⟨0, 50⟩] &&
    match m.shareholders with
    | [p2, p3] =>
      p2.owner == 2 && p2.sharesReceived == 70 && p2.cash == 10 && p2.stockValue == 70 &&
      p2.nonqualifiedPreferred == some 20 && p2.recognized == some 30 &&
      p2.blocks == [⟨20, 65, 70, 30, 30, 35, none, none, none⟩] && p2.pendingBlocks.isEmpty &&
      p3.owner == 3 && p3.sharesReceived == 0 && p3.cash == 0 && p3.stockValue == 0 &&
      p3.nonqualifiedPreferred == some 30 && p3.recognized == none &&
      p3.blocks.isEmpty && p3.pendingBlocks == [⟨21, 0, 30, 12, 18, none, none⟩]
    | _ => false
  | _ => false

private def mergerCDNqpKey (x : Exchange) (expectedType : String)
    (expectedStock expectedNqp : Nat) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m none) =>
    m.reorganizationType == expectedType && m.targetExchangeGain == some 0 &&
    m.acquiredAssets == [⟨0, 40⟩] &&
    match m.shareholders with
    | [p] =>
      p.owner == 2 && p.sharesReceived == expectedStock && p.stockValue == expectedStock &&
      p.nonqualifiedPreferred == some expectedNqp && p.recognized == some expectedNqp &&
      p.blocks == [⟨20, 65, expectedStock, expectedNqp, expectedNqp, 35, none, none, none⟩]
    | _ => false
  | _ => false

private def mergerAvoidanceKey (x : Exchange) (expectedType : String)
    (expectedGain expectedBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m none) =>
    m.reorganizationType == expectedType &&
    m.targetExchangeGain == some expectedGain &&
    m.acquiredAssets == [⟨0, expectedBasis⟩]
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct Type A, C, and D reorganizations treat target-received `nonqualifiedPreferred`
as §356(e) boot (routing NQP-only holders to `pendingBlocks` and counting NQP against
Type C's 80% test under §368(a)(2)(B)), and single-lot `avoidance = true` triggers
§357(b) `bootGain` across Type A, C, acquisitive D, and divisive D (with §357(c)(2)(A)
overriding §357(c) on excess debt, zero gain on built-in loss lots, and `reorganization`
preserved on multi-lot `avoidance` with positive debt). -/
theorem directMerger_nqp356eAndAvoidance357b_settled :
    mergerTypeANqpKey mergerTypeANqpCase = true ∧
    mergerCDNqpKey (mergerCDNqpCase false 80) "C" 80 20 = true ∧
    errorCodeKey (mergerCDNqpCase false 79) "reorganization" = true ∧
    mergerCDNqpKey (mergerCDNqpCase true 70) "D" 70 30 = true ∧
    mergerAvoidanceKey (mergerAvoidanceACase [asset 0 100 30] 50 40 10) "A" 50 80 = true ∧
    mergerAvoidanceKey (mergerAvoidanceCDCase false false 80 15 5) "C" 20 50 = true ∧
    mergerAvoidanceKey (mergerAvoidanceCDCase true false 50 40 10) "D" 50 80 = true ∧
    mergerAvoidanceKey (mergerAvoidanceCDCase true true 50 40 10) "D" 50 80 = true ∧
    mergerAvoidanceKey (mergerAvoidanceACase [asset 0 100 120] 70 20 10) "A" 0 120 = true ∧
    errorCodeKey (mergerAvoidanceACase [asset 0 60 20, asset 1 40 15] 80 20 0) "reorganization" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def failedAcqNonProRataRelatedCase (rel : Option (List Nat)) : Exchange :=
  let base := failedAcqTwoHolderCase 70 0
  { base with assetPlan := base.assetPlan.map fun plan =>
      { plan with failedAcquisitiveLiquidation := plan.failedAcquisitiveLiquidation.map fun liq =>
          { liq with relatedPartyShareholders := rel } } }

private def failedAcq332SoleParentWithPrefCase (stockDist : Nat)
    (prefs : Option (List Nat) := some [4]) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 110 50], stockValue := 80, cash := 20, debt := 10 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨80, 161⟩, ⟨80, 161⟩⟩, votingStockFor368 := false }
  let parent : ParentLiquidation := ⟨2, 100, 100, 100, 100, true, true, true⟩
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-332-p1", liquidationReference := "liq-332-p1", liquidationDate := 20250701,
    stockValueAtDistribution := stockDist, allIndividualShareholders := some true,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 80, 1⟩, ⟨8, 0, 81, 1⟩],
    debtTreatedAsSaleProceeds := true, parentLiquidation := some parent,
    section1504a4PreferredShareholders := prefs }
  let hParent : MergerShareholder := {
    owner := 2, sharesReceived := 80, cash := 10, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 10 + stockDist, 40, none⟩] }
  let hPref : MergerShareholder := {
    owner := 4, sharesReceived := 0, cash := 10, acquirerLots := [], targetProperty := [],
    blocks := [⟨7, 10, 8, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [hParent, hPref],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 80, 1⟩, ⟨8, 0, 81, 1⟩], assetPlan := some plan }

private def failedAcq332MinorityWithPrefCase (stockDist : Nat)
    (prefs : Option (List Nat) := some [4]) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 120 50], stockValue := 100, cash := 20, debt := 0 }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := ⟨⟨100, 201⟩, ⟨100, 201⟩⟩, votingStockFor368 := false }
  let parent : ParentLiquidation := ⟨2, 80, 100, 80, 100, true, true, true⟩
  let liq : FailedAcquisitiveLiquidation := {
    saleReference := "sale-332-p2", liquidationReference := "liq-332-p2", liquidationDate := 20250701,
    stockValueAtDistribution := stockDist, allIndividualShareholders := some true,
    targetSolventDomesticCCorporation := true, ordinaryTaxRegimesOnly := true,
    onlyRemainingAssetsAreSaleProceeds := true,
    ownershipAfterSale := [⟨1, 0, 100, 1⟩, ⟨8, 0, 101, 1⟩],
    debtTreatedAsSaleProceeds := true, parentLiquidation := some parent,
    section1504a4PreferredShareholders := prefs }
  let hParent : MergerShareholder := {
    owner := 2, sharesReceived := 80, cash := 8, acquirerLots := [], targetProperty := [],
    blocks := [⟨5, 8 + stockDist * 80 / 100, 30, none⟩] }
  let hMinority : MergerShareholder := {
    owner := 3, sharesReceived := 20, cash := 2, acquirerLots := [], targetProperty := [],
    blocks := [⟨6, 2 + stockDist * 20 / 100, 5, none⟩] }
  let hPref : MergerShareholder := {
    owner := 4, sharesReceived := 0, cash := 10, acquirerLots := [], targetProperty := [],
    blocks := [⟨7, 10, 8, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [hParent, hMinority, hPref],
    acquisitiveTransfer := some acq, failedAcquisitiveLiquidation := some liq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 80, 1⟩, ⟨3, 0, 20, 1⟩, ⟨8, 0, 101, 1⟩], assetPlan := some plan }

private def failedAcqNonProRataRelatedKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.targetSaleRecognized == some 60 &&
    p.targetDistributionRecognized == (-2) &&
    p.shareholderRecognized == 45 &&
    p.shareholderStockBasis == 70 &&
    match p.shareholderPostings with
    | [h2, h3] =>
      h2.owner == 2 && h2.recognized == 26 && h2.stockBasis == 56 &&
      h3.owner == 3 && h3.recognized == 19 && h3.stockBasis == 14
    | _ => false
  | _ => false

private def failedAcq332SolePrefKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.section332Parent == some 2 && p.targetSaleRecognized == some 60 &&
    p.targetDistributionRecognized == 0 && p.shareholderRecognized == 2 &&
    p.shareholderStockBasis == 80 &&
    match p.shareholderPostings with
    | [hp, hpref] =>
      hp.owner == 2 && hp.section332Parent && hp.recognized == 0 && hp.stockBasis == 80 &&
      hpref.owner == 4 && !hpref.section332Parent && hpref.recognized == 2 && hpref.stockBasis == 0
    | _ => false
  | _ => false

private def failedAcq332MinorityPrefKey (x : Exchange)
    (distGain : Int) (mRec : Int) (mBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.taxableAcquisitiveLiquidation p) =>
    p.section332Parent == some 2 && p.targetSaleRecognized == some 70 &&
    p.targetDistributionRecognized == distGain &&
    p.shareholderRecognized == mRec + 2 &&
    p.shareholderStockBasis == 80 + mBasis &&
    match p.shareholderPostings with
    | [hp, hm, hpref] =>
      hp.owner == 2 && hp.section332Parent && hp.recognized == 0 && hp.stockBasis == 80 &&
      hm.owner == 3 && !hm.section332Parent && hm.recognized == mRec && hm.stockBasis == mBasis &&
      hpref.owner == 4 && !hpref.section332Parent && hpref.recognized == 2 && hpref.stockBasis == 0
    | _ => false
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Failed acquisitive C/D liquidations disallow §267(b) related-party losses
under §336(d)(1)(A)(i) while allowing unrelated holders' losses on non-pro-rata
distributions (preserving `reorganization` when `relatedPartyShareholders := none`
and `failedAcquisitiveLiquidation` when omitting a >50% owner), and exclude
`section1504a4PreferredShareholders` from §1504(a)(2) testing under §332 for
both 100%-common and 80/20-common parent liquidations. -/
theorem failedAcquisitive_section336d1And1504a4Preferred_settled :
    failedAcqNonProRataRelatedKey (failedAcqNonProRataRelatedCase (some [2])) = true ∧
    failedAcqNonProRataLossGapKey (failedAcqNonProRataRelatedCase none) = true ∧
    failedAcqInvalidKey (failedAcqNonProRataRelatedCase (some [3])) = true ∧
    failedAcq332SolePrefKey (failedAcq332SoleParentWithPrefCase 90) = true ∧
    failedAcq332SolePrefKey (failedAcq332SoleParentWithPrefCase 70) = true ∧
    failedAcq332MinorityPrefKey (failedAcq332MinorityWithPrefCase 110) 2 19 22 = true ∧
    failedAcq332MinorityPrefKey (failedAcq332MinorityWithPrefCase 90) 0 15 18 = true ∧
    failedAcqInvalidKey (failedAcq332SoleParentWithPrefCase 90 (some [2])) = true ∧
    failedAcqInvalidKey (failedAcq332MinorityWithPrefCase 110 (some [99])) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def courtG355TargetFounderUWCase (founderRecipient : Nat) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 400 160], stockValue := 400, issuedClasses := [⟨0, 400, 400⟩] }
  let comp3 : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 25, issuedClasses := [⟨0, 25, 25⟩] }
  let comp5 : Transferor := {
    id := 5, lots := [asset 5 20 8], stockValue := 25, issuedClasses := [⟨0, 25, 25⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 8⟩], claim := some ⟨25, 15, true, true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, courtGCompanionGroup := some true,
    shareholders := [{ owner := 4, sharesReceived := 380, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨1, 380, 140, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor, comp3, comp5],
    holdings := [⟨2, 0, 20, 1⟩, ⟨4, 0, 380, 1⟩, ⟨3, 0, 25, 1⟩, ⟨5, 0, 25, 1⟩, ⟨6, 0, 20, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtG := some { corporatePartiesAndContinuity := true, courtApprovedPlan := true,
                     substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan,
    distributor355 := some 0,
    qualified355ControlTable := some [⟨0, 0, 380, 1⟩, ⟨2, 0, 20, 1⟩, ⟨3, 0, 25, 1⟩, ⟨5, 0, 25, 1⟩, ⟨6, 0, 20, 1⟩],
    founderTransfers := [{ payer := 3, recipient := founderRecipient, shares := 5, purpose := .gift }],
    cashUnderwritings := [{ purchaser := 6, underwriter := 10, cashLot := 60, cash := 20,
                            stockClass := 0, shares := 20, agent := true, transitory := false }] }

private def courtOrdinaryExistingUWCase (purchaserId comp5Shares : Nat) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 80 40], stockValue := 80, issuedClasses := [⟨0, 80, 80⟩] }
  let comp : Transferor := {
    id := 5, lots := [asset 5 20 8], stockValue := 20, issuedClasses := [⟨0, 20, 20⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 20,
    assets := [⟨0, 20, 10⟩], claim := some ⟨25, 15, false, true, none, none⟩ }
  { date := 20250630,
    parties := [debtor, comp],
    holdings := [⟨0, 0, 60, 1⟩, ⟨2, 0, 20, 1⟩, ⟨5, 0, comp5Shares, 1⟩],
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 20,
    courtPayments := some [pay],
    cashUnderwritings := [{ purchaser := purchaserId, underwriter := 7, cashLot := 99, cash := 10,
                            stockClass := 0, shares := 10, agent := true, transitory := false }] }

private def courtUntracedStockCase (typeG : Bool) : Exchange :=
  { court304Case typeG 2 with relatedAcquisition := none }

private def courtG355TargetFounderUWKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m (some (.qualified [q3, q5, q6])))) =>
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 152⟩] &&
    q3.owner == 3 && q3.aggregateStockBasis == 10 &&
    q3.outgoingFounderTransfers.map (·.grossGift) == [5] &&
    q5.owner == 5 && q5.aggregateStockBasis == 10 &&
    q6.owner == 6 && q6.aggregateStockBasis == 20
  | _ => false

private def courtOrdinaryExistingUWKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some false) [c] (.qualified [q0, q5])) =>
    c.assets.map (·.recognized) == [some 10] &&
    c.creditorRecognized == some 5 && c.creditorStockBasis == some 20 &&
    q0.owner == 0 && q0.aggregateStockBasis == 30 &&
    q5.owner == 5 && q5.stockClasses == [(0, 30, 18)] &&
    q5.aggregateStockBasis == 18 && q5.lots.map (·.lot) == [5, 99]
  | _ => false

private def courtUntracedStockOrdinaryKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.undeterminedLeg issue) (.courtPlan (some false) [c] (.qualified [q0]))) =>
    issue.code == "stockPurchaseOwnership" &&
    c.assets.map (·.recognized) == [some 12] &&
    q0.owner == 0 && q0.aggregateStockBasis == 32
  | _ => false

private def courtUntracedStockTypeGKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.undeterminedLeg issue) (.courtPlan (some true) [c] (.directReorganization m none))) =>
    issue.code == "stockPurchaseOwnership" &&
    c.creditorRecognized == some 0 && c.creditorStockBasis == some 15 &&
    m.reorganizationType == "G" && m.acquiredAssets == [⟨0, 32⟩]
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Court-plan `partialBankruptcy` closures: (4A) Type G + G-target §355
(`distributor355 == some m.target`) composes cleanly with disjoint companion
`founderTransfers` and `cashUnderwritings` (while overlapping founders throw
`partialBankruptcy`); (4B) ordinary court plans combine `cashUnderwritings`
into an existing disjoint clean companion party's shares and basis (while
excess shares or debtor overlap throw `partialBankruptcy`); and (4C) ordinary
and Type G court plans separate untraced `mergerCashStockParcel` cash purchases
as `.stockPurchaseWithFormation (.undeterminedLeg issue) (.courtPlan ...)` with
`issue.code == "stockPurchaseOwnership"`. -/
theorem courtPlan_wave23PartialBankruptcyClosures_settled :
    courtG355TargetFounderUWKey (courtG355TargetFounderUWCase 5) = true ∧
    courtPartialBankruptcyKey (courtG355TargetFounderUWCase 4) = true ∧
    courtOrdinaryExistingUWKey (courtOrdinaryExistingUWCase 5 30) = true ∧
    courtPartialBankruptcyKey (courtOrdinaryExistingUWCase 5 31) = true ∧
    courtPartialBankruptcyKey (courtOrdinaryExistingUWCase 0 30) = true ∧
    courtUntracedStockOrdinaryKey (courtUntracedStockCase false) = true ∧
    courtUntracedStockTypeGKey (courtUntracedStockCase true) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

-- ============================================================================
-- Wave 24: Type E, Type F, Merger Warrants, Court Final Creditor Basis, Triangular Type C, §304 + Companion §355
-- ============================================================================

private def typeEStandaloneCase : Exchange :=
  let h1 : TypeEHolder := {
    owner := 1, stockValue := 100, dividendEffect := some false,
    blocks := [
      ⟨10, false, none, 60, 25, 20200101, true, none⟩,
      ⟨11, true, some 40, 40, 30, 20210202, false, none⟩
    ] }
  let h2 : TypeEHolder := {
    owner := 2, stockValue := 25,
    newSecurityValue := some 75, newSecurityPrincipal := some 150,
    cash := some 10, nonqualifiedPreferred := some 10,
    dividendEffect := some true, ratableEP := some 12,
    blocks := [
      ⟨20, true, some 50, 80, 40, 20200303, true, none⟩,
      ⟨21, true, some 50, 40, 35, 20210404, false, none⟩
    ] }
  let e : TypeERecapitalization := {
    issuer := 10, date := 20250530, holders := [h1, h2],
    domesticIssuer := some true, recapitalizationPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeERecapitalization := some e }

private def typeEBootOnlyCase : Exchange :=
  let h : TypeEHolder := {
    owner := 1, stockValue := 0, cash := some 20, nonqualifiedPreferred := some 10,
    blocks := [⟨30, false, none, 30, 12, 20200101, true, none⟩] }
  let e : TypeERecapitalization := {
    issuer := 10, date := 20250530, holders := [h],
    domesticIssuer := some true, recapitalizationPlanRequirements := some true }
  { date := 20250630, parties := [], holdings := [], typeERecapitalization := some e }

private def typeEWithCompanionCase (indep : Option Bool := some true) : Exchange :=
  let companion : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 80, 100⟩] }
  let h : TypeEHolder := {
    owner := 1, stockValue := 100,
    blocks := [⟨10, false, none, 100, 35, 20210101, true, none⟩] }
  let e : TypeERecapitalization := {
    issuer := 10, date := 20250530, holders := [h],
    domesticIssuer := some true, recapitalizationPlanRequirements := some true,
    independentlyNegotiated := indep }
  { date := 20250630, parties := [companion],
    holdings := [⟨0, 0, 80, 1⟩, ⟨9, 0, 20, 1⟩],
    typeERecapitalization := some e }

private def typeEInvalidTraceCase : Exchange :=
  { typeEStandaloneCase with
    typeERecapitalization := typeEStandaloneCase.typeERecapitalization.map fun e =>
      { e with holders := match e.holders with
        | h1 :: rest => { h1 with stockValue := 99 } :: rest
        | [] => [] } }

private def typeEMissingReqCase : Exchange :=
  { typeEStandaloneCase with
    typeERecapitalization := typeEStandaloneCase.typeERecapitalization.map fun e =>
      { e with domesticIssuer := none } }

private def typeEUnavailableCase : Exchange :=
  { typeEStandaloneCase with
    typeERecapitalization := typeEStandaloneCase.typeERecapitalization.map fun e =>
      { e with domesticIssuer := some false } }

private def typeEStandaloneKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeERecapitalization 10 (some p) none none) =>
    p.date == 20250530 && p.issuerGain == 0 && p.totalBoot == 45 && p.totalRecognized == some 35 &&
    match p.shareholders with
    | [s1, s2] =>
      s1.owner == 1 && s1.stockValue == 100 && s1.qualifyingSecurityValue == 0 &&
      s1.excessPrincipalBoot == 0 && s1.boot == 0 && s1.recognized == some 0 &&
      s1.dividend == some 0 && s1.exchangeGain == some 0 &&
      s1.aggregateReplacementBasis == some 55 && s1.aggregateBootBasis == some 0 &&
      s1.pendingBlocks.isEmpty &&
      s1.blockPostings == [
        ⟨10, 35, 60, 0, 0, 25, 0, 20200101, none, none⟩,
        ⟨11, 10, 40, 0, 0, 30, 0, 20250530, none, none⟩
      ] &&
      s2.owner == 2 && s2.stockValue == 25 && s2.qualifyingSecurityValue == 50 &&
      s2.excessPrincipalBoot == 25 && s2.cash == 10 && s2.nonqualifiedPreferred == some 10 &&
      s2.boot == 45 && s2.recognized == some 35 && s2.dividend == some 12 &&
      s2.exchangeGain == some 23 && s2.aggregateReplacementBasis == some 65 &&
      s2.aggregateBootBasis == some 45 && s2.pendingBlocks.isEmpty &&
      s2.blockPostings == [
        ⟨20, 40, 50, 30, 30, 40, 30, 20200303, none, none⟩,
        ⟨21, 5, 25, 15, 5, 25, 15, 20250530, none, none⟩
      ]
    | _ => false
  | _ => false

private def typeEBootOnlyKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeERecapitalization 10 (some p) none none) =>
    p.totalBoot == 30 && p.totalRecognized == none &&
    match p.shareholders with
    | [s] =>
      s.owner == 1 && s.recognized == none && s.blockPostings.isEmpty &&
      s.pendingBlocks == [⟨30, 0, 30, 12, 18, none⟩]
    | _ => false
  | _ => false

private def typeECompanionKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeERecapitalization 10 (some p) none (some (.qualified [q]))) =>
    p.date == 20250530 && p.totalRecognized == some 0 &&
    q.owner == 0 && q.lots.map (·.recognized) == [0] && q.aggregateStockBasis == 40
  | _ => false

private def typeEIssueKey (x : Exchange) (expectedCode : String) : Bool :=
  match assessFormation x with
  | .ok (.typeERecapitalization 10 none (some issue) none) => issue.code == expectedCode
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic Type E recapitalizations under §368(a)(1)(E) settle stock-for-stock,
security-for-stock, and security-for-security exchanges with §354(a)(2)(A)/§356(d)(2)(B)
excess principal, cash and NQP boot, §356(a)(2) dividend/exchange gain, and
tackable/non-tackable §1223(1) dates, route boot-only holders to `pendingBlocks`,
compose with independent later §351 companions, and flag `typeETrace`,
`typeEExchangeIntegration`, `typeERequirements`, and `typeERouteUnavailable`. -/
theorem typeERecapitalization_standaloneBootOnlyCompanionAndBounds_settled :
    typeEStandaloneKey typeEStandaloneCase = true ∧
    typeEBootOnlyKey typeEBootOnlyCase = true ∧
    typeECompanionKey (typeEWithCompanionCase (some true)) = true ∧
    errorCodeKey typeEInvalidTraceCase "typeETrace" = true ∧
    errorCodeKey (typeEWithCompanionCase none) "typeEExchangeIntegration" = true ∧
    typeEIssueKey typeEMissingReqCase "typeERequirements" = true ∧
    typeEIssueKey typeEUnavailableCase "typeERouteUnavailable" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def typeFSplitCase : Exchange :=
  let f : TypeFReorganization := {
    target := 11, acquirer := 12, date := 20250530,
    targetLots := [asset 0 120 50, asset 1 80 30],
    targetHoldingsBefore := [⟨1, 0, 60, 1⟩, ⟨2, 0, 40, 1⟩],
    acquirerHoldingsAfter := [⟨1, 0, 120, 1⟩, ⟨2, 0, 80, 1⟩],
    shareholders := [
      { owner := 1, acquirerSharesReceived := 120,
        blocks := [
          ⟨10, 0, 40, 1, 80, 25, 20200101, true⟩,
          ⟨11, 0, 20, 1, 40, 50, 20220202, false⟩
        ] },
      { owner := 2, acquirerSharesReceived := 80,
        blocks := [⟨12, 0, 40, 1, 80, 30, 20210303, true⟩] }
    ],
    acquirerSharesIssued := 200, acquirerStockValue := 200,
    domesticParties := some true, noPriorAcquirerAttributes := some true,
    targetLiquidates := some true, singleAcquiringCorporation := some true,
    singleAcquiredCorporation := some true }
  { date := 20250630, parties := [], holdings := [], typeFReorganization := some f }

private def typeFWithCompanionCase (indep : Option Bool := some true) : Exchange :=
  let companion : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 80, 100⟩] }
  let f : TypeFReorganization := {
    target := 11, acquirer := 12, date := 20250530,
    targetLots := [asset 20 100 45],
    targetHoldingsBefore := [⟨1, 0, 100, 1⟩],
    acquirerHoldingsAfter := [⟨1, 0, 100, 1⟩],
    shareholders := [
      { owner := 1, acquirerSharesReceived := 100,
        blocks := [⟨10, 0, 100, 1, 100, 35, 20210101, true⟩] }
    ],
    acquirerSharesIssued := 100, acquirerStockValue := 100,
    domesticParties := some true, noPriorAcquirerAttributes := some true,
    targetLiquidates := some true, singleAcquiringCorporation := some true,
    singleAcquiredCorporation := some true, independentlyNegotiated := indep }
  { date := 20250630, parties := [companion],
    holdings := [⟨0, 0, 80, 1⟩, ⟨9, 0, 20, 1⟩],
    typeFReorganization := some f }

private def typeFInvalidTraceCase : Exchange :=
  { typeFSplitCase with
    typeFReorganization := typeFSplitCase.typeFReorganization.map fun f =>
      { f with acquirerStockValue := 190 } }

private def typeFMissingReqCase : Exchange :=
  { typeFSplitCase with
    typeFReorganization := typeFSplitCase.typeFReorganization.map fun f =>
      { f with domesticParties := none } }

private def typeFShiftedOwnershipCase : Exchange :=
  { typeFSplitCase with
    typeFReorganization := typeFSplitCase.typeFReorganization.map fun f =>
      { f with
        acquirerHoldingsAfter := [⟨1, 0, 150, 1⟩, ⟨2, 0, 50, 1⟩],
        shareholders := f.shareholders.map fun h =>
          if h.owner == 1 then { h with acquirerSharesReceived := 150 }
          else { h with acquirerSharesReceived := 50 } } }

private def typeFBootCase : Exchange :=
  { typeFSplitCase with
    typeFReorganization := typeFSplitCase.typeFReorganization.map fun f =>
      { f with acquirerStockValue := 190, bootValue := some 10 } }

private def typeFSplitKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeFReorganization 11 12 (some p) none none) =>
    p.date == 20250530 && p.taxYearCloses == false && p.targetExchangeGain == 0 &&
    p.acquiredAssets == [⟨0, 50, 20200101⟩, ⟨1, 30, 20200101⟩] &&
    match p.shareholders with
    | [h1, h2] =>
      h1.owner == 1 && h1.acquirerSharesReceived == 120 && h1.acquirerStockValue == 120 &&
      h1.recognized == 0 && h1.aggregateStockBasis == 75 &&
      h1.blockPostings == [
        ⟨10, 55, 0, 80, 25, 20200101⟩,
        ⟨11, -10, 0, 40, 50, 20250530⟩
      ] &&
      h2.owner == 2 && h2.acquirerSharesReceived == 80 && h2.acquirerStockValue == 80 &&
      h2.recognized == 0 && h2.aggregateStockBasis == 30 &&
      h2.blockPostings == [⟨12, 50, 0, 80, 30, 20210303⟩]
    | _ => false
  | _ => false

private def typeFCompanionKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.typeFReorganization 11 12 (some p) none (some (.qualified [q]))) =>
    p.taxYearCloses == false && p.targetExchangeGain == 0 &&
    p.acquiredAssets == [⟨20, 45, 20200101⟩] &&
    q.owner == 0 && q.lots.map (·.recognized) == [0] && q.aggregateStockBasis == 40
  | _ => false

private def typeFIssueKey (x : Exchange) (expectedCode : String) : Bool :=
  match assessFormation x with
  | .ok (.typeFReorganization 11 12 none (some issue) none) => issue.code == expectedCode
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Domestic Type F mere-change reorganizations under §368(a)(1)(F) and Reg. §1.368-2(m)
settle 2-for-1 proportional share splits with `taxYearCloses == false`, zero target gain,
carryover asset bases and dates, and tackable/non-tackable §1223(1) shareholder bases,
compose with independent later §351 companions, and flag `typeFTrace`,
`typeFExchangeIntegration`, `typeFRequirements`, and `typeFRouteUnavailable` (on both
shifted ownership proportions and positive boot). -/
theorem typeFReorganization_splitCompanionAndDiagnostics_settled :
    typeFSplitKey typeFSplitCase = true ∧
    typeFCompanionKey (typeFWithCompanionCase (some true)) = true ∧
    errorCodeKey typeFInvalidTraceCase "typeFTrace" = true ∧
    errorCodeKey (typeFWithCompanionCase none) "typeFExchangeIntegration" = true ∧
    typeFIssueKey typeFMissingReqCase "typeFRequirements" = true ∧
    typeFIssueKey typeFShiftedOwnershipCase "typeFRouteUnavailable" = true ∧
    typeFIssueKey typeFBootCase "typeFRouteUnavailable" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def mergerTypeAWarrantsCase
    (rights : Option IssuerPurchaseRights := some ⟨0, 40⟩) (withWarrants : Bool := true) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 150 60], stockValue := 100, cash := 10,
    issuerPurchaseRights := rights, issuedClasses := [⟨0, 100, 100⟩] }
  let hMixed : MergerShareholder := {
    owner := 2, sharesReceived := 100, cash := 10, acquirerLots := [], targetProperty := [],
    dividendEffect := some false,
    acquirerWarrants := if withWarrants then some 25 else none,
    blocks := [⟨20, 80, 30, some 5⟩, ⟨21, 55, 20, some 5⟩] }
  let hWarrantsOnly : MergerShareholder := {
    owner := 3, sharesReceived := 0, cash := 0, acquirerLots := [], targetProperty := [],
    acquirerWarrants := if withWarrants then some 15 else none,
    blocks := [⟨22, 15, 6, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true, shareholders := [hMixed, hWarrantsOnly] }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := [⟨2, 0, 100, 1⟩], assetPlan := some plan }

private def mergerCDWarrantsCase (isD : Bool) (stockVal : Nat) : Exchange :=
  let warrants := 100 - stockVal
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := stockVal,
    issuerPurchaseRights := some ⟨0, warrants⟩, issuedClasses := [⟨0, stockVal, stockVal⟩] }
  let acq : AcquisitiveTransfer := {
    substantiallyAll := some true, completeDistribution := some true,
    targetGroupAfter := if isD then ⟨⟨80, 100⟩, ⟨80, 100⟩⟩ else ⟨⟨49, 100⟩, ⟨49, 100⟩⟩,
    votingStockFor368 := !isD }
  let h : MergerShareholder := {
    owner := 2, sharesReceived := stockVal, cash := 0, acquirerLots := [], targetProperty := [],
    acquirerWarrants := some warrants, blocks := [⟨20, 100, 50, none⟩] }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := [h], acquisitiveTransfer := some acq }
  { date := 20250630, reorganizationPlan := true, parties := [target],
    holdings := if isD then [⟨2, 0, stockVal, 1⟩, ⟨8, 0, warrants, 1⟩]
      else [⟨2, 0, stockVal, 1⟩, ⟨8, 0, 200 - stockVal, 1⟩],
    assetPlan := some plan }

private def mergerTypeAWarrantsKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m none) =>
    m.reorganizationType == "A" && m.targetExchangeGain == some 0 &&
    m.acquiredAssets == [⟨0, 60⟩] &&
    match m.shareholders with
    | [p2, p3] =>
      p2.owner == 2 && p2.sharesReceived == 100 && p2.cash == 10 && p2.stockValue == 100 &&
      p2.acquirerWarrants == some 25 && p2.recognized == some 10 &&
      p2.dividend == some 0 && p2.exchangeGain == some 10 && p2.pendingBlocks.isEmpty &&
      p2.blocks == [
        ⟨20, 50, 60, 5, 5, 30, some 15, some 24, some 6⟩,
        ⟨21, 35, 40, 5, 5, 20, some 10, some 16, some 4⟩
      ] &&
      p3.owner == 3 && p3.sharesReceived == 0 && p3.stockValue == 0 &&
      p3.acquirerWarrants == some 15 && p3.recognized == none &&
      p3.blocks.isEmpty && p3.pendingBlocks == [⟨22, 0, 0, 6, 9, none, some 15⟩]
    | _ => false
  | _ => false

private def mergerCDWarrantsKey (x : Exchange) (expectedType : String)
    (expectedStock expectedWarrants expectedStockBasis expectedWarrantBasis : Nat) : Bool :=
  match assessFormation x with
  | .ok (.directReorganization m none) =>
    m.reorganizationType == expectedType && m.targetExchangeGain == some 0 &&
    m.acquiredAssets == [⟨0, 40⟩] &&
    match m.shareholders with
    | [p] =>
      p.owner == 2 && p.sharesReceived == expectedStock && p.stockValue == expectedStock &&
      p.acquirerWarrants == some expectedWarrants && p.recognized == some 0 &&
      p.blocks == [
        ⟨20, 50, expectedStock, 0, 0, 50, some expectedWarrants,
          some expectedStockBasis, some expectedWarrantBasis⟩
      ]
    | _ => false
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct merger warrants under Treas. Reg. §§1.354-1(e), 1.356-3(b), and 358(b)(1)
are nonrecognition zero-principal-amount securities (splitting §358 basis cleanly between
`stockBasis` and `warrantBasis`, routing warrants-only holders to `pendingBlocks`),
count against Type C's 80% voting-stock threshold (passing at 80%, failing at 79%) while
allowing >20% warrants in Type D, and preserve `reorganization` for positive `stockRights`
or untraced target warrants. -/
theorem directMerger_acquirerWarrants_settled :
    mergerTypeAWarrantsKey (mergerTypeAWarrantsCase) = true ∧
    mergerCDWarrantsKey (mergerCDWarrantsCase false 80) "C" 80 20 40 10 = true ∧
    errorCodeKey (mergerCDWarrantsCase false 79) "reorganization" = true ∧
    mergerCDWarrantsKey (mergerCDWarrantsCase true 70) "D" 70 30 35 15 = true ∧
    errorCodeKey (mergerTypeAWarrantsCase (some ⟨10, 30⟩) true) "reorganization" = true ∧
    errorCodeKey (mergerTypeAWarrantsCase (some ⟨0, 40⟩) false) "reorganization" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def courtDeemedBasisCase (rec : CourtDeemedStockRecapitalization)
    (surrenderedFairValue : Nat := 50) (creditorInAssetPlan : Bool := false)
    (extraHoldings : List Holding := []) : Exchange :=
  let debtor : Transferor := {
    id := 0, lots := [asset 0 40 20, asset 1 60 24],
    stockValue := 90, otherBoot := 10,
    distributedAssets := some [⟨50, 10, 10⟩],
    issuedClasses := [⟨0, 90, 90⟩] }
  let pay : CourtPayment := {
    claimId := 1, debtor := 0, creditor := 2, stockClass := 0, shares := 30,
    assets := [⟨0, 40, 20⟩], propertyLots := some [50],
    noteAssetSources := some [(50, 0)],
    claim := some ⟨60, 100, true, true, none, none⟩,
    replacementSecurity := some {
      lot := 50, oldStatedPrincipal := 10, newStatedPrincipal := 10,
      surrenderedFairValue := surrenderedFairValue,
      deemedStockRecapitalization := some rec } }
  let planHolders : List MergerShareholder :=
    if creditorInAssetPlan then
      [ { owner := 4, sharesReceived := 30, cash := 0, acquirerLots := [],
          targetProperty := [], blocks := [⟨1, 30, 12, none⟩] },
        { owner := 2, sharesReceived := 30, cash := 0, acquirerLots := [],
          targetProperty := [], blocks := [⟨2, 30, 13, none⟩] } ]
    else
      [ { owner := 4, sharesReceived := 60, cash := 0, acquirerLots := [],
          targetProperty := [], blocks := [⟨1, 60, 25, none⟩] } ]
  let plan : DirectAssetPlan := {
    target := 0, acquirer := 9, stockClass := 0, statutoryMerger := some false,
    commonRequirements := some true, shareholders := planHolders }
  { date := 20250630, reorganizationPlan := true,
    parties := [debtor],
    holdings := (if creditorInAssetPlan then [⟨2, 0, 60, 1⟩, ⟨4, 0, 30, 1⟩]
      else [⟨2, 0, 30, 1⟩, ⟨4, 0, 60, 1⟩]) ++ extraHoldings,
    bankruptcyStockForDebt := true, bankruptcyStockUsed := some 30,
    courtG := some {
      corporatePartiesAndContinuity := true, courtApprovedPlan := true,
      substantiallyAllAssets := true, distributesAllProperties := true, debtor := some 0 },
    courtPayments := some [pay],
    assetPlan := some plan }

private def courtDeemedBasisSettledKey (x : Exchange)
    (expectedFinal : CourtDeemedStockFinalBasis) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m none)) =>
    m.reorganizationType == "G" && c.creditorRecognized == some 0 &&
    c.creditorStockBasis == some expectedFinal.finalReceivedStockBasis &&
    c.creditorBasisReview.isNone &&
    c.initialDeemedStockBasis == some ⟨60, 10, 20, 20, none⟩ &&
    c.finalDeemedStockBasis == some expectedFinal &&
    c.replacementSecurity.any (·.basis == some expectedFinal.finalReplacementSecurityBasis)
  | _ => false

private def courtDeemedBasisPendingKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.courtPlan (some true) [c] (.directReorganization m none)) =>
    m.reorganizationType == "G" && c.creditorRecognized == some 0 &&
    c.creditorStockBasis == none && c.finalDeemedStockBasis == none &&
    c.initialDeemedStockBasis == some ⟨60, 10, 20, 20, none⟩ &&
    c.creditorBasisReview.any (·.code == "partialBankruptcy")
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Final creditor basis tracing under Reg. §1.358-2(a)(2)(iii)(A)(2) settles deemed
recapitalizations with zero, one, and two pre-existing eligible stock blocks (including
economically ineligible received stock), deemed transfers to another party, and the
pending review gate when the creditor also receives plan shares, while invalid inputs
throw `courtReplacementSecurity`. -/
theorem courtPlan_finalDeemedStockBasis_settled :
    courtDeemedBasisSettledKey
      (courtDeemedBasisCase { noDeemedTransferToOtherParty := true })
      ⟨false, 0, 0, 20, 80, 20, [], 80, none⟩ = true ∧
    courtDeemedBasisSettledKey
      (courtDeemedBasisCase
        { noDeemedTransferToOtherParty := true,
          priorEligibleBlocks := some [⟨91, 1, 10, 10, 7⟩] }
        50 false [⟨2, 1, 10, 1⟩])
      ⟨false, 0, 0, 15, 75, 20, [⟨91, 1, 10, 10, 7, 5, 12⟩], 87, none⟩ = true ∧
    courtDeemedBasisSettledKey
      (courtDeemedBasisCase
        { noDeemedTransferToOtherParty := true,
          priorEligibleBlocks := some [⟨91, 1, 10, 10, 7⟩, ⟨92, 2, 10, 10, 9⟩] }
        50 false [⟨2, 1, 10, 1⟩, ⟨2, 2, 10, 1⟩])
      ⟨false, 0, 0, 12, 72, 20,
        [⟨91, 1, 10, 10, 7, 4, 11⟩, ⟨92, 2, 10, 10, 9, 4, 13⟩], 96, none⟩ = true ∧
    courtDeemedBasisSettledKey
      (courtDeemedBasisCase
        { noDeemedTransferToOtherParty := true,
          priorEligibleBlocks := some [⟨91, 1, 10, 10, 7⟩],
          receivedStockEconomicallyEligible := some false }
        50 false [⟨2, 1, 10, 1⟩])
      ⟨false, 0, 0, 0, 60, 20, [⟨91, 1, 10, 10, 7, 20, 27⟩], 87, none⟩ = true ∧
    courtDeemedBasisSettledKey
      (courtDeemedBasisCase
        { noDeemedTransferToOtherParty := false, reference := some "gift-2025" })
      ⟨true, 10, 20, 0, 60, 20, [], 60, none⟩ = true ∧
    courtDeemedBasisPendingKey
      (courtDeemedBasisCase { noDeemedTransferToOtherParty := true } 50 true) = true ∧
    errorCodeKey
      (courtDeemedBasisCase { noDeemedTransferToOtherParty := true } 40)
      "courtReplacementSecurity" = true ∧
    errorCodeKey
      (courtDeemedBasisCase { noDeemedTransferToOtherParty := false, reference := none })
      "courtReplacementSecurity" = true ∧
    errorCodeKey
      (courtDeemedBasisCase
        { noDeemedTransferToOtherParty := true,
          priorEligibleBlocks := some [⟨91, 1, 10, 10, 7⟩, ⟨91, 2, 10, 10, 9⟩] }
        50 false [⟨2, 1, 10, 1⟩, ⟨2, 2, 10, 1⟩])
      "courtReplacementSecurity" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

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

private def triangularTypeCBootCase (stockVal : Nat) : Exchange :=
  let m : TriangularTypeCMerger := {
    target := 11, acquiringSubsidiary := 12, parent := 13, date := 20250530,
    targetGrossAssetValue := 100,
    targetLots := [asset 0 100 40],
    parentHoldingsInSubsidiary := [⟨13, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩],
    parentSharesIssued := stockVal, parentVotesPerShare := 1, parentStockValue := stockVal,
    bootValue := some 10, assumedLiabilities := some (90 - stockVal),
    domesticParties := some true, completeTargetDistribution := some true,
    noSubsidiaryStockIssued := some true }
  { date := 20250630, parties := [], holdings := [], triangularTypeCMerger := some m }

private def triangularTypeCWithCompanionCase (indep : Option Bool := some true) : Exchange :=
  let companion : Transferor := {
    id := 0, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 80, 100⟩] }
  let m : TriangularTypeCMerger := {
    target := 11, acquiringSubsidiary := 12, parent := 13, date := 20250530,
    targetGrossAssetValue := 100,
    targetLots := [asset 20 100 45],
    parentHoldingsInSubsidiary := [⟨13, 0, 80, 1⟩, ⟨2, 0, 20, 1⟩],
    parentSharesIssued := 100, parentVotesPerShare := 1, parentStockValue := 100,
    domesticParties := some true, completeTargetDistribution := some true,
    noSubsidiaryStockIssued := some true, independentlyNegotiated := indep }
  { date := 20250630, parties := [companion],
    holdings := [⟨0, 0, 80, 1⟩, ⟨9, 0, 20, 1⟩],
    triangularTypeCMerger := some m }

private def triangularTypeCInvalidTraceCase : Exchange :=
  { triangularTypeCBootCase 80 with
    triangularTypeCMerger := (triangularTypeCBootCase 80).triangularTypeCMerger.map fun m =>
      { m with targetLots := [asset 0 99 40] } }

private def triangularTypeCMissingReqCase : Exchange :=
  { triangularTypeCNoBootHighDebtCase with
    triangularTypeCMerger := triangularTypeCNoBootHighDebtCase.triangularTypeCMerger.map fun m =>
      { m with domesticParties := none } }

private def triangularTypeCKey (x : Exchange)
    (expectedStock expectedBoot expectedDebt : Nat) (expectedAssets : List MergerAssetBasis) : Bool :=
  match assessFormation x with
  | .ok (.triangularTypeC 11 12 13 (some p) none none) =>
    p.date == 20250530 && p.targetExchangeGain == 0 &&
    p.parentStockValue == expectedStock && p.bootValue == expectedBoot &&
    p.assumedLiabilities == expectedDebt && p.acquiredAssets == expectedAssets &&
    p.parentControlVotesOwned == 80 && p.parentControlVotesTotal == 100
  | _ => false

private def triangularTypeCCompanionKey (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.triangularTypeC 11 12 13 (some p) none (some (.qualified [q]))) =>
    p.parentStockValue == 100 && p.acquiredAssets == [⟨20, 45⟩] &&
    q.owner == 0 && q.lots.map (·.recognized) == [0] && q.aggregateStockBasis == 40
  | _ => false

private def triangularTypeCIssueKey (x : Exchange) (expectedCode : String) : Bool :=
  match assessFormation x with
  | .ok (.triangularTypeC 11 12 13 none (some issue) none) => issue.code == expectedCode
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Triangular Type C reorganizations under §368(a)(1)(C) and (a)(2)(B)/(C)/(G)
settle zero-boot transfers regardless of debt ratio, enforce the 80% voting-stock
boot limit under §368(a)(2)(B) (passing at 80%, flagging `triangularTypeCRouteUnavailable`
at 79%), compose with independent later §351 companions, and flag `triangularTypeCTrace`,
`triangularTypeCExchangeIntegration`, and `triangularTypeCRequirements`. -/
theorem triangularTypeC_highDebtBootCompanionAndDiagnostics_settled :
    triangularTypeCKey triangularTypeCNoBootHighDebtCase 10 0 90 [⟨0, 25⟩, ⟨1, 15⟩] = true ∧
    triangularTypeCKey (triangularTypeCBootCase 80) 80 10 10 [⟨0, 40⟩] = true ∧
    triangularTypeCIssueKey (triangularTypeCBootCase 79) "triangularTypeCRouteUnavailable" = true ∧
    triangularTypeCCompanionKey (triangularTypeCWithCompanionCase (some true)) = true ∧
    errorCodeKey triangularTypeCInvalidTraceCase "triangularTypeCTrace" = true ∧
    errorCodeKey (triangularTypeCWithCompanionCase none) "triangularTypeCExchangeIntegration" = true ∧
    triangularTypeCIssueKey triangularTypeCMissingReqCase "triangularTypeCRequirements" = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

private def merger304WithCompanion355Case (distId : Nat) : Exchange :=
  let target : Transferor := {
    id := 1, lots := [asset 0 100 40], stockValue := 100, issuedClasses := [⟨0, 50, 100⟩] }
  let comp355 : Transferor := {
    id := 3, lots := [asset 3 30 12], stockValue := 30, issuedClasses := [⟨0, 30, 30⟩] }
  let seller : Transferor := {
    id := 4, lots := [⟨10, .security 6 0, 10, 4, true, 20200101⟩],
    stockValue := 0, cash := 10 }
  let acq : RelatedAcquisition := {
    sale304Facts with
    owner := 4, acquirer := 9, issuer := 6, lot := 10, separateCashPrice := some 10,
    sellersInIssuer := stake304 10 100, sellersInAcquirer := stake304 60 100,
    redemption := some ⟨⟨10, 100⟩, ⟨60, 100⟩, ⟨10, 100⟩, ⟨60, 100⟩, true, false, some true, none, none⟩ }
  let plan : DirectAssetPlan := {
    target := 1, acquirer := 9, stockClass := 0, statutoryMerger := some true,
    commonRequirements := some true,
    shareholders := [{ owner := 2, sharesReceived := 50, cash := 0, acquirerLots := [],
                       targetProperty := [], blocks := [⟨20, 100, 35, none⟩] }] }
  { date := 20250630, reorganizationPlan := true,
    parties := [target, comp355, seller],
    holdings := [⟨2, 0, 50, 1⟩, ⟨5, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩],
    relatedAcquisition := some acq,
    assetPlan := some plan,
    distributor355 := some distId,
    qualified355ControlTable := some [⟨1, 0, 50, 1⟩, ⟨3, 0, 30, 1⟩, ⟨8, 0, 20, 1⟩] }

private def merger304WithCompanion355Key (x : Exchange) : Bool :=
  match assessFormation x with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.directReorganization m (some (.qualified [q3])))) =>
    r.exchangeTreatment == some true && r.sellerRealizedGain == some 6 &&
    m.reorganizationType == "A" && q3.owner == 3 && q3.aggregateStockBasis == 12
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Direct mergers compose cleanly with both a disjoint §304 stock purchase and a
disjoint companion §355 distribution (`distributor355 != seller.id`), while overlapping
`distributor355 == seller.id` preserves `reorganization`. -/
theorem directMerger_related304AndDisjointCompanion355_settled :
    merger304WithCompanion355Key (merger304WithCompanion355Case 3) = true ∧
    errorCodeKey (merger304WithCompanion355Case 4) "reorganization" = true := by
  refine ⟨?_, ?_⟩ <;> cbv

end Legal.USTax.Corporate.ReorgCourtTests
