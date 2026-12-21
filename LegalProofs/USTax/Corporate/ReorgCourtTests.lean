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
    courtPartialBankruptcyKey (courtG355DebtBootDistCase 210) = true ∧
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem wave18_soundnessRegressions_settled :
    failedAcqNonProRataLossGapKey failedAcqWorthlessStockNonProRataCase = true ∧
    failedAcqInvalidKey (failedAcqBadParentCase false none) = true ∧
    failedAcqInvalidKey (failedAcqBadParentCase true (some 2)) = true ∧
    failedAcqInvalidKey failedAcqParentProceedsMismatchCase = true ∧
    failedAcqNonProRataLossGapKey failedAcqSub80ParentCase = true ∧
    courtPartialBankruptcyKey courtG355OtherBootCase = true := by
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

end Legal.USTax.Corporate.ReorgCourtTests
