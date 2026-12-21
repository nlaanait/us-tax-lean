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

end Legal.USTax.Corporate.ReorgCourtTests
