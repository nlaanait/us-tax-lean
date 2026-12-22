import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
import LegalProofs.USTax.Corporate.FormationReporting

namespace Legal.USTax.Corporate
open Lean

deriving instance FromJson, ToJson for CourtBasisAuthorityKind, CourtBasisAuthority, CourtAttributeKind, CourtAttribute, CourtBasisClass, CourtBasisLot, CourtSecurityChange, CourtLienHistory, CourtSecuredBasisOrder, CourtBasisRegister, CourtSuccessorParcel, CourtSuccessorRegister, CourtTaxYear
deriving instance ToJson for CourtAttributeCut, CourtDebtBalance, CourtLotCut, CourtSuccessorBasis, CourtCreditCut, CourtAttributeRange, CourtParcelRange

deriving instance FromJson, ToJson for SurrenderParcel, RetainedParcel, SurrenderFinding, SurrenderHolder, ShareSurrender
deriving instance FromJson, ToJson for BarterKind, BarterUse, BarterIndependentPrice, BarterFacts
deriving instance ToJson for BarterAmounts, BarterSide, BarterPosting

deriving instance FromJson, ToJson for CouponAccrual, BondPrincipal, BondMarketDiscount, BondArrearsTreatment, BondArrearsEvidence, DatedIssuerSecurity, ContinuingCouponPayment
deriving instance ToJson for BondTreatment, PurchasedArrearsRetirementPosting, BondPosting, MarketDiscountPosting, BondSurrenderBounds, PendingMarketDiscount
deriving instance FromJson, ToJson for AwardEvent83, ServiceAward83
deriving instance ToJson for AwardPosting83, PayerCashPosting, FounderPricePropertyPosting, AwardPropertySharePortion
deriving instance FromJson, ToJson for RedemptionCharacter, InKindPurchaseTerms
deriving instance FromJson, ToJson for PriorCommonBlock, FixedSeniorFacts, SoleOwnerFacts
deriving instance ToJson for AddedHoldingPeriod, LiquidationProceeds, CommonCapitalBlock
deriving instance FromJson, ToJson for ListingVenue, MixedListingRule, ReportClass, ReportTaxpayer, ReportOwner, ReportRuling, Holding, Deemed304StatementFacts, SaleReturns304, SaleClosing304, IssueStatementFacts, AwardPriceClosingFacts, ReportingFacts
deriving instance ToJson for ReportAmount, ReportRecognitionChoice
deriving instance FromJson, ToJson for ParentLiquidation, LiquidatingLotHistoryKind, LiquidatingLotHistory, LiquidatingLotHistoryEntry
deriving instance ToJson for FailedAcquisitiveBlockPosting, FailedAcquisitiveHolderPosting
deriving instance ToJson for ReviewKind, FormationReview, FailedAcquisitiveLotPosting, FailedAcquisitivePosting

/-- Independent review must resolve three questions under §1.351-3(a)(3)(iii)
and (b)(3)(iii): whether installment gain on post-closing collections in
the exchange year belongs in the statement, whether later-year collections
affect the original statement or require a correction, and whether annual
ordinary §367(d) deemed payments count apart from gain on an elected sale
or a subsequent disposition. The §453 and §367(d) timing authorities
govern the corresponding income filings without addressing these categories. -/
private def reportRecognitionTiming := review .gap "reportRecognitionTiming"
  "Reg. §1.351-3(a)(3)(iii), (b)(3)(iii), §§453, 367(d)"
  ("determine whether to include installment gain on post-closing payments in the exchange year, " ++
   "whether later-year gain changes or requires correction of the original statement, and whether " ++
   "annual §367(d) ordinary deemed royalty income counts separately from an elected current sale or later disposition gain")

instance : ToJson ReportTotals where
  toJson totals := Id.run do
    let fixed := [("importation",toJson totals.importation),("lossDuplication",toJson totals.lossDuplication),
      ("recognized",toJson totals.recognized),("other",toJson totals.other)]
    let choices := totals.recognitionAlternatives
    let unresolved := [("deferredInstallment",choices.deferredInstallment),("deemedRoyalties",choices.deemedRoyalties),
      ("installmentOrRoyalties",choices.installmentOrRoyalties)].filter (fun (_,choice) => choice != {})
    if unresolved.isEmpty then return Json.mkObj fixed
    let alternatives := Json.mkObj (unresolved.map fun (key,choice) => (key,toJson choice))
    return Json.mkObj (fixed ++ [("recognitionAlternatives",alternatives),
      ("recognitionReview",toJson reportRecognitionTiming)])

deriving instance ToJson for Statement351, PartialTransferorStatement351

instance : ToJson StatementSet351 where
  toJson report := Json.mkObj [
    ("transferorStatements",toJson report.transferorStatements),
    ("corporationStatement",toJson report.corporationStatement),
    ("corporationExceptionReturns",toJson report.corporationExceptionReturns),
    ("permanentRecords",toJson report.permanentRecords),
    ("amountDenominator",toJson report.amountDenominator)]
deriving instance FromJson, ToJson for Fraction304, Control304, DividendSource304, AcquisitionDebt, BankFormation304, FamilyWaiver302, WaiverEntityKind, FamilyAttribution302, RelatedWaiver302, EntityWaiver302, RedemptionFacts304, OwnershipLink304, RedemptionBlock304, RedemptionSchedule304, CorporateDividendBlock, CommonStockDividend1059, ControlBlock304, ProprietaryGroup304, JointNoteOrganizationCost, JointNoteFacilitativeCost, StandaloneTargetBlockPrices, SharedDividendAccount, RelatedAcquisition, SaleSnapshot304, SaleYear304, EarningsPeriod304, SourcePeriods304, SaleTimeline304, JointSeriesIssue304, StockSaleSeries304
deriving instance FromJson, ToJson for PayerOwnership302, PayerCashFacts, FounderPriceProperty, AwardPricePortfolio, AwardPriceShareholderDelivery
deriving instance FromJson, ToJson for InKindRedemption
deriving instance FromJson for AwardPriceExchange

instance : ToJson AwardPriceExchange where
  toJson award :=
    let original := [
      ("propertyShares",toJson award.propertyShares),
      ("independentClosingAfterFounderIssuance",toJson award.independentClosingAfterFounderIssuance),
      ("domesticOperatingIssuer",toJson award.domesticOperatingIssuer),
      ("noBindingStockDisposition",toJson award.noBindingStockDisposition),
      ("postAwardTaxHoldings",toJson award.postAwardTaxHoldings),
      ("portfolioBeforePayment",toJson award.portfolioBeforePayment),
      ("retainedInvestmentAssetsValue",toJson award.retainedInvestmentAssetsValue),
      ("reduceStock",toJson award.reduceStock),
      ("diversifiesInterests",toJson award.diversifiesInterests),
      ("linkedRelativelySmallProperty",toJson award.linkedRelativelySmallProperty),
      ("linkedPrimaryPurposeQualifiesOthers",toJson award.linkedPrimaryPurposeQualifiesOthers)]
    let dated := [
      award.closing.map (fun date => ("closing",toJson date)),
      award.closingShareValue.map (fun value => ("closingShareValue",toJson value)),
      award.sameShareValueAsOriginal.map (fun same => ("sameShareValueAsOriginal",toJson same))]
    let paidAssets := [
      award.actualShareholderDelivery.map (fun delivery => ("actualShareholderDelivery",toJson delivery)),
      award.investmentValueInPaidProperty.map (fun value => ("investmentValueInPaidProperty",toJson value)),
      award.retainedInvestmentAssetsTotal.map (fun value => ("retainedInvestmentAssetsTotal",toJson value)),
      award.paidRestrictedSharesFairValue.map (fun value => ("paidRestrictedSharesFairValue",toJson value)),
      award.issuerStockInPaidProperty.map (fun present => ("issuerStockInPaidProperty",toJson present))]
    Json.mkObj (original ++ (dated ++ paidAssets).filterMap id)

deriving instance FromJson, ToJson for RestrictedFounderAward
deriving instance FromJson, ToJson for CompleteGRASale, GRAYear1248, PartialGRASale, DispositionDebt514, RoyaltyYear, IPPersonKind, IPRecipient, IPSuccessor, IPReportingRelief, PriorIPTransfer, IPDisclosurePerson, IPDisclosureRecords, IPReturnFacts, IPDispositionTerms, SubsequentIPDisposition, BranchLossEvent, BranchTaxYear, BranchTransfer, DomesticTarget367, StockTransfer367, ForeignAssetRule, InternationalLot, InternationalOwner, Notice304Facts, InternationalExchange
deriving instance ToJson for BranchYearPosting, BranchScheduleI, BranchAssetDisclosure, Branch926, BranchPosting
deriving instance ToJson for GRAPartialSaleProgress

instance : ToJson GRASalePosting where
  toJson g := Json.mkObj ([
    ("dispositionDate",toJson g.dispositionDate), ("expirationYear",toJson g.expirationYear),
    ("gainRecognized",toJson g.gainRecognized), ("recognitionYear",toJson g.recognitionYear),
    ("amendInitialReturn",toJson g.amendInitialReturn), ("describeInInitialAgreement",toJson g.describeInInitialAgreement),
    ("basisAdjustmentDate",toJson g.basisAdjustmentDate), ("acquirerStockBasisIncrease",toJson g.acquirerStockBasisIncrease),
    ("transferredStockBasisIncrease",toJson g.transferredStockBasisIncrease)] ++
    g.partialProgress.toList.map fun progress => ("partialProgress",toJson progress))

deriving instance ToJson for ImportationAmounts, RoyaltyPosting, IPReturnRoute, IPDispositionStatement, IPReturnPosting, GRAPartialSaleBounds, InternationalSalePosting, OutboundIPLotPosting

instance : ToJson InternationalPosting where
  toJson i := Json.mkObj ([
    ("lot",toJson i.lot), ("additionalGain367a",toJson i.additionalGain367a),
    ("inventoryOrdinaryGain",toJson i.inventoryOrdinaryGain), ("importationProperty",toJson i.importationProperty),
    ("importationAmounts",toJson i.importationAmounts), ("resetToMarket",toJson i.resetToMarket),
    ("contingentGraGain",toJson i.contingentGraGain), ("subjectTo367d",toJson i.subjectTo367d),
    ("deemedRoyalties",toJson i.deemedRoyalties), ("ipDisposition",toJson i.ipDisposition),
    ("graSale",toJson i.graSale), ("graSaleReview",toJson i.graSaleReview)] ++
    i.graPartialSaleBounds.toList.map fun bounds => ("graPartialSaleBounds",toJson bounds))
deriving instance FromJson, ToJson for NoteReceipt, InstallmentMethod, RelatedBuyer453, FinancedLot, PurchaseNote
deriving instance FromJson, ToJson for ContingentTerms, EarnoutYear, ControlledContingentFacts, ClosedRightCharacter, ClosedContingentLossEvidence, Earnout
deriving instance ToJson for NoteCollectionYear, KnownNoteCollections, ClosedContingentLossPosting, EarnoutYearPosting, EarnoutPosting, RelatedContingentClosing, RelatedContingentCashComponent, InstallmentYear, InstallmentPosting
deriving instance ToJson for AcquisitionRoute, Priority304, IssuerSaleSlice304, BlockRecovery304, ForeignRedemptionPosting, ParentBasisRange
deriving instance FromJson, ToJson for ExpenseEvent, SellerExpenseMethod, BuyerCostMethod, AssumedPriceRule, ConditionalReceipt, AssumedExpense, ExpenseAllocation, ExpenseSchedule
instance : ToJson TargetPurchaseAmount304 := ⟨fun p =>
  let fields := [("lot",toJson p.lot),("proceeds",toJson p.proceeds),("sellerBasis",toJson p.sellerBasis),
    ("realized",toJson p.realized),("recognized",toJson p.recognized),("buyerBasis",toJson p.buyerBasis),
    ("lossReview",toJson p.lossReview)]
  Json.mkObj (fields ++ (p.originalFMV.map (fun amount => ("originalFMV",toJson amount))).toList)⟩
deriving instance ToJson for DeemedTargetBlock304
deriving instance ToJson for FounderServiceShareForfeiture, RestrictedFounderPosting
instance : ToJson JointTargetPrice304 := ⟨fun p =>
  let fields := [("cash",toJson p.cash),("purchaserNote",toJson p.purchaserNote),("issuerStock",toJson p.issuerStock)]
  Json.mkObj (fields ++ (p.otherProperty.map (fun amount => ("otherProperty",toJson amount))).toList)⟩
deriving instance ToJson for FixedSeniorPosting, ContinuingStockBlock, MoneyBounds, ConstructiveBasis304, DividendBasis1059, DeemedLotCategories, DividendProjection304, JointNotePriceBounds, JointRedemptionProperty, RelatedPosting, ExpenseTiming, AssumedExpensePosting, ExpenseAssetAmounts, ExpenseAssetPosting
deriving instance FromJson, ToJson for ConduitStockBlock, ConduitDividend, ConduitDistributionFacts, ConduitDirectValue, StockConduitRedemption
deriving instance FromJson, ToJson for FounderOriginalContract, FounderContractAcquisitionOrder, ContractShareCertificate, FounderPriorUnpricedStock
deriving instance FromJson, ToJson for SuccessiveStockDelivery
deriving instance FromJson, ToJson for InstrumentKind, SecurityUse, ConversionTarget, InterestKind, Exposure, Position, ConcentrationAsset, ConcentrationPart, PortfolioProfile, ValuedAsset, EntityAssets, OwnershipFraction, SubsidiaryStake, SubsidiaryStructure, PlannedInvestmentCompany, InvestmentContract, HistoricalSecurity, NoncorporatePoolTreatment, NoncorporatePoolOpinion, NoncorporatePoolInterestTerms, InvestmentFacts, Lot, IssuedClass, AcquiredClaimCharacter, AcquiredClaimFinding, AcquiredClaimStockLedger, PurchasedClaimTaxableAllocation, PurchasedClaimSettlement, RedemptionRight, PreferredParty, PurchaseTerm, PurchaseEvent, PreferredTransition, ReplacementServiceRight, ServiceStockExchange, DatedPreferredRight, PreferredIssue, PriorLotLoss, Affiliation165, AbandonedUse, ZeroValueTitle, ZeroValueFact, IssuerDebtFacts, DistributedAsset, MergerBlock, MergerShareholder, AcquisitiveTransfer, MergerDivisiveDistributionFinding, LiquidatingLotHistoryKind, LiquidatingLotHistory, ConsolidatedMemberLiquidation, FailedAcquisitiveLiquidation, DirectAssetPlan, IssuerPurchaseRights, ContractPrice, OperatingPurchaseDebt, PooledZeroValuePrice, Transferor,
  Integration, ShareDistribution, SubsidiaryServiceLot, FounderServiceRecipient, FounderExpenseTreatment, FounderBasisBlock, FounderServiceFacts, FounderTransferPurpose, FounderGiftHistory, FounderDebtTerms, FounderDebtAllocation, FounderRepurchase, NoteRetirement, ConvertibleCall, RatableMarketDiscount, FounderNote, FounderContractIdentification, FounderShareTransfer, PrincipalResale, CashUnderwriting, CourtSlice, CourtClaim, CourtCash, CourtCollateral, CourtPriorEligibleBlock, CourtDeemedStockRecapitalization, CourtReplacementSecurity, CourtPayment, CourtGConditions, ForwardTriangularMerger, ReverseTriangularMerger, TypeBBlock, TypeBShareholder, TypeBReorganization, TypeEBlock, TypeEHolder, TypeERecapitalization, TypeFBlock, TypeFShareholder, TypeFSeparateDistribution, TypeFReorganization, TriangularTypeCBlock, TriangularTypeCShareholder, TriangularTypeCMerger, SeparateForeignAssetTransfer, AwardPropertySubscription, BindingOldShareTaxFacts, BindingOldShareSale, NewShareSalePriceEvidence, BindingNewShareSale, CashDebtPurchase, CashNoncorporateInterestPurchase
deriving instance FromJson, ToJson for SuccessiveIssue, SeparateContractClosings, Exchange
private def withoutKey (key : String) : Json → Json
  | .obj fields => .obj (fields.erase key)
  | value => value

private def relatedPostingJson (posting : RelatedPosting) : Json :=
  let encoded := toJson posting
  let encoded := if posting.dividendSourceReview.isNone then withoutKey "dividendSourceReview" encoded else encoded
  if posting.jointNoteDistributedAssetLots.isSome then encoded else
    ["redemptionPropertyGain311","redemptionPropertyAssets","jointNoteDistributedAssetLots"].foldl
      (fun j key => withoutKey key j) encoded

private def bondPostingJson (posting : BondPosting) : Json :=
  if posting.purchasedArrearsRetirement.isNone then withoutKey "purchasedArrearsRetirement" (toJson posting)
  else toJson posting

instance : ToJson IssuerDebtPosting where
  toJson p := Json.mkObj ([
    ("claimStockValue",toJson p.claimStockValue),("interestStockValue",toJson p.interestStockValue),
    ("creditorRealized",toJson p.creditorRealized),("currentInterestIncome",toJson p.currentInterestIncome),
    ("issuerGrossCancellation",toJson p.issuerGrossCancellation),("issuerTaxableCancellation",toJson p.issuerTaxableCancellation)] ++
    p.security.toList.map (fun b => ("security",bondPostingJson b)) ++
    p.securities.toList.map (fun bs => ("securities",toJson (bs.map bondPostingJson))) ++
    p.marketDiscount.toList.map (fun md => ("marketDiscount",toJson md)))

deriving instance ToJson for QualifiedExchangeGain, PurchasedCouponRecordNeed, PurchasedCouponControlBounds, PurchasedClaimSettlementPosting
deriving instance ToJson for Section351Route, Section351Control, Section351Trace, RelatedSaleYearCash
deriving instance ToJson for RelatedContingentCollectionYear
private def reviewJson (issue : FormationReview) : Json :=
  Json.mkObj [("status","review"),("reason",toJson issue.message),("code",toJson issue.code),
              ("kind",toJson issue.kind),("authority",toJson issue.authority)]

private def taxablePurchasedClaimJson (p : TaxablePurchasedClaimPosting) : Json :=
  Json.mkObj [("obligation",toJson p.obligation),("asOf",toJson p.asOf),("stockFMV",toJson p.stockFMV),
    ("claimAdjustedBasis",toJson p.claimAdjustedBasis),("remainingBondAdjustedBasis",toJson p.remainingBondAdjustedBasis),
    ("realizedGain",toJson p.realizedGain),("recognizedGain",toJson p.recognizedGain),
    ("characterReview",toJson (p.characterReview.map reviewJson))]

instance : ToJson PendingPurchasedClaim where
  toJson c := Json.mkObj ([("owner",toJson c.owner),("instrument",toJson c.instrument),
    ("purchasedArrears",toJson c.purchasedArrears),("excludedInterestStock",toJson c.excludedInterestStock),
    ("currentInterest",toJson c.currentInterest)] ++ c.finding.toList.map (fun f => ("finding",toJson f)) ++
      c.taxableDisposition.toList.map (fun p => ("taxableDisposition",taxablePurchasedClaimJson p)) ++
      c.purchasedArrearsRetirement.toList.map (fun p => ("purchasedArrearsRetirement",toJson p)) ++
      c.claimSettlement.toList.map (fun p => ("claimSettlement",toJson p)))

instance : ToJson TaxableAssetLossReview where
  toJson l := Json.mkObj [("lot",toJson l.lot),("realized",toJson l.realized),
    ("corporateBasis",toJson l.corporateBasis),("review",reviewJson l.lossReview)]

deriving instance ToJson for CourtDeemedStockInitialBasis, CourtDeemedStockBlockPosting, CourtDeemedStockFinalBasis
deriving instance ToJson for ReturningIPLiabilityAmounts
deriving instance ToJson for SubsidiaryServicePosting, FounderServicePosting, ContractStockBlock, CashSaleLoss, MergerBlockPosting, MergerPropertyPosting, MergerPendingBlock, MergerHolderPosting, MergerAssetBasis, TypeBBlockPosting, TypeBHolderPosting, TypeBPosting, TypeEBlockPosting, TypeEPendingBlock, TypeEHolderPosting, TypeEPosting, TypeFAssetBasis, TypeFBlockPosting, TypeFHolderPosting, TypeFPosting, TriangularTypeCBlockPosting, TriangularTypeCPendingBlock, TriangularTypeCHolderPosting, TriangularTypeCPosting, LiabilityBasisRange, DistributedAssetPosting, CourtAssetPosting, CourtCollateralPosting, CourtReplacementSecurityPosting, CourtPaymentPosting, PrincipalResalePosting, BasisLot, FounderNotePosting, PartialFounderPayment, FounderGiftExclusion, FounderTransferPosting, FounderGiftBasisTrace, FounderGiftDraw, FounderOnwardGift, FounderGiftPool, ZeroValueClassBasisBounds, Settlement, TaxableSettlement

deriving instance ToJson for RetainedBasis, SurrenderPosting, AbandonmentPosting, InKindObligationPosting, InKindDistributionPosting, ConduitDistributionPosting, ConduitDirectPosting, RedemptionOutcome
deriving instance ToJson for StocklessReferralOwner
deriving instance ToJson for StocklessOperatingTransfer

deriving instance ToJson for BindingOldShareDisposition
deriving instance ToJson for PendingOutboundBasis, DomesticExcessLot, KnownAwardPriceCompensation
deriving instance ToJson for CourtJointBasis, CourtSecurityOutcome, CourtLaterAttributes, CourtAttributePosting
deriving instance ToJson for SaleClosingFiling, RedemptionFilingView, RedemptionFilingAlternatives, AwardPriceClosingFiling, Filing351

open Std.DTreeMap.Internal (Impl) in
private theorem jsonObjectValueSmallerInTree (tree : Impl String (fun _ => Json))
    {field : (_key : String) × Json} (mem : field ∈ tree.toListModel) :
    sizeOf field.2 < sizeOf tree := by
  induction tree with
  | leaf => simp at mem
  | inner sz k v l r ihl ihr =>
    simp only [Impl.toListModel_inner, List.mem_append, List.mem_cons] at mem
    rcases mem with h | rfl | h
    · have := ihl h
      simp [Impl.inner.sizeOf_spec]
      omega
    · simp [Impl.inner.sizeOf_spec]
      omega
    · have := ihr h
      simp [Impl.inner.sizeOf_spec]
      omega

open Std.DTreeMap.Internal (Impl) in
private theorem jsonObjectValueSmaller (fields : Std.TreeMap.Raw String Json)
    {entry : String × Json} (mem : entry ∈ fields.toList) :
    sizeOf entry.2 < sizeOf (Json.obj fields) := by
  simp only [Std.TreeMap.Raw.toList, Std.DTreeMap.Raw.Const.toList,
    Impl.Const.toList_eq_toListModel_map, List.mem_map] at mem
  obtain ⟨field, belongs, eq⟩ := mem
  have smaller := jsonObjectValueSmallerInTree fields.inner.inner belongs
  cases fields with
  | mk map =>
    cases map with
    | mk tree =>
      subst entry
      simp [Json.obj.sizeOf_spec, Std.TreeMap.Raw.mk.sizeOf_spec,
        Std.DTreeMap.Raw.mk.sizeOf_spec] at *
      omega

/-- Reject extra fields even when a similarly named optional field has a default. -/
private def checkInputKeys (supplied canonical : Json) (path : String) : Except String Unit := do
  match supplied, canonical with
  | .obj fields, .obj _ =>
    for _mem : entry in fields.toList do
      let child ← (canonical.getObjVal? entry.1).mapError (fun _ => s!"unknown input field {path}.{entry.1}")
      checkInputKeys entry.2 child (path ++ "." ++ entry.1)
  | .arr xs, .arr ys =>
    for _mem : pair in xs.zip ys do checkInputKeys pair.1 pair.2 path
  | _, _ => pure ()
termination_by sizeOf supplied
decreasing_by
  · exact jsonObjectValueSmaller _ _mem
  · obtain ⟨i, bound, eq⟩ := Array.mem_iff_getElem.mp _mem
    simp only [Array.getElem_zip] at eq
    rw [← congrArg Prod.fst eq]
    exact Nat.lt_trans (Array.sizeOf_getElem xs i _) (by simp [Json.arr.sizeOf_spec])

private def withDefault (j : Json) (key : String) (value : Json) : Json :=
  match j with
  | .obj fields => if fields.contains key then j else j.setObjVal! key value
  | _ => j

/-- The optional fiscal year of an abandonment is nested in a sum constructor.
Derived decoders require explicit null for optional constructor arguments. -/
private def partyDefaults (p : Json) : Json := Id.run do
  let p := withDefault p "preferredIssues" (.arr #[])
  let .ok (.arr facts) := p.getObjVal? "zeroValueFacts" | return p
  return p.setObjVal! "zeroValueFacts" (.arr (facts.map fun f => Id.run do
    let .ok title := f.getObjVal? "title" | return f
    let .ok event := title.getObjVal? "abandoned" | return f
    return f.setObjVal! "title" (title.setObjVal! "abandoned" (withDefault event "fiscalYearEnd" .null))))

private def readExchange (input : Json) : Except String Exchange := do
  -- Derived FromJson requires every non-Option field. Older exchange files omit
  -- founderTransfers, and a newly documented transfer may still lack a purpose.
  let normalized := withDefault input "founderTransfers" (.arr #[])
  let normalized := withDefault normalized "cashUnderwritings" (.arr #[])
  let normalized : Json := match normalized.getObjVal? "stockSaleSeries" with
    | .ok (.obj series) =>
      let obj := Json.obj series
      match obj.getObjVal? "timeline" with
      | .ok (.obj t) =>
        let timeline := Json.obj t
        if (timeline.getObjVal? "sourcePeriods").toOption.any (· != Json.null) then
          normalized.setObjVal! "stockSaleSeries" (obj.setObjVal! "timeline" (withDefault timeline "years" (.arr #[])))
        else normalized
      | _ => normalized
    | _ => normalized
  let parties ← (← normalized.getObjVal? "parties").getArr?
  let normalized := normalized.setObjVal! "parties" (.arr (parties.map partyDefaults))
  let normalized := match normalized.getObjVal? "successiveIssue" with
    | .ok (.obj fields) =>
      let successor := Json.obj fields
      match successor.getObjVal? "parties" with
      | .ok (.arr ps) => normalized.setObjVal! "successiveIssue"
        (successor.setObjVal! "parties" (.arr (ps.map partyDefaults)))
      | _ => normalized
    | _ => normalized
  let transfers ← (← normalized.getObjVal? "founderTransfers").getArr?
  let transfers := transfers.map fun t =>
    let t := match t.getObjVal? "serviceFacts" with
      | .ok (.obj fields) => Id.run do
        let facts := withDefault (.obj fields) "assignments" (.arr #[])
        let facts := match facts.getObjVal? "restrictedIssuerAward" with
          | .ok (.obj award) => facts.setObjVal! "restrictedIssuerAward"
              (withDefault (withDefault (.obj award) "amountPaidToPayingFounder" 0) "priceProperties" (.arr #[]))
          | _ => facts
        return t.setObjVal! "serviceFacts" facts
      | _ => t
    let t := match t.getObjVal? "debtAllocation" with
      | .ok (.obj fields) =>
        let a := ["cashFromCreditor","vestedServices","interest","interestPreviouslyIncluded","gift"].foldl
          (fun obj key => withDefault obj key 0) (Json.obj fields)
        t.setObjVal! "debtAllocation" a
      | _ => t
    withDefault (withDefault t "purpose" (toJson FounderTransferPurpose.unresolved)) "giftTaxBasisIncrease" 0
  let exchange : Exchange ← fromJson? (normalized.setObjVal! "founderTransfers" (.arr transfers))
  checkInputKeys input (toJson exchange) "$"
  if exchange.parties.any (fun p => (p.earnouts.getD []).any fun e =>
      e.rightValue.isNone && e.fixedCashAtClosing.isSome && !e.tracedUnvaluedRight) then
    throw "an omitted rightValue requires a traced fixedCashAtClosing and an unascertainable wholly contingent §453(g) right"
  return exchange

private def liabilityBasisConstraintsJson (r : LiabilityBasisConstraints) : Json :=
  Json.mkObj [("preCapGain",toJson r.preCapGain),("maximumTotalIncrease",toJson r.maximumTotalIncrease),
    ("condition","the recognized gain is fully attributed across these parcels before their ceilings"),
    ("unusedGainRequiresParcelAtCeiling",toJson true),
    ("parcelCaps",toJson (r.parcelCaps.map fun c => Json.mkObj [
      ("lot",toJson c.lot),("basisBeforeLiabilityGain",toJson c.basisBeforeLiabilityGain),
      ("maximumIncrease",toJson c.maximumIncrease)]))]

private def classesJson (classes : List (Nat × Nat × Nat)) : Json :=
  toJson (classes.map fun (id,shares,basis) =>
    Json.mkObj [("stockClass",toJson id),("shares",toJson shares),("basis",toJson basis)])

private def redemptionOutcomeJson (outcome : Option RedemptionOutcome) : Json :=
  match outcome with
  | none => Json.null
  | some result =>
    let json := toJson result
    let json := if result.purchaseObligation.isNone then withoutKey "purchaseObligation" json else json
    let json := if result.departingDistribution.isNone then withoutKey "departingDistribution" json else json
    let json := if result.redemptionReview.isNone then withoutKey "redemptionReview" json else json
    let json := if result.corporationReview.isNone then withoutKey "corporationReview" json else json
    let json := if result.bootReview.isNone then withoutKey "bootReview" json else json
    if result.departingBootDividend.isNone && result.departingBootGain.isNone && result.bootReview.isNone then
      withoutKey "departingBootGain" (withoutKey "departingBootDividend" json)
    else json

private def filingJson (report : Filing351) : Json :=
  let json := withoutKey "exemptCorporateStatement" (toJson report)
  let json := if report.redemptionAlternatives.isNone then withoutKey "redemptionAlternatives" json else json
  let json := if report.partialTransferorStatements.isEmpty then withoutKey "partialTransferorStatements" json else json
  let json := if report.awardPriceClosings.isNone then withoutKey "awardPriceClosings" json else json
  let json := if report.awardPriceProperty.isNone && report.awardPricePropertyReview.isNone then
    withoutKey "awardPricePropertyReview" (withoutKey "awardPriceProperty" json)
  else json
  if report.awardProperty.isNone && report.awardPropertyReview.isNone then
    withoutKey "awardPropertyReview" (withoutKey "awardProperty" json)
  else json

private def withSection351Trace (j : Json) (trace : Option Section351Trace) : Json :=
  match trace with
  | none => withoutKey "section351Trace" j
  | some t =>
    let control := (toJson t.control).setObjVal! "passes" (toJson t.control.passes)
    j.setObjVal! "section351Trace" ((toJson t).setObjVal! "control" control)

private def taxableJson (p : TaxableSettlement) : Json := Id.run do
  let lots := p.assetResults.map fun (id,gain,basis) =>
    Json.mkObj [("lot",toJson id),("recognized",toJson gain),("corporateBasis",toJson basis)]
  let posting := Json.mkObj [("owner",toJson p.owner),("contractStockBlocks",toJson p.contractStockBlocks),("assetResults",toJson lots),("cashSaleLosses",toJson p.cashSaleLosses),("contingentSales",toJson p.contingentSales),("conditionalNoteReviews",toJson (p.conditionalNoteReviews.map fun (id,r) => Json.mkObj [("lot",toJson id),("review",reviewJson r)])),("internationalSales",toJson p.internationalSales),("installment",toJson p.installment),("expensePostings",toJson p.expensePostings),("expenseAssets",toJson p.expenseAssets),("expenseReview",toJson (p.expenseReview.map reviewJson)),("stockCost",toJson p.stockCost),("issuerDebt",toJson p.issuerDebt),
                     ("serviceIncome",toJson p.serviceIncome),("serviceAwards",toJson p.serviceAwards),("bootPropertyBasis",toJson p.bootPropertyBasis),
                     ("corporateBootRealized",toJson p.corporateBootRealized),("distributedAssetPostings",toJson p.distributedAssetPostings),("finalPropertyStockClasses",classesJson p.finalPropertyStockClasses),
                     ("originalPropertyClasses",classesJson p.originalPropertyClasses),
                     ("founderCompensationIncome",toJson p.founderCompensationIncome),("founderServices",toJson p.founderServices),
                     ("outgoingFounderTransfers",toJson p.outgoingFounderTransfers),
                     ("contingentSaleReviews",toJson (p.contingentSaleReviews.map fun (lot,issue) =>
                       Json.mkObj [("lot",toJson lot),("review",reviewJson issue)])),
                     ("preInstallmentRealized",toJson (p.preInstallmentRealized.map fun (lot,gain) =>
                       Json.mkObj [("lot",toJson lot),("realized",toJson gain)]))]

  let posting := if p.closedContingentLosses.isEmpty then posting else
    posting.setObjVal! "closedContingentLosses" (toJson p.closedContingentLosses)
  let posting := p.corporateBootRealizedReview.elim posting fun issue =>
    posting.setObjVal! "corporateBootRealizedReview" (reviewJson issue)
  let posting := if p.assetLossReviews.isEmpty then posting
    else posting.setObjVal! "assetLossReviews" (toJson p.assetLossReviews)
  let posting := p.targetPurchaseAmounts.elim posting
    (fun amounts => posting.setObjVal! "targetPurchaseAmounts" (toJson amounts))
  let posting := if p.relatedContingentClosings.isEmpty then posting
    else posting.setObjVal! "relatedContingentClosings" (toJson p.relatedContingentClosings)
  let posting := if p.relatedContingentCashComponents.isEmpty then posting
    else posting.setObjVal! "relatedContingentCashComponents" (toJson (p.relatedContingentCashComponents.map fun c =>
      if c.closingCashGainLower == c.closingCashGainUpper then
        Json.mkObj [("lot", toJson c.lot), ("sellerPropertyBasis", toJson c.sellerPropertyBasis),
          ("knownClosingCashGain1239", toJson c.closingCashGainLower)]
      else toJson c))
  let posting := if p.relatedSaleYearCash.isEmpty then posting
    else posting.setObjVal! "relatedSaleYearCash" (toJson p.relatedSaleYearCash)
  let posting := if p.relatedContingentCollectionYears.isEmpty then posting
    else posting.setObjVal! "relatedContingentCollectionYears" (toJson p.relatedContingentCollectionYears)
  return withSection351Trace posting p.section351Trace

private def qualifiedJson (p : Settlement) : Json :=
  let posting := ((toJson p).setObjVal! "stockClasses" (classesJson p.stockClasses)).setObjVal!
    "originalPropertyClasses" (classesJson p.originalPropertyClasses)
  let posting := match p.zeroValueClassBasisReview with
    | some issue => posting.setObjVal! "zeroValueClassBasisReview" (reviewJson issue)
    | none => posting
  let posting := if p.zeroValueClassBasisBounds.isNone then withoutKey "zeroValueClassBasisBounds" posting
    else posting
  let posting := match p.corporateBootGainReview with
    | some issue => posting.setObjVal! "corporateBootGainReview" (reviewJson issue)
    | none => withoutKey "corporateBootGainReview" posting
  withSection351Trace posting p.section351Trace

private def missingFounderFacts (t : FounderShareTransfer) : List Json :=
  let fields : List String := match t.purpose with
    | .unresolved => ["purpose"]
    | .debtPayment => if t.notePayments.isSome then [] else
      (if t.principalDischarged.isNone then ["principalDischarged"] else []) ++
      (if t.creditorBasis.isNone then ["creditorBasis"] else [])
    | _ => []
  fields.map fun field => Json.mkObj [("payer",toJson t.payer),("recipient",toJson t.recipient),("field",toJson field)]

private def exampleInput : Exchange := {
  date := 20250630
  parties := [{id := 0, lots := [⟨0,.operating 0,100,40,true,20200101⟩], stockValue := 80, cash := 20}]
  holdings := [⟨0,0,80,1⟩]
}



private def bindingDispositionJson (sale : BindingOldShareDisposition)
    (saleReview : Option FormationReview) : Json :=
  let posting := (toJson sale).setObjVal! "status" (toJson "bindingOldShareDisposition")
  saleReview.elim posting (fun issue => posting.setObjVal! "saleReview" (reviewJson issue))

private def withZeroValueHistory (j : Json) (history : List (Nat × ZeroValueFact)) : Json :=
  if history.isEmpty then j else
    j.setObjVal! "zeroValueHistory" (toJson (history.map fun (owner,fact) =>
      (toJson fact).setObjVal! "owner" (toJson owner)))

private def issuanceZeroValueHistory (x : Exchange) : List (Nat × ZeroValueFact) :=
  x.parties.flatMap fun p => (p.zeroValueFacts.getD []).map (fun f => (p.id,f))

private def unpricedShareAllotmentsJson (issues : List (Nat × List (Nat × Nat))) : Json :=
  toJson (issues.map fun (issue : Nat × List (Nat × Nat)) =>
    let classes := issue.2.map fun (row : Nat × Nat) =>
      Json.mkObj [("stockClass",toJson row.1),("shares",toJson row.2)]
    Json.mkObj [("owner",toJson issue.1),("classes",toJson classes)])

private def formationJson (x : Exchange) (result : FormationResult) : Json :=
  match result with
  | .separateContractClosings first second =>
    let evidence := x.separateContractClosings.getD default
    let (early,late,unpriced) := (separateContractExchanges x evidence).toOption.getD (.ok x,.ok x,[])
    let firstView := match early with
      | .ok view => withZeroValueHistory (formationJson view first) (issuanceZeroValueHistory view)
      | .error _ => formationJson x first
    let secondView := match late with
      | .ok view => withZeroValueHistory (formationJson view second) (issuanceZeroValueHistory view)
      | .error _ => formationJson x second
    let secondFields := [("date",toJson x.date),("assessment",secondView)]
    let secondFields := if unpriced.isEmpty then secondFields else
      secondFields ++ [("unpricedShareAllotments",unpricedShareAllotmentsJson unpriced)]
    Json.mkObj [
      ("status","separateContractClosings"),
      ("firstClosing",Json.mkObj [("date",toJson evidence.firstDate),("assessment",firstView)]),
      ("secondClosing",Json.mkObj secondFields)]
  | .successiveIssue carried qualificationReview first second =>
    let issue := x.successiveIssue.getD default
    let controlFindings := Json.mkObj [
      ("originalContributors",toJson (controls (x.parties.map (·.id) ++ x.cashUnderwritings.map (·.purchaser)) x.holdings)),
      ("successorContributors",toJson (controls (issue.parties.map (·.id)) issue.holdings)),
      ("successorDirectTargetControl",toJson (successiveTargetControl x issue))]
    let fields : List (String × Json) := [
      ("status","successiveIssue"),("authority","Rev. Rul. 2003-51; §§351, 358, 362, 368(c)"),
      ("firstIssuer",toJson issue.firstIssuer),("secondIssuer",toJson issue.secondIssuer),("secondDate",toJson issue.secondDate),
      ("treatment",toJson (if qualificationReview.isSome then "ifSeparateSteps" else "determined")),
      ("qualificationReview",qualificationReview.elim Json.null reviewJson),
      ("originalFormation",formationJson x first),
      ("successorFormation",formationJson (successiveExchange issue carried x.auditSection351) second)]
    Json.mkObj (if qualificationReview.isSome then fields ++ [("controlFindings",controlFindings)] else fields)
  | .noncorporatePoolAlternatives values withoutPartial interimPartial =>
    let exactValue (n : Rat) :=
      Json.mkObj [("numerator", toJson n.num), ("denominator", toJson n.den)]
    Json.mkObj [("status","noncorporatePoolAlternatives"),("authority","§351(e)(1)(B)(vii)"),
      ("entity",toJson values.entity),("totalAssetValue",toJson values.totalAssetValue),
      ("withoutPartialInvestmentValue",exactValue values.withoutPartial),
      ("interimPartialInvestmentValue",exactValue values.interimPartial),
      ("ifNoPartialLookThrough",formationJson x withoutPartial),
      ("ifInterimLookThrough",formationJson x interimPartial)]
  | .contingentRightValueRange owner lot lower upper atLower atUpper =>
    Json.mkObj [("status","contingentRightValueRange"),("owner",toJson owner),("lot",toJson lot),
      ("lowerRightValue",toJson lower),("upperRightValue",toJson upper),
      ("atLower",formationJson x atLower),("atUpper",formationJson x atUpper)]
  | .qualifiedGainPending pending companion =>
    let rows := pending.map fun p =>
      let posting := Json.mkObj [("owner",toJson p.owner),("exchangeGain",toJson p.gain),
        ("settlementReview",reviewJson p.settlementReview)]
      let posting := p.returningIPLiability.elim posting
        (fun r => posting.setObjVal! "returningIPLiability" (toJson r))
      let posting := p.aggregateStockBasis.elim posting
        (fun b => posting.setObjVal! "aggregateStockBasis" (toJson b))
      let posting := if p.corporateBasisRanges.isEmpty then posting else
        posting.setObjVal! "corporateBasisRanges" (toJson p.corporateBasisRanges)
      let posting := if p.section357cByLot.isEmpty then posting else
        posting.setObjVal! "section357cByLot" (toJson p.section357cByLot)
      let posting := p.domesticExcess.elim posting fun d =>
        let details := posting.setObjVal! "knownLots" (toJson d.lots)
        let details := details.setObjVal! "stockClasses" (toJson (d.stockClasses.map fun (c,shares,basis) =>
          Json.mkObj [("stockClass",toJson c),("shares",toJson shares),("basis",toJson basis)]))
        let details := details.setObjVal! "bootPropertyBasis" (toJson d.bootPropertyBasis)
        let details := details.setObjVal! "corporateBootGain" (toJson d.corporateBootGain)
        let details := details.setObjVal! "distributedAssetPostings" (toJson d.distributedAssetPostings)
        let details := if d.installment.isEmpty then details else
          details.setObjVal! "installment" (toJson d.installment)
        d.corporateBootGainReview.elim details (fun r =>
          details.setObjVal! "corporateBootGainReview" (reviewJson r))
      let posting := p.corporateBasisConstraints.elim posting fun constraint =>
        posting.setObjVal! "corporateBasisConstraints" (liabilityBasisConstraintsJson constraint)
      let posting := if p.noteCollections.isEmpty then posting else
        posting.setObjVal! "noteCollections" (toJson p.noteCollections)
      withSection351Trace posting p.section351Trace
    Json.mkObj [("status","qualifiedGainPending"),("pendingPostings",toJson rows),
      ("companion",formationJson x companion)]
  | .awardAndPropertyIssue index owner s original property =>
    Json.mkObj [("status","awardAndPropertyIssue"),("authority","§351(a),(d)(1), §83"),
      ("awardIndex",toJson index),("owner",toJson owner),("propertyTerms",toJson s),
      ("originalFormation",formationJson x original),("propertyExchange",formationJson x property)]
  | .pendingFounderGift gift issue original =>
    Json.mkObj [("status","pendingFounderGift"),("gift",toJson gift),("basisReview",reviewJson issue),
      ("originalFormation",formationJson x original)]
  | .pendingFounderGiftPools pools issue original =>
    Json.mkObj [("status","pendingFounderGiftPools"),("giftPools",toJson pools),("basisReview",reviewJson issue),
      ("originalFormation",formationJson x original)]
  | .pendingIndependentAward index payer employee asset issue compensation original =>
    let j := Json.mkObj [("status","pendingIndependentAward"),("awardIndex",toJson index),("payer",toJson payer),
      ("owner",toJson employee),("asset",toJson asset),("awardReview",reviewJson issue),
      ("originalFormation",formationJson x original)]
    compensation.elim j (fun row => j.setObjVal! "knownCompensation" (toJson row))
  | .shareSurrender issuer issue rows other =>
    Json.mkObj [("status","shareSurrender"),("issuer",toJson issuer),("issue",toJson issue),("holders",toJson rows),
      ("companion",formationJson x other)]
  | .abandonedProperty losses other =>
    Json.mkObj [("status",toJson "abandonedProperty"),("losses",toJson losses),("companion",formationJson (withoutAbandonments x losses) other)]
  | .operatingAssetPurchase sales other =>
    Json.mkObj [("status","operatingAssetPurchase"),("purchases",toJson (sales.map taxableJson)),("companion",formationJson x other)]
  | .stocklessOperatingTransfer transfers issue other =>
    Json.mkObj [("status","stocklessOperatingTransfer"),("authority","§351(a)"),
      ("transfers",toJson transfers),("review",reviewJson issue),
      ("companion",formationJson (withoutStocklessOperatingTransfers x transfers) other)]
  | .stocklessReferral owners issue determined ifCashSaleOutside ifCashSaleHeld =>
    Json.mkObj [("status","pendingStocklessDisposition"),("authority","§351(a),(g); §1001"),
      ("transfers",toJson owners),("review",reviewJson issue),
      ("determinedCompanion",match determined with | some r => formationJson x r | none => Json.null),
      ("ifSeparateCashSaleAssetsExcluded",match ifCashSaleOutside with | some r => formationJson x r | none => Json.null),
      ("ifSeparateCashSaleAssetsIncluded",match ifCashSaleHeld with | some r => formationJson x r | none => Json.null)]
  | .propertyBarters sales pending other =>
    let parcelJson := fun (posting : BarterPosting) =>
      let encoded := toJson posting
      if posting.stockReceivedBasis.isSome then encoded else withoutKey "stockReceivedBasis" encoded
    Json.mkObj [("status","propertyBarters"),("barters",toJson (sales.map parcelJson)),
      ("untracedContracts",toJson (pending.map fun (owner,r) => Json.mkObj [("owner",toJson owner),("review",reviewJson r)])),
      ("companion",match other with | some r => formationJson x r | none => Json.null)]
  | .pendingPurchasedArrears owner instrument purchased excluded current issue companion ifHolderCounts needs companionReview bounds =>
    Json.mkObj ([("status",toJson "pendingPurchasedArrears"),("owner",toJson owner),
      ("instrument",toJson instrument),("purchasedArrears",toJson purchased),
      ("excludedInterestStock",toJson excluded),("currentInterest",toJson current),("review",reviewJson issue),
      ("recordsNeeded",toJson needs)] ++
      companionReview.toList.map (fun r => ("companionReview",reviewJson r)) ++
      bounds.toList.map (fun b => ("controlBounds",toJson b)) ++
      match companion, ifHolderCounts with
      | some low, some high => [("ifHolderDoesNotCount",formationJson x low),("ifHolderCounts",formationJson x high)]
      | some result, none => [("companion",formationJson x result)]
      | _, _ => [])
  | .pendingPurchasedClaims claims issue baseControl minimum maximum companionReview bounds =>
    let requests := claims.filterMap fun c => if c.recordsNeeded.isEmpty then none else
      some (Json.mkObj [("owner",toJson c.owner),("instrument",toJson c.instrument),
        ("recordsNeeded",toJson c.recordsNeeded)])
    Json.mkObj ([("status",toJson (if issue.isSome then "pendingPurchasedClaims" else "purchasedClaims")),
      ("claims",toJson claims),("baseControl",toJson baseControl),("claimRecordRequests",toJson requests)] ++
      issue.toList.map (fun r => ("review",reviewJson r)) ++
      companionReview.toList.map (fun r => ("companionReview",reviewJson r)) ++
      bounds.toList.map (fun b => ("controlBounds",toJson b)) ++
      match minimum, maximum with
      | some low, some high =>
        [("ifControlFails",formationJson x low),("ifControlPasses",formationJson x high)]
      | some result, none => [("companion",formationJson x result)]
      | _, _ => [])
  | .pendingMarketDiscount bonds issue companion =>
    let posted := bonds.map fun bond =>
      if bond.combinedCreditorRealized.isNone then withoutKey "combinedCreditorRealized" (toJson bond)
      else toJson bond
    Json.mkObj [("status",toJson "pendingMarketDiscount"),("bonds",toJson posted),("review",reviewJson issue),
      ("companion",match companion with | some value => formationJson x value | none => Json.null)]
  | .stockConduitRedemption r separate companion distribution directTaxReview =>
    let direct := if r.character == .separateSteps then Json.null else
      let amounts := [
        ("departing",toJson r.departing),("redeemedBlock",toJson r.redeemedBlock),
        ("redeemedShares",toJson r.redeemedShares),("exchangedBlocks",toJson (r.blocks.filter (·.owner != r.departing))),
        ("returnedBlock",toJson (r.blocks.find? (·.owner == r.departing))),
        ("equalizingCash",toJson r.equalizingCash)]
      Json.mkObj (amounts ++ (match directTaxReview with
        | some issue => [("treatment",toJson "pendingCrossBorderTreatment"),("taxReview",reviewJson issue),
            ("recordedDividendFindings",toJson r.constructiveDividends)] ++
            r.directValues.toList.map (fun rows => ("documentedDirectValues",toJson rows))
        | none => [("authority",toJson "§1001; Kuper v. Commissioner, 533 F.2d 152"),
            ("treatment",toJson "taxableStockExchange"),("constructiveDividends",toJson r.constructiveDividends)] ++
          (conduitDirectPostings r).toList.map (fun rows => ("participantPostings",toJson rows))))
    Json.mkObj ([("status",toJson "stockConduitRedemption"),("character",toJson r.character),
      ("shareholderExchange",direct),
      ("separateFormation",match separate with | some case => formationJson x case | none => Json.null)] ++
      (match companion with | some case => [("directCompanion",formationJson x case)] | none => []) ++
      distribution.toList.map (fun row => ("separateDistribution", match row with
        | .inl posting => toJson posting
        | .inr issue => Json.mkObj [
          ("distributionDate",toJson r.redemptionDate),("departing",toJson r.departing),
          ("distributedStockValue",toJson (r.separateDistribution.map (·.distributedStockValue))),
          ("reportedDepartingStockBasis",toJson (r.separateDistribution.map (·.departingStockBasis))),
          ("taxReview",reviewJson issue)])))
  | .inKindRedemption character direct separate issue companion directReview separateReview directObligation =>
    Json.mkObj ([("status",toJson "inKindRedemption"),("character",toJson character),
      ("shareholderExchange",redemptionOutcomeJson direct),("separateSteps",redemptionOutcomeJson separate)] ++
      (match companion with | some case => [("directCompanion",formationJson x case)] | none => []) ++
      (directObligation.toList.map fun p =>
        let json := (toJson p.payment).setObjVal! "shareholder" (toJson p.shareholder)
        let json := (json.setObjVal! "issuer" (toJson p.issuer)).setObjVal! "paymentDate" (toJson p.paymentDate)
        let json := p.unadjustedPurchasedStockCost.elim json
          (fun amount => json.setObjVal! "unadjustedPurchasedStockCost" (toJson amount))
        ("directPurchaseObligation",json)) ++
      (match directReview with | some why => [("directReview",reviewJson why)] | none => []) ++
      (match separateReview with | some why => [("separateReview",reviewJson why)] | none => []) ++
      (match issue with
       | some case => if x.parties.length > 1 || separateReview.isSome then [("separateFormation",formationJson x case)] else []
       | none => []))
  | .foreignBranchTransfer before rows =>
    Json.mkObj [("status","foreignBranchTransfer"),("formationBeforeBranchAdjustments",formationJson x before),
      ("branchPostings",toJson rows)]
  | .pendingOutboundBasis owners qs ts =>
    Json.mkObj [("status","qualifiedPendingOutboundBasis"),("pendingOwners",toJson owners),
      ("qualifiedPostings",toJson (qs.map qualifiedJson)),("taxablePostings",toJson (ts.map taxableJson))]
  | .fixedSeniorAddition q classes =>
    withSection351Trace (Json.mkObj [("status","fixedSeniorContribution"),("authority","26 USC 351, 358, 1223; FSA 200028004 issue 2 for basis; AM 2020-005 holding-period method applied to documented common components (both nonprecedential)"),
      ("owner",toJson q.owner),("corporateLots",toJson q.lots),("stockBasisIncrease",toJson q.aggregateStockBasis),
      ("classes",toJson classes)]) q.section351Trace
  | .soleOwnerAddition q blocks =>
    let unresolvedAllocation := x.holdings.length > 1 && blocks.isNone
    withSection351Trace (Json.mkObj [("status","soleOwnerContribution"),("authority","26 USC 351(a), 358, 362, 1223; Lessinger"),
      ("owner",toJson q.owner),("corporateLots",toJson q.lots),
      ("stockBasisIncrease",if unresolvedAllocation then Json.null else toJson q.aggregateStockBasis),
      ("aggregateStockBasisIncrease",toJson q.aggregateStockBasis),
      ("stockBasisAllocationReview",if unresolvedAllocation then
        reviewJson (review .missing "soleOwnerClassBasis" "§§358, 1223"
          "allocate the aggregate increase and holding-period components among the continuing share classes")
        else Json.null),
      ("priorBlocksAfter",toJson blocks)]) q.section351Trace
  | .stockSaleSeries sellers =>
    let rows := sellers.map fun (owner,r) =>
      let date := (x.stockSaleSeries.bind fun s => s.snapshot owner).map SaleSnapshot304.date
      let timing := date.toList.flatMap fun d => [("date",toJson d),("returnYear",toJson (d/10000))]
      Json.mkObj (timing ++ [("owner",toJson owner), ("result",match r with
      | .redemption p => Json.mkObj [("status","relatedRedemption"),("posting",relatedPostingJson p)]
      | .ordinarySale p => Json.mkObj [("status","taxable"),("postings",toJson [taxableJson p])]
      | .pending issue => reviewJson issue)])
    Json.mkObj [("status","stockSaleSeries"),("sellers",toJson rows)]
  | .pendingZeroControlViews owners eligible fixed distributor issue cases =>
    let rows := cases.attach.map fun ⟨(ordinary,special,witness,r),mem⟩ =>
      have := List.sizeOf_lt_of_mem mem
      Json.mkObj [
      ("ordinaryControl",toJson ordinary),("distributorControl",toJson special),
      ("exampleEligibleOwners",toJson witness),("companions",formationJson x r)]
    Json.mkObj [("status","pendingZeroControlViews"),("owners",toJson owners),("eligibleOwners",toJson eligible),
      ("fixedPropertyOwners",toJson fixed),("distributor",toJson distributor),("review",reviewJson issue),
      ("controlCases",toJson rows)]
  | .pendingZeroOwners owners issue low high =>
    let fields := [("status",toJson "pendingZeroOwners"),("owners",toJson owners),("review",reviewJson issue)]
    match high with
    | none => Json.mkObj (fields ++ [("companions",formationJson x low)])
    | some r => Json.mkObj (fields ++ [("ifNoneQualify",formationJson x low),("ifAllEligibleQualify",formationJson x r)])
  | .taxableAcquisitiveLiquidation posting =>
    let authority := if posting.section332Parent.isSome || posting.section332Members.isSome then
      "26 USC 331, 332, 334, 336, 337, 1001, 1012, 1032"
      else "26 USC 331, 334(a), 336, 1001, 1012, 1032"
    let encoded := toJson posting
    let encoded := if posting.section332Parent.isNone then withoutKey "section332Parent" encoded else encoded
    let encoded := if posting.section332Members.isNone then withoutKey "section332Members" encoded else encoded
    let encoded := if posting.deferredIntercompanyGain.isNone then withoutKey "deferredIntercompanyGain" encoded else encoded
    let encoded := if posting.targetDeductibleDebtDeduction.isNone then withoutKey "targetDeductibleDebtDeduction" encoded else encoded
    let encoded := if posting.otherPropertyDistributed.isNone then withoutKey "otherPropertyDistributed" encoded else encoded
    let keepShareholders := posting.section332Parent.isSome || posting.section332Members.isSome ||
      posting.otherPropertyDistributed.isSome || posting.shareholderPostings.length > 1 ||
      posting.shareholderPostings.any (·.blocks.length > 1)
    let encoded := if keepShareholders then
      let holdersJson := posting.shareholderPostings.map fun h =>
        let hj := toJson h
        let hj := if h.otherPropertyDistributed.isNone then withoutKey "otherPropertyDistributed" hj else hj
        if h.otherPropertyBasis.isNone then withoutKey "otherPropertyBasis" hj else hj
      encoded.setObjVal! "shareholderPostings" (toJson holdersJson)
      else withoutKey "shareholderPostings" encoded
    let encoded := if posting.lotPostings.length <= 1 then
      withoutKey "lotPostings" encoded else encoded
    Json.mkObj [("status","taxableAcquisitiveLiquidation"),
      ("authority",authority),("liquidation",encoded)]
  | .directReorganization posting companion =>
    let holdersJson := posting.shareholders.map fun h =>
      let blocksJson := h.blocks.map fun b =>
        let bj := toJson b
        let bj := if b.warrantValue.isNone then withoutKey "warrantValue" bj else bj
        let bj := if b.stockBasis.isNone then withoutKey "stockBasis" bj else bj
        if b.warrantBasis.isNone then withoutKey "warrantBasis" bj else bj
      let pendingJson := h.pendingBlocks.map fun pb =>
        if pb.warrantValue.isNone then withoutKey "warrantValue" (toJson pb) else toJson pb
      let hj := (toJson h).setObjVal! "blocks" (toJson blocksJson)
      let hj := hj.setObjVal! "pendingBlocks" (toJson pendingJson)
      let hj := if h.nonqualifiedPreferred.isNone then withoutKey "nonqualifiedPreferred" hj else hj
      if h.acquirerWarrants.isNone then withoutKey "acquirerWarrants" hj else hj
    let merger := Json.mkObj ([
      ("reorganizationType",toJson posting.reorganizationType),("target",toJson posting.target),
      ("acquirer",toJson posting.acquirer),("targetExchangeGain",toJson posting.targetExchangeGain),
      ("targetDistributionGain",toJson posting.targetDistributionGain),
      ("acquirerOwnShareGain",toJson posting.acquirerOwnShareGain),
      ("acquiredAssets",toJson posting.acquiredAssets),("shareholders",toJson holdersJson)] ++
      posting.targetDebtReview.toList.map (fun issue => ("targetDebtReview",reviewJson issue)) ++
      (if posting.acquiredBasisRanges.isEmpty then [] else
        [("acquiredBasisRanges",toJson posting.acquiredBasisRanges)]) ++
      (posting.acquiredBasisConstraints.toList.map fun c =>
        ("acquiredBasisConstraints",liabilityBasisConstraintsJson c)))
    Json.mkObj [("status","assetReorganization"),("authority",toJson ("26 USC 354, 356, 358, 361, 362, 368(a)(1)(" ++ posting.reorganizationType ++ ")")),
      ("merger",merger),("companion",match companion with | none => Json.null | some r => formationJson x r)]
  | .pendingCourtGControlGroup target issue cashSales withoutTarget withTarget =>
    Json.mkObj [("status","pendingCourtGControlGroup"),("target",toJson target),("review",reviewJson issue),
      ("cashSales",toJson (cashSales.map taxableJson)),
      ("withoutTarget",formationJson x withoutTarget),("withTarget",formationJson x withTarget)]
  | .forwardTriangular target survivor parent lots issue companion parentBasisAfter =>
    Json.mkObj ([("status",toJson "forwardTriangularMerger"),("target",toJson target),("survivor",toJson survivor),
      ("parent",toJson parent),("lots",toJson lots),("directSection351Exchange",toJson false),
      ("route",match issue with
        | none => toJson "§368(a)(1)(A), (a)(2)(D)"
        | some r => reviewJson r),
      ("targetExchangeGain",toJson (if issue.isNone then some (0 : Nat) else none)),
      ("companion",formationJson x companion)] ++
      parentBasisAfter.toList.map (fun b => ("parentBasisAfter",toJson b)))
  | .reverseTriangular target mergedSubsidiary parent lots issue companion parentBasisAfter =>
    Json.mkObj ([("status",toJson "reverseTriangularMerger"),("target",toJson target),("survivor",toJson target),
      ("mergedSubsidiary",toJson mergedSubsidiary),("parent",toJson parent),("lots",toJson lots),
      ("directSection351Exchange",toJson false),
      ("route",match issue with
        | none => toJson "§368(a)(1)(A), (a)(2)(E)"
        | some r => reviewJson r),
      ("targetExchangeGain",toJson (if issue.isNone then some (0 : Nat) else none)),
      ("companion",formationJson x companion)] ++
      parentBasisAfter.toList.map (fun b => ("parentBasisAfter",toJson b)))
  | .typeBReorganization target acquirer posting issue companion =>
    let postingJson := posting.map fun p =>
      let j := if p.parent.isNone then withoutKey "parent" (toJson p) else toJson p
      if p.parentBasisInAcquirerAfter.isNone then withoutKey "parentBasisInAcquirerAfter" j else j
    Json.mkObj ([("status",toJson "typeBReorganization"),("target",toJson target),
      ("acquirer",toJson acquirer),("directSection351Exchange",toJson false),
      ("route",match issue with
        | none => toJson "§368(a)(1)(B)"
        | some r => reviewJson r)] ++
      postingJson.toList.map (fun p => ("posting",p)) ++
      match companion with
      | none => []
      | some c => [("companion",formationJson x c)])
  | .typeERecapitalization issuer posting issue companion =>
    let postingJson := posting.map fun p =>
      let holdersJson := p.shareholders.map fun h =>
        let blocksJson := h.blockPostings.map fun b =>
          let bj := toJson b
          let bj := if b.warrantValue.isNone then withoutKey "warrantValue" bj else bj
          if b.warrantBasis.isNone then withoutKey "warrantBasis" bj else bj
        let pendingJson := h.pendingBlocks.map fun pb =>
          if pb.warrantValue.isNone then withoutKey "warrantValue" (toJson pb) else toJson pb
        let hj := (toJson h).setObjVal! "blockPostings" (toJson blocksJson)
        let hj := hj.setObjVal! "pendingBlocks" (toJson pendingJson)
        let hj := if h.nonqualifiedPreferred.isNone then withoutKey "nonqualifiedPreferred" hj else hj
        let hj := if h.acquirerWarrants.isNone then withoutKey "acquirerWarrants" hj else hj
        let hj := if h.accruedInterestIncome.isNone then withoutKey "accruedInterestIncome" hj else hj
        let hj := if h.accruedInterestBasis.isNone then withoutKey "accruedInterestBasis" hj else hj
        if h.nonqualifiedPreferredNonrecognition.isNone then withoutKey "nonqualifiedPreferredNonrecognition" hj else hj
      (toJson p).setObjVal! "shareholders" (toJson holdersJson)
    Json.mkObj ([("status",toJson "typeERecapitalization"),("issuer",toJson issuer),
      ("directSection351Exchange",toJson false),
      ("route",match issue with
        | none => toJson "§368(a)(1)(E)"
        | some r => reviewJson r)] ++
      postingJson.toList.map (fun p => ("posting",p)) ++
      match companion with
      | none => []
      | some c => [("companion",formationJson x c)])
  | .typeFReorganization target acquirer posting issue companion =>
    let postingJson := posting.map fun p =>
      let j := if p.separateDistributions.isNone then withoutKey "separateDistributions" (toJson p) else toJson p
      if p.totalSeparateDistribution.isNone then withoutKey "totalSeparateDistribution" j else j
    Json.mkObj ([("status",toJson "typeFReorganization"),("target",toJson target),
      ("acquirer",toJson acquirer),("directSection351Exchange",toJson false),
      ("route",match issue with
        | none => toJson "§368(a)(1)(F)"
        | some r => reviewJson r)] ++
      postingJson.toList.map (fun p => ("posting",p)) ++
      match companion with
      | none => []
      | some c => [("companion",formationJson x c)])
  | .triangularTypeC target acquiringSubsidiary parent posting issue companion =>
    let postingJson := posting.map fun p =>
      let j := if p.parentBasisInSubsidiaryAfter.isNone then withoutKey "parentBasisInSubsidiaryAfter" (toJson p) else toJson p
      match p.shareholders with
      | none => withoutKey "shareholders" j
      | some shs => j.setObjVal! "shareholders" (toJson (shs.map fun h =>
        if h.nonqualifiedPreferred.isNone then withoutKey "nonqualifiedPreferred" (toJson h) else toJson h))
    Json.mkObj ([("status",toJson "triangularTypeCMerger"),("target",toJson target),
      ("acquiringSubsidiary",toJson acquiringSubsidiary),("parent",toJson parent),
      ("directSection351Exchange",toJson false),
      ("route",match issue with
        | none => toJson "§368(a)(1)(C), (a)(2)(C)"
        | some r => reviewJson r)] ++
      postingJson.toList.map (fun p => ("posting",p)) ++
      match companion with
      | none => []
      | some c => [("companion",formationJson x c)])
  | .separateForeignAsset owner recipient lot withoutCandidate withCandidate =>
    Json.mkObj ([("status",toJson "foreignAssetTransfer"),("foreignTransfer",Json.mkObj [
      ("status","outsideDomesticScope"),("authority","§367"),("owner",toJson owner),
      ("recipient",toJson recipient),("lot",toJson lot)])] ++
      match withCandidate with
      | none => [("companion",formationJson x withoutCandidate)]
      | some r => [("ifNoDomesticPropertyExchange",formationJson x withoutCandidate),
        ("ifDomesticPropertyExchange",formationJson x r)])
  | .pendingNoteSources first rows => (formationJson x first).setObjVal! "paymentsWithUnknownSourceBasis" (toJson rows)
  | .pendingOrdinary355Control distributor ordinaryOwners issue known low high =>
    Json.mkObj [("status","pendingOrdinary355Control"), ("distributor",toJson distributor),
      ("ordinaryOwners",toJson ordinaryOwners), ("review",reviewJson issue),
      ("distributorPosting",formationJson x known),
      ("ifOrdinaryFails",match low with | none => Json.null | some r => formationJson x r),
      ("ifOrdinaryPasses",match high with | none => Json.null | some r => formationJson x r)]
  | .pendingDebtAllocation first rows issue =>
    Json.mkObj [("status","pendingDebtAllocation"),("code",toJson issue.code),("review",reviewJson issue),
      ("formation",formationJson x first),("unallocatedPayments",toJson rows)]
  | .courtAttributeReductions plan years pending =>
    let j := (formationJson x plan).setObjVal! "attributeReductions" (toJson years)
    j.setObjVal! "attributeReviews" (toJson (pending.map fun (owner,why) =>
      Json.mkObj [("debtor",toJson owner),("review",reviewJson why)]))
  | .courtPlan typeG payments remainder =>
    let payments := payments.map fun p =>
      let j := withoutKey "creditorBasisReview" (toJson p)
      let j := match p.initialDeemedStockBasis with
        | none => withoutKey "initialDeemedStockBasis" j
        | some init => if init.initialWarrantBasis.isNone then
            j.setObjVal! "initialDeemedStockBasis" (withoutKey "initialWarrantBasis" (toJson init))
          else j
      let j := match p.finalDeemedStockBasis with
        | none => withoutKey "finalDeemedStockBasis" j
        | some fin => if fin.finalWarrantBasis.isNone then
            j.setObjVal! "finalDeemedStockBasis" (withoutKey "finalWarrantBasis" (toJson fin))
          else j
      let j := match p.replacementSecurity with
        | some rs => if rs.deemedStockRecapitalization.isNone then
            j.setObjVal! "replacementSecurity" (withoutKey "deemedStockRecapitalization" (toJson rs))
          else j
        | none => j
      match p.creditorBasisReview with
      | some issue => j.setObjVal! "creditorBasisReview" (reviewJson issue)
      | none => j
    Json.mkObj [("status","courtPlan"),("authority","26 USC 351(e)(2)"),("typeG",toJson typeG),
                ("creditorPayments",toJson payments),("remainingExchange",formationJson x remainder)]
  | .cashDebtInstrumentPurchase seller lot obligor sale issue portfolioReview companion ifExcluded =>
    let sold := sale.map fun p => Json.mkObj [
      ("buyer",toJson p.buyer),("obligor",toJson p.obligor),("closing",toJson p.closing),
      ("recognizedGain",toJson p.recognizedGain),("buyerBasis",toJson p.buyerBasis),
      ("marketDiscountOrdinary",toJson p.marketDiscountOrdinary),
      ("marketDiscountReview",toJson (p.marketDiscountReview.map reviewJson))]
    let j := Json.mkObj [("status","cashDebtInstrumentPurchase"),("seller",toJson seller),
      ("lot",toJson lot),("obligor",toJson obligor),("sale",toJson sold),("review",toJson (issue.map reviewJson))]
    match ifExcluded with
    | none => j.setObjVal! "formation" (formationJson x companion)
    | some other =>
      let j := j.setObjVal! "portfolioReview" (toJson (portfolioReview.map reviewJson))
      let j := j.setObjVal! "ifDebtIncluded" (formationJson x companion)
      j.setObjVal! "ifDebtExcluded" (formationJson x other)
  | .cashNoncorporateInterestPurchase e sellerReview portfolioReview companion ifExcluded =>
    let seller := Json.mkObj [("owner",toJson e.seller),("lot",toJson e.lot),
      ("buyer",toJson e.buyer),("entity",toJson e.entity),("closing",toJson e.closing),
      ("section351","outsideSection351"),("authority","§351(a)"),("review",reviewJson sellerReview)]
    let j := Json.mkObj [("status","cashNoncorporateInterestPurchase"),("seller",seller)]
    match ifExcluded with
    | none => j.setObjVal! "formation" (formationJson x companion)
    | some other =>
      let j := j.setObjVal! "portfolioReview" (toJson (portfolioReview.map reviewJson))
      let j := j.setObjVal! "ifInterestIncluded" (formationJson x companion)
      j.setObjVal! "ifInterestExcluded" (formationJson x other)
  | .bindingOldShareDisposition sale saleReview => bindingDispositionJson sale saleReview
  | .stockPurchaseWithFormation purchase formation =>
    Json.mkObj [("status","stockPurchaseWithFormation"),("stockPurchase",formationJson x purchase),
                ("formation",formationJson x formation)]
  | .cashSalesPendingFormation sales issue =>
    Json.mkObj [("status","cashSalesPendingFormation"),("taxablePostings",toJson (sales.map taxableJson)),("review",reviewJson issue)]
  | .principalUnderwriting issuance resales =>
    Json.mkObj [("status","principalUnderwriting"),("issuance",formationJson x issuance),("resales",toJson resales)]
  | .undeterminedLeg issue => reviewJson issue
  | .pendingRedemptionBasis postings seller minBasis maxBasis issue taxable =>
    Json.mkObj [("status","qualifiedPendingRedemptionBasis"),("owner",toJson seller),
      ("preRedemptionPostings",toJson (postings.map qualifiedJson)),("taxablePostings",toJson (taxable.map taxableJson)),("remainingBasisLower",toJson minBasis),
      ("remainingBasisUpper",toJson maxBasis),("review",reviewJson issue)]
  | .pendingJointNoteCompanionCost owner fee beforeCost gain assetBasis issue =>
    Json.mkObj [("status","pendingJointNoteCompanionCost"),("affectedOwner",toJson owner),("unclassifiedCost",toJson fee),
      ("beforeCost",formationJson x beforeCost),("invariantGain",toJson gain),("corporateBasisRanges",toJson assetBasis),
      ("review",reviewJson issue)]
  | .pendingPurchaseDateControl owner lot cash date recorded connected exchange gain dividend issue =>
    let routeName := fun r : AcquisitionRoute => match r with
      | .ordinary => "ordinary"
      | .brotherSister => "brotherSister"
      | .subsidiary => "subsidiary"
    Json.mkObj [("status","pendingPurchaseDateControl"),("owner",toJson owner),("lot",toJson lot),
      ("cashPrice",toJson cash),("purchaseDate",toJson date),
      ("recordedRoute",toJson (routeName recorded)),("candidateRoute",toJson (routeName connected)),
      ("exchangeTreatment",toJson exchange),("sellerRealizedGain",toJson gain),
      ("commonDividend",toJson dividend),("review",reviewJson issue)]
  | .pendingJointNotePrice bounds issue =>
    Json.mkObj [("status","pendingJointNotePrice"),("jointNotePriceBounds",toJson bounds),("review",reviewJson issue)]
  | .pendingJointRedemption owner lots issue =>
    let rows := lots.map fun (lot,recognized,corporateBasis) =>
      Json.mkObj [("lot",toJson lot),("recognized",toJson recognized),("corporateBasis",toJson corporateBasis)]
    Json.mkObj [("status","pendingJointRedemption"),("owner",toJson owner),
      ("assetResults",toJson rows),("review",reviewJson issue)]
  | .relatedRedemption posting =>
    Json.mkObj [("status","relatedRedemption"),("authority","26 USC 351(h)(5), 304, 302"),("posting",relatedPostingJson posting)]
  | .otherTreatment authority => Json.mkObj [("status","otherTreatment"),("authority",toJson authority)]
  | .taxable authority postings =>
    Json.mkObj [("status","taxable"),("authority",toJson authority),("postings",toJson (postings.map taxableJson))]
  | .mixed qualified taxable =>
    let authority := if x.parties.any (·.nominalForQualification) then
      "26 USC 351(a); 26 CFR 1.351-1(a)(1)(ii)" else if x.qualified355ControlTable.isSome then "26 USC 351(c)(2)" else "26 USC 351(a),(b); 26 CFR 1.351-1(a)(1)"
    Json.mkObj [("status","mixed"),("authority",if x.parties.any (fun p => p.investmentContract.any (·.protects)) then authority ++ "; 26 USC 351(e)(1); TRA 1997 §1002(b)(2)" else authority),
                ("qualifiedPostings",toJson (qualified.map qualifiedJson)),("taxablePostings",toJson (taxable.map taxableJson))]
  | .pendingFounderFormation qs ts known =>
    Json.mkObj [("status","pendingFounderCharacterization"),("qualifiedIssuance",toJson (qs.map qualifiedJson)),
                ("taxableIssuance",toJson (ts.map taxableJson)),("knownFounderTransfers",toJson known),("missingFacts",toJson (x.founderTransfers.flatMap missingFounderFacts))]
  | .qualifiedPending issuance known =>
    Json.mkObj [("status","qualifiedPendingCharacterization"),("authority","26 CFR 1.351-1(b)"),
                ("formationPostings",toJson (issuance.map qualifiedJson)),("knownFounderTransfers",toJson known),("founderTransfers",toJson x.founderTransfers),
                ("inputAmountDenominator",1),("missingFacts",toJson (x.founderTransfers.flatMap missingFounderFacts))]
  | .qualified postings =>
    Json.mkObj [("status","qualified"),("authority","26 USC 351, 357, 358, 362"),("postings",toJson (postings.map qualifiedJson))]

termination_by sizeOf result
decreasing_by all_goals simp_all +arith <;> omega

/-- The complete public tax determination and its optional return attachment. -/
structure PublicFormationResponse where
  determination : Json
  filing : Option Json

private def PublicFormationResponse.toJson (r : PublicFormationResponse) : Json :=
  match r.filing with
  | none => r.determination
  | some f => r.determination.setObjVal! "reporting" f

/-- Attaching a statement or a filing review to a well-formed public JSON object
preserves every other field, including fields the caller did not request. -/
theorem PublicFormationResponse.filing_preserves_field (fields : Std.TreeMap.Raw String Json)
    (valid : fields.WF) (filing : Option Json) (key : String) (distinct : key ≠ "reporting") :
    ((⟨.obj fields, filing⟩ : PublicFormationResponse).toJson).getObjVal? key =
      (Json.obj fields).getObjVal? key := by
  cases filing with
  | none => rfl
  | some f =>
    have preserved : (fields.insert "reporting" f)[key]? = fields[key]? := by
      rw [Std.TreeMap.Raw.getElem?_insert valid, ite_eq_right (fun h => distinct (Std.compare_eq_iff_eq.mp h).symm)]
    simp only [PublicFormationResponse.toJson, Json.setObjVal!, Json.getObjVal?,
      Std.TreeMap.Raw.get?_eq_getElem?, preserved]

private def assessmentWithFiling (x : Exchange) (audit : Bool) (filing : Option ReportingFacts) :
    PublicFormationResponse :=
  match assessExact x with
  | .error issue => ⟨reviewJson issue, none⟩
  | .ok exact =>
    let assessmentInputs := scaleExchange exact.denominator x
    let context := if x.separateContractClosings.isSome then assessmentInputs else x
    let j := (formationJson context exact.result).setObjVal! "amountDenominator" (toJson exact.denominator)
    let saleEvidence := x.bindingOldShareSale.map (fun sale => ("bindingOldShareSale",sale))
    let saleEvidence := saleEvidence.orElse (fun _ => x.bindingNewShareSale.map
      (fun (row : BindingNewShareSale) => ("bindingNewShareSale",row.sale)))
    let j := match audit, saleEvidence with
      | true, some (label,sale) => j.setObjVal! label (Json.mkObj [
          ("seller",toJson sale.seller), ("buyer",toJson sale.buyer),
          ("stockClass",toJson sale.stockClass), ("shares",toJson sale.shares),
          ("cashPaidToSeller",toJson (sale.cashPaidToSeller * exact.denominator)),
          ("agreementDate",toJson x.agreementDate), ("settledOn",toJson sale.settledOn),
          ("closingReference",toJson sale.closingReference)])
      | _, _ => j
    let j := match x.bindingOldShareSale,exact.result with
      | _, .stockPurchaseWithFormation (.bindingOldShareDisposition ..) _ => j
      | some evidence, _ =>
        if evidence.taxFacts.isNone then j else
          let (sale,why) := (evidence.scaleAmounts exact.denominator).disposition
          j.setObjVal! "bindingOldShareDisposition" (bindingDispositionJson sale why)
      | _, _ => j
    let j := withZeroValueHistory j exact.zeroValueHistory
    let report := filing.map fun facts =>
      match formationFiling x exact.result facts exact.denominator with
      | .ok r => filingJson r
      | .error issue => reviewJson issue
    let report := match exact.result, assessmentInputs.successiveIssue with
      | .successiveIssue carried qualification first second, some issue =>
        let assessmentFiling (physical : Exchange) (result : FormationResult) (facts : ReportingFacts) :=
          match formationFiling physical result facts exact.denominator 1 with
          | .ok r => filingJson {r with amountDenominator := exact.denominator}
          | .error problem => reviewJson problem
        let successor := successiveExchange issue carried x.auditSection351
        let later := issue.reporting.map fun facts =>
          if let .undeterminedLeg problem := second then reviewJson problem
          else assessmentFiling successor second facts
        if qualification.isSome then
          let originalIssue := {assessmentInputs with integration := .independent, successiveIssue := none}
          let original := filing.map (assessmentFiling originalIssue first)
          let separate := (original.map (fun r => ("originalFiling",r))).toList ++
            (later.map (fun r => ("successorFiling",r))).toList
          if separate.isEmpty then report else
            some ((report.getD (Json.mkObj [])).setObjVal! "ifSeparateSteps" (Json.mkObj separate))
        else match later with
          | some r => some ((report.getD (Json.mkObj [])).setObjVal! "successorFiling" r)
          | none => report
      | _, _ => report
    let report := match exact.result, assessmentInputs.separateContractClosings with
      | .separateContractClosings first second, some evidence =>
        match separateContractExchanges assessmentInputs evidence with
        | .error issue => some (reviewJson issue)
        | .ok (early,late,_) =>
          let closing (view : Exchange) (result : FormationResult) (facts : ReportingFacts) :=
            match formationFiling view result facts exact.denominator 1 with
            | .ok r => filingJson {r with amountDenominator := exact.denominator}
            | .error issue => reviewJson issue
          let earlier := evidence.firstReporting.map fun f => match early with
            | .ok view => closing view first f
            | .error issue => reviewJson issue
          let later := filing.map fun f => match late with
            | .ok view => closing view second f
            | .error issue => reviewJson issue
          let reports := (earlier.map fun r => ("firstClosing",r)).toList ++
            (later.map fun r => ("secondClosing",r)).toList
          if reports.isEmpty then none else some (Json.mkObj reports)
      | _, _ => report
    ⟨j, report⟩

def publicFormationResponse (x : Exchange) (audit : Bool) : PublicFormationResponse :=
  assessmentWithFiling {x with reporting := none} audit x.reporting

/-- Every successfully decoded exchange has the same complete tax determination
under any two sets of return facts, including missing or inconsistent filing facts. -/
theorem publicFormationResponse_filing_independent (x : Exchange) (audit : Bool)
    (first second : Option ReportingFacts) :
    (publicFormationResponse {x with reporting := first} audit).determination =
      (publicFormationResponse {x with reporting := second} audit).determination := by
  suffices same : ∀ (clean : Exchange),
      (assessmentWithFiling clean audit first).determination =
        (assessmentWithFiling clean audit second).determination from same {x with reporting := none}
  intro clean
  unfold assessmentWithFiling
  cases assessExact clean <;> rfl

private def decodeFiling (raw : Json) : Except String (Option ReportingFacts) := do
  let facts : Option ReportingFacts ← fromJson? raw
  checkInputKeys raw (toJson facts) "$.reporting"
  return facts

private def assessWithFilingInput (x : Exchange) (audit : Bool) (raw : Json) : PublicFormationResponse :=
  match decodeFiling raw with
  | .ok facts => publicFormationResponse {x with reporting := facts} audit
  | .error detail =>
    let result := publicFormationResponse {x with reporting := none} audit
    let issue := review .invalid "reportingInput" "Reg. §1.351-3(a),(b)"
      ("correct the return attachment fields: " ++ detail)
    {result with filing := some (reviewJson issue)}

/-- Even an undecodable return attachment preserves the complete economic
determination. The economic exchange itself must still decode successfully. -/
theorem filingInput_preserves_determination (x : Exchange) (audit : Bool) (raw : Json) :
    (assessWithFilingInput x audit raw).determination =
      (publicFormationResponse {x with reporting := none} audit).determination := by
  unfold assessWithFilingInput
  cases decodeFiling raw with
  | error _ => rfl
  | ok facts => exact publicFormationResponse_filing_independent x audit facts none

private def readPublicFormation (source : String) (audit : Bool) : Except String PublicFormationResponse := do
  let input ← Json.parse source
  let economic ← readExchange (withoutKey "reporting" input)
  let x := {economic with auditSection351 := if audit then some true else none}
  return assessWithFilingInput x audit (input.getObjValD "reporting")

def formationCLI (args : List String) : IO UInt32 := do
  if args == ["--example"] then
    IO.println (withoutKey "bindingNewShareSale" (withoutKey "bindingOldShareSale" (withoutKey "auditSection351" (toJson exampleInput)))).pretty
    return 0
  if args == ["--help"] then
    IO.println "corp351 [--v1] [input.json]   Read a 2025 exchange from a file or stdin. --example prints a complete input. --v1 includes the evaluated Section 351 control and consideration trace."
    return 0
  let audit := args.contains "--v1"
  let source ← match args.filter (· != "--v1") with
    | [] => (← IO.getStdin).readToEnd
    | [file] => IO.FS.readFile file
    | _ => IO.eprintln "usage: corp351 [input.json | --example]" *> pure ""
  match readPublicFormation source audit with
  | .error message => IO.eprintln message; return 2
  | .ok response =>
    let output := response.toJson
    IO.println output.pretty
    return 0

end Legal.USTax.Corporate

def main := Legal.USTax.Corporate.formationCLI
