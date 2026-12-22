import LegalProofs.USTax.Corporate.ExactFormation

namespace Legal.USTax.Corporate

structure Statement351 where
  title : String
  subject : ReportTaxpayer
  attachToReturns : List Nat
  /-- Acquirer on a transferor statement, significant transferors on a corporate statement. -/
  counterparties : List ReportTaxpayer
  transferDates : List Nat
  property : Option ReportTotals
  grandfatheredProperty : Option ReportAmount
  rulings : List ReportRuling
  deriving Repr, BEq

structure StatementSet351 where
  transferorStatements : List Statement351
  corporationStatement : Option Statement351
  corporationExceptionReturns : List Nat
  permanentRecords : List String
  /-- Divide statement amounts by this number to recover original input units. -/
  amountDenominator : Nat := 1
  /-- Internal evidence when attachments replace the entire corporate statement. -/
  exemptCorporateStatement : Option Statement351 := none
  deriving Repr, BEq

structure RedemptionFilingView where
  statements : Option StatementSet351 := none
  issue : Option FormationReview := none
  deriving Repr, BEq

structure RedemptionFilingAlternatives where
  shareholderExchange : RedemptionFilingView
  separateSteps : RedemptionFilingView
  deriving Repr, BEq

structure SaleClosingFiling where
  sellers : List Nat
  statements : Option StatementSet351
  issue : Option FormationReview
  deriving Repr, BEq

structure AwardPriceClosingFiling where
  transferIndex : Nat
  closingDate : Nat
  statements : Option StatementSet351
  issue : Option FormationReview
  deriving Repr, BEq

/-- Known pre-transfer category amounts for one taxpayer whose complete
statement still depends on the identified unsettled property. -/
structure PartialTransferorStatement351 where
  owner : Nat
  statement : Statement351
  issue : FormationReview
  deriving Repr, BEq

/-- The top-level statement set belongs to the actual contribution.
A companion and its deemed contribution can be resolved independently. -/
structure Filing351 extends StatementSet351 where
  deemedContribution : Option StatementSet351 := none
  deemedReview : Option FormationReview := none
  actualReview : Option FormationReview := none
  saleClosings : Option (List SaleClosingFiling) := none
  redemptionAlternatives : Option RedemptionFilingAlternatives := none
  partialTransferorStatements : List PartialTransferorStatement351 := []
  awardProperty : Option StatementSet351 := none
  awardPropertyReview : Option FormationReview := none
  awardPriceProperty : Option StatementSet351 := none
  awardPricePropertyReview : Option FormationReview := none
  awardPriceClosings : Option (List AwardPriceClosingFiling) := none
  deriving Repr, BEq

private def emptyStatements : StatementSet351 := ⟨[],none,[],[],1,none⟩

private def withoutCorporateStatement (statements : StatementSet351) : StatementSet351 :=
  {statements with corporationStatement := none, corporationExceptionReturns := [], exemptCorporateStatement := none}

private def compoundReportReason :=
  "establish each reportable §351 leg, date and recognized property category for the compound exchange"

private def compoundReport := review .gap "compoundReporting" "Reg. §1.351-3(a)–(f)" compoundReportReason

private structure OwnerReportProperty where
  owner : Nat
  categories : ReportTotals
  aggregate : ReportAmount

private def reportIdentityIssue := review .invalid "reportIdentity" "Reg. §1.351-3(a),(b)"
  "identify the acquirer and participating owners, their returns, and each private ruling once"

private def orphanAwardFiling := review .invalid "orphanAwardFiling" "Reg. §1.351-3(a),(b)"
  "identify the separate employee property subscription for these return records"

private def validTaxpayer (t : ReportTaxpayer) :=
  !t.name.trimAscii.isEmpty && !t.taxId.any (fun id => id.trimAscii.isEmpty) &&
  !t.returns.isEmpty && (t.cfcShareholderReturns.getD []).Nodup

private def validateReportedOwners (x : Exchange) (f : ReportingFacts) : Except FormationReview Unit := do
  if !(f.transferors.map (·.owner)).Nodup || f.transferors.any (fun t => !x.parties.any (·.id == t.owner)) then
    throw reportIdentityIssue

private def validateReportClasses (x : Exchange) (f : ReportingFacts) : Except FormationReview Unit := do
  let classes := f.classes.map (·.stockClass)
  if !classes.Nodup || !classes.all (fun c => x.holdings.any (·.stockClass == c)) then
    throw (review .invalid "reportClasses" "Reg. §1.351-3(d)" "identify each reported outstanding stock class only once")

private def reportClassEvidence := review .missing "reportClassEvidence" "Reg. §1.351-3(d)"
  "supply the unresolved listing venue or value per share when the ownership threshold can change"

/-- Per-class bounds survive every nonnegative choice of share prices. -/
private theorem unpricedClassBounds (leftWeight rightWeight : Nat)
    (classes : List (Nat × Nat × Nat))
    (bound : ∀ row ∈ classes, leftWeight*row.1 ≤ rightWeight*row.2.1) :
    leftWeight*((classes.map (fun row => row.1*row.2.2)).sum) ≤
      rightWeight*((classes.map (fun row => row.2.1*row.2.2)).sum) := by
  induction classes with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    apply Nat.add_le_add
    · simpa [Nat.mul_assoc] using Nat.mul_le_mul_right row.2.2 (bound row (List.mem_cons_self ..))
    · exact ih (fun entry mem => bound entry (List.mem_cons_of_mem _ mem))

/-- Unknown values are nonnegative weights of the observed share fractions
in the unpriced classes. A vote finding or an invariant bound across every
such weight can establish the result without a price for each class. -/
private def incompleteClassSignificance (x : Exchange) (f : ReportingFacts) (owner : Nat)
    (rule : Option MixedListingRule) : Option Bool := Id.run do
  let held := x.holdings.filter (·.owner == owner)
  if held.isEmpty then return some false
  let classFacts := fun id => f.classes.find? (·.stockClass == id)
  let unknown := ((x.holdings.filter fun h => (classFacts h.stockClass).isNone).map (·.stockClass)).eraseDups
  let votes := fun (hs : List Holding) => (hs.map fun h => h.shares*h.votesPerShare).sum
  let priced := fun (hs : List Holding) => (hs.map fun h =>
    h.shares * ((classFacts h.stockClass).elim 0 ReportClass.valuePerShare)).sum
  let unpricedShares := fun (hs : List Holding) c => ((hs.filter (·.stockClass == c)).map (·.shares)).sum
  let test := fun pct =>
    if reportThreshold pct (votes held) (votes x.holdings) 0 0 then some true
    else if priced x.holdings == 0 then
      if unknown.all (fun c => unpricedShares x.holdings c == 0 ||
          100*unpricedShares held c < pct*unpricedShares x.holdings c) then some false else none
    else if pct*priced x.holdings ≤ 100*priced held && unknown.all (fun c =>
        pct*unpricedShares x.holdings c ≤ 100*unpricedShares held c) then some true
    else if 100*priced held < pct*priced x.holdings && unknown.all (fun c =>
        100*unpricedShares held c ≤ pct*unpricedShares x.holdings c) then some false
    else none
  if let some finding := rule then return test (if finding == .publicThreshold then 5 else 1)
  if held.all (fun h => (classFacts h.stockClass).any (·.venue != .neither)) then return test 5
  if held.all (fun h => (classFacts h.stockClass).any (·.venue == .neither)) then return test 1
  let privateResult := test 1
  return if privateResult == test 5 then privateResult else none

/-- Under §1.351-3(b), all transferred property enters the corporate totals.
Only significant transferors need taxpayer and return details. -/
private def reportingTaxpayer (x : Exchange) (f : ReportingFacts) (owner : Nat) :
    Except FormationReview (Option ReportTaxpayer) := do
  let record := f.transferors.find? (·.owner == owner)
  let mixed := record.bind (·.mixedListingRule)
  if mixed.isSome then
    let held := x.holdings.filter (·.owner == owner)
    let venues := held.filterMap fun h => (f.classes.find? (·.stockClass == h.stockClass)).map (·.venue)
    if !venues.contains .neither || !venues.any (· != .neither) then
      if venues.length != held.length then throw reportClassEvidence
      throw (review .invalid "reportMixedRule" "Reg. §1.351-3(d)" "a mixed listing finding needs both listed and unlisted holdings for the identified owner")
  let classesComplete := x.holdings.all (fun h => f.classes.any (·.stockClass == h.stockClass))
  let significant ← if classesComplete then
    match significantOwner owner x.holdings f.classes mixed with
    | some result => pure result
    | none => throw (review .missing "mixedListingThreshold" "Reg. §1.351-3(d)" "resolve the applicable listing threshold for this holder of both traded and unlisted stock")
  else
    match incompleteClassSignificance x f owner mixed with
    | some result => pure result
    | none => throw reportClassEvidence
  if !significant then return none
  let some t := record | throw reportIdentityIssue
  if !validTaxpayer t.taxpayer then throw reportIdentityIssue
  return some t.taxpayer

private def makeStatement (transferor : Bool) (p : ReportTaxpayer) (returns : List Nat)
    (others : List ReportTaxpayer) (date : Nat) (totals : ReportTotals) (historical : Option ReportAmount) (rulings : List ReportRuling) :
    Statement351 :=
  let id := p.name ++ p.taxId.elim "" (fun t => " " ++ t)
  let title := if transferor then "STATEMENT PURSUANT TO § 1.351-3(a) BY " ++ id ++ ", A SIGNIFICANT TRANSFEROR"
    else "STATEMENT PURSUANT TO § 1.351-3(b) BY " ++ id ++ ", A TRANSFEREE CORPORATION"
  ⟨title,p,returns,others,[date],if historical.isSome then none else some totals,historical,rulings⟩

private def reportAttachmentIssue := review .invalid "reportAttachment" "Reg. §1.351-3(c)"
  "a complete attached significant-transferor statement must be on this corporation or shareholder return for the same exchange"

private def statementSet (x : Exchange) (f : ReportingFacts) (transfers : List OwnerReportProperty) :
    Except FormationReview StatementSet351 := do
  if f.grandfatheredAgreement && x.agreementDate.any (· ≥ 20160328) then
    throw (review .invalid "historicAgreementDate" "Reg. §1.351-3(f)" "the continuously binding agreement must predate March 28, 2016")
  validateReportedOwners x f
  if !validTaxpayer f.acquirer || !transfers.all (fun q => x.parties.any (·.id == q.owner)) ||
      !(f.rulings.map (·.controlNumber)).Nodup || f.rulings.any (fun r =>
      !calendarDate r.date || r.controlNumber.trimAscii.isEmpty) then throw reportIdentityIssue
  validateReportClasses x f
  let mut totals : ReportTotals := {}
  let mut aggregate : ReportAmount := {}
  let mut statements := []
  for q in transfers do
    let taxpayer ← reportingTaxpayer x f q.owner
    totals := totals.add q.categories
    aggregate := aggregate.add q.aggregate
    if let some t := taxpayer then
      statements := statements ++ [makeStatement true t t.returns [f.acquirer] x.date q.categories
        (if f.grandfatheredAgreement then some q.aggregate else none) f.rulings]
  let companyReturns := f.acquirer.returns
  if !f.completeAttachmentsOn.Nodup || !f.completeAttachmentsOn.all (fun id =>
      companyReturns.contains id && statements.any (fun s => s.attachToReturns.contains id)) then
    throw reportAttachmentIssue
  let outstanding := companyReturns.filter (fun id => !f.completeAttachmentsOn.contains id)
  let full := makeStatement false f.acquirer companyReturns (statements.map (·.subject)) x.date totals
    (if f.grandfatheredAgreement then some aggregate else none) f.rulings
  let corp := if outstanding.isEmpty then none else some {full with attachToReturns := outstanding}
  return ⟨statements,corp,f.completeAttachmentsOn,
    ["amount, adjusted basis and fair market value of each transferred property",
     "facts concerning liabilities assumed or extinguished in the exchange"],1,
    if outstanding.isEmpty then some full else none⟩


structure ExcludedProperty where
  owner : Nat
  lot : Nat
  amount : ReportAmount

/-- Subtract identified property outside the reported exchange, in common units. -/
def ReportAmount.remaining (whole sold : ReportAmount) : ReportAmount :=
  ⟨whole.marketValue-sold.marketValue,whole.adjustedBasis-sold.adjustedBasis⟩

theorem ReportAmount.remaining_add_excluded (whole sold : ReportAmount)
    (hv : sold.marketValue ≤ whole.marketValue) (hb : sold.adjustedBasis ≤ whole.adjustedBasis) :
    (whole.remaining sold).add sold = whole := by
  cases whole
  cases sold
  simp_all [ReportAmount.remaining, ReportAmount.add, Nat.sub_add_cancel]

def excludedAmount (cuts : List ExcludedProperty) (owner lot : Nat) : ReportAmount :=
  (cuts.filter fun c => c.owner == owner && c.lot == lot).foldl (fun total c => total.add c.amount) {}

theorem excludedAmount_perm {a b : List ExcludedProperty} (h : a.Perm b) (owner lot : Nat) :
    excludedAmount a owner lot = excludedAmount b owner lot := by
  unfold excludedAmount
  apply (h.filter _).foldl_eq'
  intro x _ y _ z
  simp [ReportAmount.add] <;> omega

private def parcelUnits (x : Exchange) (assessmentDenominator : Nat) : Nat :=
  if x.international.any (fun f => f.owners.any (fun o => o.lots.any (·.debtFinancedBefore.isSome)))
  then assessmentDenominator else 1

private def importationCategories (original part : ReportAmount)
    (duplicated recognized : Bool) : ReportTotals :=
  (reportLot part true duplicated recognized).add
    (reportLot (original.remaining part) false duplicated recognized)

/-- Category (i) follows the tentative importation portion. Categories (ii)
and (iii) concern the reunited property. A historical total counts it once. -/
private def parcelCategories (x : Exchange) (owner lot : Nat) (original : ReportAmount)
    (imported duplicated recognized : Bool) : Except FormationReview ReportTotals := do
  let profile := x.international.bind fun f => (f.owners.find? (·.owner == owner)).bind fun o =>
    o.lots.find? (·.lot == lot)
  if !imported then return reportLot original false duplicated recognized
  let (weight,total) := profile.elim (1,1) InternationalLot.importWeight
  let part : ReportAmount := ⟨← allocateAmount original.marketValue weight total,
    ← allocateAmount original.adjustedBasis weight total⟩
  return importationCategories original part duplicated recognized

private theorem allocateAmount_remove_weight_scale (amount weight total part scale : Nat)
    (positive : 0 < total) (scalePositive : 0 < scale)
    (allocated : allocateAmount amount (weight * scale) (total * scale) = .ok part) :
    allocateAmount amount weight total = .ok part := by
  have n := (allocateAmount_iff _ _ _ _ (Nat.mul_pos positive scalePositive)).mp allocated
  apply (allocateAmount_iff _ _ _ _ positive).mpr
  exact Nat.mul_right_cancel scalePositive (by simpa only [Nat.mul_assoc] using n)

/-- If a filing uses the uncut original amounts allocated in formation and
the two weights differ only by a common positive factor, the filing's
allocation cannot need a new refinement. Excluded property or a different
importation ratio requires a separate check. -/
theorem parcelCategories_from_allocated_importation (x : Exchange) (owner lot : Nat)
    (original : ReportAmount) (duplicated recognized : Bool)
    (profile : InternationalLot)
    (sameProfile : (x.international.bind fun f => (f.owners.find? (·.owner == owner)).bind fun o =>
      o.lots.find? (·.lot == lot)) = some profile)
    (corporateBasis : Nat) (portion : ImportationAmounts) (scale : Nat)
    (positive : 0 < profile.importWeight.2) (scalePositive : 0 < scale)
    (allocated : allocateImportationAmounts original.adjustedBasis corporateBasis original.marketValue
      (profile.importWeight.1 * scale) (profile.importWeight.2 * scale) = .ok portion) :
    parcelCategories x owner lot original true duplicated recognized =
      .ok (importationCategories original ⟨portion.marketValue,portion.transferorBasis⟩
        duplicated recognized) := by
  obtain ⟨scaledValue, scaledBasis⟩ := allocateImportationAmounts_projections _ _ _ _ _ _ allocated
  have value := allocateAmount_remove_weight_scale _ _ _ _ _ positive scalePositive scaledValue
  have basis := allocateAmount_remove_weight_scale _ _ _ _ _ positive scalePositive scaledBasis
  simp [parcelCategories, sameProfile, value, basis, bind, Except.bind, pure, Except.pure]

/-- The allocated importation amount and the nonimported remainder preserve
the original transferor valuation and adjusted basis. It is valid for the
legal categories to overlap, so this conservation is over portions of the
parcel, without summing across filing categories. -/
theorem allocated_importation_preserves_original (original : ReportAmount) (corporateBasis weight total : Nat)
    (positive : 0 < total) (bounded : weight ≤ total) (portion : ImportationAmounts)
    (allocated : allocateImportationAmounts original.adjustedBasis corporateBasis
      original.marketValue weight total = .ok portion) :
    let imported : ReportAmount := ⟨portion.marketValue,portion.transferorBasis⟩
    (original.remaining imported).add imported = original := by
  obtain ⟨value, basis⟩ := allocateImportationAmounts_projections _ _ _ _ _ _ allocated
  have hv := (allocateAmount_iff _ _ _ _ positive).mp value
  have hb := (allocateAmount_iff _ _ _ _ positive).mp basis
  apply ReportAmount.remaining_add_excluded
  · apply Nat.le_of_mul_le_mul_right _ positive
    rw [← hv]
    exact Nat.mul_le_mul_left _ bounded
  · apply Nat.le_of_mul_le_mul_right _ positive
    rw [← hb]
    exact Nat.mul_le_mul_left _ bounded

/-- A pending issue on a distinct founder-to-founder transfer does not change
the property, gain or owners at the earlier corporate issuance. -/
private def founderIssuanceResult : FormationResult → FormationResult
  | .successiveIssue _ _ first _ => founderIssuanceResult first
  | .qualifiedPending qs _ => .qualified qs
  | .pendingFounderFormation qs ts _ => .mixed qs ts
  | .pendingDebtAllocation before .. | .pendingNoteSources before _ => founderIssuanceResult before
  | .pendingIndependentAward _ _ _ _ _ _ before | .pendingFounderGift _ _ before | .pendingFounderGiftPools _ _ before |
    .awardAndPropertyIssue _ _ _ before _ =>
    founderIssuanceResult before
  | result => result

private def hasReportableProperty (q : Settlement) : Bool :=
  !q.lots.isEmpty || (q.issuerDebt.bind (·.security)).any (·.propertyStockValue > 0)

private def deferredInstallmentAt (lot : Nat) (rows : List InstallmentPosting) : Bool :=
  rows.any fun n => n.lot == lot && n.installmentProfit > 0 && n.closingGain == 0

/-- The holder received only nonqualified preferred stock under §351(g)(1), while the
aggregate issuance can still qualify. The property remains in the exchange. -/
private def taxablePreferredParties (x : Exchange) (ts : List TaxableSettlement) :
    List (Transferor × TaxableSettlement) :=
  ts.filterMap fun t => (x.parties.find? (fun p => p.id == t.owner && p.stockValue == 0 &&
    p.nonqualifiedPreferred > 0 && !p.nominalForQualification)).map (·,t)

private def preferredReportProperty (f : ReportingFacts) (p : Transferor) (t : TaxableSettlement)
    (cuts : List ExcludedProperty) (denominator : Nat) : Except FormationReview OwnerReportProperty := do
  if !f.grandfatheredAgreement then
    if let some pending := t.assetLossReviews.head? then throw pending.lossReview
  let unsettled := !f.grandfatheredAgreement && (
    p.lots.any (fun lot => !t.assetResults.any (fun (id,_,_) => id == lot.id)) ||
    !t.contingentSales.isEmpty || !t.contingentSaleReviews.isEmpty)
  if p.issuerDebtFacts.isSome || p.lots.isEmpty || unsettled then throw compoundReport
  let mut categories : ReportTotals := {}
  let mut aggregate : ReportAmount := {}
  for lot in p.lots do
    let whole : ReportAmount := ⟨lot.value*denominator,lot.basis*denominator⟩
    let original := whole.remaining (excludedAmount cuts p.id lot.id)
    aggregate := aggregate.add original
    -- The corporation's purchase basis equals value. This parcel cannot
    -- import or duplicate a built-in loss merely because its seller had one.
    let recognized := t.assetResults.any (fun (id,amount,_) => id == lot.id && amount != 0)
    let fixed := reportLot original false false recognized
    let installment := !recognized && deferredInstallmentAt lot.id t.installment
    categories := categories.add (fixed.withRecognitionAlternatives original installment false)
  return ⟨p.id,categories,aggregate⟩

private def actualIssueSnapshot (x : Exchange) : Except FormationReview Exchange :=
  if x.founderTransfers.isEmpty then pure x else do
    return {x with holdings := ← founderIssueHoldings x, founderTransfers := []}

private def awardPriceReportProperty (owner : Nat) (award : RestrictedFounderAward)
    (units : Nat) : OwnerReportProperty :=
  let netLoss := awardPriceNetLoss award.priceProperties
  let (categories, aggregate) := award.priceProperties.foldl (fun (totals, aggregate) parcel =>
    let amount : ReportAmount := ⟨parcel.marketValue*units,parcel.employeeBasis*units⟩
    (totals.add (reportLot amount false (netLoss > 0 && parcel.marketValue < parcel.employeeBasis) false),
      aggregate.add amount)) (({} : ReportTotals), ({} : ReportAmount))
  ⟨owner,categories,aggregate⟩

private def actualStatements (x : Exchange) (result : FormationResult) (f : ReportingFacts)
    (cuts : List ExcludedProperty := []) (denominator : Nat := 1)
    (additional : List OwnerReportProperty := []) :
    Except FormationReview StatementSet351 := do
  let result := founderIssuanceResult result
  let x ← actualIssueSnapshot x
  let (qs, taxable) ← match result with
    | .qualified qs => pure (qs,[])
    | .fixedSeniorAddition q _ | .soleOwnerAddition q _ => pure ([q],[])
    | .mixed qs ts => pure (qs,taxablePreferredParties (← preparePreferred x) ts)
    | .taxable .. | .taxableAcquisitiveLiquidation .. => if additional.isEmpty then return emptyStatements else pure ([],[])
    | .cashSalesPendingFormation _ issue => throw issue
    | _ => throw {compoundReport with message :=
        match result with
        | .directReorganization posting none =>
          if posting.reorganizationType == "A" then
            "establish the merger target's actual stock register before distributing the acquirer shares for the §351 statement"
          else compoundReportReason
        | _ => compoundReportReason}
  -- Formation has already reconciled the integrated ownership register from
  -- specifically identified old shares and the new issue. Use that closing
  -- register for §1.351-3(d); shareholder-sale cash is never transferred property.
  let tracedBinding := x.integration == .bindingSale &&
    (x.bindingOldShareSale.isSome || x.bindingNewShareSale.isSome)
  if (x.integration != .independent && !tracedBinding) || !x.founderTransfers.isEmpty ||
      !x.cashUnderwritings.isEmpty || x.relatedAcquisition.isSome then throw compoundReport
  let rows ← (qs.filter hasReportableProperty).mapM fun q => do
    let some p := x.parties.find? (·.id == q.owner) | throw compoundReport
    let mut own : ReportTotals := {}
    let mut ownAggregate : ReportAmount := {}
    for r in q.lots do
      let some l := p.lots.find? (·.id == r.lot) | throw compoundReport
      let foreign := q.internationalLots.find? (fun i => i.lot == l.id)
      let imported := foreign.any (·.resetToMarket)
      let whole : ReportAmount := ⟨l.value*denominator,l.basis*denominator⟩
      let original := whole.remaining (excludedAmount cuts q.owner l.id)
      ownAggregate := ownAggregate.add original
      let recognized := r.recognized > 0
      let fixed ← parcelCategories x q.owner l.id original imported (q.lossDuplicationLots.contains l.id) recognized
      let installment := !recognized && deferredInstallmentAt l.id q.installment
      let royalties := !recognized && foreign.any (·.subjectTo367d)
      own := own.add (fixed.withRecognitionAlternatives original installment royalties)
    if let some security := p.issuerDebtFacts.bind (·.datedSecurity) then
      if security.propertyStock > 0 then
        -- An extinguished issuer obligation has no remaining duplicative basis.
        -- Use the original input unit, then scale once to the filing denominator.
        let bond := security.post true none
        let property : ReportAmount := ⟨bond.propertyStockValue*denominator,bond.propertyBasisBefore*denominator⟩
        ownAggregate := ownAggregate.add property
        let recognized := (q.issuerDebt.bind (·.security)).any (fun s => s.recognizedOnProperty.any (· > 0))
        own := own.add (reportLot property false false recognized)
    return ⟨q.owner,own,ownAggregate⟩
  let taxable ← taxable.mapM fun (p,t) => preferredReportProperty f p t cuts denominator
  let all := rows ++ taxable ++ additional
  let merged := (all.map (·.owner)).eraseDups.map fun owner =>
    (all.filter (·.owner == owner)).foldl (fun (acc : OwnerReportProperty) q =>
      ⟨owner,acc.categories.add q.categories,acc.aggregate.add q.aggregate⟩) ⟨owner,{},{}⟩
  let statements ← statementSet x f merged
  return {statements with amountDenominator := denominator}

/-- Remove precisely one whole, independently purchased lot. The companion's
original property, cap table and financing of other lots are preserved. -/
private def separatePurchase (x : Exchange) (purchase : FormationResult) : Option (Exchange × Transferor × Lot) := do
  let some a := x.relatedAcquisition
    | if let .undeterminedLeg _ := purchase then
        (untracedCashStockPurchase x).orElse fun () =>
          match x.parties.filterMap (fun p => do
            let stock ← mergerCashStockParcel p
            if p.cash == stock.value then some (p, stock) else none) with
          | [(seller, stock)] =>
            some ({x with
              parties := x.parties.filter (·.id != seller.id),
              existingAssets := x.existingAssets ++ [⟨x.assetPlan.elim seller.id (·.acquirer), stock.exposure, stock.value⟩]},
              seller, stock)
          | _ => none
      else none
  let p ← x.parties.find? (·.id == a.owner)
  let l ← p.lots.find? (·.id == a.lot)
  let allCash := p.lots.length == 1 && p.cash == l.value && p.stockValue + p.otherBoot +
    p.debt + p.deductibleDebt + p.nonqualifiedPreferred == 0
  let sold := a.lot :: a.additionalTargetLots.getD []
  let allBlocks := a.additionalTargetLots.isSome && sold.length == p.lots.length &&
    p.lots.all (fun lot => sold.contains lot.id) &&
    p.stockValue + p.otherBoot + p.debt + p.deductibleDebt + p.nonqualifiedPreferred == 0
  let wholeNote := match purchase with
    | .relatedRedemption r => r.redemptionNote.isSome || r.deemedLotCategories.isSome
    | .taxable _ [row] =>
      a.route == .ordinary && row.owner == p.id && row.installment.any (·.lot == l.id)
    | _ => false
  if !(a.separateCashPrice.isSome || a.separateNotePrice.isSome || (inferredWholeStockNotePrice x a).isSome || allCash || allBlocks || (p.lots.length == 1 && wholeNote)) then none else
    let parties := x.parties.map fun t =>
      if t.id != p.id then t else
        let lots := t.lots.filter (fun lot => !sold.contains lot.id)
        {t with lots, purchaseNote := t.purchaseNote.bind (·.keepLots (lots.map (·.id)))}
    return ({x with parties, relatedAcquisition := none},p,l)

private def validReportHoldings (hs : List Holding) : Bool :=
  (hs.map (fun h => (h.owner,h.stockClass))).Nodup && hs.all (fun h => h.shares > 0 &&
    hs.all (fun k => h.stockClass != k.stockClass || h.votesPerShare == k.votesPerShare))

private def deemedStatements (x rest : Exchange) (parcels : List (Nat × Lot × DeemedLotCategories))
    (f : ReportingFacts) (denominator : Nat) (laterMerger := false) : Except FormationReview StatementSet351 := do
  let some d := f.deemed304 | throw (review .missing "deemedIssueRecords" "§304(a)(1), Reg. §1.351-3(d)"
    "identify deemed shares, outstanding shares, listing venues and the immediate post-issue share values")
  let before := d.beforeCompanion.getD x.holdings
  let table := before ++ d.issued
  let invalid := review .invalid "deemedReportShares" "§304(a)(1), Reg. §1.351-3(d)"
    "reconcile the deemed price, issued classes and voting rights to the complete holdings at the deemed transfer"
  let owners := (parcels.map Prod.fst).eraseDups
  if !validReportHoldings x.holdings || !validReportHoldings before || !validReportHoldings d.issued || d.issued.isEmpty ||
      d.issued.any (fun h => !owners.contains h.owner ||
        before.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)) ||
      d.valueDenominator == 0 then throw invalid
  for owner in owners do
    let price := ((parcels.filter (·.1 == owner)).map (fun (_,lot,_) => lot.value)).sum
    let issued := d.issued.filter (·.owner == owner)
    let issueValue := (issued.map fun h => h.shares *
      (d.classes.find? (·.stockClass == h.stockClass)).elim 0 ReportClass.valuePerShare).sum
    if issued.isEmpty || issueValue != price * d.valueDenominator then throw invalid
  if d.beforeCompanion.isSome then
    -- For a direct asset reorganization the verified §354 distribution
    -- identifies the actual later holders of the stock issued to the
    -- target. Reconcile those delivered shares once through the physical
    -- register. A further divisive distribution needs its own trace.
    let plan := if laterMerger then rest.assetPlan else none
    if laterMerger && plan.all (fun m => m.targetDivisiveDistribution.any (·.jointlyQualifies)) then throw compoundReport
    let companions := rest.parties.filter (fun p => !plan.any (·.target == p.id))
    if !companions.all Transferor.hasTracedIssues then
      throw (review .missing "actualIssueRecords" "Reg. §1.351-3(d)"
        "trace the actual shares issued after the deemed exchange to reconcile the two ownership snapshots")
    let payments := rest.courtPayments.getD []
    let sentTooMuch := companions.any fun p =>
      p.issuedClasses.any fun c =>
        ((payments.filter (fun r => r.debtor == p.id && r.stockClass == c.stockClass)).map (·.shares)).sum > c.shares
    let issues := companions.flatMap fun p =>
      (p.issuedClasses.filterMap fun c =>
        let sent := ((payments.filter (fun r => r.debtor == p.id && r.stockClass == c.stockClass)).map (·.shares)).sum
        if c.shares ≤ sent then none else some (p.id, c.stockClass, c.shares - sent)) ++
      p.electedServiceIssues.map (fun c => (p.id, c.stockClass, c.shares))
    let deliveries := plan.elim [] fun m =>
      (m.shareholders.filter (·.sharesReceived > 0)).map (fun h => (h.owner,m.stockClass,h.sharesReceived))
    let creditorDeliveries := (payments.filter (·.shares > 0)).map fun r => (r.creditor,r.stockClass,r.shares)
    let additions := issues ++ deliveries ++ creditorDeliveries
    if sentTooMuch ||
        before.any (fun h => !x.holdings.any (fun k => h.owner == k.owner && h.stockClass == k.stockClass &&
        h.votesPerShare == k.votesPerShare)) || additions.any (fun (owner, stockClass, _) =>
          !x.holdings.any (fun h => h.owner == owner && h.stockClass == stockClass)) ||
        x.holdings.any (fun h =>
          let old := (before.find? (fun k => h.owner == k.owner && h.stockClass == k.stockClass)).elim 0 Holding.shares
          let issued := ((additions.filter (fun (owner, stockClass, _) =>
            owner == h.owner && stockClass == h.stockClass)).map (·.2.2)).sum
          old+issued != h.shares) then throw invalid
  let atIssue := {x with holdings := table}
  let records := {f with
    classes := d.classes, completeAttachmentsOn := d.completeAttachmentsOn,
    rulings := d.rulings, grandfatheredAgreement := d.grandfatheredAgreement,
    transferors := f.transferors.map fun t =>
      let mixed := if owners.contains t.owner then
        (if owners.length == 1 then d.mixedListingRule else t.mixedListingRule.orElse (fun _ => d.mixedListingRule))
        else none
      {t with mixedListingRule := mixed}}
  let units := parcelUnits x denominator
  let rows ← owners.mapM fun owner => do
    let mut totals : ReportTotals := {}
    let mut aggregate : ReportAmount := {}
    for (_,lot,cats) in parcels.filter (·.1 == owner) do
      let amount : ReportAmount := ⟨lot.value*units,lot.basis*units⟩
      let categories ← parcelCategories x owner lot.id amount cats.imported cats.duplicated cats.recognized
      totals := totals.add categories
      aggregate := aggregate.add amount
    pure (⟨owner,totals,aggregate⟩ : OwnerReportProperty)
  let result ← statementSet atIssue records rows
  return {result with amountDenominator := units}

private def unexpectedIssue := review .invalid "unexpectedDeemedReport" "§304(a)(1)"
    "a deemed-issuance reporting schedule requires a section 301 brother-sister redemption"

private def deemedSellerParcels (x : Exchange) (owner : Nat) (posting : RelatedPosting) :
    Except FormationReview (List (Nat × Lot × DeemedLotCategories)) := do
  let some transferor := x.parties.find? (·.id == owner) | throw compoundReport
  if let some blocks := posting.deemedTargetBlocks then
    return ← blocks.mapM fun block => do
      let some lot := transferor.lots.find? (·.id == block.lot) | throw compoundReport
      return (owner,lot,⟨false,block.lossDuplication,false⟩)
  let some categories := posting.deemedLotCategories | throw (posting.targetBasisReview.getD compoundReport)
  let some lot := transferor.lots.find? (·.id == posting.lot) | throw compoundReport
  return [(owner,lot,categories)]

/-- Rev. Rul. 2007-8, Situation 2 treats the target and the companion
property contributor as one §351 exchange despite the target's §361 treatment.
For a traced domestic stock-only target, use the documented issue register
before liquidation and include its pre-transfer property under §1.351-3(b)(3).
When a complete statement still depends on timing, retain owner forms common
to the physical and reconstructed issue registers. -/
private def mergerCompanionFiling (x : Exchange) (posting : MergerPosting)
    (qualified : List Settlement) (f : ReportingFacts) (units : Nat) :
    Except FormationReview Filing351 := do
  let some plan := x.assetPlan | throw compoundReport
  validateReportedOwners x f
  let issueHoldings ← directMergerIssueHoldings x posting.target plan.stockClass posting.shareholders
  -- An open corporate aggregate cannot support the attachment exception.
  -- Still surface invalid claims and retain established owner statements.
  let attachmentIssue := if !f.completeAttachmentsOn.Nodup ||
    !f.completeAttachmentsOn.all f.acquirer.returns.contains then some reportAttachmentIssue else none
  let records := {f with completeAttachmentsOn := []}
  let screen (register : Exchange) (owner : Nat) : Except FormationReview (Option ReportTaxpayer) := do
    let snap ← actualIssueSnapshot register
    let supplied := f.transferors.find? (·.owner == owner)
    if supplied.any (fun t => !validTaxpayer t.taxpayer) then throw reportIdentityIssue
    else reportingTaxpayer snap f owner
  let statementsAt := fun (register : Exchange) (additional : List OwnerReportProperty) => do
    let rows := (qualified.filter hasReportableProperty).map fun q => (q, screen register q.owner)
    let added := additional.map fun q => (q, screen register q.owner)
    let known := (rows.filter fun (_,outcome) => outcome.isOk).map Prod.fst
    let knownAdditional := (added.filter fun (_,outcome) => outcome.isOk).map Prod.fst
    let issues := (rows.map Prod.snd ++ added.map Prod.snd).filterMap fun result => match result with
      | .ok _ => none
      | .error issue => some issue
    return (← actualStatements register (.qualified known) records [] units knownAdditional, issues)
  let chooseIssue := fun (issues : List FormationReview) => (attachmentIssue.orElse
    (fun _ => issues.find? (·.kind == .invalid))).orElse (fun _ => issues.head?)
  let atIssue := {x with holdings := issueHoldings}
  let key := fun (h : Holding) => (h.owner,h.stockClass)
  let sameRegister := plan.targetPreDistributionHoldings.any fun supplied =>
    supplied.length == issueHoldings.length &&
      supplied.all (fun h => issueHoldings.any (fun k => key h == key k && h == k))
  let owners := posting.target :: qualified.map (·.owner)
  let standaloneA := posting.reorganizationType == "A" && qualified.isEmpty &&
    x.parties.all (·.id == posting.target) && !x.foreignParty && x.international.isNone
  if standaloneA && sameRegister && !controls owners issueHoldings then
    if let some why := attachmentIssue then throw why
    return {toStatementSet351 := emptyStatements}
  let targetProperty : Option OwnerReportProperty := do
    let t ← x.parties.find? (·.id == posting.target)
    -- For a sole Type A target, tested operating property and ordinary
    -- cash fully distributed under §361(b) leave no recognized property
    -- amount. Use the original transfer information, before liquidation.
    let operating := fun exposure => match exposure with | Exposure.operating _ => true | _ => false
    let ordinaryA := standaloneA && t.otherBoot == 0 && t.issuerPurchaseRights.all (·.value == 0) &&
      t.lots.all (fun l => operating l.exposure) && x.existingAssets.all (fun p => operating p.exposure) &&
      !x.investment.ricOrReit && x.investment.plannedCompany.isNone &&
      !x.investment.laterDiversification && x.investment.subsidiaryStructure.isNone && x.postLookThrough.isNone
    -- Reg. §1.362-4(h), Ex. 3 classifies §351 loss-duplication
    -- property even when the complete, nonrecognition distribution
    -- of the acquirer shares prevents a basis reduction under (c)(1).
    -- Each reported shareholder block here takes its predecessor
    -- shareholder's basis, so none carries the target's acquirer basis.
    let ordinaryALoss := ordinaryA && posting.targetDistributionGain == 0 &&
      posting.shareholders.all (·.pendingBlocks.isEmpty) &&
      t.lots.all (fun l => posting.acquiredAssets.any (fun a => a.lot == l.id && a.basis == l.basis))
    if x.foreignParty || x.international.isSome || !sameRegister ||
        !(ordinaryA || posting.reorganizationType == "C" || posting.reorganizationType == "D") ||
        plan.targetDivisiveDistribution.any (·.jointlyQualifies) ||
        posting.targetExchangeGain != some 0 || !(controls owners issueHoldings || (!x.distributions.isEmpty && !qualified.isEmpty)) ||
        !issueHoldings.any (fun h => h.owner == posting.target && h.stockClass == plan.stockClass &&
          h.votesPerShare > 0) || t.stockValue == 0 ||
        (!ordinaryA && (t.cash + t.otherBoot != 0 || t.issuerPurchaseRights.any (·.value > 0))) ||
        (t.lots.map (·.value)).sum ≤ t.debt ||
        (!ordinaryALoss && t.lots.any (fun l => l.basis > l.value)) then none else
    let netLoss := (t.lots.map (·.value)).sum < (t.lots.map (·.basis)).sum
    let (categories,original) := t.lots.foldl (fun (totals,aggregate) l =>
      let amount : ReportAmount := ⟨l.value*units,l.basis*units⟩
      (totals.add (reportLot amount false (netLoss && l.value < l.basis) false),aggregate.add amount))
      (({} : ReportTotals),({} : ReportAmount))
    some ⟨t.id,categories,original⟩
  if let some target := targetProperty then
    let (supported,reportIssues) ← statementsAt atIssue [target]
    let known := withoutCorporateStatement supported
    if let some issue := chooseIssue reportIssues then
      return {toStatementSet351 := known, actualReview := some issue}
    match actualStatements atIssue (.qualified qualified) f [] units [target] with
    | .ok complete => return {toStatementSet351 := complete}
    | .error why => return {toStatementSet351 := known, actualReview := some why}
  let (physical,physicalIssues) ← statementsAt x []
  let (issued,issuedIssues) ← statementsAt atIssue []
  let established := physical.transferorStatements.filter issued.transferorStatements.contains
  let known := withoutCorporateStatement {physical with transferorStatements := established}
  let unresolved := {compoundReport with message :=
    if standaloneA then
      "reconcile the target's merger-issue register and determine section 351 investment-company eligibility and original property categories, including any gain or loss-duplication treatment"
    else "establish whether the merger target also belongs on the transferee statement and reconcile any change in significant transferor status across the merger share distribution"}
  return {toStatementSet351 := known, actualReview := some ((chooseIssue (physicalIssues ++ issuedIssues)).getD unresolved)}

/-- Use the original debtor lot IDs to exclude only the portions exchanged for
creditor shares. The same computation applies after an earlier §304 purchase. -/
private def courtStatements (x : Exchange) (r : FormationResult) (f : ReportingFacts)
    (denominator : Nat) : Except FormationReview StatementSet351 := do
  let r := match r with | .courtAttributeReductions plan .. => plan | other => other
  let .courtPlan _ payments remainder := r | return ← actualStatements x r f [] (parcelUnits x denominator)
  if let .directReorganization _ companion := remainder then
    let some other := companion | return emptyStatements
    if let .pendingCourtGControlGroup _ issue _ _ _ := other then throw issue
    return ← actualStatements x other f [] (parcelUnits x denominator)
  if payments.any (fun p => p.typeG.isNone && p.commonWarrantValue > 0) then throw compoundReport
  let cuts := payments.flatMap fun payment => payment.assets.map fun a =>
    (⟨payment.debtor,a.lot,⟨a.value,a.basis⟩⟩ : ExcludedProperty)
  if x.parties.all (fun p => p.lots.all (fun l =>
      excludedAmount cuts p.id l.id == ⟨l.value*denominator,l.basis*denominator⟩)) then
    return emptyStatements
  return ← actualStatements x remainder f cuts denominator

/-- A determined distributor can file its own statement while the
corporation's aggregate property categories depend on the ordinary view. -/
private def courtFiling (x : Exchange) (result : FormationResult) (f : ReportingFacts)
    (denominator : Nat) : Except FormationReview Filing351 := do
  let plan := match result with | .courtAttributeReductions r .. => r | other => other
  if let .courtPlan route payments (.pendingOrdinary355Control _ _ issue posting _ _) := plan then
    let known ← courtStatements x (.courtPlan route payments posting)
      {f with completeAttachmentsOn := []} denominator
    return {toStatementSet351 := withoutCorporateStatement known, actualReview := some issue}
  return {toStatementSet351 := ← courtStatements x plan f denominator}

private def purchaseFiling (x : Exchange) (purchase : FormationResult) (companion : Option FormationResult)
    (f : ReportingFacts) (denominator : Nat) : Except FormationReview Filing351 := do
  if let .relatedRedemption r := purchase then
    if companion.isNone && r.purchasedTargetLotIds.isSome &&
        x.relatedAcquisition.any (·.additionalTargetLots.isSome) then
      if f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue
      if r.priority.route == .brotherSister && r.exchangeTreatment == some false && r.deemedTargetBlocks.isSome then
        let deemed := do
          let parcels ← deemedSellerParcels x r.owner r
          deemedStatements x {x with parties := []} parcels f denominator
        return match deemed with
          | .ok report => {toStatementSet351 := emptyStatements, deemedContribution := some report}
          | .error issue => {toStatementSet351 := emptyStatements, deemedReview := some issue}
      let deemedReview := if r.priority.route == .brotherSister then
        match r.exchangeTreatment with
        | none => some missingDeemedCharacter
        | some false => r.targetBasisReview
        | some true => none
        else none
      if f.deemed304.isSome && deemedReview.isNone then throw unexpectedIssue
      return {toStatementSet351 := emptyStatements, deemedReview}
    if let (some true, some _, some basis, some c) :=
        (r.exchangeTreatment, r.issuerStockSales, r.sellerBasisOfStockSold, companion) then
      if f.deemed304.isSome then throw unexpectedIssue
      let sale : ExcludedProperty := ⟨r.owner,r.lot,⟨r.priority.redemptionProperty,basis⟩⟩
      let original := {x with relatedAcquisition := none}
      if let .pendingJointNoteCompanionCost owner _ before _ _ issue := c then
        let certain : List Settlement := match before with
          | .qualified rows | .mixed rows _ => rows.filter (fun (row : Settlement) => row.owner != owner)
          | _ => []
        let forms ← actualStatements original (.qualified certain) f [sale] denominator
        return {toStatementSet351 := withoutCorporateStatement forms, actualReview := some issue}
      return {toStatementSet351 := ← actualStatements original c f [sale] denominator}
  let some (rest,p,l) := separatePurchase x purchase | throw compoundReport
  -- The undetermined cash seller remains an identified transaction party.
  -- The companion postings govern whose property enters actual statements.
  let actualSource := if x.relatedAcquisition.isNone then {rest with parties := x.parties} else rest
  let actual : Except FormationReview Filing351 := do
    if rest.parties.isEmpty then return {toStatementSet351 := emptyStatements}
    let some c := companion | return {toStatementSet351 := emptyStatements}
    let units := parcelUnits rest denominator
    match c with
    | .undeterminedLeg issue => throw issue
    | .directReorganization posting (some sub) =>
      match founderIssuanceResult sub with
      | .qualified qualified => mergerCompanionFiling actualSource posting qualified f units
      | _ => return {toStatementSet351 := ← actualStatements actualSource c f [] units}
    | .courtPlan .. | .courtAttributeReductions .. =>
      courtFiling rest c f denominator
    | _ => return {toStatementSet351 := ← actualStatements actualSource c f [] units}
  let base : Filing351 := match actual with
    | .ok report => report
    | .error issue => {toStatementSet351 := emptyStatements, actualReview := some issue}
  let isLaterMerger := companion.any fun r => match r with
    | .directReorganization ..
    | .courtPlan _ _ (.directReorganization ..)
    | .courtAttributeReductions (.courtPlan _ _ (.directReorganization ..)) .. => true
    | _ => false
  match purchase with
  | .relatedRedemption r =>
    if r.priority.route == .brotherSister && r.exchangeTreatment != some true then
      let deemed : Except FormationReview StatementSet351 :=
        if r.exchangeTreatment.isNone then .error missingDeemedCharacter
        else if r.deemedTargetBlocks.isSome then do
          let parcels ← deemedSellerParcels x p.id r
          deemedStatements x rest parcels f denominator
            (laterMerger := isLaterMerger)
        else match r.deemedLotCategories with
          | some cs => deemedStatements x rest [(p.id,l,cs)] f denominator
              (laterMerger := isLaterMerger)
          | none => .error (r.dividendSourceReview.getD compoundReport)
      return match deemed with
        | .ok report => {base with deemedContribution := some report}
        | .error issue => {base with deemedReview := some issue}
  | .taxable .. => pure ()
  | .undeterminedLeg issue => return {base with deemedReview := some issue}
  | _ => throw compoundReport
  if f.deemed304.isSome then throw unexpectedIssue
  return ← actual

def closingParticipants304 (sellers : List Nat) (rows : List (Nat × StockSellerResult)) :=
  rows.filter fun row => sellers.contains row.1

theorem closingParticipants304_iff (sellers : List Nat) (rows : List (Nat × StockSellerResult))
    (row : Nat × StockSellerResult) :
    row ∈ closingParticipants304 sellers rows ↔ row ∈ rows ∧ row.1 ∈ sellers := by
  simp [closingParticipants304]

/-- Quoted block values and filing values per share may use different units.
All observed classes must nevertheless imply the same conversion factor. -/
private def jointFilingPrices (x : Exchange) (s : StockSaleSeries304)
    (issue : JointSeriesIssue304) (classes : List ReportClass) : Bool := Id.run do
  let price := fun cls => (classes.find? (·.stockClass == cls)).elim 0 ReportClass.valuePerShare
  let actual := (x.parties.filterMap s.companionParty).flatMap fun p =>
    p.issuedClasses.map fun c => (c.value, c.shares * price c.stockClass)
  let quotes := match issue with
    | .atIssuePrice _ => actual
    | .recorded units blocks => actual ++ blocks.map fun (b : Holding × Nat) =>
      (b.2 * units, b.1.shares * price b.1.stockClass)
  let some (amount,worth) := quotes.head? | return true
  return worth > 0 && quotes.all fun (v,w) => amount*w == v*worth

private def seriesFiling (x physical : Exchange) (rows : List (Nat × StockSellerResult))
    (companion : Option FormationResult) (f : ReportingFacts) (denominator : Nat) :
    Except FormationReview Filing351 := do
  let owners := rows.map Prod.fst
  if let some s := x.stockSaleSeries then
    if s.proprietaryOwners.isSome && rows.any (fun (_,r) => r.deemedUncertainty.isSome || r.deemedSeller) then
      if let some (.undeterminedLeg why) := companion then
        return {toStatementSet351 := emptyStatements,actualReview := some why,deemedReview := some why}
      if let some issue := s.jointFormationIssue then
        if f.saleClosings304.isSome || f.deemed304.isSome || f.simultaneous304Issue.isSome then throw jointSeriesFacts
        if !jointFilingPrices x s issue f.classes then throw jointSeriesFacts
        let some actual := companion | throw jointSeriesFacts
        let participants := rows.filter fun (_,r) => r.deemedSeller
        let reportDenominator := if participants.any (fun (_,r) => match r with
          | .redemption p => p.deemedTargetBlocks.isSome | _ => false) then denominator else 1
        if let some why := participants.findSome? (fun (_,r) => match r with
          | .redemption p => p.targetBasisReview | _ => none) then
          return {toStatementSet351 := emptyStatements,actualReview := some why,deemedReview := some why}
        let table ← jointSeriesHoldings x (participants.map Prod.fst) issue
        let extra ← participants.mapM fun (owner,outcome) => do
          let .redemption r := outcome | throw jointSeriesFacts
          if let some blocks := r.deemedTargetBlocks then
            let (totals, aggregate) := blocks.foldl (fun (totals, aggregate) block =>
              let amount : ReportAmount := ⟨block.value,block.sellerBasis⟩
              (totals.add (reportLot amount false block.lossDuplication false),aggregate.add amount))
              (({} : ReportTotals),({} : ReportAmount))
            return (⟨owner,totals,aggregate⟩ : OwnerReportProperty)
          let some cat := r.deemedLotCategories | throw compoundReport
          let some l := (x.parties.find? (·.id == owner)).bind (fun p => p.lots.find? (·.id == r.lot)) | throw jointSeriesFacts
          let amount : ReportAmount := ⟨l.value*reportDenominator,l.basis*reportDenominator⟩
          return (⟨owner,reportLot amount cat.imported cat.duplicated cat.recognized,amount⟩ : OwnerReportProperty)
        return {toStatementSet351 := ← actualStatements {x with holdings := table} actual f [] reportDenominator extra}
  -- Keep their identities for the filing records, while removing sold property
  -- from the list of actual §351 transfers.
  let rest := {x with stockSaleSeries := none, parties := x.parties.map fun p =>
    (x.stockSaleSeries.bind (·.companionParty p)).getD {id := p.id, lots := [], stockValue := 0}}
  let actual := companion.elim (.ok ({toStatementSet351 := emptyStatements} : Filing351))
    fun r => courtFiling rest r f denominator
  let base : Filing351 := match actual with
    | .ok result => result
    | .error why => {toStatementSet351 := emptyStatements, actualReview := some why}
  let report (participants : List (Nat × StockSellerResult)) (records : ReportingFacts)
      (oneIssue : Bool) : Except FormationReview (Option StatementSet351) := do
    let f := records
    let parcels ← participants.mapM fun (owner,r) => do
      match r with
      | .pending why => throw why
      | .ordinarySale _ => return []
      | .redemption p =>
        if p.priority.route != .brotherSister || p.exchangeTreatment == some true then return []
        if p.exchangeTreatment.isNone then throw missingDeemedCharacter
        deemedSellerParcels x owner p
    let deemed := parcels.flatten
    let deemedOwners := (deemed.map Prod.fst).eraseDups
    if deemed.isEmpty then
      if f.deemed304.isSome then throw unexpectedIssue
      return none
    if deemedOwners.length > 1 && !oneIssue then
      throw (review .missing "saleClosingSequence" "§304(a)(1), Reg. §1.351-3(d)"
        "identify the sellers at each closing and the shares outstanding immediately after each deemed issue")
    let snaps := deemedOwners.filterMap fun owner => x.stockSaleSeries.bind (·.snapshot owner)
    if let row :: others := snaps then
      let sameTable := fun (hs : List Holding) => hs.length == row.holdings.length && hs.all row.holdings.contains
      if others.any (fun r => r.date != row.date || !sameTable r.holdings) ||
          f.deemed304.any (fun d => d.beforeCompanion.any (fun hs => !sameTable hs)) then
        throw (review .invalid "datedDeemedIssue304" "§304(a)(1), Reg. §1.351-3(d)"
          "use one actual closing date and physical ownership table for a joint deemed issue")
      let atSale := {x with date := row.date, holdings := row.holdings}
      let records := {f with deemed304 := f.deemed304.map fun d => {d with beforeCompanion := none}}
      return some (← deemedStatements atSale rest deemed records denominator)
    if !(x.courtPayments.getD []).isEmpty || x.stockSaleSeries.any (·.hasTracedCompanionIssue physical) ||
        x.parties.any (fun p => owners.contains p.id && p.lots.length > 1) then
      let before ← courtOpeningHoldings physical
      if f.deemed304.any (fun d => d.beforeCompanion.any (fun hs =>
          hs.length != before.length || !before.all hs.contains)) then
        throw (review .invalid "courtDeemedIssueSnapshot" "§304(a)(1), Reg. §1.351-3(d)"
          "reconcile the supplied opening holdings with shares actually issued and delivered in the later exchange")
      let earlier := {x with holdings := before}
      let records := {f with deemed304 := f.deemed304.map fun d => {d with beforeCompanion := none}}
      return some (← deemedStatements earlier rest deemed records denominator)
    if companion.isSome && f.deemed304.any (·.beforeCompanion.isNone) then
      throw (review .missing "seriesOpeningShares" "Reg. §1.351-3(d)"
        "identify the outstanding shares before the separate companion issuance")
    return some (← deemedStatements x rest deemed f denominator)
  let simultaneous := x.stockSaleSeries.bind (·.simultaneousDeemedIssue)
  if let some closings := f.saleClosings304 then
    let listed := closings.flatMap (·.sellers)
    let known := rows.filterMap fun (owner,r) => match r with
      | .redemption p => if p.priority.route == .brotherSister && p.exchangeTreatment == some false then some owner else none
      | _ => none
    let classified := rows.all fun (_,r) => match r with
      | .redemption p => p.priority.route != .brotherSister || p.exchangeTreatment.isSome
      | .ordinarySale _ => true | .pending _ => false
    let count := (closings.filter fun c => c.sellers.any known.contains).length
    let days := fun (c : SaleClosing304) => (c.sellers.filterMap fun owner =>
      (x.stockSaleSeries.bind (·.snapshot owner)).map (·.date)).eraseDups
    let dates := closings.flatMap days
    if !dates.Pairwise (· ≤ ·) || closings.any (fun c => (days c).length > 1) ||
        f.deemed304.isSome || closings.any (·.sellers.isEmpty) || !listed.Nodup ||
        listed.length != owners.length || !owners.all listed.contains ||
        (simultaneous == some true && count > 1) ||
        (simultaneous == some false && classified && known.length > 1 && count == 1) then
      return {base with deemedReview := some (review .invalid "saleClosingRecords" "§304(a)(1), Reg. §1.351-3(d)"
        "assign every seller to one closing and reconcile the sequence with any joint-issuance finding")}
    let filings := closings.map fun c =>
      let participants := closingParticipants304 c.sellers rows
      let records := {f with
        deemed304 := c.statement,
        acquirer := c.returnRecords.elim f.acquirer (·.acquirer),
        transferors := c.returnRecords.elim f.transferors (·.transferors)}
      match report participants records true with
      | .ok statements => (⟨c.sellers,statements,none⟩ : SaleClosingFiling)
      | .error why => ⟨c.sellers,none,some why⟩
    return {base with saleClosings := some filings}
  return match report rows f (simultaneous == some true) with
    | .ok statements => {base with deemedContribution := statements}
    | .error why => {base with deemedReview := some why}

private def partialIssuanceStatements (physical : Exchange) (qualified : List Settlement) (f : ReportingFacts)
    (owners : List Nat) (issue : FormationReview) (denominator : Nat)
    (additional : List OwnerReportProperty := []) : Except FormationReview Filing351 := do
  let x ← actualIssueSnapshot physical
  validateReportedOwners x f
  validateReportClasses x f
  let known := qualified.filter (fun q => !owners.contains q.owner && hasReportableProperty q && (reportingTaxpayer x f q.owner).isOk)
  if known.isEmpty && additional.isEmpty then throw issue
  let records := {f with completeAttachmentsOn := []}
  let statements ← actualStatements x (.qualified known) records [] denominator additional
  return {toStatementSet351 := withoutCorporateStatement statements, actualReview := some issue}

/-- A later branch adjustment can affect the loss categories. Existing
positive parcel gain and the transferor's pre-exchange amounts still belong
in category (a)(3)(iii), even if another category for the parcel is open. -/
private def branchIssuanceStatements (physical : Exchange) (qualified : List Settlement)
    (f : ReportingFacts) (affected pending : List Nat) (issue : FormationReview) (denominator : Nat) :
    Except FormationReview Filing351 := do
  let x ← actualIssueSnapshot physical
  validateReportedOwners x f
  let rows := qualified.filter hasReportableProperty
  let assessed := ((rows.map (·.owner)) ++ pending).eraseDups.map fun owner =>
    let supplied := f.transferors.find? (·.owner == owner)
    (owner, if supplied.any (fun r => !validTaxpayer r.taxpayer) then .error reportIdentityIssue
        else reportingTaxpayer x f owner)
  let identified := rows.filter fun q => (assessed.lookup q.owner).any (·.isOk)
  let complete := identified.filter fun q => !affected.contains q.owner
  let records := {f with completeAttachmentsOn := []}
  let statements ← actualStatements x (.qualified complete) records [] denominator
  let partials ← (identified.filter fun q => affected.contains q.owner).flatMapM fun q => do
    let some p := x.parties.find? (·.id == q.owner) | throw issue
    let mut recognized : ReportAmount := {}
    -- This branch wraps the original closing without any ExcludedProperty
    -- cuts. A contract split's taxable lot has a distinct ID and does not
    -- occur in this qualified posting.
    for r in q.lots.filter (·.recognized > 0) do
      let some l := p.lots.find? (·.id == r.lot) | throw issue
      recognized := recognized.add ⟨l.value*denominator,l.basis*denominator⟩
    if recognized == {} then return []
    let known ← statementSet x records [⟨q.owner,{recognized},recognized⟩]
    return known.transferorStatements.map (fun form => ⟨q.owner,form,issue⟩)
  let errors := assessed.filterMap fun (_, taxpayer) => match taxpayer with
    | .error why => some why
    | .ok _ => none
  let possibleReturns := assessed.flatMap fun (_, taxpayer) =>
    taxpayer.toOption.join.toList.flatMap ReportTaxpayer.returns
  let invalidAttachment := !f.completeAttachmentsOn.Nodup ||
    !f.completeAttachmentsOn.all f.acquirer.returns.contains ||
    (errors.isEmpty && !f.completeAttachmentsOn.all possibleReturns.contains)
  let filingIssue := if invalidAttachment then reportAttachmentIssue else
    ((errors.find? (·.kind == .invalid)).orElse (fun _ => errors.head?)).getD issue
  return {
    toStatementSet351 := withoutCorporateStatement statements
    partialTransferorStatements := partials
    actualReview := some filingIssue}

private def directIssuanceStatements (physical : Exchange) (result : FormationResult) (f : ReportingFacts)
    (denominator : Nat) : Except FormationReview Filing351 := do
  let result := founderIssuanceResult result
  let (qualified, taxable) := match result with
    | .qualified qs => (qs, [])
    | .mixed qs ts => (qs, taxablePreferredParties physical ts)
    | _ => ([], [])
  if qualified.isEmpty then return {toStatementSet351 := ← actualStatements physical result f [] denominator}
  let x ← actualIssueSnapshot physical
  validateReportedOwners x f
  validateReportClasses x f
  let unknown := (qualified.filter hasReportableProperty).filterMap fun q =>
    match reportingTaxpayer x f q.owner with
    | .ok _ => none
    | .error issue => some (q.owner, issue)
  let preferred := taxable.map fun (p,t) => do
    let _ ← reportingTaxpayer x f p.id
    preferredReportProperty f p t [] denominator
  let preferredUnknown := preferred.filterMap fun r => match r with
    | .error issue => some issue
    | .ok _ => none
  if let some issue := (unknown.head?.map Prod.snd).orElse (fun _ => preferredUnknown.head?) then
    let knownPreferred := preferred.filterMap Except.toOption
    let hasKnown := qualified.any (fun q => hasReportableProperty q &&
      !unknown.any (fun owner => owner.1 == q.owner))
    if hasKnown || !knownPreferred.isEmpty then
      return ← partialIssuanceStatements x qualified f [] issue denominator knownPreferred
  return {toStatementSet351 := ← actualStatements x result f [] denominator}

/-- The statement reports pre-transfer amounts, so an unresolved corporate
basis does not prevent reporting a parcel with established transferor gain.
A positive §351(b) amount suffices even when §357(c) attribution is open. -/
private def pendingLiabilityReportProperty (x : Exchange) (row : PendingQualifiedGain)
    (units snapshotToAssessmentScale : Nat) : Option (OwnerReportProperty × Bool) := do
  let transferor ← x.parties.find? (·.id == row.owner)
  if let some parcels := row.ordinaryLiabilityParcels then
    -- Normal issuance supplies the unscaled exchange. The successor
    -- filing supplies the reconstructed exchange already in exact units.
    let sorted := parcels.mergeSort (fun a b => a.1 ≤ b.1)
    let actual := (transferor.lots.map (fun l => (l.id,l.value,l.basis))).mergeSort (fun a b => a.1 ≤ b.1)
    let scaled := actual.map fun (id,value,basis) => (id,value*snapshotToAssessmentScale,basis*snapshotToAssessmentScale)
    if sorted != scaled then none else
    let property := actual.foldl (fun (totals : ReportAmount) (_,value,basis) =>
      totals.add ⟨value*units,basis*units⟩) {}
    return (⟨row.owner,reportLot property false false false,property⟩,true)
  let detail ← row.domesticExcess
  let (categories,aggregate,complete) := transferor.lots.foldl (fun (categories,aggregate,complete) l =>
    let original : ReportAmount := ⟨l.value*units,l.basis*units⟩
    let boot := (detail.lots.find? (·.lot == l.id)).map (·.section351b)
    let excess := row.section357cByLot.lookup l.id
    let recognized := boot.any (· > 0) || excess.any (· > 0)
    let known := recognized || (boot.isSome && excess.isSome)
    let fixed := if known then reportLot original false false recognized else {}
    (categories.add fixed,aggregate.add original,complete && known))
      (({} : ReportTotals),({} : ReportAmount),true)
  return (⟨row.owner,categories,aggregate⟩,complete)

private def pendingLiabilityStatements (x : Exchange) (result : FormationResult)
    (f : ReportingFacts) (pending : List PendingQualifiedGain) (qualified : List Settlement)
    (issue : FormationReview) (denominator snapshotToAssessmentScale : Nat) : Except FormationReview Filing351 := do
  let x ← actualIssueSnapshot x
  validateReportedOwners x f
  validateReportClasses x f
  let rows := pending.filterMap (fun row => pendingLiabilityReportProperty x row denominator snapshotToAssessmentScale)
  let records := rows.map Prod.fst
  let preferred := match result with
    | .mixed _ sales => taxablePreferredParties x sales
    | _ => []
  let owners := (qualified.filter hasReportableProperty).map (·.owner) ++
    records.map (·.owner) ++ preferred.map (fun (_,q) => q.owner)
  let resolveOwner := fun owner => reportingTaxpayer x f owner
  let ownerIssue := owners.findSome? (fun owner =>
    match resolveOwner owner with | .error why => some why | .ok _ => none)
  if ownerIssue.isNone && rows.length == pending.length &&
      (f.grandfatheredAgreement || rows.all Prod.snd) then
    return {toStatementSet351 := ← actualStatements x result f [] denominator records}
  let knownPreferred := preferred.filterMap fun (p,q) =>
    if (resolveOwner q.owner).isOk then (preferredReportProperty f p q [] denominator).toOption else none
  let supported := records.filter (fun row => (resolveOwner row.owner).isOk)
  partialIssuanceStatements x qualified f (pending.map (·.owner)) (ownerIssue.getD issue)
    denominator (knownPreferred ++ supported)

private def redemptionStatementView (filing : Except FormationReview StatementSet351) : RedemptionFilingView :=
  match filing with
  | .ok result => {statements := some result}
  | .error issue => {issue := some issue}

private def filingForRedemption (character : RedemptionCharacter)
    (direct separate : Except FormationReview StatementSet351) : Except FormationReview Filing351 := do
  match character with
  | .shareholderExchange => return {toStatementSet351 := ← direct}
  | .separateSteps => return {toStatementSet351 := ← separate}
  | .unresolved =>
    if let (.ok a,.ok b) := (direct,separate) then
      if a == b then return {toStatementSet351 := a}
    return {
      toStatementSet351 := emptyStatements
      actualReview := some compoundReport
      redemptionAlternatives := some ⟨redemptionStatementView direct,redemptionStatementView separate⟩}

private def redemptionCompanionStatement (x : Exchange) (f : ReportingFacts)
    (direct : Option FormationResult) (denominator : Nat) : Except FormationReview StatementSet351 := do
  let some result := direct | return emptyStatements
  if let .undeterminedLeg issue := result then throw issue
  let facts := {f with transferors := f.transferors.filter (fun row => x.parties.any (·.id == row.owner))}
  actualStatements x result facts [] (parcelUnits x denominator)

private def filingForIssuance (physical : Exchange) (result : FormationResult) (f : ReportingFacts)
    (denominator snapshotToAssessmentScale : Nat) :
    Except FormationReview Filing351 := do
  if let [t] := physical.founderTransfers then
    if let some a := t.serviceFacts.bind (·.restrictedIssuerAward) then
      if let some e := a.priceExchange then
        if !e.independentClosingAfterFounderIssuance then
          let assessed := founderIssuanceResult result
          let rows := match assessed with
            | .qualified qs => qs.flatMap Settlement.founderServices
            | .mixed qs ts => qs.flatMap Settlement.founderServices ++ ts.flatMap TaxableSettlement.founderServices
            | .taxable _ ts => ts.flatMap TaxableSettlement.founderServices
            | _ => []
          if let some posted := rows.findSome? (fun r =>
              if r.transferIndex == 0 then r.restrictedAward.bind (·.priceSection351) else none) then
            let some holdings := e.postAwardTaxHoldings | throw compoundReport
            let extra := if posted then [awardPriceReportProperty t.recipient a denominator] else []
            let issued ← if physical.cashUnderwritings.isEmpty then pure physical else underwritingIssuance physical
            let atIssue := {issued with holdings, founderTransfers := []}
            return {toStatementSet351 := ← actualStatements atIssue assessed f [] denominator extra}
  let x ← preparePreferred physical
  let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
  match result with
  | .inKindRedemption character direct _ formal companion _ separateReview _ =>
    validateReportedOwners x f
    let directFacts := x.inKindRedemption
    let swapped := direct.map (·.finalHoldings) |>.getD (directFacts.elim x.holdings fun r =>
      let shares := (x.parties.find? (·.id == r.contributor)).bind (fun p => p.issuedClasses.head?)
      inKindSwapHoldings x r (shares.elim 0 (·.shares)))
    let later := {x with
      holdings := swapped
      date := directFacts.elim x.date (·.redemptionDate)
      parties := x.parties.filter (fun p => directFacts.all (fun r => p.id != r.contributor))}
    let directStatement := redemptionCompanionStatement later f companion denominator
    let separateStatement := match formal with
      | some result => redemptionCompanionStatement x f (some result) denominator
      | none => if let some why := separateReview then .error why else .ok emptyStatements
    return ← filingForRedemption character directStatement separateStatement
  | .stockConduitRedemption r formal companion _ _ =>
    validateReportedOwners x f
    let later := {x with
      holdings := conduitSwapHoldings x r
      date := r.redemptionDate
      parties := x.parties.filter (fun p => !r.blocks.any (·.owner == p.id))}
    return ← filingForRedemption r.character
      (redemptionCompanionStatement later f companion denominator)
      (redemptionCompanionStatement x f formal denominator)
  | _ => pure ()
  let result ← match result with
    | .foreignBranchTransfer before rows =>
      -- A branch-level basis adjustment can change the §362 loss
      -- categories even when all the transferor's lots already show gain.
      let taxable := match before with | .taxable .. => true | _ => false
      let affected := (rows.filter fun r => r.usSourceIncome91 != some 0 ||
        !(r.recapture904 == some 0 || (r.recapture904.isSome && r.recapture904 == r.overlap904))).map (·.owner)
      if !taxable && !f.grandfatheredAgreement && !affected.isEmpty then
        let (known, pending) := match founderIssuanceResult before with
          | .qualified qs | .mixed qs _ => (qs,[])
          | .pendingOutboundBasis ps qs _ => (qs,ps.map (·.owner))
          | _ => ([],[])
        return ← branchIssuanceStatements x known f affected pending compoundReport denominator
      pure before
    | .courtAttributeReductions plan .. => pure plan
    | .principalUnderwriting issuance _ => pure issuance
    | other => pure other
  if f.saleClosings304.isSome && (x.stockSaleSeries.isNone || f.simultaneous304Issue.isSome) then throw unexpectedIssue
  if let some issued := f.simultaneous304Issue then
    let issue := review .invalid "simultaneousIssueFacts" "§304(a)(1), Reg. §1.351-3(d)"
      "reconcile one joint formation, its actual and deemed shares, and their common issue price"
    if f.deemed304.isSome then throw issue
    let .stockPurchaseWithFormation (.relatedRedemption r) companion := result | throw issue
    let some a := x.relatedAcquisition | throw issue
    if r.priority.route != .brotherSister || r.exchangeTreatment == some true ||
        a.separateCashPrice.isSome || a.separateNotePrice.isSome then throw issue
    -- The joint tax posting settles the entire issuance before the redemption.
    -- Missing post-redemption basis cannot change any transferred lot category.
    if let .undeterminedLeg why := companion then throw why
    if r.exchangeTreatment != some false || r.beforeRedemptionBasis.isNone then throw issue
    let some p := x.parties.find? (·.id == r.owner) | throw issue
    let [c] := p.issuedClasses | throw issue
    if issued.owner != p.id || issued.stockClass != c.stockClass || issued.shares == 0 ||
        !x.holdings.any (fun h => h.owner == p.id && h.stockClass == c.stockClass &&
          h.votesPerShare == issued.votesPerShare && h.shares == c.shares) ||
        issued.shares*c.value*denominator != c.shares*r.priority.redemptionProperty then throw issue
    let issuance := match companion with
      | .pendingRedemptionBasis before _ _ _ _ ts => if ts.isEmpty then FormationResult.qualified before else .mixed before ts
      | other => other
    let atIssue := {x with relatedAcquisition := none, holdings := issued :: x.holdings}
    return {toStatementSet351 := ← actualStatements atIssue issuance f [] (parcelUnits atIssue denominator)}
  match result with
  | .stockSaleSeries rows => seriesFiling x physical rows none f denominator
  | .stockPurchaseWithFormation (.stockSaleSeries rows) companion => seriesFiling x physical rows (some companion) f denominator
  | .stockPurchaseWithFormation (.bindingOldShareDisposition ..) (.undeterminedLeg planReview) =>
    if f.deemed304.isSome || f.saleClosings304.isSome then throw unexpectedIssue
    return {toStatementSet351 := emptyStatements, actualReview := some planReview}
  | .stockPurchaseWithFormation purchase companion => purchaseFiling x purchase (some companion) f denominator
  | .relatedRedemption _ => purchaseFiling x result none f denominator
  | .courtPlan .. =>
    if f.deemed304.isSome then throw unexpectedIssue
    courtFiling x result f denominator
  | _ =>
    if f.deemed304.isSome then throw unexpectedIssue
    let units := if x.founderTransfers.isEmpty then parcelUnits x denominator else 1
    match result with
    | .qualifiedGainPending pending companion =>
      let qualified := match founderIssuanceResult companion with
        | .qualified qs | .mixed qs _ => qs
        | _ => []
      let pendingReview := if let [row] := pending then row.settlementReview else compoundReport
      if pending.any (fun row => row.domesticExcess.isSome || row.ordinaryLiabilityParcels.isSome) then
        return ← pendingLiabilityStatements x (founderIssuanceResult companion) f
          pending qualified pendingReview units snapshotToAssessmentScale
      let owners := pending.map (·.owner)
      if qualified.isEmpty then throw compoundReport
      partialIssuanceStatements x qualified f owners pendingReview units
    | .pendingOutboundBasis pending qualified _ =>
      let basisReview := if let [row] := pending then row.basisIssue else compoundReport
      if qualified.isEmpty then throw compoundReport
      partialIssuanceStatements x qualified f (pending.map (·.owner)) basisReview units
    | .directReorganization posting (some sub) =>
      match founderIssuanceResult sub with
      | .qualified qualified => mergerCompanionFiling x posting qualified f units
      | _ => directIssuanceStatements x result f units
    | .directReorganization posting none =>
      if posting.reorganizationType == "A" && x.assetPlan.any (·.targetPreDistributionHoldings.isSome) then
        mergerCompanionFiling x posting [] f units
      else directIssuanceStatements x result f units
    | _ => directIssuanceStatements x result f units

private def separateAwardRecords (f : ReportingFacts) (records : Option IssueStatementFacts)
    (other : List IssueStatementFacts := []) :
    Except FormationReview IssueStatementFacts := do
  let some records := records |
    throw (review .missing "awardPropertyFiling" "Reg. §1.351-3(a),(b)"
      "supply the separate property closing's return, stock-class, ruling and attachment records")
  let differentId := fun (a b : ReportTaxpayer) =>
    a.taxId.any (fun id => b.taxId.any (· != id))
  let differs := fun (a b : IssueStatementFacts) =>
    differentId a.acquirer b.acquirer || a.transferors.any (fun o =>
      b.transferors.any (fun t => t.owner == o.owner && differentId o.taxpayer t.taxpayer))
  let opening := f.toIssueStatementFacts
  if differs records opening || other.any (fun prior => !differs prior opening && differs records prior) then
    throw reportIdentityIssue
  return records

private def independentPriceIndices (x : Exchange) : List Nat :=
  x.founderTransfers.zipIdx.filterMap fun (t,i) =>
    if (t.serviceFacts.bind (·.restrictedIssuerAward)).any
      (fun a => a.priceExchange.any (·.independentClosingAfterFounderIssuance)) then some i else none

private def awardPriceClosingDate (x : Exchange) (index : Nat) : Nat :=
  (do
    let transfer ← x.founderTransfers[index]?
    let facts ← transfer.serviceFacts
    let award ← facts.restrictedIssuerAward
    let exchange ← award.priceExchange
    exchange.closing).getD x.date

private def priceClosingRecords (x : Exchange) (index : Nat) (f : ReportingFacts) :
    Option IssueStatementFacts :=
  if let some all := f.awardPriceClosings then
    (all.find? (·.transferIndex == index)).map (·.records)
  else if (independentPriceIndices x).length > 1 then none
  else if x.awardPropertySubscription.isSome then f.awardPriceProperty else f.awardProperty

/-- The employee's price parcel enters a second property statement. The same
physical issuer receives both transfers, with different transferors, tax
registers, amounts, and possible attachments to returns. -/
private def qualifiedPriceStatement (x : Exchange) (index owner : Nat)
    (f : ReportingFacts) : Except FormationReview StatementSet351 := do
  let some transfer := x.founderTransfers[index]? | throw orphanAwardFiling
  let some award := transfer.serviceFacts.bind (·.restrictedIssuerAward) | throw orphanAwardFiling
  let some holdings := award.priceExchange.bind (·.postAwardTaxHoldings) | throw orphanAwardFiling
  let other := (f.awardPriceClosings.getD []).map (·.records)
  let records ← separateAwardRecords f (priceClosingRecords x index f) other
  if award.priceProperties.isEmpty then throw orphanAwardFiling
  let row := awardPriceReportProperty owner award 1
  let exchange : Exchange := {
    date := awardPriceClosingDate x index
    holdings := holdings
    parties := [{id := owner, lots := [], stockValue := row.aggregate.marketValue}]}
  statementSet exchange {toIssueStatementFacts := records} [row]

/-- The filing determination for one separate award-related exchange. -/
private structure AwardFiling where
  statement : Option StatementSet351 := none
  issue : Option FormationReview := none

private def employeePriceStatement (x : Exchange) (service : FounderServicePosting)
    (f : ReportingFacts) : Except FormationReview StatementSet351 := do
  if let some award := service.restrictedAward then
    if award.priceSection351 == some true then
      return ← qualifiedPriceStatement x service.transferIndex service.provider f
    if award.priceSection351.isNone then
      if let some issue := award.priceHoldingPeriodReview then throw issue
  return emptyStatements

private def AwardFiling.ofResult : Except FormationReview StatementSet351 → AwardFiling
  | .ok statement => {statement := some statement}
  | .error issue => {issue := some issue}

private def filingReviewKey (issue : FormationReview) :=
  (issue.kind, issue.code, issue.authority, issue.scaleFactor)

private def matchingEntries (equal : α → α → Bool) : List α → List α → List α
  | [], _ => []
  | entry :: rest, candidates =>
    if candidates.any (equal entry) then
      entry :: matchingEntries equal rest (candidates.eraseP (equal entry))
    else matchingEntries equal rest candidates

private def sameEntries (equal : α → α → Bool) (a b : List α) : Bool :=
  a.length == b.length && (matchingEntries equal a b).length == a.length

private def sameOptional (equal : α → α → Bool) : Option α → Option α → Bool
  | some a, some b => equal a b
  | none, none => true
  | _, _ => false

private def sameTaxpayer (a b : ReportTaxpayer) : Bool :=
  a.name == b.name && a.taxId == b.taxId && a.ownReturn == b.ownReturn &&
    sameOptional (sameEntries (· == ·)) a.cfcShareholderReturns b.cfcShareholderReturns

private def sameStatementContents (a b : Statement351) : Bool :=
  a.title == b.title && sameTaxpayer a.subject b.subject &&
    sameEntries sameTaxpayer a.counterparties b.counterparties &&
    sameEntries (· == ·) a.transferDates b.transferDates && a.property == b.property &&
    a.grandfatheredProperty == b.grandfatheredProperty && sameEntries (· == ·) a.rulings b.rulings

private def sameStatement (a b : Statement351) : Bool :=
  sameStatementContents a b && sameEntries (· == ·) a.attachToReturns b.attachToReturns

private def sameStatementSet (a b : StatementSet351) : Bool :=
  a.amountDenominator == b.amountDenominator &&
    sameEntries sameStatement a.transferorStatements b.transferorStatements &&
    sameOptional sameStatement a.corporationStatement b.corporationStatement &&
    sameOptional sameStatement a.exemptCorporateStatement b.exemptCorporateStatement &&
    sameEntries (· == ·) a.corporationExceptionReturns b.corporationExceptionReturns &&
    sameEntries (· == ·) a.permanentRecords b.permanentRecords

/-- Preserve the statement if every view establishes it, even when the
remaining reporting findings differ. -/
private def agreeAwardFiling (a b : AwardFiling) : AwardFiling :=
  let same := sameOptional sameStatementSet a.statement b.statement
  let statement := if same then a.statement else none
  let issue := if same && a.issue.map filingReviewKey == b.issue.map filingReviewKey then
    a.issue else some compoundReport
  ⟨statement, issue⟩

private def matchAwardPrices (compare : AwardFiling → AwardFiling → AwardFiling)
    (left right : List (Nat × AwardFiling)) : List (Nat × AwardFiling) :=
  let indices := ((left.map Prod.fst ++ right.map Prod.fst).eraseDups).mergeSort (· ≤ ·)
  indices.map fun i => (i, compare ((left.lookup i).getD {}) ((right.lookup i).getD {}))

private def combineAwardFiling (a b : AwardFiling) : AwardFiling :=
  if a.statement.isNone && a.issue.isNone then b
  else if b.statement.isNone && b.issue.isNone then a
  else agreeAwardFiling a b

private def servicePriceFiling (x : Exchange) (f : ReportingFacts)
    (qs : List Settlement) (ts : List TaxableSettlement) : List (Nat × AwardFiling) :=
  let rows := qs.flatMap Settlement.founderServices ++ ts.flatMap TaxableSettlement.founderServices
  let services := rows.filter fun row =>
    !(x.founderTransfers[row.transferIndex]?.bind (fun t =>
      t.serviceFacts.bind (·.restrictedIssuerAward) |>.bind (·.priceExchange))).any
      (!·.independentClosingAfterFounderIssuance) &&
    row.restrictedAward.any (fun a => a.priceSection351.isSome || a.priceHoldingPeriodReview.isSome)
  let prices := services.map fun row => (row.transferIndex, AwardFiling.ofResult (employeePriceStatement x row f))
  prices.mergeSort (fun a b => a.1 ≤ b.1)

private structure AwardFilings where
  subscription : AwardFiling := {}
  price : List (Nat × AwardFiling) := []

private def AwardFilings.agree (a b : AwardFilings) : AwardFilings :=
  ⟨agreeAwardFiling a.subscription b.subscription, matchAwardPrices agreeAwardFiling a.price b.price⟩

private def AwardFilings.combine (a b : AwardFilings) : AwardFilings :=
  ⟨combineAwardFiling a.subscription b.subscription, matchAwardPrices combineAwardFiling a.price b.price⟩

private def awardFilingResult (x : Exchange) (original : Except FormationReview Filing351)
    (awards : AwardFilings) (separatePrice explicitClosings : Bool) : Except FormationReview Filing351 :=
  let useClosings := explicitClosings || awards.price.length > 1
  let single := if useClosings then {} else (awards.price.head?.map Prod.snd).getD {}
  let property := if separatePrice then awards.subscription else single
  let price := if separatePrice then single else {}
  let closings := if useClosings then some (awards.price.map fun (i,row) =>
    (⟨i,awardPriceClosingDate x i,row.statement,row.issue⟩ : AwardPriceClosingFiling)) else none
  if property.statement.isNone && property.issue.isNone && price.statement.isNone && price.issue.isNone &&
      closings.isNone then
    original
  else
    let base := match original with
      | .ok report => report
      | .error issue => {toStatementSet351 := emptyStatements, actualReview := some issue}
    .ok {base with
      awardProperty := property.statement
      awardPropertyReview := property.issue
      awardPriceProperty := price.statement
      awardPricePropertyReview := price.issue
      awardPriceClosings := closings}

/-- Visit every result constructor, including the companion of a distinct
transaction and the alternatives of an unresolved transaction. The original
physical exchange supplies award indices and filing records throughout; it
must not be replaced by a residual property or cash-sale exchange. -/
private def awardFilings (x : Exchange) (f : ReportingFacts) :
    FormationResult → AwardFilings
  | .successiveIssue _ _ first _ => awardFilings x f first
  | .separateContractClosings .. => {}
  | .pendingFounderGift _ _ original | .pendingFounderGiftPools _ _ original => awardFilings x f original
  | .pendingIndependentAward index _ owner _ issue _ original =>
    -- §1.362-4(g)(1) classifies the parcel before the basis election. The
    -- evaluator reaches this review only after resolving §351 qualification.
    let price := if issue.code == awardPriceBasisElection.code then
      AwardFiling.ofResult (qualifiedPriceStatement x index owner f)
    else {issue := some issue}
    AwardFilings.combine {price := [(index,price)]} (awardFilings x f original)
  | .awardAndPropertyIssue _ owner _ original property =>
    let separate := AwardFiling.ofResult (do
      if let .taxable .. := property then return emptyStatements
      if let .undeterminedLeg why := property then throw why
      let some subscription := x.awardPropertySubscription | throw orphanAwardFiling
      let records ← separateAwardRecords f f.awardProperty
      actualStatements (subscription.exchange owner x.auditSection351) property
        {toIssueStatementFacts := records})
    AwardFilings.combine {subscription := separate} (awardFilings x f original)
  | .taxableAcquisitiveLiquidation _ => {}
  | .qualified qs | .qualifiedPending qs _ => {price := servicePriceFiling x f qs []}
  | .taxable _ ts | .cashSalesPendingFormation ts _ => {price := servicePriceFiling x f [] ts}
  | .mixed qs ts | .pendingFounderFormation qs ts _ | .pendingOutboundBasis _ qs ts =>
    {price := servicePriceFiling x f qs ts}
  | .fixedSeniorAddition q _ | .soleOwnerAddition q _ => {price := servicePriceFiling x f [q] []}
  | .pendingRedemptionBasis qs _ _ _ _ ts => {price := servicePriceFiling x f qs ts}
  | .stockSaleSeries rows => {price := servicePriceFiling x f [] (rows.filterMap fun (_, r) =>
      match r with | .ordinarySale t => some t | _ => none)}
  | .shareSurrender _ _ _ r | .abandonedProperty _ r | .operatingAssetPurchase _ r
  | .stocklessOperatingTransfer _ _ r | .foreignBranchTransfer r _
  | .forwardTriangular _ _ _ _ _ r _ | .reverseTriangular _ _ _ _ _ r _ | .pendingNoteSources r _ | .pendingDebtAllocation r _ _
  | .courtAttributeReductions r _ _ | .courtPlan _ _ r | .qualifiedGainPending _ r
  | .principalUnderwriting r _ => awardFilings x f r
  | .propertyBarters _ _ r | .stockConduitRedemption _ r .. | .inKindRedemption _ _ _ r ..
  | .directReorganization _ r | .typeBReorganization _ _ _ _ r | .typeERecapitalization _ _ _ r | .typeFReorganization _ _ _ _ r | .triangularTypeC _ _ _ _ _ r | .pendingMarketDiscount _ _ r =>
    match r with | none => {} | some other => awardFilings x f other
  | .stockPurchaseWithFormation purchase formation =>
    AwardFilings.combine (awardFilings x f formation) (awardFilings x f purchase)
  | .pendingZeroOwners _ _ r alternative | .separateForeignAsset _ _ _ r alternative
  | .cashDebtInstrumentPurchase _ _ _ _ _ _ r alternative
  | .cashNoncorporateInterestPurchase _ _ _ r alternative =>
    let primary := awardFilings x f r
    match alternative with
    | none => primary
    | some other => AwardFilings.agree primary (awardFilings x f other)
  | .pendingCourtGControlGroup _ _ _ l r | .noncorporatePoolAlternatives _ l r
  | .contingentRightValueRange _ _ _ _ l r =>
    AwardFilings.agree (awardFilings x f l) (awardFilings x f r)
  | .pendingPurchasedArrears _ _ _ _ _ _ l r _ _ _
  | .pendingPurchasedClaims _ _ _ l r _ _ =>
    match l, r with
    | some low, some high => AwardFilings.agree (awardFilings x f low) (awardFilings x f high)
    | some low, none => awardFilings x f low
    | none, some high => AwardFilings.agree {} (awardFilings x f high)
    | none, none => {}
  | .pendingZeroControlViews _ _ _ _ _ cases =>
    let filings := cases.attach.map fun ⟨(_, _, _, r), mem⟩ =>
      have := List.sizeOf_lt_of_mem mem
      awardFilings x f r
    match filings with
    | [] => {}
    | a :: rest => rest.foldl AwardFilings.agree a
  | .stocklessReferral _ _ determined l r =>
    match determined with
    | some actual => awardFilings x f actual
    | none =>
      let a := match l with | none => {} | some low => awardFilings x f low
      let b := match r with | none => {} | some high => awardFilings x f high
      AwardFilings.agree a b
  | .pendingOrdinary355Control _ _ _ distributor l r =>
    let a := match l with | none => {} | some low => awardFilings x f low
    let b := match r with | none => {} | some high => awardFilings x f high
    AwardFilings.combine (awardFilings x f distributor) (AwardFilings.agree a b)
  | .relatedRedemption _ | .undeterminedLeg _ | .pendingJointRedemption _ _ _
  | .pendingJointNoteCompanionCost .. | .pendingJointNotePrice .. | .pendingPurchaseDateControl ..
  | .bindingOldShareDisposition .. | .otherTreatment _ => {}
termination_by result => sizeOf result
decreasing_by all_goals simp_all +arith <;> omega

private def sameFilingReview (left right : Option FormationReview) : Bool :=
  left.map filingReviewKey == right.map filingReviewKey

private def sameSaleClosingFiling (a b : SaleClosingFiling) : Bool :=
  sameEntries (· == ·) a.sellers b.sellers && sameOptional sameStatementSet a.statements b.statements &&
    sameFilingReview a.issue b.issue

/-- Each significant transferor can file its own complete, agreed statement.
The corporation must agree on the whole exchange. Its obligation and the
same-return exception are determined separately for each return. -/
private def agreedStatements (left right : StatementSet351) : StatementSet351 := Id.run do
  if left.amountDenominator != right.amountDenominator then return emptyStatements
  let corporate := match left.corporationStatement, right.corporationStatement with
    | some a, some b => do
      if !sameStatementContents a b then none else
      let returns := matchingEntries (· == ·) a.attachToReturns b.attachToReturns
      if returns.isEmpty then none else some {a with attachToReturns := returns}
    | _, _ => none
  let requirement := left.corporationStatement.or left.exemptCorporateStatement
  let otherRequirement := right.corporationStatement.or right.exemptCorporateStatement
  let sameRequirement := requirement.isSome && sameOptional sameStatementContents requirement otherRequirement
  let exceptions := left.corporationExceptionReturns.filter fun id => Id.run do
    if !right.corporationExceptionReturns.contains id || !sameRequirement then return false
    let l := left.transferorStatements.filter (fun s => s.attachToReturns.contains id)
    let r := right.transferorStatements.filter (fun s => s.attachToReturns.contains id)
    return !l.isEmpty && sameEntries sameStatementContents l r
  return {
    transferorStatements := matchingEntries sameStatement left.transferorStatements right.transferorStatements
    corporationStatement := corporate
    corporationExceptionReturns := exceptions
    permanentRecords := matchingEntries (· == ·) left.permanentRecords right.permanentRecords
    amountDenominator := left.amountDenominator
    exemptCorporateStatement := if corporate.isNone && !exceptions.isEmpty then requirement else none }

private def agreeFiling (why : FormationReview) (left right : Except FormationReview Filing351) :
    Except FormationReview Filing351 := do
  match left, right with
  | .ok a, .ok b =>
    let agreedDeemed := sameOptional sameStatementSet a.deemedContribution b.deemedContribution &&
      sameOptional (sameEntries sameSaleClosingFiling) a.saleClosings b.saleClosings &&
      sameFilingReview a.deemedReview b.deemedReview
    let samePartial := fun (l r : PartialTransferorStatement351) =>
      l.owner == r.owner && sameStatement l.statement r.statement &&
        filingReviewKey l.issue == filingReviewKey r.issue
    let agreedActual := sameStatementSet a.toStatementSet351 b.toStatementSet351 &&
      sameEntries samePartial a.partialTransferorStatements b.partialTransferorStatements &&
      sameFilingReview a.actualReview b.actualReview
    if agreedActual && agreedDeemed then return a
    let statements := agreedStatements a.toStatementSet351 b.toStatementSet351
    let partials := if a.amountDenominator == b.amountDenominator then
      matchingEntries samePartial a.partialTransferorStatements b.partialTransferorStatements else []
    if statements == emptyStatements && partials.isEmpty && agreedDeemed && a.deemedContribution.isNone &&
        a.saleClosings.isNone && a.deemedReview.isNone then throw why
    return {
      toStatementSet351 := statements
      partialTransferorStatements := partials
      actualReview := if agreedActual then a.actualReview else some why
      deemedContribution := if agreedDeemed then a.deemedContribution else none
      saleClosings := if agreedDeemed then a.saleClosings else none
      deemedReview := if agreedDeemed then a.deemedReview else some why }
  | .error a, .error b => throw (if filingReviewKey a == filingReviewKey b then a else why)
  | _, _ => throw why

private def incompleteActualFiling (why : FormationReview) (known : Except FormationReview Filing351) :
    Except FormationReview Filing351 := do
  let filed ← known
  return {filed with
    toStatementSet351 := withoutCorporateStatement filed.toStatementSet351
    actualReview := some why}

/-- Uncertain zero-value owners can leave the whole corporate filing fixed
when their parcels have no basis and no possible significant taxpayer entry. -/
private def invariantZeroOwnerTotals (x : Exchange) (f : ReportingFacts) (owners : List Nat) : Bool :=
  (validateReportClasses x f).isOk && owners.all fun owner =>
    (x.parties.find? (·.id == owner)).any (fun p => p.lots.all (fun l => l.value == 0 && l.basis == 0)) &&
    (match reportingTaxpayer x f owner with | .ok none => true | _ => false)

private def excludingReportedOwners (x : Exchange) (f : ReportingFacts) (owners : List Nat) : Exchange × ReportingFacts :=
  ({x with parties := x.parties.filter (fun p => !owners.contains p.id)},
    {f with transferors := f.transferors.filter (fun p => !owners.contains p.owner)})

/-- For one operating parcel exchanged for common stock and the valued
right, the range reallocates a fixed price between stock and boot. The owner,
share counts, pretax parcel amounts and qualification stay fixed. The
§351(b) gain is the lesser of boot and realized gain, so its recognition
category can change only if the endpoint categories differ. -/
private def singleParcelContingentFiling (x : Exchange) (owner lot : Nat) : Bool :=
  match x.parties.find? (·.id == owner) with
  | some p => match p.lots with
    | [asset] => p.id == owner && asset.id == lot &&
      (match asset.exposure with | .operating _ => true | _ => false) &&
      p.debt + p.deductibleDebt + p.nonsecurityClaim + p.accruedInterest + p.services == 0 &&
      p.investmentContract.isNone && p.expenseSchedule.isNone && p.issuerDebtFacts.isNone &&
      p.restrictedServiceAwards.isNone && p.distributedAssets.isNone && p.propertyBarters.isNone &&
      x.investment.plannedCompany.isNone && !x.investment.ricOrReit && !x.investment.laterDiversification &&
      x.existingAssets.isEmpty && x.postLookThrough.isNone &&
      x.cashUnderwritings.all (fun u => u.principalResale.isNone && (u.agent || u.transitory) &&
        u.purchaser != owner && u.underwriter != owner) &&
      x.distributor355.isNone && x.qualified355ControlTable.isNone && x.ordinary355ControlTable.isNone &&
      x.preferredTransition.isNone &&
      !x.bankruptcyStockForDebt && !x.reorganizationPlan && x.inKindRedemption.isNone &&
      x.stockConduitRedemption.isNone && x.assetPlan.isNone && x.priorShareSurrender.isNone &&
      x.soleOwnerContribution.isNone && x.soleOwnerFixedSenior.isNone && x.courtPayments.isNone &&
      x.awardPropertySubscription.isNone && x.forwardTriangularMerger.isNone && x.reverseTriangularMerger.isNone && x.typeBReorganization.isNone && x.typeERecapitalization.isNone && x.typeFReorganization.isNone && x.triangularTypeCMerger.isNone && x.foreignAssetTransfer.isNone
    | _ => false
  | _ => false

/-- Preserve independently established transferor forms across a bond or
purchased coupon review. Property of an owner with an unfinished bond leg
remains explicitly partial on that owner's form. -/
private def pendingBondFiling (x : Exchange) (owners : List Nat) (issue : FormationReview)
    (companion : Option FormationResult) (f : ReportingFacts) (denominator : Nat) :
    Except FormationReview Filing351 := do
  match companion with
  | some (.qualified qs) => do
    let parties := x.parties.filterMap fun p =>
      if !owners.contains p.id then some p
      else if qs.any (·.owner == p.id) then some {p with issuerDebtFacts := none, accruedInterest := 0}
      else none
    let remaining := {x with parties}
    let facts := {f with
      transferors := f.transferors.filter (fun p => parties.any (·.id == p.owner))
      completeAttachmentsOn := []}
    validateReportClasses remaining facts
    let assessed := (qs.filter hasReportableProperty).map fun q =>
      let supplied := facts.transferors.find? (·.owner == q.owner)
      (q, if supplied.any (fun t => !validTaxpayer t.taxpayer) then .error reportIdentityIssue
          else reportingTaxpayer remaining facts q.owner)
    let identified := (assessed.filter fun (_, result) => result.isOk).map Prod.fst
    let errors := assessed.filterMap fun (_, result) => match result with
      | .error why => some why
      | .ok _ => none
    let invalidAttachment := !f.completeAttachmentsOn.Nodup ||
      !f.completeAttachmentsOn.all f.acquirer.returns.contains
    let filingIssue := if invalidAttachment then some reportAttachmentIssue else
      (errors.find? (·.kind == .invalid)).orElse (fun _ => errors.head?)
    if identified.isEmpty then
      return {toStatementSet351 := emptyStatements, actualReview := some (filingIssue.getD issue)}
    let units := parcelUnits remaining denominator
    let complete ← actualStatements remaining (.qualified (identified.filter
      (fun q => !owners.contains q.owner))) facts [] units
    let partials ← (identified.filter (fun q => owners.contains q.owner)).flatMapM fun q => do
      let known ← actualStatements remaining (.qualified [q]) facts [] units
      return known.transferorStatements.map (fun s => (⟨q.owner,s,issue⟩ : PartialTransferorStatement351))
    return {
      toStatementSet351 := withoutCorporateStatement complete
      partialTransferorStatements := partials
      actualReview := some (filingIssue.getD issue)}
  | _ => return {toStatementSet351 := emptyStatements, actualReview := some issue}

private def validateCouponFiling (x : Exchange) (f : ReportingFacts) : Except FormationReview Unit := do
  validateReportedOwners x f
  if f.deemed304.isSome || f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue

private def pendingPurchasedCouponFiling (x : Exchange) (owners : List Nat) (issue : FormationReview)
    (companion alternative : Option FormationResult) (f : ReportingFacts) (denominator : Nat) :
    Except FormationReview Filing351 := do
  validateCouponFiling x f
  let first := pendingBondFiling x owners issue companion f denominator
  match alternative with
  | none => first
  | some _ => agreeFiling issue first (pendingBondFiling x owners issue alternative f denominator)

/-- The stock retirement of a separately established claim contributes
its original FMV and basis when it qualifies under §351. Neither the
surviving bond nor the separately earned coupon enters the statement. -/
private def settledPurchasedCouponFiling (x : Exchange) (claims : List PendingPurchasedClaim)
    (companion : Option FormationResult) (f : ReportingFacts) (denominator : Nat) :
    Except FormationReview Filing351 := do
  validateCouponFiling x f
  let owners := claims.map (·.owner)
  let parties := x.parties.map fun p =>
    if owners.contains p.id then {p with issuerDebtFacts := none, accruedInterest := 0} else p
  let remaining := {x with parties}
  let units := parcelUnits remaining denominator
  let amounts ← (claims.filter (fun c => c.claimSettlement.any (·.qualifies351))).mapM fun c => do
    let supplied : Option (Nat × Nat × Int) := do
      let settled ← c.claimSettlement
      let holder ← x.parties.find? (fun (party : Transferor) => party.id == c.owner)
      let records ← holder.issuerDebtFacts
      let finding ← (records.acquiredClaimFindings.getD []).find? (fun (f : AcquiredClaimFinding) =>
        f.obligation == settled.obligation && f.bond == c.instrument)
      let original ← (records.purchasedClaimSettlements.getD []).find? (fun (entry : PurchasedClaimSettlement) =>
        entry.obligation == settled.obligation)
      return (finding.claimStock.value, original.claimAdjustedBasis, settled.recognizedGain)
    let some (value,basis,recognized) := supplied | throw reportIdentityIssue
    let original : ReportAmount := ⟨value*units,basis*units⟩
    return (⟨c.owner,reportLot original false false (recognized > 0),original⟩ : OwnerReportProperty)
  let result := companion.getD (.qualified [])
  return {toStatementSet351 := ← actualStatements remaining result f [] units amounts}

private def formationFilingCore (x : Exchange) (result : FormationResult) (f : ReportingFacts)
    (denominator snapshotToAssessmentScale : Nat) :
    Except FormationReview Filing351 := do
  match result with
  | .successiveIssue _ issue first _ =>
    if let some why := issue then
      return {toStatementSet351 := emptyStatements, actualReview := some why}
    formationFilingCore {x with integration := .independent, successiveIssue := none} first f denominator snapshotToAssessmentScale
  | .shareSurrender issuer issue rows other =>
    if let .undeterminedLeg why := other then throw why
    formationFilingCore (← applySurrenderBasis x issuer issue rows denominator) other f denominator snapshotToAssessmentScale
  | .operatingAssetPurchase _ other =>
    if let .undeterminedLeg why := other then throw why
    let (_,remaining) ← separateOperatingPurchases x
    formationFilingCore remaining other f denominator snapshotToAssessmentScale
  | .cashDebtInstrumentPurchase seller _ _ _ _ scenario companion alternative
  | .cashNoncorporateInterestPurchase {seller, ..} _ scenario companion alternative =>
    let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
    validateReportedOwners x f
    if f.deemed304.isSome || f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue
    let soldOnly := x.parties.any (fun p => p.id == seller && p.lots.length == 1 && p.stockValue == 0)
    let (remaining, facts) := excludingReportedOwners x f (if soldOnly then [seller] else [])
    let remaining := {remaining with
      cashDebtPurchase := none
      cashNoncorporateInterestPurchase := none
      cashNoncorporateInterestPurchases := none}
    if remaining.parties.isEmpty then
      let why := match companion with | .undeterminedLeg issue => some issue | _ => none
      return {toStatementSet351 := emptyStatements, actualReview := why}
    let primary := formationFilingCore remaining companion facts denominator snapshotToAssessmentScale
    if let some other := alternative then
      let why := scenario.getD compoundReport
      match agreeFiling why primary (formationFilingCore remaining other facts denominator snapshotToAssessmentScale) with
      | .ok filed => return filed
      | .error issue => return {toStatementSet351 := emptyStatements, actualReview := some issue}
    else
      if let .undeterminedLeg why := companion then
        return {toStatementSet351 := emptyStatements, actualReview := some why}
      primary
  | .noncorporatePoolAlternatives _ first second =>
    let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
    agreeFiling compoundReport (formationFilingCore x first f denominator snapshotToAssessmentScale) (formationFilingCore x second f denominator snapshotToAssessmentScale)
  | .contingentRightValueRange owner lot _ _ first second =>
    if !singleParcelContingentFiling x owner lot then throw compoundReport
    -- The grandfathered statement needs only pre-transfer value and basis.
    -- An open installment settlement cannot change those amounts.
    if f.grandfatheredAgreement && x.parties.length == 1 && x.distributions.isEmpty && x.cashUnderwritings.isEmpty then
      if let (.qualifiedGainPending [_] (.qualified []), .qualifiedGainPending [_] (.qualified [])) := (first, second) then
        if f.deemed304.isSome || f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue
        let some parcel := (x.parties.head?).bind (fun p => p.lots.head?) | throw compoundReport
        let amount : ReportAmount := ⟨parcel.value,parcel.basis⟩
        return {toStatementSet351 := ← statementSet x f [⟨owner,{},amount⟩]}
    agreeFiling compoundReport (formationFilingCore x first f denominator snapshotToAssessmentScale) (formationFilingCore x second f denominator snapshotToAssessmentScale)
  | .pendingZeroOwners owners issue first alternative =>
    let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
    validateReportedOwners x f
    let invariant := invariantZeroOwnerTotals x f owners
    let records := if invariant then f else {f with completeAttachmentsOn := []}
    let (remaining, facts) := excludingReportedOwners x records owners
    let primary := formationFilingCore remaining first facts denominator snapshotToAssessmentScale
    let known := match alternative with
      | none => primary
      | some other => agreeFiling issue primary (formationFilingCore remaining other facts denominator snapshotToAssessmentScale)
    if invariant then known else incompleteActualFiling issue known
  | .pendingZeroControlViews owners _ _ _ issue views =>
    let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
    validateReportedOwners x f
    let invariant := invariantZeroOwnerTotals x f owners
    let records := if invariant then f else {f with completeAttachmentsOn := []}
    let (remaining, facts) := excludingReportedOwners x records owners
    let filings := views.attach.map fun ⟨(_, _, _, other), mem⟩ =>
      have := List.sizeOf_lt_of_mem mem
      formationFilingCore remaining other facts denominator snapshotToAssessmentScale
    match filings with
    | [] => throw issue
    | first :: others =>
      let known := others.foldl (agreeFiling issue) first
      if invariant then known else incompleteActualFiling issue known
  | .pendingMarketDiscount bonds issue companion =>
    let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
    if !(f.transferors.map (·.owner)).Nodup || f.transferors.any (fun t => !x.parties.any (·.id == t.owner)) then
      throw reportIdentityIssue
    if f.deemed304.isSome || f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue
    pendingBondFiling x (bonds.map (·.owner)) issue companion f denominator
  | .pendingPurchasedArrears owner _ _ _ _ issue low high _ _ _ =>
    let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
    pendingPurchasedCouponFiling x [owner] issue low high f denominator
  | .pendingPurchasedClaims claims issue _ low high _ _ =>
    let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
    match issue with
    | none => settledPurchasedCouponFiling x claims low f denominator
    | some why => pendingPurchasedCouponFiling x (claims.map (·.owner)) why low high f denominator
  | .stocklessReferral _ issue .. =>
    let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
    if !(f.transferors.map (·.owner)).Nodup || f.transferors.any (fun t =>
        !x.parties.any (·.id == t.owner) || !validTaxpayer t.taxpayer) then throw reportIdentityIssue
    if f.deemed304.isSome || f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue
    return {toStatementSet351 := emptyStatements, actualReview := some issue}
  | .stocklessOperatingTransfer transfers issue other =>
    if let .undeterminedLeg why := other then throw why
    let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
    if !(f.transferors.map (·.owner)).Nodup || f.transferors.any (fun t => !x.parties.any (·.id == t.owner)) then
      throw reportIdentityIssue
    let owners := transfers.map (·.owner)
    let remaining := withoutStocklessOperatingTransfers x transfers
    if remaining.parties.isEmpty then
      if f.deemed304.isSome || f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue
      return {toStatementSet351 := emptyStatements, actualReview := some issue}
    let facts := {f with transferors := f.transferors.filter (fun p => !owners.contains p.owner)}
    return ← formationFilingCore remaining other facts denominator snapshotToAssessmentScale
  | .pendingIndependentAward _ _ _ _ _ _ original | .pendingFounderGift _ _ original | .pendingFounderGiftPools _ _ original =>
    formationFilingCore x original f denominator snapshotToAssessmentScale
  | .awardAndPropertyIssue _ _ _ original _ =>
    formationFilingCore {x with awardPropertySubscription := none} original f denominator snapshotToAssessmentScale
  | .forwardTriangular _ _ _ _ _ other _ =>
    formationFilingCore {x with forwardTriangularMerger := none} other f denominator snapshotToAssessmentScale
  | .reverseTriangular _ _ _ _ _ other _ =>
    formationFilingCore {x with reverseTriangularMerger := none} other f denominator snapshotToAssessmentScale
  | .typeBReorganization _ _ _ _ none
  | .typeERecapitalization _ _ _ none
  | .typeFReorganization _ _ _ _ none
  | .triangularTypeC _ _ _ _ _ none =>
    if f.deemed304.isSome || f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue
    return {toStatementSet351 := emptyStatements}
  | .typeBReorganization _ _ _ _ (some other) =>
    formationFilingCore {x with typeBReorganization := none} other f denominator snapshotToAssessmentScale
  | .typeERecapitalization _ _ _ (some other) =>
    formationFilingCore {x with typeERecapitalization := none} other f denominator snapshotToAssessmentScale
  | .typeFReorganization _ _ _ _ (some other) =>
    formationFilingCore {x with typeFReorganization := none} other f denominator snapshotToAssessmentScale
  | .triangularTypeC _ _ _ _ _ (some other) =>
    formationFilingCore {x with triangularTypeCMerger := none} other f denominator snapshotToAssessmentScale
  | .separateForeignAsset _ _ _ other none =>
    formationFilingCore {x with foreignAssetTransfer := none} other f denominator snapshotToAssessmentScale
  | .separateForeignAsset owner _ _ first (some second) =>
    validateReportedOwners x f
    let (remaining, facts) := excludingReportedOwners {x with foreignAssetTransfer := none}
      {f with completeAttachmentsOn := []} [owner]
    let issue := review .missing "foreignContributorFiling" "Reg. §1.351-3"
      "establish whether the distinct domestic stock issue belongs to the unresolved property exchange"
    let known := agreeFiling issue (formationFilingCore remaining first facts denominator snapshotToAssessmentScale)
      (formationFilingCore remaining second facts denominator snapshotToAssessmentScale)
    if let (.taxable .., .taxable ..) := (first, second) then known else incompleteActualFiling issue known
  | .abandonedProperty rows other =>
    let remaining := withoutAbandonments x rows
    if !(f.transferors.map (·.owner)).Nodup || f.transferors.any (fun t =>
        !x.parties.any (·.id == t.owner) || !validTaxpayer t.taxpayer) then throw reportIdentityIssue
    if let .undeterminedLeg why := other then throw why
    if let .otherTreatment _ := other then
      if remaining.parties.all (·.lots.isEmpty) then
        if f.deemed304.isSome || f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue
        return {toStatementSet351 := emptyStatements}
    let facts := {f with transferors := f.transferors.filter (fun t => remaining.parties.any (·.id == t.owner))}
    return ← formationFilingCore remaining other facts denominator snapshotToAssessmentScale
  | .propertyBarters rows pending other =>
    let owners := rows.map (·.owner) ++ pending.map Prod.fst
    let underwritingOwners := x.cashUnderwritings.map fun u =>
      if !u.agent && !u.transitory && u.principalResale.isSome then u.underwriter else u.purchaser
    if !(f.transferors.map (·.owner)).Nodup || f.transferors.any (fun t =>
        (!x.parties.any (·.id == t.owner) && !underwritingOwners.contains t.owner) ||
          (owners.contains t.owner && !validTaxpayer t.taxpayer)) then throw reportIdentityIssue
    match other with
    | none =>
      if f.deemed304.isSome || f.simultaneous304Issue.isSome || f.saleClosings304.isSome then throw unexpectedIssue
      return {toStatementSet351 := emptyStatements}
    | some r =>
      if let .undeterminedLeg why := r then throw why
      let parties := x.parties.filterMap fun p =>
        if owners.contains p.id then (barterAndSeparateIssue p).map Prod.snd else some p
      let remaining := {x with parties := parties}
      let facts := {f with transferors := f.transferors.filter (fun o =>
        parties.any (·.id == o.owner) || underwritingOwners.contains o.owner)}
      return ← formationFilingCore remaining r facts denominator snapshotToAssessmentScale
  | .pendingJointNoteCompanionCost _ _ _ _ _ costReview => throw costReview
  | .pendingPurchaseDateControl _ _ _ _ _ _ exchangeTreatment _ _ controlReview =>
    if exchangeTreatment != some true then throw controlReview
    -- This result identifies a standalone cash purchase. An ordinary
    -- sale issues no stock, and a §302 exchange does not trigger the
    -- deemed contribution in §304(a)(1) reserved for §301 distributions.
    if f.deemed304.isSome || f.saleClosings304.isSome || f.simultaneous304Issue.isSome then throw unexpectedIssue
    return {toStatementSet351 := emptyStatements}
  | .pendingJointNotePrice _ priceReview => throw priceReview
  | _ => filingForIssuance x result f denominator snapshotToAssessmentScale
termination_by sizeOf result
decreasing_by all_goals simp_all +arith <;> omega

def formationFiling (x : Exchange) (result : FormationResult) (f : ReportingFacts)
    (denominator : Nat := 1) (snapshotToAssessmentScale : Nat := denominator) :
    Except FormationReview Filing351 := do
  let pricedAward := x.founderTransfers.any fun t =>
    t.serviceFacts.any fun s => s.restrictedIssuerAward.any (fun a =>
      a.priceExchange.isSome || a.priceProperties.any (·.separateTaxableDisposition != some true))
  if (f.awardProperty.isSome && x.awardPropertySubscription.isNone && !pricedAward) ||
      (f.awardPriceProperty.isSome && (x.awardPropertySubscription.isNone || !pricedAward)) then
    throw orphanAwardFiling
  if let some closings := f.awardPriceClosings then
    let indices := closings.map (·.transferIndex)
    if !indices.Nodup || !indices.all (independentPriceIndices x).contains || f.awardPriceProperty.isSome ||
        (x.awardPropertySubscription.isNone && f.awardProperty.isSome) then throw orphanAwardFiling
  let baseFacts := {f with
    awardProperty := none
    awardPriceProperty := none
    awardPriceClosings := none}
  let base := formationFilingCore x result baseFacts denominator snapshotToAssessmentScale
  awardFilingResult x base (awardFilings x f result)
    x.awardPropertySubscription.isSome f.awardPriceClosings.isSome

/-- When two operating-asset purchase exchanges separate into the same
remaining §351 exchange with identical companion results and award context,
their §1.351-3 filings are identical even if the sold purchase parcels diverge
on `controlledContingentRatable` or buyer-cost determinations. -/
theorem formationFiling_operatingAssetPurchase_invariant
    (x₁ x₂ remaining : Exchange) (sales₁ sales₂ : List Transferor)
    (rows₁ rows₂ : List TaxableSettlement) (companion : FormationResult)
    (f : ReportingFacts) (d s : Nat)
    (hDate : x₁.date = x₂.date)
    (hPart₁ : separateOperatingPurchases x₁ = .ok (sales₁, remaining))
    (hPart₂ : separateOperatingPurchases x₂ = .ok (sales₂, remaining))
    (hTransfers : x₁.founderTransfers = x₂.founderTransfers)
    (hSub : x₁.awardPropertySubscription = x₂.awardPropertySubscription)
    (hAwards : awardFilings x₁ f companion = awardFilings x₂ f companion) :
    formationFiling x₁ (.operatingAssetPurchase rows₁ companion) f d s =
      formationFiling x₂ (.operatingAssetPurchase rows₂ companion) f d s := by
  have hClosing : ∀ i, awardPriceClosingDate x₁ i = awardPriceClosingDate x₂ i := fun i => by
    simp [awardPriceClosingDate, hTransfers, hDate]
  have hIndices : independentPriceIndices x₁ = independentPriceIndices x₂ := by
    simp [independentPriceIndices, hTransfers]
  have hBase : ∀ bf,
      formationFilingCore x₁ (.operatingAssetPurchase rows₁ companion) bf d s =
      formationFilingCore x₂ (.operatingAssetPurchase rows₂ companion) bf d s := by
    intro bf
    unfold formationFilingCore
    cases companion <;> simp [hPart₁, hPart₂, Except.bind, bind]
  unfold formationFiling
  simp only [hTransfers, hSub, hIndices]
  have hResult :
      awardFilingResult x₁
        (formationFilingCore x₁ (.operatingAssetPurchase rows₁ companion)
          {f with awardProperty := none, awardPriceProperty := none, awardPriceClosings := none} d s)
        (awardFilings x₁ f (.operatingAssetPurchase rows₁ companion))
        x₂.awardPropertySubscription.isSome f.awardPriceClosings.isSome =
      awardFilingResult x₂
        (formationFilingCore x₂ (.operatingAssetPurchase rows₂ companion)
          {f with awardProperty := none, awardPriceProperty := none, awardPriceClosings := none} d s)
        (awardFilings x₂ f (.operatingAssetPurchase rows₂ companion))
        x₂.awardPropertySubscription.isSome f.awardPriceClosings.isSome := by
    have hAw : awardFilings x₁ f (.operatingAssetPurchase rows₁ companion) =
        awardFilings x₂ f (.operatingAssetPurchase rows₂ companion) := by
      simpa [awardFilings] using hAwards
    rw [hAw]
    unfold awardFilingResult
    have hBaseEq := hBase {f with awardProperty := none, awardPriceProperty := none, awardPriceClosings := none}
    have hClosingsFun : (fun (row : Nat × AwardFiling) =>
        (⟨row.1, awardPriceClosingDate x₁ row.1, row.2.statement, row.2.issue⟩ : AwardPriceClosingFiling)) =
        (fun (row : Nat × AwardFiling) =>
        (⟨row.1, awardPriceClosingDate x₂ row.1, row.2.statement, row.2.issue⟩ : AwardPriceClosingFiling)) := by
      funext row
      simp [hClosing row.1]
    simp [hClosingsFun, hBaseEq]
  split
  · rfl
  · split
    · split <;> simp [hResult]
    · simp [hResult]

end Legal.USTax.Corporate
