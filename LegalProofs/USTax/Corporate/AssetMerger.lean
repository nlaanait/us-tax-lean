import LegalProofs.USTax.Corporate.RelatedAcquisition
import LegalProofs.USTax.Corporate.Liquidation

namespace Legal.USTax.Corporate

def bootGain (value basis boot : Nat) := min (value - basis) boot

/-- An unencumbered asset or identified portion, with values at the exchange. -/
structure DistributedAsset where
  lot : Nat
  value : Nat
  basis : Nat
  deriving Repr, BEq

structure MergerBlock where
  block : Nat
  value : Nat
  basis : Nat
  /-- Economically reasonable terms specifically assigning boot to this block.
  Unspecified blocks share the unassigned consideration in proportion to FMV. -/
  specifiedBoot : Option Nat := none
  deriving Repr, BEq

structure MergerShareholder where
  owner : Nat
  sharesReceived : Nat
  cash : Nat
  /-- IDs of acquirer-origin assets passed on unchanged under the plan. -/
  acquirerLots : List Nat
  /-- Separate, target-owned ordinary property distributed as §356 consideration. -/
  targetProperty : List DistributedAsset
  blocks : List MergerBlock
  dividendEffect : Option Bool := none
  ratableEP : Option Nat := none
  /-- FMV of acquirer nonqualified preferred stock (§351(g)) received for
  non-NQP target stock, treated as §356(e) boot under §354(a)(2)(C)(i). -/
  nonqualifiedPreferred : Option Nat := none
  /-- FMV of acquirer stock warrants (§354/§356 zero-principal-amount securities
  under Treas. Reg. §1.354-1(e) and §1.356-3(b)) distributed to this shareholder. -/
  acquirerWarrants : Option Nat := none
  deriving Repr, BEq

/-- Direct acquisitive C/D exchange (no divisive distribution or triangular
consideration). Target-group control is measured under §§368(a)(2)(H), 304(c). -/
structure AcquisitiveTransfer where
  substantiallyAll : Option Bool
  completeDistribution : Option Bool
  targetGroupAfter : Control304
  votingStockFor368 : Bool
  deriving Repr, BEq

def votingConsiderationC (voting boot gross : Nat) : Bool :=
  voting > 0 && (boot == 0 || 5*voting ≥ 4*gross)

def acquisitiveType (f : AcquisitiveTransfer) (stock boot gross : Nat) : Option String :=
  if f.substantiallyAll != some true || f.completeDistribution != some true then none
  else if f.targetGroupAfter.controls then some "D"
  else if f.votingStockFor368 && votingConsiderationC stock boot gross then some "C"
  else none

/-- Documented legal finding for the jointly applicable D and section 355
rules on the identified distribution. A negative can reflect any failed condition. -/
structure MergerDivisiveDistributionFinding where
  target : Nat
  acquirer : Nat
  distributionDate : Nat
  reference : String
  jointlyQualifies : Bool
  deriving Repr, BEq

/-- Direct acquisition history of the sold lot as held by the liquidating
target, excluding substituted-basis property. -/
inductive LiquidatingLotHistoryKind where
  | taxableCost
  | contribution
  deriving Repr, BEq

structure LiquidatingLotHistory where
  kind : LiquidatingLotHistoryKind
  reference : String
  /-- Actual target acquisition, which can follow the beginning of a
  contributed lot's carryover holding period. -/
  acquisitionDate : Nat
  acquisitionBasis : Option Nat := none
  acquisitionValue : Option Nat := none
  planAdopted : Option Nat := none
  principalLossPurpose : Option Bool := none
  deriving Repr, BEq

structure LiquidatingLotHistoryEntry where
  lot : Nat
  history : LiquidatingLotHistory
  deriving Repr, BEq

/-- One solvent C corporation sold property to an unrelated domestic issuer
and then cancelled its sole domestic individual owner's shares in a complete
2025 liquidation. The two records establish distinct taxpayer dispositions. -/
structure FailedAcquisitiveLiquidation where
  saleReference : String
  liquidationReference : String
  liquidationDate : Nat
  /-- FMV of the acquired shares when actually distributed on liquidationDate.
  The sole cancelled block's value includes this amount and all distributed
  cash. Purchase-date issuer share FMV is the target's separate stockValue. -/
  stockValueAtDistribution : Nat
  soleIndividualShareholder : Option Nat := none
  targetSolventDomesticCCorporation : Bool
  /-- No deemed asset election, special liquidation regime or related-party
  purchase changes either of the two ordinary dispositions. -/
  ordinaryTaxRegimesOnly : Bool
  /-- Completed distribution covers all remaining assets after creditor and
  tax claims. The transferred parcel, stock and cash comprise the entire price. -/
  onlyRemainingAssetsAreSaleProceeds : Bool
  /-- Target's issuer ownership immediately after purchase, counting its
  receipt of newly issued shares before distributing them. -/
  ownershipAfterSale : List Holding
  /-- Ordinary borrowing principal assumed as part of the actual lot price,
  with no separate discharge or missing opening-basis inclusion. -/
  debtTreatedAsSaleProceeds : Bool
  soldLotHistory : Option LiquidatingLotHistory := none
  parentLiquidation : Option ParentLiquidation := none
  allIndividualShareholders : Option Bool := none
  soldLotHistories : Option (List LiquidatingLotHistoryEntry) := none
  /-- Shareholder IDs that are §267(b) related persons to the liquidating
  corporation, governing §336(d)(1)(A)(i) loss disallowance on non-pro-rata
  liquidating distributions. -/
  relatedPartyShareholders : Option (List Nat) := none
  /-- Shareholder IDs whose surrendered target stock consists solely of
  §1504(a)(4) nonvoting limited/preferred stock excluded from §1504(a)(2)
  vote/value testing in a corporate-parent liquidation. -/
  section1504a4PreferredShareholders : Option (List Nat) := none
  /-- Consolidated-group corporate distributees aggregated under Reg. §1.1502-34
  and tested individually under §337(c) (mutually exclusive with `parentLiquidation`). -/
  consolidatedMembers : Option (List ConsolidatedMemberLiquidation) := none
  consolidatedVotesOutstanding : Option Nat := none
  consolidatedValueOutstanding : Option Nat := none
  deriving Repr, BEq

structure FailedAcquisitiveBlockPosting where
  block : Nat
  value : Nat
  basis : Nat
  recognized : Int
  deriving Repr, BEq

structure FailedAcquisitiveHolderPosting where
  owner : Nat
  section332Parent : Bool
  cashDistributed : Nat
  issuerSharesDistributed : Nat
  issuerStockDistributed : Nat
  recognized : Int
  stockBasis : Nat
  blocks : List FailedAcquisitiveBlockPosting
  otherPropertyDistributed : Option Nat := none
  otherPropertyBasis : Option Nat := none
  deriving Repr, BEq

structure FailedAcquisitiveLotPosting where
  lot : Nat
  saleAmountRealized : Nat
  basis : Nat
  saleRealized : Int
  saleRecognized : Option Int
  saleLossReview : Option FormationReview
  acquirerCostBasis : Nat
  deriving Repr, BEq

structure FailedAcquisitivePosting where
  target : Nat
  acquirer : Nat
  oldShareholder : Nat
  saleDate : Nat
  liquidationDate : Nat
  acquiredLot : Nat
  saleAmountRealized : Nat
  targetSaleRealized : Int
  targetSaleRecognized : Option Int
  saleLossReview : Option FormationReview
  targetDistributionRecognized : Int
  acquirerCostBasis : Nat
  acquirerOwnShareRecognized : Nat
  cashDistributed : Nat
  issuerSharesDistributed : Nat
  issuerStockDistributed : Nat
  shareholderRecognized : Int
  shareholderStockBasis : Nat
  section332Parent : Option Nat := none
  shareholderPostings : List FailedAcquisitiveHolderPosting := []
  lotPostings : List FailedAcquisitiveLotPosting := []
  section332Members : Option (List Nat) := none
  deferredIntercompanyGain : Option Nat := none
  targetDeductibleDebtDeduction : Option Nat := none
  otherPropertyDistributed : Option Nat := none
  deriving Repr, BEq

structure DirectAssetPlan where
  target : Nat
  acquirer : Nat
  stockClass : Nat
  /-- State-law merger with the direct domestic survivor. Common requirements
  include continuity, business purpose, party status and applicable exclusions. -/
  statutoryMerger : Option Bool
  commonRequirements : Option Bool
  shareholders : List MergerShareholder
  acquisitiveTransfer : Option AcquisitiveTransfer := none
  /-- Whether each identified companion's noncash boot exchange falls outside
  the reorganization plan for purposes of §351(f). -/
  companionBootOutsidePlan : Option (List (Nat × Bool)) := none
  /-- Cohort finding for a separately assessed companion stock issue in the
  direct court Type G and §355 overlap. Records whether the G debtor's
  property-for-stock transfer participates in that issuance's §351 group. -/
  courtGCompanionGroup : Option Bool := none
  /-- Actual holdings immediately before the target's distribution. The
  companion group uses its own section 351 register. -/
  targetPreDistributionHoldings : Option (List Holding) := none
  targetDivisiveDistribution : Option MergerDivisiveDistributionFinding := none
  failedAcquisitiveLiquidation : Option FailedAcquisitiveLiquidation := none
  deriving Repr, BEq

structure MergerBlockPosting where
  block : Nat
  realized : Int
  stockValue : Nat
  boot : Nat
  recognized : Nat
  replacementBasis : Nat
  warrantValue : Option Nat := none
  stockBasis : Option Nat := none
  warrantBasis : Option Nat := none
  deriving Repr, BEq

structure MergerPropertyPosting where
  lot : Nat
  sourceCorporation : Nat
  shareholderBasis : Nat
  /-- Acquirer's §1001 realization, before loss limitations. -/
  acquirerRealized : Int
  targetDistributionGain : Nat
  deriving Repr, BEq

structure MergerPendingBlock where
  block : Nat
  stockValue : Nat
  boot : Nat
  surrenderedBasis : Nat
  realized : Int
  /-- Known §356 amount when only basis placement remains open. -/
  recognized356 : Option Nat
  warrantValue : Option Nat := none
  deriving Repr, BEq

structure MergerHolderPosting where
  owner : Nat
  sharesReceived : Nat
  cash : Nat
  stockValue : Nat
  blocks : List MergerBlockPosting
  property : List MergerPropertyPosting
  pendingBlocks : List MergerPendingBlock
  recognized : Option Nat
  dividend : Option Nat
  exchangeGain : Option Nat
  nonqualifiedPreferred : Option Nat := none
  acquirerWarrants : Option Nat := none
  deriving Repr, BEq

structure MergerAssetBasis where
  lot : Nat
  basis : Nat
  deriving Repr, BEq

/-- Section 362(d)(1) limits the increase from attributed liability gain. -/
def mergerDebtAssetBasis (basis value attributedGain : Nat) : Nat :=
  basis + min attributedGain (value - basis)

theorem mergerDebtAssetBasis_fixed (basis value : Nat) (capped : value ≤ basis)
    (attributedGain : Nat) : mergerDebtAssetBasis basis value attributedGain = basis := by
  simp [mergerDebtAssetBasis, Nat.sub_eq_zero_of_le capped]

theorem mergerDebtAssetBasis_bounds (basis value attributedGain totalGain : Nat)
    (withinTotal : attributedGain ≤ totalGain) :
    basis ≤ mergerDebtAssetBasis basis value attributedGain ∧
      mergerDebtAssetBasis basis value attributedGain ≤ basis + min totalGain (value - basis) := by
  unfold mergerDebtAssetBasis
  omega

/-- Marginal bounds on one asset's basis when the aggregate liability gain
is known and parcel attribution remains unresolved. The upper bounds on
different assets need not be attainable together. -/
structure LiabilityBasisRange where
  lot : Nat
  lower : Nat
  upper : Nat
  deriving Repr, BEq

def LiabilityBasisRange.ofGain (lot basis value totalGain : Nat) : LiabilityBasisRange :=
  ⟨lot,basis,mergerDebtAssetBasis basis value totalGain⟩

theorem LiabilityBasisRange.sound (lot basis value attributedGain totalGain : Nat)
    (withinTotal : attributedGain ≤ totalGain) :
    let bounds := LiabilityBasisRange.ofGain lot basis value totalGain
    bounds.lower ≤ mergerDebtAssetBasis basis value attributedGain ∧
      mergerDebtAssetBasis basis value attributedGain ≤ bounds.upper := by
  exact mergerDebtAssetBasis_bounds basis value attributedGain totalGain withinTotal

/-- One parcel's carryover plus any independently determined nonliability
gain, and its remaining capacity under the liability-gain ceiling. -/
structure LiabilityBasisCapacity where
  lot : Nat
  basisBeforeLiabilityGain : Nat
  maximumIncrease : Nat
  deriving Repr, BEq

def LiabilityBasisCapacity.ofParcel (lot basis value : Nat) : LiabilityBasisCapacity :=
  ⟨lot,basis,value-basis⟩

/-- These joint constraints are conditional on the full recognized amount
being attributed across these parcels before applying the ceilings. They
do not supply legally permissible parcel weights or a taxpayer election. -/
structure LiabilityBasisConstraints where
  preCapGain : Nat
  maximumTotalIncrease : Nat
  parcelCaps : List LiabilityBasisCapacity
  deriving Repr, BEq

def LiabilityBasisConstraints.ofCaps (gain : Nat) (caps : List LiabilityBasisCapacity) :
    LiabilityBasisConstraints :=
  ⟨gain,min gain (caps.map (·.maximumIncrease)).sum,caps⟩

/-- If conserving attributions lose basis to the ceilings, at least one
parcel must have hit its ceiling. Otherwise every capped amount equals
its pre-cap attribution and their sum still equals the recognized gain. -/
theorem LiabilityBasisConstraints.ofCaps_sound (gain : Nat) (caps : List LiabilityBasisCapacity)
    (allocation : List (LiabilityBasisCapacity × Nat))
    (parcels : allocation.map Prod.fst = caps)
    (conserves : (allocation.map Prod.snd).sum = gain) :
    let total := (allocation.map (fun (p,a) => min p.maximumIncrease a)).sum
    let joint := LiabilityBasisConstraints.ofCaps gain caps
    total ≤ joint.maximumTotalIncrease ∧
      (total < gain → ∃ row ∈ allocation, row.1.maximumIncrease ≤ row.2) := by
  have arithmetic : ∀ xs : List (LiabilityBasisCapacity × Nat),
      let total := (xs.map (fun (p,a) => min p.maximumIncrease a)).sum
      total ≤ (xs.map Prod.snd).sum ∧
      total ≤ (xs.map fun row => row.1.maximumIncrease).sum ∧
      (total < (xs.map Prod.snd).sum → ∃ row ∈ xs, row.1.maximumIncrease ≤ row.2) := by
    intro xs
    induction xs with
    | nil => simp
    | cons row rest step =>
      simp only [List.map_cons, List.sum_cons] at *
      rcases step with ⟨byGain,byCap,lost⟩
      have h₁ := Nat.min_le_right row.1.maximumIncrease row.2
      have h₂ := Nat.min_le_left row.1.maximumIncrease row.2
      refine ⟨by omega,by omega,?_⟩
      intro strict
      by_cases hit : row.1.maximumIncrease ≤ row.2
      · exact ⟨row,List.mem_cons_self,hit⟩
      · have intact := Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hit))
        obtain ⟨a,mem,cap⟩ := lost (by omega)
        exact ⟨a,List.mem_cons_of_mem _ mem,cap⟩
  have capacities : (allocation.map fun row => row.1.maximumIncrease).sum =
      (caps.map (·.maximumIncrease)).sum := by rw [← parcels,List.map_map]; rfl
  obtain ⟨gainLimit,capLimit,unused⟩ := arithmetic allocation
  rw [conserves] at gainLimit unused
  rw [capacities] at capLimit
  exact ⟨Nat.le_min.mpr ⟨gainLimit,capLimit⟩,unused⟩

structure MergerPosting where
  reorganizationType : String
  target : Nat
  acquirer : Nat
  targetExchangeGain : Option Nat
  targetDistributionGain : Nat
  acquirerOwnShareGain : Nat
  acquiredAssets : List MergerAssetBasis
  shareholders : List MergerHolderPosting
  targetDebtReview : Option FormationReview := none
  acquiredBasisRanges : List LiabilityBasisRange := []
  acquiredBasisConstraints : Option LiabilityBasisConstraints := none
  deriving Repr, BEq

def mergerGap := review .gap "reorganization" "§351(f)" "determine the reorganization type and trace the consideration, parties and plan distributions"

def MergerBlock.post (b : MergerBlock) (boot : Nat) : MergerBlockPosting :=
  let gain := bootGain b.value b.basis boot
  ⟨b.block,(b.value : Int)-b.basis,b.value-boot,boot,gain,b.basis+gain-boot,none,none,none⟩

def mergerDividend (gain : Nat) (effect : Option Bool) (ep : Option Nat) : Option Nat :=
  if gain == 0 || ep == some 0 || effect == some false then some 0
  else if effect == some true then ep.map (min gain)
  else none

def MergerShareholder.post (h : MergerShareholder) (target acquirer : Nat) (assets : List DistributedAsset) :
    Except FormationReview MergerHolderPosting := do
  let fromAcquirer := assets.filter (fun a => h.acquirerLots.contains a.lot)
  let property := (fromAcquirer.map fun a =>
    (⟨a.lot,acquirer,a.value,(a.value : Int)-a.basis,0⟩ : MergerPropertyPosting)) ++
    h.targetProperty.map fun a => ⟨a.lot,target,a.value,0,a.value-a.basis⟩
  let nqp := h.nonqualifiedPreferred.getD 0
  let warrants := h.acquirerWarrants.getD 0
  let boot := h.cash + nqp + (property.map (·.shareholderBasis)).sum
  let value := (h.blocks.map (·.value)).sum
  let assigned := (h.blocks.filterMap (·.specifiedBoot)).sum
  let unassigned := ((h.blocks.filter (·.specifiedBoot.isNone)).map (·.value)).sum
  if !(h.blocks.map (·.block)).Nodup || h.blocks.isEmpty || h.blocks.any (fun b =>
      b.value == 0 || b.specifiedBoot.any (· > b.value)) || assigned > boot || boot-assigned > unassigned ||
      boot + warrants > value then
    throw (review .invalid "mergerBlockTerms" "Reg. §1.356-1(b)" "reconcile old-share values, individually identified blocks and assigned boot")
  let stock := value - boot - warrants
  let outside354 := stock == 0
  if outside354 != (h.sharesReceived == 0) then
    throw (review .invalid "mergerHolderShares" "§354, §356" "shares received must match the stock consideration assigned to this holder")
  let rows ← h.blocks.mapM fun b => do
    let k ← match b.specifiedBoot with
      | some k => pure k
      | none => allocateAmount (boot-assigned) b.value unassigned
    let blockNonboot := b.value - k
    let w ← if warrants == 0 then pure 0 else allocateAmount warrants blockNonboot (value - boot)
    let s := blockNonboot - w
    let gain := bootGain b.value b.basis k
    let totalBasis := b.basis + gain - k
    let (sbOpt, wbOpt) ← if w > 0 && !outside354 then do
        let sb ← allocateAmount totalBasis s blockNonboot
        pure (some sb, some (totalBasis - sb))
      else pure (none, none)
    let r : MergerBlockPosting :=
      ⟨b.block,(b.value : Int)-b.basis,s,k,gain,totalBasis,
        if w > 0 then some w else none,sbOpt,wbOpt⟩
    return (b,r)
  let unsettled := fun (r : MergerBlockPosting) => outside354 || (r.stockValue == 0 && r.warrantValue.isNone && r.replacementBasis > 0)
  let known := rows.filterMap fun (_,r) => if unsettled r then none else some r
  let pending := rows.filterMap fun (b,r) => if unsettled r then
    some (⟨r.block,r.stockValue,r.boot,b.basis,r.realized,if outside354 then none else some r.recognized,r.warrantValue⟩ : MergerPendingBlock)
    else none
  let gain := if outside354 then none else some ((rows.map fun (_,r) => r.recognized).sum)
  let div := gain.bind fun g => mergerDividend g h.dividendEffect h.ratableEP
  return ⟨h.owner,h.sharesReceived,h.cash,stock,known,property,pending,gain,div,do return (← gain)-(← div),if nqp > 0 then some nqp else none,if warrants > 0 then some warrants else none⟩

def DirectAssetPlan.scale (m : DirectAssetPlan) (k : Nat) : DirectAssetPlan :=
  {m with
    failedAcquisitiveLiquidation := m.failedAcquisitiveLiquidation.map fun f =>
      {f with
        stockValueAtDistribution := f.stockValueAtDistribution * k
        soldLotHistory := f.soldLotHistory.map fun h => {h with
          acquisitionBasis := h.acquisitionBasis.map (k * ·)
          acquisitionValue := h.acquisitionValue.map (k * ·)}
        soldLotHistories := f.soldLotHistories.map fun hs => hs.map fun e =>
          {e with history := {e.history with
            acquisitionBasis := e.history.acquisitionBasis.map (k * ·)
            acquisitionValue := e.history.acquisitionValue.map (k * ·)}}}
    shareholders := m.shareholders.map fun h => {h with
    cash := k*h.cash, ratableEP := h.ratableEP.map (k*·)
    nonqualifiedPreferred := h.nonqualifiedPreferred.map (k * ·)
    acquirerWarrants := h.acquirerWarrants.map (k * ·)
    targetProperty := h.targetProperty.map fun a => {a with value := k*a.value, basis := k*a.basis}
    blocks := h.blocks.map fun b => {b with value := k*b.value, basis := k*b.basis, specifiedBoot := b.specifiedBoot.map (k*·)}}}

end Legal.USTax.Corporate
