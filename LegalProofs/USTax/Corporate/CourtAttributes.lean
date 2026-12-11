import LegalProofs.USTax.Corporate.AssumedExpense

/-! Post-tax attribute balances of a separate-return calendar-year C corporation.
Amounts available to a §381 successor exclude the replacement shares. All claim
and attribute identifiers belong to the debtor being assessed. -/
namespace Legal.USTax.Corporate

inductive CourtAttributeKind where
  | operatingLoss | businessCredit | minimumTaxCredit | capitalLoss
  deriving Repr, BEq

structure CourtAttribute where
  id : Nat
  kind : CourtAttributeKind
  year : Nat
  amount : Nat
  /-- Statutory utilization order of business credit carryovers to/from the
  discharge year, as established in the post-tax credit ledger. -/
  creditOrder : Option Nat := none
  deriving Repr, BEq

inductive CourtBasisClass where
  | securedReal | securedPersonal | otherBusinessOrInvestment | inventoryOrReceivables | personalUse
  deriving Repr, BEq

structure CourtBasisLot where
  lot : Nat
  category : CourtBasisClass
  basis : Nat
  /-- The discharged debt secured by a lot in either secured-property tier. -/
  securedClaim : Option Nat := none
  deriving Repr, BEq

/-- Changes before discharge, including earlier on the discharge date.
Order distinguishes successive changes on the same civil date. -/
structure CourtSecurityChange where
  date : Nat
  added : Bool
  order : Nat := 0
  principalBasisPurpose : Option Bool := none
  deriving Repr, BEq

structure CourtLienHistory where
  lot : Nat
  claimId : Nat
  dischargeDate : Nat
  realProperty : Bool
  changes : List CourtSecurityChange
  deriving Repr, BEq

/-- A federal tax determination supplied as an established case fact.
A privately chosen order or an unadjudicated plan schedule is insufficient. -/
inductive CourtBasisAuthorityKind where
  | controllingFederalAuthority
  | bindingFederalTaxDetermination
  deriving Repr, BEq

structure CourtBasisAuthority where
  kind : CourtBasisAuthorityKind
  reference : String
  deriving Repr, BEq

private def CourtBasisAuthority.established (a : CourtBasisAuthority) : Bool :=
  !a.reference.trimAscii.toString.isEmpty

/-- The effective claim sequence for applying the secured tiers, established
by a determination covering the overlapping collateral and affected debts. -/
structure CourtSecuredBasisOrder where
  claims : List Nat
  determinationReference : String
  federalAuthority : Option CourtBasisAuthority := none
  deriving Repr, BEq

/-- A complete register for bankruptcy/insolvency reductions under §1017(b)(2).
The balance-sheet amounts are immediately after discharge. Eligible asset bases
are at the statutory later measurement time and net of any §108(b)(5) election.
In a §381 succession use the transferor's pretransfer, post-tax property bases,
excluding the replacement stock and securities. Foreign credits carry their
established utilization order. -/
structure CourtBasisRegister where
  adjustedBasisAndMoneyAfterDischarge : Nat
  liabilitiesAfterDischarge : Nat
  property : List CourtBasisLot
  passiveLoss : Nat
  passiveCredit : Nat
  establishedPassiveLossReduction : Option Nat := none
  foreignCredits : List (Nat × Nat)
  /-- Established portion of a binding aggregate basis limit attributable to
  each discharge. No taxpayer election as to the secured-property order is implied. -/
  ordinaryBasisByClaim : Option (List (Nat × Nat)) := none
  ordinaryBasisAuthority : Option CourtBasisAuthority := none
  securedBasisOrder : Option CourtSecuredBasisOrder := none
  /-- Additional (parcel, discharged claim) liens on parcels whose primary
  secured claim is identified in the property register. The basis occurs once. -/
  additionalLiens : Option (List (Nat × Nat)) := none
  /-- Complete change histories for affected eligible business or investment liens. -/
  securityHistory : Option (List CourtLienHistory) := none
  /-- (Partnership-interest lot, claim) for each additional excluded discharge
  representing this corporate partner's distributive share of partnership COD. -/
  partnershipDischarges : Option (List (Nat × Nat)) := none
  deriving Repr, BEq

def CourtBasisRegister.scale (r : CourtBasisRegister) (k : Nat) : CourtBasisRegister :=
  {r with
    adjustedBasisAndMoneyAfterDischarge := k*r.adjustedBasisAndMoneyAfterDischarge,
    liabilitiesAfterDischarge := k*r.liabilitiesAfterDischarge,
    property := r.property.map fun b => {b with basis := k*b.basis},
    passiveLoss := k*r.passiveLoss, passiveCredit := k*r.passiveCredit,
    establishedPassiveLossReduction := r.establishedPassiveLossReduction.map (k*·),
    foreignCredits := r.foreignCredits.map fun (i,n) => (i,k*n),
    ordinaryBasisByClaim := r.ordinaryBasisByClaim.map fun entries => entries.map fun (id,n) => (id,k*n)}

structure CourtLotCut where
  lot : Nat
  reduction : Nat
  remaining : Nat
  deriving Repr, BEq

structure CourtCreditCut where
  utilizationOrder : Nat
  reduction : Nat
  remaining : Nat
  deriving Repr, BEq

structure CourtAttributeRange where
  minimum : Nat
  maximum : Nat
  deriving Repr, BEq

structure CourtParcelRange where
  lot : Nat
  openingBasis : Nat
  remaining : CourtAttributeRange
  deriving Repr, BEq

/-- Necessary joint constraints when the law or record has not selected an
attribution or an order. These marginal bounds need not be attainable. -/
structure CourtJointBasis where
  totalBasisRemaining : Nat
  businessBasisRemaining : Nat
  securedReductionAtLeast : Nat
  generalBusinessReductionAtMost : Nat
  necessaryParcelBounds : List CourtParcelRange
  deriving Repr, BEq

structure CourtSecurityOutcome where
  securedLiens : List (Nat × Nat)
  property : Option (List CourtLotCut)
  determinedWhenPartial : List CourtLotCut
  propertyReview : Option FormationReview
  parcelBounds : List CourtParcelRange
  jointBasis : Option CourtJointBasis
  deriving Repr, BEq

structure CourtLaterAttributes where
  ordinaryBasisLimit : Nat
  basisReduction : Nat
  property : Option (List CourtLotCut)
  determinedWhenPartial : List CourtLotCut
  propertyReview : Option FormationReview
  passiveLossReduction : CourtAttributeRange
  passiveCreditReduction : CourtAttributeRange
  foreignCredits : List CourtCreditCut
  permanentlyExcludedExcess : Nat
  /-- Bounds under all allocations consistent with the outstanding debts and cap.
  Endpoints are attained over the modeled debt budgets; individual parcel endpoints need not be simultaneous. -/
  parcelBounds : List CourtParcelRange := []
  securityOutcomes : List CourtSecurityOutcome := []
  jointBasis : Option CourtJointBasis := none
  deriving Repr, BEq

/-- A parcel actually conveyed to the G acquirer. The signed adjustment
bridges the exchange-date basis to the post-tax basis before the election.
The separately evidenced election amount counts against the annual election. -/
structure CourtSuccessorParcel where
  lot : Nat
  category : CourtBasisClass
  securedClaim : Option Nat := none
  adjustment : Int
  electedReduction : Option Nat := none
  deriving Repr, BEq

structure CourtSuccessorRegister where
  acquirer : Nat
  parcels : List CourtSuccessorParcel
  deriving Repr, BEq

structure CourtSuccessorBasis where
  lot : Nat
  acquirer : Nat
  exchangeBasis : Nat
  netAdjustment : Int
  electedReduction : Nat
  ordinaryOpeningBasis : Nat
  afterOrdinaryReduction : Option Nat
  deriving Repr, BEq

structure CourtTaxYear where
  debtor : Nat
  attributes : List CourtAttribute
  /-- Amount covered by the §108(b)(5) election, with established eligible
  depreciable basis at the applicable §1017 measurement date. -/
  electedBasisFirst : Nat
  eligibleDepreciableBasis : Nat
  /-- Other §108(b)-subject excluded discharges in the same taxable year. The
  ledger plus the identified court claims must cover the taxpayer's year. -/
  additionalDischarges : List (Nat × Nat)
  /-- For a non-Title-11 court claim, the amount independently established as
  excluded under §108(a)(1)(B) or (C). Other exclusions can have different rules. -/
  subjectFromOtherExclusions : Option (List (Nat × Nat)) := none
  ordinaryBasisRegister : Option CourtBasisRegister := none
  successorRegister : Option CourtSuccessorRegister := none
  deriving Repr, BEq

structure CourtAttributeCut where
  opening : CourtAttribute
  reduction : Nat
  remaining : Nat
  exclusionApplied : Nat
  deriving Repr, BEq

structure CourtDebtBalance where
  claimId : Nat
  excluded : Nat
  appliedBeforeOrdinaryBasis : Nat
  remainingForOrdinaryBasis : Nat
  deriving Repr, BEq

structure CourtAttributePosting where
  debtor : Nat
  totalExcluded : Nat
  electedBasisFirst : Nat
  reductions : List CourtAttributeCut
  remainingForBasisAndLaterAttributes : Nat
  byDebt : List CourtDebtBalance
  laterAttributes : Option CourtLaterAttributes
  successorBases : List CourtSuccessorBasis := []
  deriving Repr, BEq

private def courtTierWeight (ids : List Nat) (r : CourtLotCut) : Nat :=
  if ids.contains r.lot then r.remaining else 0

private theorem courtTierWeight_sum (ids : List Nat) (rows : List CourtLotCut) :
    (rows.map (courtTierWeight ids)).sum =
      ((rows.filter (fun r => ids.contains r.lot)).map (·.remaining)).sum := by
  induction rows with
  | nil => rfl
  | cons lot rows step =>
    by_cases eligible : lot.lot ∈ ids <;> simp [courtTierWeight, eligible, step]

private def cutCourtTierRow (ids : List Nat) (used pool : Nat) (r : CourtLotCut) :
    Except FormationReview CourtLotCut := do
  if !ids.contains r.lot then return r
  let n ← allocateAmount used r.remaining pool
  return {r with reduction := r.reduction+n, remaining := r.remaining-n}

/-- Consume one regulatory tier in proportion to the remaining basis of its
eligible parcels. Every other parcel retains its prior basis. -/
private def cutBasisTier (rows : List CourtLotCut) (ids : List Nat) (available : Nat) :
    Except FormationReview (List CourtLotCut × Nat) := do
  let pool := (rows.map (courtTierWeight ids)).sum
  let used := min available pool
  let next ← rows.mapM (cutCourtTierRow ids used pool)
  return (next,used)

private theorem cutCourtTierRow_sound (ids : List Nat) (used pool : Nat)
    (fit : used ≤ pool) (r next : CourtLotCut)
    (result : cutCourtTierRow ids used pool r = .ok next) :
    next.remaining + next.reduction = r.remaining + r.reduction ∧
      next.reduction*pool = r.reduction*pool + used*courtTierWeight ids r := by
  by_cases eligible : r.lot ∈ ids
  · cases allocation : allocateAmount used r.remaining pool with
    | error issue =>
      simp [cutCourtTierRow,eligible,allocation,Except.bind,bind] at result
    | ok n =>
      have output : {r with reduction := r.reduction+n, remaining := r.remaining-n} = next := by
        simpa [cutCourtTierRow,eligible,allocation,Except.bind,bind,Except.pure,pure] using result
      subst next
      have proportional : used*r.remaining = n*pool := by
        by_cases positive : 0 < pool
        · exact (allocateAmount_iff used r.remaining pool n positive).mp allocation
        · have pzero : pool = 0 := by omega
          have uzero : used = 0 := by omega
          simp [pzero,uzero]
      have bounded : n ≤ r.remaining := by
        by_cases positive : 0 < pool
        · apply Nat.le_of_mul_le_mul_right _ positive
          rw [← proportional, Nat.mul_comm r.remaining pool]
          exact Nat.mul_le_mul_right r.remaining fit
        · have uzero : used = 0 := by omega
          have nzero : n = 0 := by
            simpa [allocateAmount,uzero,Except.pure,pure] using allocation.symm
          omega
      constructor
      · dsimp only
        omega
      · simp [courtTierWeight,eligible,Nat.add_mul,proportional]
  · have same : r = next := by simpa [cutCourtTierRow,eligible,Except.pure,pure] using result
    subst next
    simp [courtTierWeight,eligible]

private theorem cutCourtTierRows_sound (ids : List Nat) (used pool : Nat) (fit : used ≤ pool)
    (rows next : List CourtLotCut)
    (result : rows.mapM (cutCourtTierRow ids used pool) = .ok next) :
    (next.map (fun r => r.remaining+r.reduction)).sum =
      (rows.map (fun r => r.remaining+r.reduction)).sum ∧
    (next.map (·.reduction)).sum*pool =
      (rows.map (·.reduction)).sum*pool + used*(rows.map (courtTierWeight ids)).sum := by
  induction rows generalizing next with
  | nil =>
    have same : [] = next := by simpa [Except.pure,pure] using result
    subst next
    simp
  | cons r rows step =>
    cases first : cutCourtTierRow ids used pool r with
    | error issue => simp [List.mapM_cons,first,Except.bind,bind] at result
    | ok updated =>
      cases rest : rows.mapM (cutCourtTierRow ids used pool) with
      | error issue => simp [List.mapM_cons,first,rest,Except.bind,bind] at result
      | ok tail =>
        have same : updated :: tail = next := by
          simpa [List.mapM_cons,first,rest,Except.bind,bind,Except.pure,pure] using result
        subst next
        obtain ⟨fixed,part⟩ := cutCourtTierRow_sound ids used pool fit r updated first
        obtain ⟨fixedTail,parts⟩ := step tail rest
        constructor
        · simp [fixed,fixedTail]
        · simp only [List.map_cons,List.sum_cons,Nat.add_mul]
          rw [part,parts,Nat.mul_add]
          ac_rfl

private theorem cutCourtTierRows_zero (ids : List Nat) (pool : Nat) (rows : List CourtLotCut) :
    rows.mapM (cutCourtTierRow ids 0 pool) = .ok rows := by
  induction rows with
  | nil => rfl
  | cons row rest same =>
    by_cases eligible : row.lot ∈ ids <;>
      simp [List.mapM_cons,cutCourtTierRow,eligible,allocateAmount,Except.pure,pure,
        Except.bind,bind,same]

/-- Every successful real tier moves exactly its reported amount from
remaining basis to reductions. This invariant is independent of the order
lawfully chosen for different tiers and debts. -/
theorem cutBasisTier_conserves (rows : List CourtLotCut) (ids : List Nat)
    (available : Nat) (next : List CourtLotCut) (used : Nat)
    (result : cutBasisTier rows ids available = .ok (next,used)) :
    (next.map (fun r => r.remaining+r.reduction)).sum =
      (rows.map (fun r => r.remaining+r.reduction)).sum ∧
    (next.map (·.reduction)).sum = (rows.map (·.reduction)).sum + used := by
  let pool := (rows.map (courtTierWeight ids)).sum
  let allocated := min available pool
  change (do
    let updated ← rows.mapM (cutCourtTierRow ids allocated pool)
    return (updated,allocated)) = .ok (next,used) at result
  cases step : rows.mapM (cutCourtTierRow ids allocated pool) with
  | error issue => simp [step,Except.bind,bind] at result
  | ok updated =>
    have exactResult : (updated,allocated) = (next,used) := by
      simpa [step,Except.bind,bind,Except.pure,pure] using result
    have nextEq : updated = next := congrArg Prod.fst exactResult
    have usedEq : allocated = used := congrArg Prod.snd exactResult
    subst next
    rw [← usedEq]
    obtain ⟨conserved, exactCut⟩ :=
      cutCourtTierRows_sound ids allocated pool (Nat.min_le_right ..) rows updated step
    refine ⟨conserved, ?_⟩
    by_cases positive : 0 < pool
    · apply Nat.eq_of_mul_eq_mul_right positive
      simpa [Nat.add_mul,pool] using exactCut
    · have zero : allocated = 0 := by
        have : pool = 0 := by omega
        simp [allocated,this]
      have unchanged : rows.mapM (cutCourtTierRow ids allocated pool) = .ok rows := by
        rw [zero]
        exact cutCourtTierRows_zero ids pool rows
      have same := Except.ok.inj (step.symm.trans unchanged)
      subst updated
      simp [zero]

/-- The elective depreciable basis cut consumes part of the fresh-start
limit before ordinary basis can be reduced. Reg. §1.1017-1(c)(3). -/
def courtOrdinaryBasisLimit (basisAndMoney elected liabilities : Nat) : Nat :=
  basisAndMoney-elected-liabilities

theorem courtOrdinaryBasisLimit_allows (basisAndMoney elected liabilities amount : Nat) :
    amount ≤ courtOrdinaryBasisLimit basisAndMoney elected liabilities ↔
      amount = 0 ∨ amount+elected+liabilities ≤ basisAndMoney := by
  unfold courtOrdinaryBasisLimit
  omega

/-- Feasible budget for one discharge given the aggregate reduction and the
capacity of all other claims. Endpoints use the same units as the register. -/
def courtClaimBudget (cut balance own : Nat) : CourtAttributeRange :=
  ⟨cut-(balance-own),min cut own⟩

theorem courtClaimBudget_iff (cut balance own assigned : Nat) (h : own ≤ balance) :
    let r := courtClaimBudget cut balance own
    r.minimum ≤ assigned ∧ assigned ≤ r.maximum ↔
      assigned ≤ own ∧ assigned ≤ cut ∧ cut-assigned ≤ balance-own := by
  simp only [courtClaimBudget, Nat.le_min]
  omega

/-- Monotonicity of the funded share of a parcel's tier after earlier priorities. -/
theorem courtSecuredTier_bounds (lo actual hi earlier pool : Nat) (l : lo ≤ actual) (u : actual ≤ hi) :
    min pool (lo-earlier) ≤ min pool (actual-earlier) ∧
    min pool (actual-earlier) ≤ min pool (hi-earlier) := by omega

private structure SecuredClaimRange where
  id : Nat
  real : Nat
  personal : Nat
  budget : CourtAttributeRange

/-- A linear-fractional parcel amount cannot cross an endpoint bound within
a secured-priority interval. Cross multiplication covers exact fractional weights. -/
theorem courtWeightedEndpointBound (a b c d e f u v : Nat)
    (first : a*c ≤ b*d) (second : e*c ≤ b*f) :
    (u*a+v*e)*c ≤ b*(u*d+v*f) := by
  simpa [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    Nat.add_le_add (Nat.mul_le_mul_left u first) (Nat.mul_le_mul_left v second)

private def SecuredClaimRange.breaks (c : SecuredClaimRange) : List Nat :=
  ([c.budget.minimum,c.real,c.real+c.personal,c.budget.maximum].filter fun n =>
    c.budget.minimum ≤ n && n ≤ c.budget.maximum).eraseDups

private def securedRemainder (b : CourtBasisLot) (c : SecuredClaimRange) (assigned : Nat) : Rat :=
  let real := b.category == .securedReal
  let prior := if real then 0 else c.real
  let pool := if real then c.real else c.personal
  if pool == 0 then b.basis else
    (b.basis : Rat) * (pool - min pool (assigned-prior)) / pool

private abbrev ParcelExtrema := List (Rat × Rat)

private def includeCourtVertex (property : List CourtBasisLot) (businessBasis cut : Nat)
    (assigned : List (SecuredClaimRange × Nat)) (prior : ParcelExtrema) : ParcelExtrema :=
  let direct := (assigned.map fun (c,n) => min n (c.real+c.personal)).sum
  let retain := ((businessBasis-cut : Nat) : Rat) / (businessBasis-direct : Nat)
  let amounts := property.map fun b =>
    if b.category == .inventoryOrReceivables || b.category == .personalUse then (b.basis : Rat)
    else
      let own := b.securedClaim.bind fun id => assigned.find? (fun row => row.1.id == id)
      retain * own.elim (b.basis : Rat) (fun (c,n) => securedRemainder b c n)
  if prior.isEmpty then amounts.map fun n => (n,n)
  else prior.zipWith (fun (lo,hi) n => (min lo n,max hi n)) amounts

/-- The cap fixes the sum of the budgets. In any region between the secured-real
and secured-personal thresholds, each parcel is a ratio of affine amounts with
positive denominator. At a vertex all but one claim are at a boundary. Fold
feasible vertices into per-parcel extrema without storing the allocation grid. -/
private def visitCourtVertices (visit : List (SecuredClaimRange × Nat) → ParcelExtrema → ParcelExtrema)
    (pivot : SecuredClaimRange) (others : List SecuredClaimRange) (left : Nat)
    (assigned : List (SecuredClaimRange × Nat)) (bounds : ParcelExtrema) : ParcelExtrema :=
  match others with
  | [] => if pivot.budget.minimum ≤ left && left ≤ pivot.budget.maximum then
      visit ((pivot,left)::assigned) bounds else bounds
  | c::rest =>
    let lo := pivot.budget.minimum + (rest.map (·.budget.minimum)).sum
    let hi := pivot.budget.maximum + (rest.map (·.budget.maximum)).sum
    c.breaks.foldl (fun best n => if n+lo ≤ left && left ≤ n+hi then
      visitCourtVertices visit pivot rest (left-n) ((c,n)::assigned) best else best) bounds

private def courtParcelBounds (property : List CourtBasisLot) (debts : List CourtDebtBalance)
    (cut balance businessBasis : Nat) : Except FormationReview (List CourtParcelRange) := do
  let claims := debts.map fun d =>
    let own := property.filter (fun b => b.securedClaim == some d.claimId)
    let pool := fun category => ((own.filter (·.category == category)).map (·.basis)).sum
    (⟨d.claimId,pool .securedReal,pool .securedPersonal,courtClaimBudget cut balance d.remainingForOrdinaryBasis⟩ : SecuredClaimRange)
  let amounts : ParcelExtrema := if claims.all (fun c => c.budget.maximum ≤ c.real+c.personal) then
      -- No debt can spill. Each parcel depends monotonically on its own claim's budget.
      property.map fun b =>
        match b.securedClaim.bind (fun id => claims.find? (·.id == id)) with
        | none => ((b.basis : Rat),(b.basis : Rat))
        | some c => (securedRemainder b c c.budget.maximum,securedRemainder b c c.budget.minimum)
    else Id.run do
      -- Unsecured debts share one pool. Their internal split cannot affect a parcel.
      let (secured,unsecured) := claims.partition (fun c => c.real+c.personal > 0)
      let mut groups := secured
      if let representative::_ := unsecured then
        let face := ((debts.filter fun d => unsecured.any (·.id == d.claimId)).map (·.remainingForOrdinaryBasis)).sum
        groups := {representative with budget := courtClaimBudget cut balance face} :: groups
      let visit := includeCourtVertex property businessBasis cut
      return groups.foldl (fun best pivot => visitCourtVertices visit pivot
        (groups.filter (·.id != pivot.id)) cut [] best) []
  (property.zip amounts).mapM fun (b,(lo,hi)) => do
    let lower ← allocateAmount lo.num.natAbs 1 lo.den
    let upper ← allocateAmount hi.num.natAbs 1 hi.den
    return ⟨b.lot,b.basis,⟨lower,upper⟩⟩

/-- Two discharges that reach the same tier reduce its basis by the
combined budget limited to the single opening pool. -/
theorem commonCollateralCut (basis a b : Nat) :
    min a basis + min b (basis - min a basis) = min (a+b) basis := by omega

/-- Debts secured by identical sets of positive-basis parcels encounter
the same proportional tiers. Aggregate their budgets before reducing any
parcel. Distinct but overlapping collateral pools require separate treatment. -/
private def groupCourtCollateral (r : CourtBasisRegister) (cut : Nat) (active : List CourtDebtBalance)
    (allocation : Option (List (Nat × Nat))) :
    List CourtBasisLot × List CourtDebtBalance × Option (List (Nat × Nat)) × Bool := Id.run do
  let liens := r.additionalLiens.getD []
  if liens.isEmpty then return (r.property,active,allocation,false)
  let active := active.filter fun d => allocation.elim true (fun ns => (ns.lookup d.claimId).getD 0 > 0)
  let holds (b : CourtBasisLot) (id : Nat) := b.securedClaim == some id || liens.contains (b.lot,id)
  let collateral (id : Nat) := Id.run do
    let pledged := r.property.filter fun b =>
      b.basis > 0 && holds b id
    let real := pledged.filter (·.category == .securedReal)
    -- Even if other claims reduce this realty first, every dollar they use
    -- also reduces the aggregate available to this claim.
    -- Only debts secured on this realty can consume it in the secured tiers.
    let competing := active.filter fun d => real.any (fun b => holds b d.claimId)
    let budgets := competing.map fun d => allocation.elim d.remainingForOrdinaryBasis
      (fun ns => (ns.lookup d.claimId).getD 0)
    if !real.isEmpty && min cut budgets.sum ≤ (real.map (·.basis)).sum then return real.map (·.lot)
    return pledged.map (·.lot)
  let groups := (active.groupByKey fun d => collateral d.claimId).toList
  let overlap := groups.any fun (xs,_) =>
    groups.any fun (ys,_) => xs != ys && xs.any ys.contains
  let mut grouped := []
  let mut amounts := []
  let mut tags := []
  for (lots,claims) in groups do
    if let first::_ := claims then
      grouped := {first with
        excluded := (claims.map (·.excluded)).sum,
        appliedBeforeOrdinaryBasis := (claims.map (·.appliedBeforeOrdinaryBasis)).sum,
        remainingForOrdinaryBasis := (claims.map (·.remainingForOrdinaryBasis)).sum} :: grouped
      amounts := (first.claimId,(claims.map fun d =>
        ((allocation.getD []).lookup d.claimId).getD 0).sum) :: amounts
      tags := tags ++ lots.map fun lot => (lot,first.claimId)
  return (r.property.map (fun b => {b with securedClaim := tags.lookup b.lot}),grouped,
    allocation.map (fun _ => amounts),overlap)

private def businessBasisLot (b : CourtBasisLot) : Bool :=
  b.category != .inventoryOrReceivables && b.category != .personalUse

private def CourtBasisRegister.pledged (r : CourtBasisRegister) (b : CourtBasisLot) (claim : Nat) : Bool :=
  b.securedClaim == some claim || (r.additionalLiens.getD []).contains (b.lot,claim)

/-- The reduction inside a claim's collateral already made by earlier
claims plus the forced cut against the remaining collateral reaches at
least the smaller of this claim's budget and its opening collateral pool. -/
theorem courtCollateralForcedCut (opening earlier budget : Nat) (valid : earlier ≤ opening) :
    min opening budget ≤ earlier + min budget (opening-earlier) := by omega

private def necessaryRemaining (opening businessAfter cut directCap spillCap : Nat) : CourtAttributeRange :=
  ⟨opening-min cut (directCap+spillCap),min opening businessAfter⟩

/-- Every parcel fits the joint remaining-basis sum and its own maximum
direct and general class reductions. No assumption of endpoint attainment. -/
theorem courtNecessaryRemaining_bounds
    (opening businessAfter cut directCap spillCap direct spill other : Nat)
    (directBound : direct ≤ directCap) (spillBound : spill ≤ spillCap)
    (totalBound : direct+spill ≤ cut)
    (reconciled : opening-direct-spill+other = businessAfter) :
    let r := necessaryRemaining opening businessAfter cut directCap spillCap
    r.minimum ≤ opening-direct-spill ∧ opening-direct-spill ≤ r.maximum := by
  simp only [necessaryRemaining, Nat.le_min]
  constructor
  · rw [Nat.min_def]
    split <;> omega
  · omega

private def CourtBasisRegister.jointConstraints (r : CourtBasisRegister) (active : List CourtDebtBalance)
    (allocation : Option (List (Nat × Nat))) (cut balance total businessBasis : Nat) : CourtJointBasis := Id.run do
  let pledged := fun b id => r.pledged b id
  let budgets := active.map fun d =>
    let assessed := (allocation.getD []).lookup d.claimId |>.getD 0
    let budget := if allocation.isSome then (⟨assessed,assessed⟩ : CourtAttributeRange)
      else courtClaimBudget cut balance d.remainingForOrdinaryBasis
    (d.claimId,budget)
  let candidates := budgets.map fun (id,b) =>
    let lots := r.property.filter fun p => p.basis > 0 && pledged p id
    let opening := (lots.map (·.basis)).sum
    let competitors := budgets.filter fun (other,_) =>
      lots.any fun p => pledged p other
    let competingUpper := min cut (competitors.map (fun (_,a) => a.maximum)).sum
    (min b.minimum opening,b.maximum == 0 || opening > 0 && competingUpper ≤ opening)
  -- If all competing budgets fit against each claim's opening collateral,
  -- earlier claims cannot force any of that claim's budget to spill.
  let directFloor := if candidates.all Prod.snd then cut
    else candidates.foldl (fun n c => max n c.1) 0
  let spillCap := cut-directFloor
  let bounds := r.property.map fun p =>
    if !businessBasisLot p then (⟨p.lot,p.basis,⟨p.basis,p.basis⟩⟩ : CourtParcelRange)
    else
      let directCap := ((budgets.filter fun (id,_) => pledged p id).map fun (_,b) => b.maximum).sum
      ⟨p.lot,p.basis,necessaryRemaining p.basis (businessBasis-cut) cut directCap spillCap⟩
  return ⟨total-cut,businessBasis-cut,directFloor,spillCap,bounds⟩

private def CourtBasisRegister.validate (r : CourtBasisRegister) (debts : List CourtDebtBalance) :
    Except FormationReview Unit := do
  let secured := fun (b : CourtBasisLot) => b.category == .securedReal || b.category == .securedPersonal
  let links := (r.property.filterMap fun b => b.securedClaim.map (fun id => (b.lot,id))) ++ r.additionalLiens.getD []
  let invalidLien := (r.additionalLiens.getD []).any fun (lot,id) =>
    !r.property.any (fun b => b.lot == lot && secured b && b.securedClaim.isSome) || !debts.any (·.claimId == id)
  if !links.Nodup || invalidLien || !(r.property.map (·.lot)).Nodup || !(r.foreignCredits.map Prod.fst).Nodup ||
      r.property.any (fun b => secured b != b.securedClaim.isSome ||
        b.securedClaim.any (fun id => !debts.any (fun d => d.claimId == id))) then
    throw (review .invalid "courtBasisRegister" "§1017(b), Reg. §1.1017-1(a),(b)"
      "identify each eligible parcel and credit order once and trace secured property to its discharged claim")

/-- Apply the five ordinary basis tiers after any elected basis and loss/credit
reductions. Unknown allocation among several debts does not change the aggregate
basis cut or its effect on the subsequent categories. -/
private def CourtBasisRegister.post (r : CourtBasisRegister) (balance elected : Nat) (debts : List CourtDebtBalance) :
    Except FormationReview CourtLaterAttributes := do
  let secured := fun (b : CourtBasisLot) => b.category == .securedReal || b.category == .securedPersonal
  let limit := courtOrdinaryBasisLimit r.adjustedBasisAndMoneyAfterDischarge elected r.liabilitiesAfterDischarge
  let total := (r.property.map (·.basis)).sum
  let cut := min balance (min limit total)
  let business := businessBasisLot
  let businessBasis := ((r.property.filter business).map (·.basis)).sum
  let active := debts.filter (·.remainingForOrdinaryBasis > 0)
  let suppliedAllocation := r.ordinaryBasisByClaim
  if suppliedAllocation.any (fun ns => !(ns.map Prod.fst).Nodup || (ns.map Prod.snd).sum != cut ||
      ns.any (fun (id,n) => !debts.any (fun d => d.claimId == id && n ≤ d.remainingForOrdinaryBasis))) then
    throw (review .invalid "courtBasisByClaim" "§1017(b)(2), Reg. §1.1017-1(b)(2)"
      "reconcile the evidenced attribution of the basis limit to the surviving discharge balances")
  let attributed := cut == balance || active.length ≤ 1 ||
    r.ordinaryBasisAuthority.any (·.established)
  let allocation := if attributed then suppliedAllocation else none
  let establishedOrder := r.securedBasisOrder.filter (fun order =>
    order.federalAuthority.any (·.established) &&
      (allocation.isSome || cut == balance || active.length ≤ 1))
  if r.securedBasisOrder.any (fun order =>
      order.determinationReference.trimAscii.isEmpty || !order.claims.Nodup ||
      order.claims.length != active.length || order.claims.any (fun id => !active.any (·.claimId == id))) then
    throw (review .invalid "courtSecuredBasisOrder" "Reg. §1.1017-1(a),(b)(2)"
      "reconcile the documented secured-basis order to every debt with a positive remaining discharge balance")
  let (parcels,active,allocation,overlap) := match establishedOrder with
    | none => groupCourtCollateral r cut active allocation
    | some order => (r.property,order.claims.filterMap (fun id => active.find? (·.claimId == id)),allocation,false)
  let holds (b : CourtBasisLot) (id : Nat) :=
    b.securedClaim == some id || (establishedOrder.isSome && (r.additionalLiens.getD []).contains (b.lot,id))
  let relevant := fun (b : CourtBasisLot) => active.any (fun d => holds b d.claimId)
  let (property,why) ← if cut == 0 || cut == total then
      pure (some (parcels.map fun b => (⟨b.lot,if cut == 0 then 0 else b.basis,if cut == 0 then b.basis else 0⟩ : CourtLotCut)),none)
    else if businessBasis ≤ cut then do
      -- Every business or investment parcel is exhausted regardless of which
      -- discharge consumed it. Only the lower-priority classes still compete.
      let rows := parcels.map fun b =>
        if business b then (⟨b.lot,b.basis,0⟩ : CourtLotCut) else ⟨b.lot,0,b.basis⟩
      let (rows,n) ← cutBasisTier rows ((parcels.filter (·.category == .inventoryOrReceivables)).map (·.lot)) (cut-businessBasis)
      let (rows,_) ← cutBasisTier rows ((parcels.filter (·.category == .personalUse)).map (·.lot)) (cut-businessBasis-n)
      pure (some rows,none)
    -- Reg. §1.1017-1(a) orders the property tiers. Its paragraph (b)(2)
    -- prorates earlier attribute reductions. Paragraph (b)(3) imposes an
    -- aggregate basis cap without allocating that cap across debt budgets.
    -- A lien register determines collateral, not which claim uses shared
    -- collateral basis first or whether the governing rule is simultaneous.
    else if overlap || active.length > 1 && cut < balance && allocation.isNone && parcels.any relevant then
      pure (none,some (review .gap "courtSecuredBasis" "Reg. §1.1017-1(a),(b)(2)"
        (if overlap then "determine the federally applicable order or simultaneous method for cuts on shared collateral and the secured budgets after any binding cap"
         else "determine how the aggregate §1017(b)(2) limit reduces the individual discharge budgets before applying the secured-property tiers")))
    else do
      let mut cuts := parcels.map fun b => (⟨b.lot,0,b.basis⟩ : CourtLotCut)
      let mut left := cut
      for d in active do
        let mut budget := allocation.elim (min cut d.remainingForOrdinaryBasis)
          (fun ns => ((ns.find? (·.1 == d.claimId)).map Prod.snd).getD 0)
        for category in [CourtBasisClass.securedReal,.securedPersonal] do
          let ids := (parcels.filter (fun b => b.category == category && holds b d.claimId)).map (·.lot)
          let (next,n) ← cutBasisTier cuts ids budget
          cuts := next
          budget := budget-n
          left := left-n
      for category in [CourtBasisClass.otherBusinessOrInvestment,.inventoryOrReceivables,.personalUse] do
        let ids := (parcels.filter fun b =>
          (if secured b then .otherBusinessOrInvestment else b.category) == category).map (·.lot)
        let (next,n) ← cutBasisTier cuts ids left
        cuts := next
        left := left-n
      pure (some cuts,none)
  let afterBasis := balance-cut
  let usePassive := min afterBasis (r.passiveLoss+3*r.passiveCredit)
  let lower := usePassive-3*r.passiveCredit
  let upper := min usePassive r.passiveLoss
  if r.establishedPassiveLossReduction.any (fun n => n < lower || n > upper) then
    throw (review .invalid "courtPassiveAllocation" "§108(b)(2)(F),(3)"
      "reconcile the established passive loss reduction with the loss and credit carryovers")
  let lo := r.establishedPassiveLossReduction.getD lower
  let hi := r.establishedPassiveLossReduction.getD upper
  let creditLo ← allocateAmount (usePassive-hi) 1 3
  let creditHi ← allocateAmount (usePassive-lo) 1 3
  let mut left := afterBasis-usePassive
  let mut foreign := []
  for (order,n) in r.foreignCredits.mergeSort (fun a b => a.1 ≤ b.1) do
    let applied := min left (3*n)
    let reduction ← allocateAmount applied 1 3
    foreign := foreign ++ [⟨order,reduction,n-reduction⟩]
    left := left-applied
  let bounds ← if property.isSome || overlap then pure [] else courtParcelBounds parcels active cut balance businessBasis
  let settled := bounds.filterMap fun b => if b.remaining.minimum == b.remaining.maximum then
    some (⟨b.lot,b.openingBasis-b.remaining.minimum,b.remaining.minimum⟩ : CourtLotCut) else none
  let joint := if overlap && property.isNone then
    some (r.jointConstraints (debts.filter (·.remainingForOrdinaryBasis > 0))
      (if attributed then suppliedAllocation else none)
      cut balance total businessBasis)
    else none
  let settled := if let some j := joint then j.necessaryParcelBounds.filterMap fun b =>
    if b.remaining.minimum == b.remaining.maximum then
      some (⟨b.lot,b.openingBasis-b.remaining.minimum,b.remaining.minimum⟩ : CourtLotCut)
    else none
    else settled
  let complete := property.isNone && settled.length == r.property.length
  return ⟨limit,cut,if complete then some settled else property,if complete then [] else settled,
    if complete then none else why,⟨lo,hi⟩,⟨creditLo,creditHi⟩,foreign,left,bounds,[],if complete then none else joint⟩

/-- Enumerate exactly the effective states admitted by a single purpose finding.
Changes outside the lookback always take legal effect. -/
def courtLienStates (before added inWindow : Bool) (purpose : Option Bool) : List Bool :=
  if !inWindow then [added] else match purpose with
    | some true => [before]
    | some false => [added]
    | none => [before,added].eraseDups

theorem courtLienStates_iff (before added window result : Bool) (purpose : Option Bool) :
    result ∈ courtLienStates before added window purpose ↔
      ∃ finding : Bool, (purpose = none ∨ purpose = some finding) ∧
        result = (if window && finding then before else added) := by
  cases before <;> cases added <;> cases window <;> cases result <;>
    cases purpose with
    | none => decide
    | some v => cases v <;> decide

private def priorCourtAnniversary (date : Nat) : Nat :=
  let year := date/10000-1
  let month := date/100%100
  year*10000 + month*100 + min (date%100) (Legal.daysIn year month)

/-- Replay a chronological register, retaining the reachable states after each act. -/
def courtHistoryStates (start : Nat) (states : List Bool) : List CourtSecurityChange → List Bool
  | [] => states
  | e::es => courtHistoryStates start ((states.flatMap fun b =>
      courtLienStates b e.added (start ≤ e.date) e.principalBasisPurpose).eraseDups) es

/-- A completion assigns an actual purpose to each act consistently with the evidence. -/
def CourtLienCompletion (start : Nat) (state finalState : Bool) : List CourtSecurityChange → Prop
  | [] => state = finalState
  | e::es => ∃ finding : Bool, (e.principalBasisPurpose = none ∨ e.principalBasisPurpose = some finding) ∧
      CourtLienCompletion start (if decide (start ≤ e.date) && finding then state else e.added) finalState es

theorem courtHistoryStates_iff (start : Nat) (states : List Bool) (events : List CourtSecurityChange) (result : Bool) :
    result ∈ courtHistoryStates start states events ↔ ∃ b ∈ states, CourtLienCompletion start b result events := by
  induction events generalizing states with
  | nil => simp [courtHistoryStates, CourtLienCompletion]
  | cons e es ih =>
    rw [courtHistoryStates, ih]
    simp only [List.mem_eraseDups, List.mem_flatMap, courtLienStates_iff, CourtLienCompletion]
    constructor
    · rintro ⟨_,⟨b,hb,finding,hfinding,rfl⟩,tail⟩
      exact ⟨b,hb,finding,hfinding,tail⟩
    · rintro ⟨b,hb,finding,hfinding,tail⟩
      exact ⟨_,⟨b,hb,finding,hfinding,rfl⟩,tail⟩

private def CourtBasisRegister.postWithSecurity (r : CourtBasisRegister) (balance elected year : Nat)
    (debts : List CourtDebtBalance) (courtClaims : List Nat) (courtDate : Option Nat) :
    Except FormationReview CourtLaterAttributes := do
  r.validate debts
  let histories := r.securityHistory.getD []
  let attributed := r.partnershipDischarges.getD []
  if histories.isEmpty && attributed.isEmpty then return ← r.post balance elected debts
  if !(attributed.map Prod.snd).Nodup || attributed.any (fun (lot,id) =>
      courtClaims.contains id || !debts.any (·.claimId == id) ||
      !r.property.any (fun b => b.lot == lot &&
        (b.category == .otherBusinessOrInvestment || b.category == .securedPersonal)) ||
      histories.any (fun h => h.lot == lot && h.realProperty)) then
    throw (review .invalid "courtPartnershipDischarge" "Reg. §1.1017-1(g)(1)"
      "identify each distributive share once among other annual discharges and link it to its partnership interest")
  let invalid := review .invalid "courtLienHistory" "Reg. §1.1017-1(d)"
    "trace each security change to its eligible parcel and discharge, reconcile dates, event order and closing liens"
  let links := (r.property.filterMap fun b => b.securedClaim.map (fun id => (b.lot,id))) ++ r.additionalLiens.getD []
  if !(histories.map fun h => (h.lot,h.claimId)).Nodup then throw invalid
  let mut worlds := [links]
  for h in histories do
    let some b := r.property.find? (·.lot == h.lot) | throw invalid
    if !debts.any (·.claimId == h.claimId) || !calendarDate h.dischargeDate || h.dischargeDate/10000 != year ||
        (courtClaims.contains h.claimId && courtDate.any (· != h.dischargeDate)) ||
        histories.any (fun t => (t.lot == h.lot && t.realProperty != h.realProperty) ||
          (t.claimId == h.claimId && t.dischargeDate != h.dischargeDate)) ||
        b.category == .personalUse || b.category == .inventoryOrReceivables ||
        (b.category == .securedReal && !h.realProperty) || (b.category == .securedPersonal && h.realProperty) then throw invalid
    let events := h.changes.mergeSort fun a b => a.date < b.date || (a.date == b.date && a.order ≤ b.order)
    let first::_ := events | throw invalid
    if !(events.map fun e => (e.date,e.order)).Nodup then throw invalid
    let mut physical := !first.added
    for e in events do
      if !calendarDate e.date || e.date > h.dischargeDate || physical == e.added then throw invalid
      physical := e.added
    let states := courtHistoryStates (priorCourtAnniversary h.dischargeDate) [!first.added] events
    let edge := (h.lot,h.claimId)
    if physical != links.contains edge then throw invalid
    worlds := worlds.flatMap fun w => states.map fun pledged =>
      if pledged then edge :: w.erase edge else w.erase edge
  -- The statutory security exists independently of the commercial lien history.
  -- Multiple legal paths to the same tax-effective register produce one outcome.
  let effectiveWorlds := (worlds.map fun w => ((w ++ attributed).eraseDups).mergeSort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).eraseDups
  let mut postings := []
  for w in effectiveWorlds do
    let property := r.property.map fun b => Id.run do
      let claim := w.lookup b.lot
      let real := (histories.find? (·.lot == b.lot)).elim (b.category == .securedReal) (·.realProperty)
      let category := if claim.isSome then (if real then CourtBasisClass.securedReal else .securedPersonal)
        else if b.securedClaim.isSome then .otherBusinessOrInvestment else b.category
      return {b with category, securedClaim := claim}
    let extra := w.filter fun (lot,id) => w.lookup lot != some id
    let effective := {r with property, additionalLiens := some extra, securityHistory := none, partnershipDischarges := none}
    postings := postings ++ [(w, ← effective.post balance elected debts)]
  let (w,base) :: rest := postings | throw invalid
  let outcomes := ((w,base)::rest).map fun (edges,a) =>
    (⟨edges,a.property,a.determinedWhenPartial,a.propertyReview,a.parcelBounds,a.jointBasis⟩ : CourtSecurityOutcome)
  if rest.all (fun t => t.2 == base) then return {base with securityOutcomes := outcomes}
  let mut bounds := []
  let mut settled := []
  for b in r.property do
    let ranges := outcomes.mapM fun o => Id.run do
      if let some cut := (o.property.getD o.determinedWhenPartial).find? (·.lot == b.lot) then
        return some (⟨cut.remaining,cut.remaining⟩ : CourtAttributeRange)
      return (o.parcelBounds.find? (·.lot == b.lot)).map (·.remaining)
    if let some (first::tail) := ranges then
      let lo := tail.foldl (fun n a => min n a.minimum) first.minimum
      let hi := tail.foldl (fun n a => max n a.maximum) first.maximum
      bounds := bounds ++ [⟨b.lot,b.basis,⟨lo,hi⟩⟩]
      if lo == hi then settled := settled ++ [⟨b.lot,b.basis-lo,lo⟩]
  if settled.length == r.property.length then
    return {base with
      property := some settled, determinedWhenPartial := [], propertyReview := none,
      parcelBounds := bounds, securityOutcomes := outcomes, jointBasis := none}
  return {base with
    property := none, determinedWhenPartial := settled, parcelBounds := bounds,
    jointBasis := none, securityOutcomes := outcomes, propertyReview := some (review .missing "courtLienPurpose" "Reg. §1.1017-1(d)"
      "establish which recent changes had a principal purpose of affecting basis reductions")}

private def CourtAttribute.sequence (a : CourtAttribute) (year : Nat) : Nat × Nat :=
  let lossOrder := if a.year == year then 0 else a.year
  match a.kind with
  | .operatingLoss => (0,lossOrder)
  | .businessCredit => (1,a.creditOrder.getD 0)
  | .minimumTaxCredit => (2,0)
  | .capitalLoss => (3,lossOrder)

private def CourtAttribute.valid (a : CourtAttribute) (year : Nat) :=
  a.year > 0 && match a.kind with
    | .operatingLoss | .capitalLoss => a.year ≤ year && a.creditOrder.isNone
    | .businessCredit => a.creditOrder.isSome
    | .minimumTaxCredit => a.year == year+1 && a.creditOrder.isNone

def CourtTaxYear.scale (y : CourtTaxYear) (k : Nat) : CourtTaxYear :=
  {y with
    electedBasisFirst := k*y.electedBasisFirst, eligibleDepreciableBasis := k*y.eligibleDepreciableBasis,
    attributes := y.attributes.map fun a => {a with amount := k*a.amount},
    ordinaryBasisRegister := y.ordinaryBasisRegister.map (·.scale k),
    successorRegister := y.successorRegister.map fun sr => {sr with parcels := sr.parcels.map fun b =>
      {b with adjustment := (k : Int)*b.adjustment, electedReduction := b.electedReduction.map (k*·)}},
    subjectFromOtherExclusions := y.subjectFromOtherExclusions.map fun entries => entries.map fun (id,n) => (id,k*n)
    additionalDischarges := y.additionalDischarges.map fun (id,n) => (id,k*n)}

def CourtTaxYear.post (y : CourtTaxYear) (year : Nat) (courtDebts : List (Nat × Nat)) (courtDate : Option Nat := none) :
    Except FormationReview CourtAttributePosting := do
  let debts := courtDebts ++ y.additionalDischarges
  let total := (debts.map Prod.snd).sum
  if !(debts.map Prod.fst).Nodup || y.electedBasisFirst > min total y.eligibleDepreciableBasis ||
      !(y.attributes.map (·.id)).Nodup || !(y.attributes.map (·.sequence year)).Nodup ||
      !y.attributes.all (·.valid year) then
    throw (review .invalid "courtTaxYearLedger" "§108(b)(2)–(5), Reg. §1.1017-1(b)(2)"
      "reconcile the year, balances, distinct claims, annual loss vintages, credit priority and elected basis reduction")
  let attrs := y.attributes.mergeSort fun a b =>
    let (i,j) := a.sequence year
    let (k,l) := b.sequence year
    i < k || (i == k && j ≤ l)
  let mut balance := total - y.electedBasisFirst
  let mut cuts := []
  for a in attrs do
    let multiplier := if a.kind == .businessCredit || a.kind == .minimumTaxCredit then 3 else 1
    let used := min balance (multiplier*a.amount)
    let reduction ← allocateAmount used 1 multiplier
    cuts := cuts ++ [⟨a,reduction,a.amount-reduction,used⟩]
    balance := balance-used
  let byDebt ← debts.mapM fun (id,n) => do
    let applied ← allocateAmount (total-balance) n total
    return (⟨id,n,applied,n-applied⟩ : CourtDebtBalance)
  let later ← y.ordinaryBasisRegister.mapM (·.postWithSecurity balance y.electedBasisFirst year byDebt (courtDebts.map Prod.fst) courtDate)
  return ⟨y.debtor,total,y.electedBasisFirst,cuts,balance,byDebt,later,[]⟩

end Legal.USTax.Corporate
