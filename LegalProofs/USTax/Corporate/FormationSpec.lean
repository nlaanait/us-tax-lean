import LegalProofs.USTax.Corporate.ExactFormation

/-! Independent constraints on the numeric result for an asset already determined
to be in §351(b). The realized gain is measured before the boot ceiling. -/
namespace Legal.USTax.Corporate

theorem RestrictedFounderAward.totalPrice_perm (a : RestrictedFounderAward) (lots : List FounderPriceProperty)
    (h : a.priceProperties.Perm lots) :
    a.totalPrice = ({a with priceProperties := lots} : RestrictedFounderAward).totalPrice := by
  exact congrArg (a.amountPaidToPayingFounder + ·) (h.map FounderPriceProperty.marketValue).sum_nat

/-- Whatever the mix of cash and property, a vesting event adds compensation
only once. The election chooses whether to value the stock at grant or vest. -/
theorem paid_award_vesting (a : RestrictedFounderAward) (block cls shares grant closing vest value : Nat)
    (h : a.firstEvent = some (.vest vest value)) :
    let r := (a.employeeAward block cls shares grant).post closing a.totalPrice
    r.closingIncome + r.eventCompensation.getD 0 =
      (if a.validElection then grant else value) - a.totalPrice := by
  cases elect : a.validElection <;>
    simp [RestrictedFounderAward.employeeAward,ServiceAward83.post,h,elect]

/-- At-cost price property has the same monetary consequences for every
admissible completion of the parcel classification and holding-period facts. -/
theorem award_price_at_cost_amounts (p : FounderPriceProperty) (closing : Nat)
    (disallowed : Option Bool) (h : p.employeeBasis = p.marketValue) :
    (p.post closing disallowed).toOption.map (fun r =>
      (r.employeeRealization,r.employeeRecognizedGain,r.employeeLossAfter267,r.issuerReceiptBasis,
        r.issuerDistributionGain,r.founderReceiptBasis)) =
      some (0,0,some 0,p.marketValue,0,p.marketValue) := by
  simp [FounderPriceProperty.post,h,Except.toOption,Except.pure,pure]

private theorem sumPriceBasis_le_sumValue_add_losses (ps : List FounderPriceProperty) :
    (ps.map (·.employeeBasis)).sum ≤ (ps.map (·.marketValue)).sum +
      (ps.map fun p => p.employeeBasis - p.marketValue).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem successfulPostings_weightedSum {α β : Type}
    (input : List α) (output : List β) (post : α → Except FormationReview β)
    (basis weight : α → Nat) (inside : β → Nat) (total loss : Nat)
    (item : ∀ a b, post a = .ok b → inside b * total + loss * weight a = basis a * total)
    (success : input.mapM post = .ok output) :
    (output.map inside).sum * total + loss * (input.map weight).sum =
      (input.map basis).sum * total := by
  induction input generalizing output with
  | nil =>
    have eq : [] = output := by simpa [Except.pure, pure] using success
    subst output
    simp
  | cons a input ih =>
    rw [List.mapM_cons] at success
    cases h : post a with
    | error issue => simp [h, Bind.bind, Except.bind] at success
    | ok b =>
      cases hTail : input.mapM post with
      | error issue => simp [h, hTail, Bind.bind, Except.bind] at success
      | ok tail =>
        have eq : b :: tail = output := by
          simpa [h, hTail, Bind.bind, Except.bind, Except.pure, pure] using success
        subst output
        have one := item a b h
        have rest := ih tail hTail
        simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
        omega

private theorem allocateAmount_le {amount weight total part : Nat}
    (positive : 0 < total) (le : amount ≤ total)
    (posted : allocateAmount amount weight total = .ok part) : part ≤ weight := by
  have eq := (allocateAmount_iff _ _ _ _ positive).mp posted
  apply Nat.le_of_mul_le_mul_right _ positive
  rw [← eq]
  simpa [Nat.mul_comm weight total] using Nat.mul_le_mul_right weight le

/-- On success, the production price-parcel operation preserves the aggregate
    basis cut and allocates it only once across the two parties. -/
theorem postQualifiedPriceProperties_conserves (ps : List FounderPriceProperty)
    (closing : Nat) (elect : Bool) (rows : List FounderPricePropertyPosting)
    (success : postQualifiedPriceProperties ps closing elect = .ok rows) :
    (rows.map (·.issuerReceiptBasis)).sum =
      (ps.map (·.employeeBasis)).sum - (if elect then 0 else awardPriceNetLoss ps) := by
  unfold postQualifiedPriceProperties at success
  let loss := awardPriceNetLoss ps
  let gross := (ps.map fun p => p.employeeBasis - p.marketValue).sum
  have maxLoss : loss ≤ gross := by
    have conserving := sumPriceBasis_le_sumValue_add_losses ps
    unfold loss awardPriceNetLoss gross
    omega
  cases elect with
  | true =>
    have ledger := successfulPostings_weightedSum ps rows _ FounderPriceProperty.employeeBasis
      (fun _ => 0) FounderPricePropertyPosting.issuerReceiptBasis 1 0 (by
        intro p row posted
        have eq : row.issuerReceiptBasis = p.employeeBasis := by
          simp [Bind.bind, Except.bind, Except.pure, pure] at posted
          subst row
          rfl
        simp [eq]) success
    simpa using ledger
  | false =>
    by_cases grossPositive : 0 < gross
    · have ledger := successfulPostings_weightedSum ps rows _ FounderPriceProperty.employeeBasis
        (fun p => p.employeeBasis - p.marketValue) FounderPricePropertyPosting.issuerReceiptBasis
        gross loss (by
          intro p row posted
          cases hcut : allocateAmount loss (p.employeeBasis - p.marketValue) gross with
          | error issue => simp [gross, loss, hcut, Bind.bind, Except.bind] at posted
          | ok cut =>
            have eq : row.issuerReceiptBasis = p.employeeBasis - cut := by
              simp [gross, loss, hcut, Bind.bind, Except.bind, Except.pure, pure] at posted
              subst row
              rfl
            have cutBasis : cut ≤ p.employeeBasis :=
              Nat.le_trans (allocateAmount_le grossPositive maxLoss hcut) (Nat.sub_le _ _)
            have h := (allocateAmount_iff _ _ _ _ grossPositive).mp hcut
            rw [eq, h, ← Nat.add_mul, Nat.sub_add_cancel cutBasis]) success
      change (rows.map (·.issuerReceiptBasis)).sum * gross + loss * gross =
        (ps.map (·.employeeBasis)).sum * gross at ledger
      rw [← Nat.add_mul] at ledger
      have eq := Nat.mul_right_cancel grossPositive ledger
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (rows.map (·.issuerReceiptBasis)).sum = _ - loss
      omega
    · have zero : loss = 0 := by omega
      have ledger := successfulPostings_weightedSum ps rows _ FounderPriceProperty.employeeBasis
        (fun _ => 0) FounderPricePropertyPosting.issuerReceiptBasis 1 0 (by
          intro p row posted
          have hcut : allocateAmount loss (p.employeeBasis - p.marketValue) gross = .ok 0 := by
            rw [zero]
            rfl
          have eq : row.issuerReceiptBasis = p.employeeBasis := by
            simp [gross, loss, hcut, Bind.bind, Except.bind, Except.pure, pure] at posted
            subst row
            rfl
          simp [eq]) success
      change (rows.map (·.issuerReceiptBasis)).sum = _ - loss
      simpa [zero] using ledger

/-- The aggregate net built-in loss is eliminated exactly once by the
issuer's receipt basis or the employee's stock basis. -/
theorem awardPriceJointBasis_conserves (ps : List FounderPriceProperty)
    (closing : Nat) (elect : Bool) (rows : List FounderPricePropertyPosting)
    (success : postQualifiedPriceProperties ps closing elect = .ok rows) :
    (rows.map (·.issuerReceiptBasis)).sum + awardPriceStockBasis ps elect =
      2 * (ps.map (·.employeeBasis)).sum - awardPriceNetLoss ps := by
  rw [postQualifiedPriceProperties_conserves ps closing elect rows success]
  have within : awardPriceNetLoss ps ≤ (ps.map (·.employeeBasis)).sum := Nat.sub_le _ _
  cases elect <;> simp [awardPriceStockBasis] <;> omega

private theorem successfulPosting_iff {α β : Type} (post : α → Except FormationReview β)
    (input : List α) (output : List β) :
    input.mapM post = .ok output ↔
      input.all (fun p => (post p).isOk) = true ∧
        input.filterMap (fun p => (post p).toOption) = output := by
  induction input generalizing output with
  | nil => simp [Except.pure, pure]
  | cons p input ih =>
    rw [List.mapM_cons]
    cases h : post p with
    | error issue => simp [h, Except.isOk, Except.toBool, Bind.bind, Except.bind]
    | ok row =>
      cases tail : input.mapM post with
      | error issue =>
        have missing : input.all (fun p => (post p).isOk) = false := by
          apply Bool.eq_false_iff.mpr
          intro checked
          have success := (ih (input.filterMap (fun p => (post p).toOption))).2 ⟨checked,rfl⟩
          rw [tail] at success
          contradiction
        rw [List.all_cons, missing]
        simp [h, Bind.bind, Except.bind]
      | ok rows =>
        have ⟨all,items⟩ := (ih rows).1 tail
        rw [List.filterMap_cons, items, List.all_cons, all]
        simp [h, Except.isOk, Except.toBool, Except.toOption, Bind.bind, Except.bind,
          Except.pure, pure]

/-- If a qualified price posting succeeds, every parcel order succeeds in
the same units and preserves the per-parcel posting, up to that order. -/
theorem postQualifiedPriceProperties_perm (ps qs : List FounderPriceProperty)
    (closing : Nat) (elect : Bool) (rows : List FounderPricePropertyPosting)
    (order : ps.Perm qs) (success : postQualifiedPriceProperties ps closing elect = .ok rows) :
    ∃ permuted, postQualifiedPriceProperties qs closing elect = .ok permuted ∧ rows.Perm permuted := by
  have net : awardPriceNetLoss ps = awardPriceNetLoss qs := by
    unfold awardPriceNetLoss
    rw [(order.map FounderPriceProperty.employeeBasis).sum_nat,
      (order.map FounderPriceProperty.marketValue).sum_nat]
  have gross : (ps.map fun p => p.employeeBasis - p.marketValue).sum =
      (qs.map fun p => p.employeeBasis - p.marketValue).sum :=
    (order.map (fun p => p.employeeBasis - p.marketValue)).sum_nat
  unfold postQualifiedPriceProperties at success ⊢
  simp only [← net, ← gross]
  have successFields := (successfulPosting_iff _ _ _).1 success
  refine ⟨_, (successfulPosting_iff _ _ _).2 ⟨?_, rfl⟩, ?_⟩
  · exact (order.all_eq).symm.trans successFields.1
  · rw [← successFields.2]
    exact order.filterMap _

/-- Once every relative-loss allocation is integral, the qualified price
parcel posting succeeds and returns every parcel. -/
theorem postQualifiedPriceProperties_has_integral_posting (ps : List FounderPriceProperty)
    (closing : Nat) (elect : Bool)
    (clears : ∀ p ∈ ps, (ps.map fun q => q.employeeBasis - q.marketValue).sum ∣
      awardPriceNetLoss ps * (p.employeeBasis - p.marketValue)) :
    ∃ rows, postQualifiedPriceProperties ps closing elect = .ok rows := by
  unfold postQualifiedPriceProperties
  refine ⟨_, (successfulPosting_iff _ _ _).2 ⟨List.all_eq_true.mpr ?_, rfl⟩⟩
  intro p hp
  let amount := awardPriceNetLoss ps
  let weight := p.employeeBasis - p.marketValue
  let total := (ps.map fun q => q.employeeBasis - q.marketValue).sum
  have allocated : ∃ cut, allocateAmount amount weight total = .ok cut := by
    by_cases h : 0 < total
    · refine ⟨amount*weight/total, (allocateAmount_iff _ _ _ _ h).2 ?_⟩
      exact (Nat.div_mul_cancel (clears p hp)).symm
    · have conservation := sumPriceBasis_le_sumValue_add_losses ps
      have noLoss : amount = 0 := by
        unfold amount awardPriceNetLoss
        unfold total at h
        omega
      exact ⟨0, by rw [noLoss]; rfl⟩
  obtain ⟨cut,hcut⟩ := allocated
  dsimp [amount, weight, total] at hcut
  cases elect
  · simp [hcut, Bind.bind, Except.bind, Except.pure, pure, Except.isOk, Except.toBool]
  · simp [Bind.bind, Except.bind, Except.pure, pure, Except.isOk, Except.toBool]

private theorem sum_map_scaled {α : Type} (input : List α) (value : α → Nat) (units : Nat) :
    (input.map fun a => units * value a).sum = units * (input.map value).sum := by
  induction input with
  | nil => simp
  | cons a input ih => simp [Nat.mul_add, ih]

/-- The aggregate positive loss is itself a common monetary denominator
for all issuer allocations in this award. The proof uses the same value
and basis scaling as FounderServiceFacts.scale. -/
theorem postQualifiedPriceProperties_has_common_units (ps : List FounderPriceProperty)
    (closing : Nat) (elect : Bool) :
    let units := max 1 (ps.map fun p => p.employeeBasis - p.marketValue).sum
    let scaled := ps.map fun p =>
      {p with marketValue := units*p.marketValue, employeeBasis := units*p.employeeBasis}
    ∃ rows, postQualifiedPriceProperties scaled closing elect = .ok rows := by
  let gross := (ps.map fun p => p.employeeBasis - p.marketValue).sum
  let units := max 1 gross
  let scale := fun p : FounderPriceProperty =>
    {p with marketValue := units*p.marketValue, employeeBasis := units*p.employeeBasis}
  change ∃ rows, postQualifiedPriceProperties (ps.map scale) closing elect = .ok rows
  apply postQualifiedPriceProperties_has_integral_posting
  intro parcel member
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp member
  have scaledGross : ((ps.map scale).map fun p => p.employeeBasis - p.marketValue).sum = units*gross := by
    simpa [List.map_map, Function.comp_def, scale, gross, ← Nat.mul_sub_left_distrib] using
      sum_map_scaled ps (fun p => p.employeeBasis - p.marketValue) units
  have scaledNet : awardPriceNetLoss (ps.map scale) = units * awardPriceNetLoss ps := by
    simp [awardPriceNetLoss, List.map_map, Function.comp_def, scale, sum_map_scaled,
      ← Nat.mul_sub_left_distrib]
  rw [scaledGross, scaledNet]
  change units*gross ∣ (units * awardPriceNetLoss ps) * (units*p.employeeBasis - units*p.marketValue)
  rw [← Nat.mul_sub_left_distrib]
  by_cases h : gross = 0
  · have netZero : awardPriceNetLoss ps = 0 := by
      have bounds := sumPriceBasis_le_sumValue_add_losses ps
      unfold awardPriceNetLoss
      unfold gross at h
      omega
    simp [h, netZero]
  · have unitEq : units = gross := Nat.max_eq_right (by omega)
    rw [unitEq]
    exact ⟨awardPriceNetLoss ps * (p.employeeBasis-p.marketValue), by ac_rfl⟩

private theorem classBasis_le_sum (amount : Nat) (amounts : List Nat) (member : amount ∈ amounts) :
    amount ≤ amounts.sum := by
  induction amounts with
  | nil => simp at member
  | cons a amounts ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp member with eq | tail
    · omega
    · have bound := ih tail
      omega

/-- The class intervals describe exactly the arithmetic consequences of
a known aggregate and nonnegative class amounts, with the sum constraint
coupling the intervals. The result characterizes the arithmetic constraints of an unresolved basis position. -/
theorem zeroValueClassBasisBounds_exact (aggregate : Nat) (classes : List (Nat × Nat))
    (amounts : List Nat) :
    let bounds := zeroValueClassBasisBounds aggregate classes
    (amounts.length = bounds.zeroValueClasses.length ∧ amounts.sum = bounds.requiredSum ∧
      ∀ amount ∈ amounts, bounds.minimumBasisPerClass ≤ amount ∧ amount ≤ bounds.maximumBasisPerClass) ↔
    amounts.length = classes.length ∧ amounts.sum = aggregate := by
  simp only [zeroValueClassBasisBounds, List.length_map, Nat.zero_le, true_and]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,fun amount member =>
    h.2 ▸ classBasis_le_sum amount amounts member⟩⟩

private theorem fiscal_period_count (pools : List EarningsPeriod304) (day : Nat)
    (disjoint : pools.Pairwise (fun l r => l.lastDate < r.firstDate ∨ r.lastDate < l.firstDate)) :
    (pools.filter (·.contains day)).length ≤ 1 := by
  induction pools with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp disjoint
    by_cases hit : p.contains day = true
    · have empty : ps.filter (·.contains day) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q member qHit
        have separated := sep q member
        simp [EarningsPeriod304.contains] at hit qHit
        omega
      simp [hit,empty]
    · simpa [List.filter_cons,hit] using ih tail

/-- Validation assigns every sale to exactly one period of each respective
source, including boundaries of short and 52–53 week years. -/
theorem validated_fiscal_period_unique (dates : List Nat) (pools : List EarningsPeriod304)
    (budget day : Nat) (valid : validEarningsPeriods304 dates pools budget = true) (member : day ∈ dates) :
    (pools.filter (·.contains day)).length = 1 := by
  simp only [validEarningsPeriods304,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  obtain ⟨p,hp,hday⟩ := List.any_eq_true.mp (valid.2 day member)
  have positive : 0 < (pools.filter (·.contains day)).length :=
    List.length_pos_iff_exists_mem.mpr ⟨p,List.mem_filter.mpr ⟨hp,hday⟩⟩
  have upper := fiscal_period_count pools day valid.1.2
  omega

theorem first_source_residual_exact (r : DividendDemand304) (first : Nat) (h : first ≤ r.upper) :
    first + (r.afterFirst (some first)).upper = r.upper := by
  simp [DividendDemand304.afterFirst]; omega

def PermittedBootRecognition (value basis boot recognized : Nat) : Prop :=
  recognized ≤ boot ∧ (recognized : Int) ≤ max 0 ((value : Int) - basis) ∧
  (recognized = boot ∨ (recognized : Int) = max 0 ((value : Int) - basis))

theorem bootRecognition_iff (v b k r : Nat) :
    PermittedBootRecognition v b k r ↔ bootGain v b k = r := by
  unfold PermittedBootRecognition bootGain
  omega

theorem bootRecognition_unique (v b k : Nat) :
    ∃ r, PermittedBootRecognition v b k r ∧ ∀ s, PermittedBootRecognition v b k s → s = r := by
  exact ⟨_, (bootRecognition_iff ..).2 rfl, fun _ hs => ((bootRecognition_iff ..).1 hs).symm⟩

private theorem allocateAll_exact (amount weight : Nat) (positive : 0 < weight) :
    allocateAmount amount weight weight = .ok amount :=
  (allocateAmount_iff _ _ _ _ positive).2 rfl

/-- A qualified domestic single-parcel exchange for one class of stock,
cash boot, and ordinary counted debt has no fractional monetary site.
The parcel carries all cash and all debt. The aggregate §357(c) excess
belongs to that parcel. After the basis calculation, the one issued class
receives the whole stock basis. The recognition result is unique under the
boot ceiling, including a loss parcel. -/
theorem singleParcelCashDebt_wholeUnitArithmetic
    (value basis cash debt stock stockBasis : Nat) (stockPositive : 0 < stock)
    (price : stock + cash + debt = value) :
    allocateAmount cash value value = .ok cash ∧
    allocateAmount debt value value = .ok debt ∧
    allocateAmount (debt-basis) value value = .ok (debt-basis) ∧
    allocateAmount stockBasis stock stock = .ok stockBasis ∧
    (∀ excessBasis, allocateAmount excessBasis excessBasis excessBasis = .ok excessBasis) ∧
    (∃ recognized, PermittedBootRecognition value basis cash recognized ∧
      ∀ other, PermittedBootRecognition value basis cash other → other = recognized) ∧
    (QualifiedExchangeGain.fromBootAndDebt (bootGain value basis cash) debt 0 basis false).total =
      bootGain value basis cash + (debt-basis) := by
  have parcelPositive : 0 < value := by omega
  refine ⟨allocateAll_exact _ _ parcelPositive, allocateAll_exact _ _ parcelPositive,
    allocateAll_exact _ _ parcelPositive, allocateAll_exact _ _ stockPositive, ?_,
    bootRecognition_unique value basis cash, rfl⟩
  intro excessBasis
  cases excessBasis with
  | zero => rfl
  | succ n => exact allocateAll_exact _ _ (Nat.zero_lt_succ n)

private def leveragedCashExchange (basis : Nat) : Exchange := {
  date := 20250630
  parties := [{
    id := 0
    lots := [⟨0,.operating 0,100,basis,true,20200101⟩]
    stockValue := 20
    cash := 10
    debt := 70}]
  holdings := [⟨0,0,80,1⟩,⟨1,0,20,1⟩]}

private def leveragedCashPublicAmounts (basis : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let result ← (assessExact (leveragedCashExchange basis)).toOption
  let .qualified [posting] := result.result | none
  let gain ← posting.exchangeGain
  return (result.denominator,gain.section351b,gain.section357c,gain.total)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
/-- The public exact evaluator completes every integer basis from $0 through
$120 for the $100 parcel at exactly 80% control, including loss parcels and
both sides of the §357(c) threshold. All postings use denominator one. -/
theorem leveragedCash_public_wholeUnits :
    ∀ basis : Fin 121,
      leveragedCashPublicAmounts basis.val =
        some (1,min (100-basis.val) 10,70-basis.val,min (100-basis.val) 10 + (70-basis.val)) := by
  decide +kernel

private def twoClassBasisExchange (total basis : Nat) : Exchange := {
  date := 20250630
  parties := [{
    id := 0
    lots := [⟨0,.operating 0,total,basis,true,20200101⟩]
    stockValue := total
    issuedClasses := [⟨0,1,1⟩,⟨1,1,total-1⟩]}]
  holdings := [⟨0,0,1,1⟩,⟨0,1,1,0⟩]}

private def firstBasisAssessment (total basis : Nat) : Option (String × Nat) :=
  match assessFormation (twoClassBasisExchange total basis) with
  | .error why => some (why.code,why.scaleFactor)
  | .ok _ => none

private def twoClassPublicAmounts (total basis : Nat) :
    Option (Nat × Nat × List (Nat × Nat × Nat)) := do
  let result ← (assessExact (twoClassBasisExchange total basis)).toOption
  let .qualified [posting] := result.result | none
  let gain ← posting.exchangeGain
  return (result.denominator,gain.total,posting.stockClasses)

private abbrev twoClassBasisCertificate (size residue : Nat) : Prop :=
  let total := size + 2
  let basis := residue % total
  let common := Nat.gcd total basis
  let denominator := total / common
  let first := basis / common
  firstBasisAssessment total basis =
    (if basis == 0 then none else some ("fractionalAllocation",denominator)) ∧
  twoClassPublicAmounts total basis =
    some (denominator,0,[(0,1,first),(1,1,first*(total-1))])

private instance (size residue : Nat) : Decidable (twoClassBasisCertificate size residue) := by
  unfold twoClassBasisCertificate
  infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem twoClassBasis_public_encoded :
    ∀ index : Fin 90, twoClassBasisCertificate (index.val/10) (index.val%10) := by
  decide +kernel

/-- The ordinary public formation path reaches a real fractional allocation
for each positive basis residue. The exact public entry point clears the
same roll-forward for valuations from 2 through 10, including common
factors of the basis and valuation and the integral zero-residue control. -/
theorem twoClassBasis_public_fractionalGrid (size : Fin 9) (residue : Fin 10) :
    twoClassBasisCertificate size.val residue.val := by
  let index : Fin 90 := ⟨size.val*10+residue.val, by omega⟩
  have quotient : index.val/10 = size.val := by dsimp [index]; omega
  have remainder : index.val%10 = residue.val := by dsimp [index]; omega
  simpa only [quotient,remainder] using twoClassBasis_public_encoded index

section

private def documentedSimpleIssue (basis : Nat) (elect : Bool) : Exchange := {
  date := 20250630
  parties := [{
    id := 0
    lots := [⟨0,.operating 0,100,basis,true,20200101⟩]
    stockValue := 100
    reduceStock := elect}]
  holdings := [⟨0,0,80,1⟩,⟨1,0,20,1⟩]}

private def ordinaryPureStockAmounts (basis : Nat) (elect : Bool) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let result ← (assessExact (documentedSimpleIssue basis elect)).toOption
  let .qualified [posting] := result.result | none
  let gain ← posting.exchangeGain
  let [lot] := posting.lots | none
  return (result.denominator,gain.total,lot.recognized,lot.corporateBasis,posting.aggregateStockBasis)

attribute [local cbv_eval] Nat.zero_sub Nat.sub_zero Nat.add_zero Nat.zero_add
attribute [local cbv_eval] Nat.mul_zero Nat.zero_mul
attribute [local cbv_opaque] Nat.sub
private theorem zeroBoot (basis : Nat) : bootGain 100 basis 0 = 0 := by simp [bootGain]
attribute [local cbv_eval] zeroBoot

private theorem allocateSelf (a : Nat) : allocateAmount a a a = .ok a := by
  cases a with
  | zero => rfl
  | succ a => exact (allocateAmount_iff _ _ _ _ (Nat.zero_lt_succ a)).2 rfl

private theorem allocateAllHundred (a : Nat) : allocateAmount a 100 100 = .ok a :=
  (allocateAmount_iff _ _ _ _ (by decide)).2 rfl

attribute [local cbv_opaque] Nat.beq allocateAmount
attribute [local cbv_eval] allocateSelf allocateAllHundred

set_option maxRecDepth 1024 in
set_option maxHeartbeats 2500000 in
/-- In a documented domestic pure stock issue of $100 at exactly 80%
control, `assessExact` needs no monetary refinement for any adjusted basis.
The posting recognizes zero gain and applies the loss-duplication reduction
to corporate basis by default or to shareholder stock basis with an election. -/
theorem ordinaryPureStock_public_symbolicBasis (basis : Nat) (elect : Bool) :
    ordinaryPureStockAmounts basis elect =
      some (1, 0, 0, if elect then basis else min basis 100,
        if elect then min basis 100 else basis) := by
  by_cases h : basis ≤ 100
  · cases elect <;> unfold ordinaryPureStockAmounts <;> cbv <;>
      simp [Nat.sub_eq_zero_of_le h] <;> cbv <;> simp [h]
  · have loss : 0 < basis - 100 := by omega
    cases elect <;> unfold ordinaryPureStockAmounts <;> cbv <;>
      simp [Nat.ne_of_gt loss, loss] <;> cbv <;>
      simp [h, Nat.sub_sub_self (by omega : 100 ≤ basis)]

end

/-- §368(c) on a table of outstanding shares with established voting rights.
The predicate quantifies every represented nonvoting class independently. -/
def StatutoryControl (owners : List Nat) (table : List Holding) : Prop :=
  let group := table.filter fun h => owners.contains h.owner
  let votes (rows : List Holding) := (rows.map fun h => h.shares * h.votesPerShare).sum
  let shares (c : Nat) (rows : List Holding) :=
    ((rows.filter fun h => h.stockClass == c).map (·.shares)).sum
  votes table > 0 ∧ 4 * votes table ≤ 5 * votes group ∧
    ∀ h ∈ table, h.votesPerShare = 0 → 4 * shares h.stockClass table ≤ 5 * shares h.stockClass group

theorem controls_iff_statutory (owners : List Nat) (table : List Holding) :
    controls owners table = true ↔ StatutoryControl owners table := by
  simp [controls, StatutoryControl]
  grind

def Holding.totalVotes (rows : List Holding) : Nat :=
  (rows.map fun h => h.shares * h.votesPerShare).sum

def Holding.sharesInClass (cls : Nat) (rows : List Holding) : Nat :=
  ((rows.filter fun h => h.stockClass == cls).map (·.shares)).sum

/-- If the total vote and every outstanding nonvoting class are the same,
control passes from a lower bound on the contributors' holdings to any
register with at least that many contributor votes and nonvoting shares.
The registers may use different owner identities for their aggregate rows. -/
theorem controls_of_class_bounds (lowerOwners owners : List Nat) (lower actual : List Holding)
    (sameVotes : Holding.totalVotes lower = Holding.totalVotes actual)
    (groupVotes : Holding.totalVotes (lower.filter fun h => lowerOwners.contains h.owner) ≤
      Holding.totalVotes (actual.filter fun h => owners.contains h.owner))
    (byClass : ∀ a ∈ actual, a.votesPerShare = 0 →
      (∃ h ∈ lower, h.votesPerShare = 0 ∧ h.stockClass = a.stockClass) ∧
      Holding.sharesInClass a.stockClass lower = Holding.sharesInClass a.stockClass actual ∧
      Holding.sharesInClass a.stockClass (lower.filter fun h => lowerOwners.contains h.owner) ≤
        Holding.sharesInClass a.stockClass (actual.filter fun h => owners.contains h.owner))
    (held : controls lowerOwners lower = true) : controls owners actual = true := by
  rw [controls_iff_statutory] at held ⊢
  simp only [StatutoryControl] at held ⊢
  obtain ⟨positive, voteBound, classBound⟩ := held
  unfold Holding.totalVotes at sameVotes groupVotes
  refine ⟨by omega, by omega, ?_⟩
  intro a ha hv
  obtain ⟨⟨h, existing, noVote, sameClass⟩, sameTotal, atLeast⟩ := byClass a ha hv
  have bound := classBound h existing noVote
  rw [sameClass] at bound
  unfold Holding.sharesInClass at sameTotal atLeast
  omega

/-- Adding a voting issue to an outsider can change control only through
the voting threshold. Every existing nonvoting class keeps its own test. -/
theorem controls_after_outsider_issue (owners : List Nat) (before : List Holding) (issue : Holding)
    (outside : issue.owner ∉ owners) (voting : issue.votesPerShare ≠ 0)
    (classRights : ∀ h ∈ before, h.votesPerShare = 0 → h.stockClass ≠ issue.stockClass)
    (outstanding : 0 < (before.map fun h => h.shares * h.votesPerShare).sum) :
    controls owners (issue :: before) = true ↔ controls owners before = true ∧
      4 * (issue.shares * issue.votesPerShare + (before.map fun h => h.shares * h.votesPerShare).sum) ≤
        5 * ((before.filter fun h => owners.contains h.owner).map fun h => h.shares * h.votesPerShare).sum := by
  simp only [controls_iff_statutory, StatutoryControl, List.map_cons, List.sum_cons,
    List.filter_cons, List.contains_eq_mem, outside, decide_false, Bool.false_eq_true, ite_false,
    List.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨_, threshold, _, classes⟩
    refine ⟨⟨outstanding, by omega, ?_⟩, threshold⟩
    intro h mem hv
    simpa [Ne.symm (classRights h mem hv)] using classes h mem hv
  · rintro ⟨⟨_, _, classes⟩, threshold⟩
    refine ⟨by omega, threshold, ?_, ?_⟩
    · simp [voting]
    · intro h mem hv
      simpa [Ne.symm (classRights h mem hv)] using classes h mem hv

/-- A settled sale of voting shares to an outsider changes only the voting
test. It removes exactly the sold votes from the property's contributors
while leaving each nonvoting class and the total outstanding votes intact. -/
theorem controls_after_binding_voting_sale (owners : List Nat) (rest : List Holding)
    (seller buyer cls kept sold weight : Nat) (inside : seller ∈ owners)
    (outside : buyer ∉ owners) (voting : weight ≠ 0)
    (classRights : ∀ h ∈ rest, h.votesPerShare = 0 → h.stockClass ≠ cls) :
    let before := (⟨seller,cls,kept + sold,weight⟩ : Holding) :: rest
    let after := (⟨seller,cls,kept,weight⟩ : Holding) :: ⟨buyer,cls,sold,weight⟩ :: rest
    controls owners after = true ↔ controls owners before = true ∧
      4 * Holding.totalVotes before ≤ 5 * (kept * weight +
        Holding.totalVotes (rest.filter fun h => owners.contains h.owner)) := by
  simp only [controls_iff_statutory, StatutoryControl, Holding.totalVotes, List.map_cons, List.sum_cons,
    List.filter_cons, List.contains_eq_mem, inside, outside, decide_true, decide_false, ite_true,
    ite_false, Bool.false_eq_true, List.mem_cons, forall_eq_or_imp, Nat.add_mul]
  constructor
  · rintro ⟨pos,threshold,_,_,classes⟩
    refine ⟨⟨by omega, by omega, by simp [voting], ?_⟩, by omega⟩
    intro h mem hv
    simpa [Ne.symm (classRights h mem hv)] using classes h mem hv
  · rintro ⟨⟨pos,_,_,classes⟩, threshold⟩
    refine ⟨by omega, by omega, by simp [voting], by simp [voting], ?_⟩
    intro h mem hv
    simpa [Ne.symm (classRights h mem hv)] using classes h mem hv

/-- Control of the retained court exchange with two property contributors,
a creditor receiving shares, and a later issue to an outsider. Both founders
hold voting and nonvoting stock. The two tests apply to each register
separately, including equality at the statutory boundary. -/
theorem court_retained_control_iff (debtor founder creditor outsider later : Nat)
    (debtorNV founderNV creditorNV outsiderNV : Nat)
    (issued : 0 < debtor + founder) :
    controls [0,1]
      [⟨0,0,debtor,1⟩, ⟨1,0,founder,1⟩, ⟨2,0,creditor,1⟩, ⟨3,0,outsider+later,1⟩,
       ⟨0,1,debtorNV,0⟩, ⟨1,1,founderNV,0⟩, ⟨2,1,creditorNV,0⟩, ⟨3,1,outsiderNV,0⟩] = true ↔
      4 * (creditor + outsider + later) ≤ debtor + founder ∧
      4 * (creditorNV + outsiderNV) ≤ debtorNV + founderNV := by
  rw [controls_iff_statutory]
  simp [StatutoryControl, List.filter, List.contains, List.elem]
  omega

/-- Two contributors receive new shares. The second sells identified old
shares to a noncontributor in a binding sale. Transferring an old share
preserves the outstanding class total and removes one share from the group.
The two statutory tests cover both a voting and a nonvoting class. -/
theorem binding_old_sale_control_iff
    (a bNew bOld outside sold aNV bNewNV bOldNV outsideNV soldNV : Nat)
    (available : sold ≤ bOld) (availableNV : soldNV ≤ bOldNV)
    (votingIssue : 0 < a + bNew) :
    controls [0,1]
      [⟨0,0,a,1⟩, ⟨1,0,bNew + (bOld-sold),1⟩, ⟨2,0,outside,1⟩, ⟨3,0,sold,1⟩,
       ⟨0,1,aNV,0⟩, ⟨1,1,bNewNV + (bOldNV-soldNV),0⟩, ⟨2,1,outsideNV,0⟩, ⟨3,1,soldNV,0⟩] = true ↔
      4*outside + 5*sold ≤ a+bNew+bOld ∧
      4*outsideNV + 5*soldNV ≤ aNV+bNewNV+bOldNV := by
  have h := court_retained_control_iff a (bNew + (bOld-sold)) outside sold 0
    aNV (bNewNV + (bOldNV-soldNV)) outsideNV soldNV (by omega)
  simpa only [Nat.add_zero] using h.trans (by omega)

/-- For a same-class joint issuance in the $40/$10 acquisition, cash buys a
quarter of A's share count. The entire group consists of A and B.  The voting
threshold is characterized for every distribution of the 100 physical shares. -/
theorem joint_common_control_iff (actual retained : Nat) (available : actual + retained ≤ 100) :
    controls [0,1] [⟨0,0,4*actual,1⟩, ⟨1,0,4*retained + actual,1⟩,
      ⟨2,0,4*(100-actual-retained),1⟩] = true ↔ 1600 ≤ 21*actual + 20*retained := by
  rw [controls_iff_statutory]
  simp [StatutoryControl, List.filter, List.contains, List.elem]
  omega

private theorem group_sublist {a b : List Nat} (incl : ∀ i ∈ a, i ∈ b) (table : List Holding) :
    (table.filter (fun h => a.contains h.owner)).Sublist (table.filter (fun h => b.contains h.owner)) := by
  induction table with
  | nil => exact .slnil
  | cons h rest ih =>
    by_cases ha : h.owner ∈ a
    · simpa [ha, incl _ ha] using ih.cons_cons h
    · by_cases hb : h.owner ∈ b
      · simpa [ha, hb] using ih.cons h
      · simpa [ha, hb] using ih

private theorem sum_sublist {a b : List Nat} (sub : a.Sublist b) : a.sum ≤ b.sum := by
  induction sub <;> simp_all <;> omega

/-- Once any contributor set has control, admitting additional owners preserves
both the voting-power threshold and every nonvoting class threshold. -/
theorem controls_monotone {a b : List Nat} (incl : ∀ i ∈ a, i ∈ b) (table : List Holding)
    (held : controls a table = true) : controls b table = true := by
  rw [controls_iff_statutory] at held ⊢
  obtain ⟨pos, votes, classes⟩ := held
  have sub := group_sublist incl table
  exact ⟨pos, Nat.le_trans votes (Nat.mul_le_mul_left 5
    (sum_sublist (sub.map (fun h => h.shares * h.votesPerShare)))), fun h mem nv =>
      Nat.le_trans (classes h mem nv) (Nat.mul_le_mul_left 5
        (sum_sublist ((sub.filter (fun row => row.stockClass == h.stockClass)).map Holding.shares)))⟩

theorem controls_between {a m b : List Nat} (am : ∀ i ∈ a, i ∈ m) (mb : ∀ i ∈ m, i ∈ b)
    (table : List Holding) (stable : controls a table = controls b table) :
    controls m table = controls a table := by
  cases low : controls a table with
  | true => exact controls_monotone am table low
  | false =>
    cases mid : controls m table with
    | false => rfl
    | true => have := controls_monotone mb table mid; simp_all

/-- Reordering the physical register preserves both voting power and the
separate share test for each nonvoting class. -/
theorem controls_register_order (owners : List Nat) {a b : List Holding} (h : a.Perm b) :
    controls owners a = controls owners b := by
  rw [Bool.eq_iff_iff,controls_iff_statutory,controls_iff_statutory]
  have group := h.filter (fun r => owners.contains r.owner)
  have votes := fun {x y : List Holding} (p : x.Perm y) => (p.map (fun r => r.shares*r.votesPerShare)).sum_nat
  have shares := fun {x y : List Holding} (p : x.Perm y) (c : Nat) =>
    ((p.filter (fun r => r.stockClass == c)).map Holding.shares).sum_nat
  simp only [StatutoryControl, votes h, votes group, shares h, shares group, h.mem_iff]

private theorem jointControl_not_excluded (ordinary special : List Holding) (fixed : List Nat)
    {lo mid hi : List Nat} (lower : lo ⊆ mid) (upper : mid ⊆ hi) :
    jointControlExcluded (jointControlOutcome ordinary special fixed lo)
      (jointControlOutcome ordinary special fixed hi) (jointControlOutcome ordinary special fixed mid) = false := by
  have mono {a b : List Nat} (inc : a ⊆ b) (t : List Holding) :
      controls (a ++ fixed) t = true → controls (b ++ fixed) t = true :=
    controls_monotone (fun _ h => (List.mem_append.mp h).elim
      (fun x => List.mem_append_left _ (inc x)) (List.mem_append_right _)) t
  have h₁ := mono lower ordinary
  have h₂ := mono upper ordinary
  have h₃ := mono lower special
  have h₄ := mono upper special
  simp only [jointControlExcluded,jointControlOutcome]
  grind

/-- Every returned list extends the already chosen owners, uses only admissible
owners and produces the requested pair of statutory control determinations. -/
theorem jointControlWitness_sound (ordinary special : List Holding) (flags : Bool × Bool)
    (fixed remaining chosen result : List Nat)
    (h : jointControlWitness ordinary special flags fixed remaining chosen = some result) :
    chosen ⊆ result ∧ result ⊆ remaining ++ chosen ∧ jointControlOutcome ordinary special fixed result = flags := by
  induction remaining generalizing chosen result with
  | nil =>
    rw [jointControlWitness] at h
    simp only [List.nil_append] at h ⊢
    split at h
    · grind
    · grind
  | cons owner rest ih =>
    rw [jointControlWitness] at h
    split at h
    · grind
    split at h
    · grind
    split at h
    · contradiction
    cases hl : jointControlWitness ordinary special flags fixed rest chosen with
    | some w =>
      simp [hl] at h
      subst result
      obtain ⟨a,b,c⟩ := ih chosen w hl
      exact ⟨a,by grind,c⟩
    | none =>
      simp [hl] at h
      obtain ⟨a,b,c⟩ := ih (owner :: chosen) result h
      refine ⟨by grind,?_,c⟩
      intro i hi
      have := b hi
      simpa [List.mem_append,or_assoc,or_left_comm,or_comm] using this

/-- Any admissible completion gives a control pair on the published list.
In particular the search cannot discard an intermediate membership that
qualifies the distributor alone, or the other transferors alone. -/
theorem jointControlWitness_complete (ordinary special : List Holding) (fixed remaining chosen completed : List Nat)
    (lower : chosen ⊆ completed) (upper : completed ⊆ remaining ++ chosen) :
    (jointControlWitness ordinary special (jointControlOutcome ordinary special fixed completed)
      fixed remaining chosen).isSome = true := by
  induction remaining generalizing chosen with
  | nil =>
    simp only [List.nil_append] at upper
    have equal (t : List Holding) : controls (chosen ++ fixed) t = controls (completed ++ fixed) t := by
      apply (controls_between _ _ t rfl).symm
      · intro i h; exact (List.mem_append.mp h).elim (fun h => List.mem_append_left _ (lower h)) (List.mem_append_right _)
      · intro i h; exact (List.mem_append.mp h).elim (fun h => List.mem_append_left _ (upper h)) (List.mem_append_right _)
    rw [jointControlWitness]
    simp [jointControlOutcome,equal]
  | cons owner rest ih =>
    have possible := jointControl_not_excluded ordinary special fixed lower upper
    rw [jointControlWitness]
    split
    · rfl
    split
    · rfl
    have orSome {α : Type} (left right : Option α) :
        (left.orElse (fun _ => right)).isSome = (left.isSome || right.isSome) := by cases left <;> rfl
    simp only [possible,Bool.false_eq_true,ite_false,orSome]
    by_cases hm : owner ∈ completed
    · have l : owner :: chosen ⊆ completed := by grind
      have u : completed ⊆ rest ++ owner :: chosen := by
        intro i hi; have := upper hi
        simpa [List.mem_append,or_assoc,or_left_comm,or_comm] using this
      simp [ih _ l u]
    · have u : completed ⊆ rest ++ chosen := by grind
      simp [ih _ lower u]

/-- Assuming issue-date economic findings, the four triggers and exceptions of
§351(g)(2) are an independently stated disjunction over individual rights. -/
def NonqualifyingTerms (limited noGrowth indexed traded : Bool) (rs : List RedemptionRight) : Prop :=
  limited = true ∧ noGrowth = true ∧ (indexed = true ∨ ∃ r ∈ rs,
    (r.holderPutOrMandatory = true ∨ r.probableIssuerCall = true) ∧
    r.withinTwentyYears = true ∧ r.remoteContingency = false ∧
    (r.deathDisabilityOnly = false ∨ traded = true) ∧ r.serviceSeparationException = false)

theorem nonqualified_iff_terms (limited noGrowth indexed traded : Bool) (rs : List RedemptionRight) :
    nonqualifiedPreferred limited noGrowth indexed traded rs = true ↔
      NonqualifyingTerms limited noGrowth indexed traded rs := by
  simp [nonqualifiedPreferred, NonqualifyingTerms]
  grind

private theorem carriedService_mono (h : ServiceStockExchange) {a b : Bool}
    (hab : a = true → b = true) :
    h.carriesCompensation a = true → h.carriesCompensation b = true := by
  cases he : h.statusAtEffectiveDate <;> cases a <;> cases b <;>
    simp_all [ServiceStockExchange.carriesCompensation]

private theorem separationException_mono (r : DatedPreferredRight) (d : Nat)
    {a b : Bool} (hab : a = true → b = true) :
    (r.classify d a).serviceSeparationException = true →
    (r.classify d b).serviceSeparationException = true := by
  cases he : r.replacement with
  | none => simp [DatedPreferredRight.classify, he]
  | some h =>
    have hi := carriedService_mono h hab
    simp [DatedPreferredRight.classify, he]
    grind

private theorem preferredHistory_antitone (i : PreferredIssue) (d : Nat) (t : Bool)
    (a b : DatedPreferredRight → Bool) (hab : ∀ r, a r = true → b r = true) :
    i.nonqualifiedAt d t b = true → i.nonqualifiedAt d t a = true := by
  simp [PreferredIssue.nonqualifiedAt, nonqualifiedPreferred, List.any_map, Function.comp_def]
  intro ht hl hg trigger
  refine ⟨ht,⟨hl,hg⟩,?_⟩
  rcases trigger with indexed | legacy | ⟨r, hr, h⟩
  · exact Or.inl indexed
  · exact Or.inr (Or.inl legacy)
  · refine Or.inr (Or.inr ⟨r,hr,?_⟩)
    have hservice := separationException_mono r d (hab r)
    simp only [DatedPreferredRight.classify] at hservice h ⊢
    grind

/-- The two completions used in the public evaluator agree exactly when every
assignment of the missing historical status to the represented rights agrees. -/
theorem preferredHistory_complete (i : PreferredIssue) (d : Nat) (t : Bool) :
    i.nonqualifiedAt d t (fun _ => false) = i.nonqualifiedAt d t (fun _ => true) ↔
    ∀ history, i.nonqualifiedAt d t history = i.nonqualifiedAt d t (fun _ => false) := by
  constructor
  · intro same h
    have lo := preferredHistory_antitone i d t (fun _ => false) h (by simp)
    have hi := preferredHistory_antitone i d t h (fun _ => true) (by simp)
    rw [← same] at hi
    cases he : i.nonqualifiedAt d t h <;> cases h0 : i.nonqualifiedAt d t (fun _ => false) <;> simp_all
  · intro h
    exact (h (fun _ => true)).symm

/-- §1015(a) and Reg. §1.1015-1(a). A sale of gifted shares can yield a gain,
a loss or zero between the two bases. The independent formula sums the taxable
spread on either side of the interval and works for every lawful pair of bases. -/
theorem founderStockRealization_eq (price gainBasis lossBasis : Nat) (h : lossBasis ≤ gainBasis) :
    founderStockRealization price gainBasis lossBasis =
      max 0 ((price : Int) - gainBasis) + min 0 ((price : Int) - lossBasis) := by
  unfold founderStockRealization
  split <;> (try split) <;> omega

/-- For §304(b)(3) the nonstock consideration subject to redemption treatment
and the statutory exceptions partition the transferred value. This specification
also fixes the route and the treatment of each type of exception individually. -/
theorem priority304_iff (route : AcquisitionRoute) (property debt eligible bank : Nat)
    (hd : eligible ≤ debt) (hp : bank ≤ property) (p : Priority304) :
    p = priority304 route property debt eligible bank ↔
      p.route = route ∧ p.acquisitionDebtOutside304 = eligible ∧
      p.bankSecuritiesOutside304 = bank ∧
      p.redemptionProperty + eligible + bank = property + debt := by
  cases p
  simp [priority304]
  intro _
  omega

/-- Direct control under §304(c)(1), on the attributed votes and value of
the particular corporation. Integer comparisons include the half-way point. -/
def controlsHalf304 (stake : Control304) : Prop :=
  stake.votes.outstanding ≤ 2*stake.votes.owned ∨ stake.value.outstanding ≤ 2*stake.value.owned

/-- For the selling owners’ direct ownership table all three routes are characterized
by the legal thresholds. Subsidiary priority holds even if the sellers also
control both corporations. -/
theorem direct_acquisition_route_iff (a : RelatedAcquisition)
    (direct : (a.indirectOwnership.getD []).isEmpty = true) :
    (a.sellerRoute = .subsidiary ↔ controlsHalf304 a.issuerInAcquirer) ∧
    (a.sellerRoute = .brotherSister ↔ ¬ controlsHalf304 a.issuerInAcquirer ∧
      controlsHalf304 a.sellersInIssuer ∧ controlsHalf304 a.sellersInAcquirer) ∧
    (a.sellerRoute = .ordinary ↔ ¬ controlsHalf304 a.issuerInAcquirer ∧
      ¬ (controlsHalf304 a.sellersInIssuer ∧ controlsHalf304 a.sellersInAcquirer)) := by
  have law (c : Control304) : c.controls = true ↔ controlsHalf304 c := by
    simp [Control304.controls, controlsHalf304]
  simp [RelatedAcquisition.sellerRoute, direct, acquisitionRoute, law]
  split <;> (try split) <;> simp_all

/-- For closings on different dates, the marked sequence that agrees with
the dates places exactly the earlier purchased parcels in the issue-time pool. -/
theorem parcelsAtIssue_iff_earlier (s : StockSaleSeries304) (parcels : List (Nat × α))
    (r : Nat × α) (purchase issue : Nat) (differentDays : purchase ≠ issue)
    (chronology : if s.sellsAfterIssue r.1 then issue ≤ purchase else purchase ≤ issue) :
    r ∈ s.parcelsAtIssue parcels ↔ r ∈ parcels ∧ purchase < issue := by
  rw [s.mem_parcelsAtIssue]
  cases h : s.sellsAfterIssue r.1 <;> simp [h] at chronology ⊢ <;> omega

/-- In a direct, equal-vote, equal-value class, a seller who controls the
issuer and keeps the same buyer shares loses §304(a)(1) precisely when the
additional issue makes those retained shares less than half the outstanding
shares. This characterizes every issue size including the equality boundary. -/
theorem ordinary_after_independent_issue_iff (a : RelatedAcquisition)
    (seller opening issued : Nat) (direct : (a.indirectOwnership.getD []).isEmpty = true)
    (noSubsidiary : ¬ controlsHalf304 a.issuerInAcquirer) (controlsIssuer : controlsHalf304 a.sellersInIssuer)
    (votes : a.sellersInAcquirer.votes = ⟨seller, opening + issued⟩)
    (value : a.sellersInAcquirer.value = ⟨seller, opening + issued⟩) :
    a.sellerRoute = .ordinary ↔ 2 * seller < opening + issued := by
  rw [(direct_acquisition_route_iff a direct).2.2]
  simp only [noSubsidiary, controlsIssuer, true_and]
  simp [controlsHalf304, votes, value]

/-- Legal membership and both independent vote-or-value thresholds for §304(c)(2)(B). -/
def proprietaryControl304 (a : RelatedAcquisition) : Prop :=
  ∃ group, a.proprietaryGroup = some group ∧ a.owner ∈ group.proprietaryOwners ∧
    controlsHalf304 (blockControl304 group.issuerBefore group.proprietaryOwners) ∧
    controlsHalf304 (blockControl304 group.acquirerAfter group.proprietaryOwners)

theorem proprietaryControl304_matches (a : RelatedAcquisition) :
    a.proprietaryGroup.any (·.controlsFor a.owner) = true ↔ proprietaryControl304 a := by
  cases h : a.proprietaryGroup <;>
    simp [proprietaryControl304,h,ProprietaryGroup304.controlsFor,controlsHalf304,Control304.controls, and_assoc]

theorem direct_proprietary_priority_iff (a : RelatedAcquisition)
    (direct : (a.indirectOwnership.getD []).isEmpty = true) :
    let parent := controlsHalf304 a.issuerInAcquirer
    let owners := (controlsHalf304 a.sellersInIssuer ∧ controlsHalf304 a.sellersInAcquirer) ∨
      proprietaryControl304 a
    (a.route = .subsidiary ↔ parent) ∧
    (a.route = .brotherSister ↔ ¬parent ∧ owners) ∧
    (a.route = .ordinary ↔ ¬parent ∧ ¬owners) := by
  have base := direct_acquisition_route_iff a direct
  have route := proprietary_group_priority_iff a
  have group := proprietaryControl304_matches a
  dsimp only
  cases h : a.proprietaryGroup.any (·.controlsFor a.owner) <;> simp_all <;> grind

/-- A control path uses at most the stated number of §304(c)(1) links.
Each link can meet the threshold independently by votes or by value. -/
def ControlPath304 (edges : List OwnershipLink304) (target : Nat) : Nat → Nat → Prop
  | 0, owner => owner = target
  | n+1, owner => owner = target ∨ ∃ e ∈ edges,
      e.holder = owner ∧ e.stake.controls = true ∧ ControlPath304 edges target n e.corporation

private theorem controlPath304_mono (edges : List OwnershipLink304) (target : Nat) (n : Nat) :
    ∀ owner, ControlPath304 edges target n owner → ControlPath304 edges target (n+1) owner := by
  induction n with
  | zero => intro owner h; exact Or.inl h
  | succ n ih =>
    intro owner h
    rcases h with h | ⟨e, he, src, ctrl, rest⟩
    · exact Or.inl h
    · exact Or.inr ⟨e,he,src,ctrl,ih _ rest⟩

private theorem controlPath304_closed (edges : List OwnershipLink304) (target : Nat) (frontier : List Nat)
    (closed : ∀ e ∈ edges, e.holder ∈ frontier → e.stake.controls = true → e.corporation ∈ frontier)
    (n : Nat) : ∀ o ∈ frontier, ControlPath304 edges target n o → target ∈ frontier := by
  induction n with
  | zero => intro o ho h; change o = target at h; simpa [← h] using ho
  | succ n ih =>
    intro o ho h
    rcases h with h | ⟨e, he, src, ctrl, rest⟩
    · simpa [← h] using ho
    · exact ih _ (closed e he (src ▸ ho) ctrl) rest

/-- The evaluator's frontier search succeeds exactly for a path in the
measured control graph of length at most its fuel. This includes cyclic graphs. -/
theorem reachesCorporation_iff_path304 (edges : List OwnershipLink304) (target : Nat)
    (frontier : List Nat) (n : Nat) :
    reachesCorporation edges target frontier n = true ↔
      ∃ o ∈ frontier, ControlPath304 edges target n o := by
  induction n generalizing frontier with
  | zero => simp [reachesCorporation, ControlPath304]
  | succ n ih =>
    let fresh := edges.filterMap fun e =>
      if frontier.contains e.holder && e.stake.controls && !frontier.contains e.corporation
      then some e.corporation else none
    have mem_fresh (c : Nat) : c ∈ fresh ↔
        ∃ e ∈ edges, e.holder ∈ frontier ∧ e.stake.controls = true ∧
          e.corporation ∉ frontier ∧ e.corporation = c := by
      simp only [fresh,List.mem_filterMap]
      constructor
      · rintro ⟨e, he, h⟩
        split at h
        next test => exact ⟨e,he,by simp_all,by simp_all,by simp_all,by simpa using h⟩
        next => contradiction
      · rintro ⟨e,he,ho,hc,hn,rfl⟩
        exact ⟨e,he,by simp [ho,hc,hn]⟩
    by_cases done_ : target ∈ frontier
    · simp [reachesCorporation,done_]
      exact ⟨target,done_,Or.inl rfl⟩
    change (if frontier.contains target then true else
      !fresh.isEmpty && reachesCorporation edges target (frontier ++ fresh.eraseDups) n) = true ↔ _
    simp only [List.contains_iff_mem,done_, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, ih, List.mem_append, List.mem_eraseDups]
    constructor
    · rintro ⟨_,o, ho | ho, path⟩
      · exact ⟨o,ho,controlPath304_mono edges target n o path⟩
      · obtain ⟨e,he,src,ctrl,_,rfl⟩ := (mem_fresh o).mp ho
        exact ⟨e.holder,src,Or.inr ⟨e,he,rfl,ctrl,path⟩⟩
    · rintro ⟨o,ho,path⟩
      have progress : fresh ≠ [] := by
        intro empty
        have closed (e) (he : e ∈ edges) (src : e.holder ∈ frontier) (ctrl : e.stake.controls = true) :
            e.corporation ∈ frontier := by
          apply Classical.byContradiction
          intro missing
          have h := (mem_fresh e.corporation).mpr ⟨e,he,src,ctrl,missing,rfl⟩
          simp [empty] at h
        exact done_ (controlPath304_closed edges target frontier closed (n+1) o ho path)
      refine ⟨progress,?_⟩
      rcases path with eq | ⟨e,he,src,ctrl,rest⟩
      · exact False.elim (done_ (eq ▸ ho))
      · refine ⟨e.corporation,?_,rest⟩
        by_cases prior : e.corporation ∈ frontier
        · exact Or.inl prior
        · exact Or.inr ((mem_fresh _).mpr ⟨e,he,src ▸ ho,ctrl,prior,rfl⟩)

private def missingControlTargets304 (edges : List OwnershipLink304) (frontier : List Nat) :=
  edges.countP fun e => !frontier.contains e.corporation

private theorem missingTargets304_decrease (edges : List OwnershipLink304) (frontier next : List Nat)
    (included : ∀ o ∈ frontier, o ∈ next) (e : OwnershipLink304) (he : e ∈ edges)
    (old : e.corporation ∉ frontier) (found : e.corporation ∈ next) :
    missingControlTargets304 edges next < missingControlTargets304 edges frontier := by
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp he
  have le (xs : List OwnershipLink304) : missingControlTargets304 xs next ≤ missingControlTargets304 xs frontier := by
    apply List.countP_mono_left
    intro link _ h
    simpa using (mt (included link.corporation) (by simpa using h))
  have h₁ := le before
  have h₂ := le after
  simp only [missingControlTargets304] at *
  simp [List.countP_append,old,found] at h₁ h₂ ⊢
  omega

/-- If a path exists, each unsuccessful search round adds a previously
unreached edge destination. Counting edges therefore suffices even for paths
with repeated vertices and for graphs with duplicate or disjoint edges. -/
private theorem controlSearch304_complete (edges : List OwnershipLink304) (target : Nat)
    (frontier : List Nat) (fuel : Nat) (enough : missingControlTargets304 edges frontier ≤ fuel)
    (reachable : ∃ o ∈ frontier, ∃ n, ControlPath304 edges target n o) :
    reachesCorporation edges target frontier fuel = true := by
  induction fuel generalizing frontier with
  | zero =>
    have closed (e) (he : e ∈ edges) (_ : e.holder ∈ frontier) (_ : e.stake.controls = true) :
        e.corporation ∈ frontier := by
      apply Classical.byContradiction
      intro missing
      have pos : 0 < missingControlTargets304 edges frontier :=
        List.countP_pos_iff.mpr ⟨e,he,by simpa using missing⟩
      omega
    obtain ⟨o,ho,n,path⟩ := reachable
    simpa [reachesCorporation] using controlPath304_closed edges target frontier closed n o ho path
  | succ fuel ih =>
    by_cases hit : target ∈ frontier
    · simp [reachesCorporation,hit]
    obtain ⟨o,ho,n,path⟩ := reachable
    have existsExit : ∃ e ∈ edges, e.holder ∈ frontier ∧ e.stake.controls = true ∧ e.corporation ∉ frontier := by
      apply Classical.byContradiction
      intro noExit
      apply hit
      apply controlPath304_closed edges target frontier _ n o ho path
      intro e he src ctrl
      exact Classical.byContradiction (fun missing => noExit ⟨e,he,src,ctrl,missing⟩)
    obtain ⟨e,he,src,ctrl,missing⟩ := existsExit
    let fresh := edges.filterMap fun link =>
      if frontier.contains link.holder && link.stake.controls && !frontier.contains link.corporation
      then some link.corporation else none
    have discovered : e.corporation ∈ fresh :=
      List.mem_filterMap.mpr ⟨e,he,by simp [src,ctrl,missing]⟩
    have progress : fresh ≠ [] := by intro empty; simp [empty] at discovered
    let next := frontier ++ fresh.eraseDups
    have incl (x) (hx : x ∈ frontier) : x ∈ next := List.mem_append_left _ hx
    have dec := missingTargets304_decrease edges frontier next incl e he missing (by simp [next,discovered])
    have recurse := ih next (by omega) ⟨o,incl _ ho,n,path⟩
    change (if frontier.contains target then true else !fresh.isEmpty && reachesCorporation edges target next fuel) = true
    simp [hit,progress,recurse]

/-- The executable's actual search limit finds every finite control path,
regardless of length, and every successful result has a path witness. -/
theorem controlSearch304_iff (edges : List OwnershipLink304) (target start : Nat) :
    reachesCorporation edges target [start] edges.length = true ↔
      ∃ n, ControlPath304 edges target n start := by
  constructor
  · intro result
    obtain ⟨o,ho,path⟩ := (reachesCorporation_iff_path304 _ _ _ _).mp result
    obtain rfl : o = start := by simpa using ho
    exact ⟨_,path⟩
  · intro path
    exact controlSearch304_complete edges target [start] edges.length List.countP_le_length
      ⟨start,by simp,path⟩

/-- For the selling owners’ indirect ownership, classify the purchase by existence of paths in
the supplied attributed ownership graph. The subsidiary route always wins. -/
theorem indirect304_priority_iff (a : RelatedAcquisition)
    (indirect : (a.indirectOwnership.getD []).isEmpty = false) :
    let graph := [⟨a.owner,a.issuer,a.sellersInIssuer⟩, ⟨a.owner,a.acquirer,a.sellersInAcquirer⟩,
      ⟨a.issuer,a.acquirer,a.issuerInAcquirer⟩] ++ a.indirectOwnership.getD []
    let path (src dst : Nat) := ∃ n, ControlPath304 graph dst n src
    (a.sellerRoute = .subsidiary ↔ path a.issuer a.acquirer) ∧
    (a.sellerRoute = .brotherSister ↔ ¬path a.issuer a.acquirer ∧ path a.owner a.issuer ∧ path a.owner a.acquirer) ∧
    (a.sellerRoute = .ordinary ↔ ¬path a.issuer a.acquirer ∧ ¬(path a.owner a.issuer ∧ path a.owner a.acquirer)) := by
  intro graph path
  cases first : a.issuerInAcquirer.controls
  · have direct : (acquisitionRoute a.issuerInAcquirer a.sellersInIssuer a.sellersInAcquirer ==
          AcquisitionRoute.subsidiary) = false := by
      simp only [acquisitionRoute,first,Bool.false_eq_true,↓reduceIte]
      split <;> rfl
    have classify : a.sellerRoute = (if reachesCorporation graph a.acquirer [a.issuer] graph.length then .subsidiary
        else if reachesCorporation graph a.issuer [a.owner] graph.length &&
            reachesCorporation graph a.acquirer [a.owner] graph.length then .brotherSister else .ordinary) := by
      simp only [RelatedAcquisition.sellerRoute,direct,indirect,Bool.or_self,Bool.false_eq_true,↓reduceIte]
      rfl
    have spec (src dst) : reachesCorporation graph dst [src] graph.length = true ↔ path src dst :=
      controlSearch304_iff _ _ _
    rw [classify,← spec,← spec,← spec]
    cases reachesCorporation graph a.acquirer [a.issuer] graph.length <;>
      cases reachesCorporation graph a.issuer [a.owner] graph.length <;>
      cases reachesCorporation graph a.acquirer [a.owner] graph.length <;> simp
  · have parent : path a.issuer a.acquirer :=
      ⟨1,Or.inr ⟨⟨a.issuer,a.acquirer,a.issuerInAcquirer⟩,by simp [graph],rfl,first,rfl⟩⟩
    have classify : a.sellerRoute = .subsidiary := by
      have same : (AcquisitionRoute.subsidiary == AcquisitionRoute.subsidiary) = true := rfl
      simp [RelatedAcquisition.sellerRoute,acquisitionRoute,first,same]
    simp [classify,parent]


/-- With an incomplete finding, a reported route must be shared by every
admissible decision on whether the sales belong together. The left side is
the selection used by assessStockSaleSeries before examining §302 facts. -/
theorem seller_route_agreement_iff (related : Option Bool) (solo grouped candidate : AcquisitionRoute) :
    (if related.isNone && solo != grouped then none
      else some (if related == some true then grouped else solo)) = some candidate ↔
      ∀ connected : Bool, (related = none ∨ related = some connected) →
        (if connected then grouped else solo) = candidate := by
  cases related with
  | some r => cases r <;> simp
  | none =>
    cases solo <;> cases grouped <;> cases candidate <;> simp [Bool.forall_bool] <;> rfl

/-- Changing the order or multiplicity of the claimants of a block cannot
change the group's vote or value. The same attributed stock is counted once. -/
theorem blockControl304_same_members (bs : List ControlBlock304) (a b : List Nat)
    (members : ∀ id, id ∈ a ↔ id ∈ b) : blockControl304 bs a = blockControl304 bs b := by
  have pred : (fun (x : ControlBlock304) => x.creditedSellers.any a.contains) =
      (fun x => x.creditedSellers.any b.contains) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, members]
  simp [blockControl304, pred]

/-- Reordering sellers or listing a seller twice leaves every intermediate
control edge and the resulting indirect route unchanged. -/
theorem series_control_graph_same_members (s : StockSaleSeries304) (a : RelatedAcquisition)
    (left right : List Nat) (members : ∀ id, id ∈ left ↔ id ∈ right) :
    let measure (owners : List Nat) := {a with
      sellersInIssuer := blockControl304 s.issuerBlocks owners,
      sellersInAcquirer := blockControl304 s.acquirerBlocks owners,
      indirectOwnership := some (s.controlLinks a.owner owners)}
    (measure left).route = (measure right).route := by
  have eqStake (bs : List ControlBlock304) := blockControl304_same_members bs left right members
  simp only [StockSaleSeries304.controlLinks, eqStake]

/-- Any one or more credited group members add exactly the block's own
votes and value. Other credited claimants of the same block add nothing. -/
theorem blockControl304_credit_once (b : ControlBlock304) (bs : List ControlBlock304)
    (owners : List Nat) (id : Nat) (credited : id ∈ b.creditedSellers) (member : id ∈ owners) :
    let old := blockControl304 bs owners
    let newStake := blockControl304 (b :: bs) owners
    newStake.votes.owned = b.votes + old.votes.owned ∧
      newStake.value.owned = b.value + old.value.owned := by
  have covered : b.creditedSellers.any owners.contains = true :=
    List.any_eq_true.mpr ⟨id, credited, by simpa using member⟩
  simp [blockControl304, covered]

/-- For every trace and basis of a qualifying principal security, the §354
exchange recognizes zero and preserves the holder's basis in replacement stock. -/
theorem courtG_security_basis (p : Transferor) (r : CourtPayment) (c : CourtClaim)
    (claim : r.claim = some c) (security : c.security = true) (stockOnly : r.creditorBoot (p.distributedAssets.getD []) = 0) (noWarrants : r.warrantValue = 0)
    (noReplacement : r.replacementSecurity = none) :
    (courtPost p r (some true)).creditorRecognized = some 0 ∧
    (courtPost p r (some true)).creditorStockBasis = some c.holderBasis := by
  simp [courtPost, noReplacement, claim, security, stockOnly, bootGain, courtSecurityBases, noWarrants]

theorem courtG_boot_recognition (p : Transferor) (r : CourtPayment) (c : CourtClaim)
    (claim : r.claim = some c) (security : c.security = true) (noWarrants : r.warrantValue = 0)
    (noReplacement : r.replacementSecurity = none) :
    (courtPost p r (some true)).creditorRecognized = some (Int.ofNat (min (r.claimPayment-c.holderBasis) (r.creditorBoot (p.distributedAssets.getD [])))) ∧
    (courtPost p r (some true)).creditorStockBasis =
      some (c.holderBasis + min (r.claimPayment-c.holderBasis) (r.creditorBoot (p.distributedAssets.getD [])) - (r.creditorBoot (p.distributedAssets.getD []))) := by
  simp [courtPost, noReplacement, claim, security, bootGain, courtSecurityBases, noWarrants]

/-- §356 caps recognized gain at actual boot for every mix of shares, common
warrants and other consideration, including a claim receiving no shares. -/
theorem courtG_recognition (p : Transferor) (r : CourtPayment) (c : CourtClaim)
    (claim : r.claim = some c) (security : c.security = true)
    (noReplacement : r.replacementSecurity = none) :
    (courtPost p r (some true)).creditorRecognized =
      some (Int.ofNat (min (r.claimPayment-c.holderBasis) (r.creditorBoot (p.distributedAssets.getD [])))) := by
  simp [courtPost, noReplacement, claim, security, bootGain]

/-- A common warrant shares in the adjusted §358 basis in proportion to FMV.
The two numerators remain exact even before unit refinement. -/
theorem courtG_warrant_basis (p : Transferor) (r : CourtPayment) (c : CourtClaim)
    (claim : r.claim = some c) (security : c.security = true) (positive : r.warrantValue ≠ 0)
    (noReplacement : r.replacementSecurity = none) :
    let issued := p.distributedAssets.getD []
    let b := c.holderBasis + bootGain r.claimPayment c.holderBasis (r.creditorBoot issued) - r.creditorBoot issued
    let post := courtPost p r (some true)
    post.creditorStockBasis = some (b*r.value issued) ∧
      post.creditorWarrantBasis = some (b*r.warrantValue) ∧
      post.creditorBasisDenominator = r.value issued+r.warrantValue := by
  simp [courtPost, noReplacement,claim,security,courtSecurityBases,positive]

/-- Only the value above old stated principal enters §356 boot for the
validated at-par replacement security. The old adjusted issue price does
not determine the security principal eligible for nonrecognition. -/
theorem courtG_replacementSecurity_gain (p : Transferor) (r : CourtPayment)
    (c : CourtClaim) (n : CourtReplacementSecurity)
    (claim : r.claim = some c) (security : c.security = true)
    (replacement : r.replacementSecurity = some n) :
    let qualifying := min n.oldStatedPrincipal n.newStatedPrincipal
    let delivered := r.creditorBoot (p.distributedAssets.getD []) - qualifying
    (courtPost p r (some true)).creditorRecognized =
      some (Int.ofNat (bootGain r.claimPayment c.holderBasis delivered)) := by
  simp [courtPost,claim,security,replacement,Option.filter]

/-- Every nonsecurity recourse claim uses ordinary recognition even while
the asset reorganization is disputed. A nonnegative gain requires no loss finding. -/
theorem court_nonsecurity_gain (p : Transferor) (r : CourtPayment) (c : CourtClaim) (g : Option Bool)
    (hc : r.claim = some c) (security : c.security = false) (gain : c.holderBasis ≤ r.claimPayment) :
    (courtPost p r g).creditorRecognized = some ((r.claimPayment : Int)-c.holderBasis) ∧
    (courtPost p r g).creditorStockBasis = some (r.value (p.distributedAssets.getD [])) := by
  simp [courtPost, hc, security, Nat.not_lt.mpr gain]

/-- The stock leg and all consideration delivered on the recourse claim
reconcile even when the creditor obtains separate debtor-origin property. -/
theorem court_claim_price_conserves (r : CourtPayment) (issued : List DistributedAsset)
    (funded : r.bootPaid issued ≤ r.totalPrice) :
    r.value issued + r.warrantValue + r.creditorBoot issued = r.claimPayment := by
  simp [CourtPayment.value, CourtPayment.creditorBoot, CourtPayment.claimPayment]
  omega

/-- A court-approved Title 11 discharge excludes this debt's gross excess
over the value paid, independently of the regime for the asset exchange. -/
theorem court_title11_cancellation (p : Transferor) (r : CourtPayment) (c : CourtClaim)
    (regime : Option Bool) (claim : r.claim = some c) (discharge : c.title11Discharge = true) :
    (courtPost p r regime).grossDischarge = some (c.adjustedIssuePrice - r.claimPayment) ∧
    (courtPost p r regime).taxableDischarge = some 0 := by
  simp [courtPost, claim, discharge]

/-- Any allocation respecting the independently known values lies within
the price bounds reported for the untraced tangible boot. No allocation
within these necessary bounds is deemed to satisfy a legal rule. -/
theorem jointNotePriceBounds_sound (property targetRoom otherRoom targetBoot otherBoot stock : Nat)
    (across : targetBoot+otherBoot = property)
    (remaining : targetBoot+stock = targetRoom) (otherFits : otherBoot ≤ otherRoom) :
    property-otherRoom ≤ targetBoot ∧ targetBoot ≤ min property targetRoom ∧
      targetRoom-min property targetRoom ≤ stock ∧ stock ≤ targetRoom-(property-otherRoom) := by
  have ceiling : targetBoot ≤ min property targetRoom := by
    exact Nat.le_min.mpr ⟨by omega,by omega⟩
  exact ⟨by omega,ceiling,by omega,by omega⟩

/-- The partial decision agrees with every assignment of the uncertain amount.
If its interval contains both legal outcomes, the threshold remains open. -/
theorem investmentThreshold_all (t k u : Nat) :
    (strictInvestmentThreshold t k u = some true ↔ ∀ n, k ≤ n → n ≤ k+u → 5*n > 4*t) ∧
    (strictInvestmentThreshold t k u = some false ↔ ∀ n, k ≤ n → n ≤ k+u → 5*n ≤ 4*t) := by
  have lo : (∀ n : Nat, k ≤ n → n ≤ k+u → 5*n > 4*t) ↔ 5*k > 4*t :=
    ⟨fun h => h k (by omega) (by omega), by intro h n hk hu; omega⟩
  have hi : (∀ n : Nat, k ≤ n → n ≤ k+u → 5*n ≤ 4*t) ↔ 5*(k+u) ≤ 4*t :=
    ⟨fun h => h (k+u) (by omega) (by omega), by intro h n hk hu; omega⟩
  rw [lo, hi]
  unfold strictInvestmentThreshold
  split <;> (try split) <;> simp_all <;> omega

/-- With ratable subsidiary interests, unknown investment weights and their
completions are rational. Agreement at both endpoints decides exactly the
strict 80% tests that are invariant over the entire interval. -/
theorem consolidatedInvestmentThreshold_all (t k u : Rat) (nonnegative : 0 ≤ u) :
    (strictInvestmentThreshold t k u = some true ↔ ∀ n, k ≤ n → n ≤ k+u → 5*n > 4*t) ∧
    (strictInvestmentThreshold t k u = some false ↔ ∀ n, k ≤ n → n ≤ k+u → 5*n ≤ 4*t) := by
  have bounds : k ≤ k+u := by grind
  have lo : (∀ n : Rat, k ≤ n → n ≤ k+u → 5*n > 4*t) ↔ 5*k > 4*t := by
    constructor
    · intro h; exact h k (by grind) bounds
    · intro h n hn _; grind
  have hi : (∀ n : Rat, k ≤ n → n ≤ k+u → 5*n ≤ 4*t) ↔ 5*(k+u) ≤ 4*t := by
    constructor
    · intro h; exact h (k+u) bounds (by grind)
    · intro h n _ hn; grind
  rw [lo, hi]
  unfold strictInvestmentThreshold
  split <;> (try split) <;> simp_all <;> grind
/-- When the public subsidiary threshold returns no answer, its lower and
upper completions are explicit witnesses on opposite sides of the threshold. -/
theorem consolidatedInvestmentThreshold_unknown (t k u : Rat) :
    strictInvestmentThreshold t k u = none ↔ 5*k ≤ 4*t ∧ 4*t < 5*(k+u) := by
  unfold strictInvestmentThreshold
  split <;> (try split) <;> simp_all <;> grind

/-- The §301(c)(2) return of basis and §301(c)(3) gain are the unique
partition that exhausts the nondividend proceeds and uses available basis first. -/
theorem recover301_iff (n b r g : Nat) :
    recover301 n b = (r,g) ↔ r + g = n ∧ r ≤ b ∧ (g = 0 ∨ r = b) := by
  simp [recover301]
  omega

/-- Every completion of the parent's redemption character and permitted recovery
falls within the reported interval. Exchange treatment leaves the retained shares alone. -/
theorem parentBasisRange_sound (prior sold cap r : Nat) (character : Option Bool)
    (reported : Option Nat) (exchange : Bool)
    (hchar : character = none ∨ character = some exchange)
    (hr : r ≤ sold) (hc : r ≤ cap) (known : reported = none ∨ reported = some r) :
    let range := parentBasisRange prior sold cap character reported
    let final := if exchange then prior else prior+sold-r
    range.lower ≤ final ∧ final ≤ range.upper := by
  rcases hchar with h | h <;> subst character <;> rcases known with h | h <;>
    subst reported <;> cases exchange <;> simp [parentBasisRange] <;> omega

/-- For every completion of unsettled E&P, bounding nondividend proceeds on
each block bounds the final aggregate stock basis through the actual recovery rule. -/
theorem remaining301_lower (basis : Nat) (blocks : List (Nat × Nat × Nat))
    (h : ∀ p ∈ blocks, p.1 ≤ p.2.1) :
    basis - (blocks.map (fun p => (recover301 p.2.1 p.2.2).1)).sum ≤
    basis - (blocks.map (fun p => (recover301 p.1 p.2.2).1)).sum := by
  suffices (blocks.map (fun p => (recover301 p.1 p.2.2).1)).sum ≤
      (blocks.map (fun p => (recover301 p.2.1 p.2.2).1)).sum by omega
  induction blocks with
  | nil => simp
  | cons p tail ih =>
    have head := h p (by simp)
    have rest := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ rest
    simp [recover301]
    omega

/-- At par, the same shortfall is posted exactly once for every price and balance.
Recourse assigns it to cancellation. Surrender of all nonrecourse collateral
adds it to property proceeds. Above par both treatments leave the price intact. -/
theorem noteShortfall_conserves (balance price : Nat) (excluded : Option Nat) :
    let (_,extra,cod,_) := (NoteRetirement.recourse balance excluded).amounts price
    let (_,collateral,otherCod,_) := (NoteRetirement.nonrecoursePar balance).amounts price
    extra = 0 ∧ otherCod = 0 ∧ price + cod = max balance price ∧ price + collateral = max balance price := by
  simp [NoteRetirement.amounts]
  omega

theorem noteMarketDiscount_iff (gain : Int) (discount ordinary : Nat) :
    marketDiscountIncome (some gain) (some discount) = some ordinary ↔
      ordinary ≤ gain.toNat ∧ ordinary ≤ discount ∧ (ordinary = gain.toNat ∨ ordinary = discount) := by
  unfold marketDiscountIncome
  split <;> simp_all <;> omega

/-- Seller economic-performance acceleration cannot change a purchaser's cost
for any accounting method, event date, sale price or observation date. -/
theorem expenseBuyerIndependent (x : AssumedExpense) (when_ : Nat) :
    ((expenseTiming x true when_).toOption.map (·.buyerCapitalized)) =
    ((expenseTiming x false when_).toOption.map (·.buyerCapitalized)) := by
  cases h : x.sellerPrice <;> simp [expenseTiming,h] <;> rfl

/-- For an undated indivisible event, the interval contains the result for
either resolution. Both endpoints are attained. -/
theorem unknownExpenseBounds (n : Nat) (resolved : Bool) :
    (amountAt n none).lower ≤ (amountAt n (some resolved)).lower ∧
    (amountAt n (some resolved)).upper ≤ (amountAt n none).upper ∧
    (amountAt n none).lower = (amountAt n (some false)).lower ∧
    (amountAt n none).upper = (amountAt n (some true)).upper := by
  cases resolved <;> simp [amountAt]

/-- With qualifying debt no greater than price, equal amounts of basis
are removed from price and debt. The note and all other principal payments,
including the excess debt at closing, exhaust the contract price. -/
theorem installmentTerms_conserve (price basis debt : Nat) (h : debt ≤ price) :
    (installmentTerms price basis debt).1 = price - debt + (installmentTerms price basis debt).2 ∧
    (installmentTerms price basis debt).2 + min debt basis = debt := by
  simp [installmentTerms]
  omega

/-- Reordering assets or owners cannot change whether the aggregate
importation basis exceeds the aggregate fair market value. -/
theorem importationLoss_perm {a b : List (Nat × Nat)} (h : a.Perm b) :
    importationLoss a = importationLoss b := by
  have preserve {x y : List Nat} (perm : x.Perm y) : x.sum = y.sum := by
    induction perm with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap a b tail => simp [Nat.add_left_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  simp only [importationLoss]
  rw [preserve (h.map Prod.fst), preserve (h.map Prod.snd)]

theorem outboundIncrement_once (section351 value basis : Nat) :
    section351 + (outboundRecognition section351 value basis - section351) = max section351 (value-basis) := by
  unfold outboundRecognition
  omega

/-- A distributed loss lot changes neither the §311 gain on the other lot
nor the recipient's fair-value basis in either item. -/
theorem distributedLoss_separate (a b : DistributedAsset) (loss : b.value ≤ b.basis) :
    (([a,b].map (·.post true)).filterMap (·.recognized311)).sum = a.value - a.basis ∧
    ([a,b].map (·.post true)).map (·.recipientBasis) = [a.value,b.value] := by
  simp [DistributedAsset.post, Nat.sub_eq_zero_of_le loss]

/-- Each holder block separately exhausts its basis and recognized gain between
cash/property and replacement shares; loss never offsets another block's gain. -/
theorem mergerBlock_basis (b : MergerBlock) (k : Nat) (h : k ≤ b.value) :
    (b.post k).replacementBasis + k = b.basis + (b.post k).recognized ∧
    ((b.post k).recognized = 0 ↔ k = 0 ∨ b.value ≤ b.basis) := by
  simp [MergerBlock.post, bootGain]
  omega

/-- Under the §354(b) findings, meeting the acquisitive D control test
selects D for every voting-stock and boot amount, including overlapping C cases. -/
theorem acquisitiveD_priority (f : AcquisitiveTransfer) (stock boot gross : Nat)
    (assets : f.substantiallyAll = some true) (plan : f.completeDistribution = some true)
    (control : f.targetGroupAfter.controls = true) :
    acquisitiveType f stock boot gross = some "D" := by
  simp [acquisitiveType,assets,plan,control]

/-- Completing either missing dividend finding cannot change a determined amount. -/
theorem mergerDividend_stable (gain amount earnings : Nat) (effect : Option Bool)
    (ep : Option Nat) (actual : Bool)
    (he : effect = none ∨ effect = some actual)
    (hp : ep = none ∨ ep = some earnings)
    (known : mergerDividend gain effect ep = some amount) :
    amount = (if actual then min gain earnings else 0) := by
  rcases he with he | he <;> rcases hp with hp | hp <;> subst effect <;> subst ep <;>
    cases actual <;> by_cases hg : gain = 0 <;> by_cases hz : earnings = 0 <;>
    simp_all [mergerDividend] <;> omega

/-- When non-stock consideration activates the C percentage test, the voting
stock must cover at least four-fifths of all target property. -/
theorem votingConsiderationC_boot (v b total : Nat) (hv : 0 < v) (hb : 0 < b) :
    votingConsiderationC v b total = true ↔ 4*total ≤ 5*v := by
  simp [votingConsiderationC,hv,Nat.ne_of_gt hb]

/-- Each payment is exhausted by its income and recovery components. Any
unabsorbed annual allowance is the amount available for the shortfall rule. -/
theorem earnout_shortfall (payment allowance : Nat) :
    payment - earnoutRecovery payment allowance + earnoutRecovery payment allowance = payment ∧
    allowance - earnoutRecovery payment allowance + earnoutRecovery payment allowance = allowance := by
  exact ⟨Nat.sub_add_cancel (Nat.min_le_left ..), Nat.sub_add_cancel (Nat.min_le_right ..)⟩

/-- The nontaxed portion is the dividend less gross inclusion plus the allowed
deduction. Every admissible pair of missing return amounts lies inside these endpoints. -/
theorem nontaxedRange1059_sound (dividend i d : Nat) (inc ded : Option Nat)
    (hi : i ≤ dividend) (hd : d ≤ i) (ki : inc = none ∨ inc = some i)
    (kd : ded = none ∨ ded = some d) :
    let r := nontaxedRange1059 dividend inc ded
    r.lower ≤ dividend-i+d ∧ dividend-i+d ≤ r.upper := by
  rcases ki with h | h <;> subst inc <;> rcases kd with h | h <;> subst ded <;>
    simp [nontaxedRange1059] <;> omega

/-- With two unidentified stock bases, every allocation of their common total
and every admissible pair of charges lies in this interval. Allocating up to
the maximum first charge attains the lower end; assigning all basis to a
least-charge block attains the upper end. -/
theorem twoBlockResidual_extrema (total lowA highA lowB highB : Nat)
    (okA : lowA ≤ highA) (okB : lowB ≤ highB) :
    let result := fun (a b x y : Nat) => (a-x)+(b-y)
    let possible := fun (value : Nat) => ∃ a b x y : Nat, a+b = total ∧
      lowA ≤ x ∧ x ≤ highA ∧ lowB ≤ y ∧ y ≤ highB ∧ value = result a b x y
    let least := total-(highA+highB)
    let greatest := total-min lowA lowB
    (∀ value, possible value → least ≤ value ∧ value ≤ greatest) ∧
      possible least ∧ possible greatest := by
  dsimp
  constructor
  · rintro value ⟨a,b,x,y,h,xa,xb,ya,yb,rfl⟩
    omega
  constructor
  · refine ⟨min total highA,total-min total highA,highA,highB,?_,okA,(Nat.le_refl _),okB,(Nat.le_refl _),?_⟩ <;> omega
  · by_cases cheaper : lowA ≤ lowB
    · refine ⟨total,0,lowA,lowB,?_,(Nat.le_refl _),okA,(Nat.le_refl _),okB,?_⟩ <;> omega
    · refine ⟨0,total,lowA,lowB,?_,(Nat.le_refl _),okA,(Nat.le_refl _),okB,?_⟩ <;> omega

/-- Connect the executable bounds to the extrema above when the entire
redeemed basis is available for assignment to either of two blocks. -/
theorem afterCorporateDividend_twoUnknown (opening redeemed : Nat) (a b : DividendBasis1059)
    (positive : 0 < redeemed) (ha : a.openingBasisBounds = ⟨0,redeemed⟩)
    (hb : b.openingBasisBounds = ⟨0,redeemed⟩) :
    afterCorporateDividend opening redeemed [a,b] =
      ⟨opening-redeemed + (redeemed-((a.nondividendAmount+a.nontaxedBounds.upper)+
        (b.nondividendAmount+b.nontaxedBounds.upper))),
       opening-redeemed + (redeemed-min (a.nondividendAmount+a.nontaxedBounds.lower)
         (b.nondividendAmount+b.nontaxedBounds.lower))⟩ := by
  have different : (0 : Nat) ≠ redeemed := by omega
  simp [afterCorporateDividend, List.partition_eq_filter_filter, ha, hb, different, List.min?]

/-- A reported recapture amount is exactly the common result of every
applicable carryover-limit finding consistent with the evidence. -/
theorem qualifiedRecapture_complete (potential gain n : Nat) (known : Option Bool) :
    qualifiedRecapture potential gain known = some n ↔
      ∀ limited : Bool, (known = none ∨ known = some limited) →
        (if limited then min potential gain else potential) = n := by
  cases known with
  | none =>
    simp [qualifiedRecapture, Bool.forall_bool]
    omega
  | some limited =>
    cases limited <;> by_cases h : potential ≤ gain <;>
      simp [qualifiedRecapture, h, Nat.min_def] <;> omega

/-- With one newly issued listed voting share and no previously owned shares
of the same uniformly valued class, significance changes at 19 outside shares. -/
theorem deemedOneShare_publicThreshold (outside price : Nat) (positive : 0 < price) :
    reportThreshold 5 1 (outside+1) price ((outside+1)*price) = true ↔ outside ≤ 19 := by
  simp only [reportThreshold, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · omega
    · have mulBound : (5*(outside+1))*price ≤ 100*price := by simpa [Nat.mul_assoc] using h.2
      have := Nat.le_of_mul_le_mul_right mulBound positive
      omega
  · intro h
    exact Or.inl ⟨by omega,by omega⟩

theorem entityWaiver_iff (w : EntityWaiver302) :
    w.qualifies = some true ↔ w.completeAttribution = true ∧ ∀ d ∈ w.decisions, d = some true := by
  constructor
  · intro good
    have clear : some false ∉ w.decisions ∧ none ∉ w.decisions ∧ w.completeAttribution = true := by
      simp [EntityWaiver302.qualifies] at good
      grind
    refine ⟨clear.2.2, fun d hd => ?_⟩
    cases d with
    | none => exact False.elim (clear.2.1 hd)
    | some b => cases b <;> simp_all
  · rintro ⟨complete, all⟩
    have neg : some false ∉ w.decisions := fun h => by simpa using all _ h
    have unk : none ∉ w.decisions := fun h => by simpa using all _ h
    simp [EntityWaiver302.qualifies,complete,neg,unk]

theorem waiver_reacquired (f : FamilyWaiver302) (h : f.prohibitedReacquisition = some true) :
    f.qualifies = some false := by simp [FamilyWaiver302.qualifies, waiverDecision302, h]

/-- The waiver rule is exact with missing findings. A result is determined
precisely when every admissible completion gives that legal outcome. The two
endpoints set each missing adverse finding to true or false respectively. -/
theorem waiverDecision302_exact (barred covered : Bool) (acquired avoidance : Option Bool) :
    let legal := fun (a t : Bool) => !barred && !a && !(covered && t)
    let low := legal (acquired.getD true) (avoidance.getD true)
    let high := legal (acquired.getD false) (avoidance.getD false)
    waiverDecision302 barred covered acquired avoidance =
      (if low == high then some low else none) := by
  cases barred <;> cases covered <;> cases acquired <;> cases avoidance <;>
    repeat' first | rename_i h; cases h
  all_goals decide

theorem waiverDecision302_sound (barred covered a t : Bool) (acquired avoidance : Option Bool)
    (outcome : Bool) (decision : waiverDecision302 barred covered acquired avoidance = some outcome)
    (ha : acquired = none ∨ acquired = some a) (ht : avoidance = none ∨ avoidance = some t) :
    (!barred && !a && !(covered && t)) = outcome := by
  rcases ha with h | h <;> rcases ht with ht | ht <;> subst acquired <;> subst avoidance <;>
    cases barred <;> cases covered <;> cases a <;> cases t <;> simp_all [waiverDecision302]

/-- Moving a §453 receipt to closing reduces the deferred principal dollar for
dollar. This identity includes the still-contingent price and the mortgage. -/
theorem conditionalOpening_conserves (price debt face contingent collected : Nat)
    (allocated : debt + face + contingent ≤ price) (paid : collected ≤ face + contingent) :
    conditionalOpening price debt face contingent collected + (face+contingent-collected) + debt = price := by
  unfold conditionalOpening
  omega

/-- With a complete share schedule the basis or FMV added to all continuing
blocks sums to the amount contributed. The order and number of blocks are arbitrary. -/
theorem allocateAmount_conserves_blocks (amount total : Nat) (blocks : List (Nat × Nat))
    (positive : 0 < total)
    (covered : (blocks.map Prod.fst).sum = total)
    (posted : ∀ b ∈ blocks, allocateAmount amount b.1 total = .ok b.2) :
    (blocks.map Prod.snd).sum = amount := by
  have balance (rows : List (Nat × Nat))
      (h : ∀ b ∈ rows, allocateAmount amount b.1 total = .ok b.2) :
      amount * (rows.map Prod.fst).sum = (rows.map Prod.snd).sum * total := by
    induction rows with
    | nil => simp
    | cons row rest ih =>
      have first := (allocateAmount_iff amount row.1 total row.2 positive).mp (h row (by simp))
      have remaining := ih (fun b hb => h b (List.mem_cons_of_mem row hb))
      simp [Nat.mul_add, Nat.add_mul, first, remaining]
  exact Nat.mul_right_cancel positive (by simpa [covered] using (balance blocks posted).symm)
/-- Each reconstructed opening block is precisely the holding which, with
that owner's new shares in this class, produces the reported closing block. -/
theorem sharesBeforeIssue_iff (closing issued opening : Nat) :
    sharesBeforeIssue closing issued = some opening ↔ opening + issued = closing := by
  unfold sharesBeforeIssue
  split <;> simp_all <;> omega

/-- The charter sets a maximum senior claim. The two classes exhaust the net
proceeds available after creditors. Common can be paid only once the senior
claim is satisfied. These conditions specify the entire waterfall. -/
def PermittedFixedLiquidation (claim : Nat) (net : Int) (p : LiquidationProceeds) : Prop :=
  p.preferred ≤ claim ∧ p.preferred + p.common = net.toNat ∧
    (0 < p.common → p.preferred = claim)

theorem fixedLiquidation_iff_charter (claim : Nat) (net : Int) (p : LiquidationProceeds) :
    PermittedFixedLiquidation claim net p ↔ fixedLiquidation claim net = p := by
  cases p with
  | mk senior common =>
    simp only [PermittedFixedLiquidation, fixedLiquidation, LiquidationProceeds.mk.injEq]
    omega

theorem fixedLiquidation_unique (claim : Nat) (net : Int) :
    ∃ p, PermittedFixedLiquidation claim net p ∧ ∀ q, PermittedFixedLiquidation claim net q → q = p := by
  exact ⟨_, (fixedLiquidation_iff_charter ..).2 rfl,
    fun _ hp => ((fixedLiquidation_iff_charter ..).1 hp).symm⟩

/-- Only proceeds that survive creditor claims enter equity. For every increase
in those proceeds the impaired part of the preference is paid first. -/
theorem fixedLiquidation_increment (claim : Nat) (before afterValue : Int) (h : before ≤ afterValue) :
    let initial := fixedLiquidation claim before
    let final := fixedLiquidation claim afterValue
    let increment := afterValue.toNat - before.toNat
    final.preferred - initial.preferred = min increment (claim-before.toNat) ∧
      final.common - initial.common = increment - (final.preferred - initial.preferred) := by
  simp only [fixedLiquidation]
  omega

/-- Every dollar of remaining basis receives exactly one loss character or is disallowed. -/
theorem abandonment_basis_accounted (owner date : Nat) (lot : Lot) (use : AbandonedUse) (yearEnd : Option Nat) :
    let r := abandonmentPost owner lot date use yearEnd
    r.ordinaryLoss + r.shortTermCapitalLoss + r.longTermCapitalLoss + r.personalLossDisallowed = lot.basis := by
  cases use <;> simp [abandonmentPost] <;> split <;> simp_all <;> split <;> simp_all

/-- With one or more unassigned parcels and no other restriction, the
increment going to a particular one is forced exactly when its interval of
possible nonnegative allocations collapses. -/
theorem retainedIncrement_iff_forced (budget count amount : Nat) (hc : 0 < count) :
    retainedIncrement budget count none = some amount ↔
      ∀ n, n ≤ budget → (count = 1 → n = budget) → n = amount := by
  by_cases z : budget = 0
  · subst budget
    simp [retainedIncrement, eq_comm]
  by_cases one : count = 1
  · simp [retainedIncrement, one]
    constructor
    · intro h n _ hn
      omega
    · intro h
      exact h budget (Nat.le_refl _) rfl
  · simp [retainedIncrement, z, one]
    by_cases h : amount = 0
    · exact ⟨budget, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩

/-- The checked zero stock basis is independent of the per-asset liability-gain allocation. -/
theorem exactZeroStockBasisBoundsAssetBases
    (basis gain debt cash boot stock value : Nat)
    (hBasis : basis + gain = debt + cash + boot)
    (hValue : stock + cash + boot + debt = value)
    (hStock : 0 < stock) :
    Int.ofNat (basis + gain) - Int.ofNat (debt + cash + boot) = 0 ∧
      basis + gain < value := by
  constructor
  · rw [hBasis]
    omega
  · omega

section

attribute [local cbv_opaque] strictInvestmentThreshold
attribute [local cbv_eval] Rat.zero_add Rat.add_zero
private theorem operatingOnlyInvestmentThreshold (n : Nat) : strictInvestmentThreshold (n : Rat) 0 0 = some false := by
  have nonneg : 0 ≤ (4 : Rat) * (n : Rat) :=
    Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  simp [strictInvestmentThreshold, nonneg, Rat.not_lt.mpr nonneg, Rat.mul_zero, Rat.zero_add]
attribute [local cbv_eval] operatingOnlyInvestmentThreshold
private theorem singleOperatingLotInvestmentAssetTest (n : Nat) :
    investmentAssetTest [⟨0,.operating 0,n+1⟩] {} = .ok (some false) := by
  cbv
  erw [operatingOnlyInvestmentThreshold (n+1)]
  cbv
  exact congrArg Except.ok (operatingOnlyInvestmentThreshold (n+1))

attribute [local cbv_opaque] investmentAssetTest
attribute [local cbv_eval] singleOperatingLotInvestmentAssetTest

/-- A domestic operating-lot issue within one voting class at the 80% boundary. -/
def documentedSingleClassIssue (value basis : Nat) (elect : Bool) : Exchange := {
  date := 20250630
  parties := [{
    id := 0
    lots := [⟨0,.operating 0,value,basis,true,20200101⟩]
    stockValue := value
    reduceStock := elect}]
  holdings := [⟨0,0,80,1⟩,⟨1,0,20,1⟩]}

/-- Qualification and exact units, exchange gain, lot gain, corporate basis and stock basis. -/
def singletonPureStockAmounts (value basis : Nat) (elect : Bool) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let result ← (assessExact (documentedSingleClassIssue value basis elect)).toOption
  let .qualified [posting] := result.result | none
  let gain ← posting.exchangeGain
  let [lot] := posting.lots | none
  return (result.denominator,gain.total,lot.recognized,lot.corporateBasis,posting.aggregateStockBasis)

attribute [local cbv_eval] Nat.zero_sub Nat.sub_zero Nat.add_zero Nat.zero_add
attribute [local cbv_eval] Nat.mul_zero Nat.zero_mul
attribute [local cbv_opaque] Nat.sub
private theorem singleClassZeroBoot (value basis : Nat) : bootGain value basis 0 = 0 := by simp [bootGain]
attribute [local cbv_eval] singleClassZeroBoot

private theorem singleClassAllocateSelf (a : Nat) : allocateAmount a a a = .ok a := by
  cases a with
  | zero => rfl
  | succ a => exact (allocateAmount_iff _ _ _ _ (Nat.zero_lt_succ a)).2 rfl

private theorem singleClassAllocatePositive (a n : Nat) : allocateAmount a n.succ n.succ = .ok a :=
  (allocateAmount_iff _ _ _ _ (Nat.zero_lt_succ _)).2 rfl

attribute [local cbv_opaque] Nat.beq allocateAmount
private theorem singleClassPositiveBeqZero (n : Nat) : (n+1).beq 0 = false := by rfl
private theorem singleClassSuccBeqZero (n : Nat) : (Nat.succ n).beq 0 = false := by rfl
private theorem singleClassZeroBeqSucc (n : Nat) : (0 : Nat).beq n.succ = false := by rfl
private theorem singleClassBeqSelf (n : Nat) : n.beq n = true := Nat.beq_refl n
attribute [local cbv_eval] singleClassAllocateSelf singleClassAllocatePositive singleClassPositiveBeqZero singleClassSuccBeqZero singleClassZeroBeqSucc singleClassBeqSelf

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 15000000 in
/-- In a documented domestic pure stock issue at exactly 80% control, for every positive
fair value, `assessExact` needs no monetary refinement for any adjusted basis.
The posting recognizes zero gain and applies the loss-duplication reduction
to corporate basis by default or to shareholder stock basis with an election. -/
theorem ordinaryPureStock_public_symbolicValueAndBasis (remainder basis : Nat) (elect : Bool) :
    let value := remainder.succ
    singletonPureStockAmounts value basis elect =
      some (1, 0, 0, if elect then basis else min basis value,
        if elect then min basis value else basis) := by
  dsimp only
  by_cases h : basis ≤ remainder.succ
  · have sub : Nat.sub basis remainder.succ = 0 := Nat.sub_eq_zero_of_le h
    have noLoss : ¬ (0 < Nat.sub basis remainder.succ) := by omega
    have cap : min basis remainder.succ = basis := Nat.min_eq_left h
    cases elect <;> unfold singletonPureStockAmounts <;> cbv
    all_goals
      iterate 4
        try simp only [singleClassPositiveBeqZero, singleClassSuccBeqZero, singleClassZeroBeqSucc, singleClassBeqSelf,
          sub, cap, h, Nat.lt_irrefl, ite_false, ite_true]
        try cbv
    all_goals
      erw [ite_eq_right noLoss]
      cbv <;> try simp [h, cap]
  · have above : remainder.succ ≤ basis := by omega
    have loss : 0 < Nat.sub basis remainder.succ := Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
    have cap : min basis remainder.succ = remainder.succ := Nat.min_eq_right above
    have reduced : Nat.sub basis (Nat.sub basis remainder.succ) = remainder.succ := Nat.sub_sub_self above
    cases elect <;> unfold singletonPureStockAmounts <;> cbv
    all_goals
      iterate 4
        try simp only [singleClassPositiveBeqZero, singleClassSuccBeqZero, singleClassZeroBeqSucc, singleClassBeqSelf,
          Nat.ne_of_gt loss, loss, reduced, cap, h, ite_true, ite_false]
        try cbv
    all_goals
      erw [ite_eq_left loss]
      cbv <;> try simp [h, cap]
      all_goals exact reduced

/-- A single domestic transferor whose holdings fall one share short of control. -/
def failedSingleClassIssue (value basis : Nat) : Exchange :=
  let base := documentedSingleClassIssue value basis false
  {base with
    holdings := [⟨0,0,79,1⟩,⟨1,0,21,1⟩]
    parties := base.parties.map fun p => {p with allowableLossLots := [0]}}

/-- Signed recognized gain and the corporation’s acquisition basis. -/
def failedSingleClassAmounts (value basis : Nat) : Option (Nat × Int × Nat) := do
  let exactResult ← (assessExact (failedSingleClassIssue value basis)).toOption
  let .taxable _ [posting] := exactResult.result | none
  let [(_,gain,corporateBasis)] := posting.assetResults | none
  return (exactResult.denominator,gain,corporateBasis)

private theorem constantBoolResult (b : Bool) (v : α) :
    Bool.rec (motive := fun _ => α) v v b = v := by cases b <;> rfl
attribute [local cbv_eval] constantBoolResult
attribute [local cbv_opaque] Int.sub

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 1500 in
set_option maxHeartbeats 10000000 in
/-- The public taxable determination below 80% for arbitrary values and
adjusted bases, including a loss documented as allowable. -/
theorem ordinaryStock_failedControl_public (v b : Nat) :
    failedSingleClassAmounts (v+1) b = some (1, (v+1 : Nat) - (b : Int), v+1) := by
  unfold failedSingleClassAmounts
  cbv
  iterate 5
    try simp only [singleClassPositiveBeqZero, singleClassSuccBeqZero, singleClassZeroBeqSucc, singleClassBeqSelf,
      ite_false, ite_true]
    try cbv
  by_cases zero : (Int.ofNat v.succ).sub (Int.ofNat b) = 0
  · iterate 6
      try simp only [constantBoolResult, zero, decide_eq_true_eq, ite_true, ite_false]
      try cbv
    all_goals try exact congrArg (fun n : Int => some (1,n,v.succ)) zero.symm
  · by_cases negative : (Int.ofNat v.succ).sub (Int.ofNat b) < 0
    all_goals
      iterate 7
        try simp only [constantBoolResult, zero, negative, decide_eq_true_eq, ite_true, ite_false]
        try cbv
      try rfl

end


/-- The public symbolic result for a fair value supplied with a positivity proof. -/
theorem ordinaryPureStock_public_positiveValue (value basis : Nat) (elect : Bool) (positive : 0 < value) :
    singletonPureStockAmounts value basis elect =
      some (1, 0, 0, if elect then basis else min basis value,
        if elect then min basis value else basis) := by
  cases value with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ remainder => exact ordinaryPureStock_public_symbolicValueAndBasis remainder basis elect

/-- At the one-share voting boundary, both outputs of the public evaluator
are fixed for every positive fair value and nonnegative basis, including permitted losses.
The 79% case records a finding that any loss is allowable. -/
theorem ordinaryStock_public_controlBoundary (value basis : Nat) (elect : Bool) (positive : 0 < value) :
    singletonPureStockAmounts value basis elect =
      some (1, 0, 0, if elect then basis else min basis value,
        if elect then min basis value else basis) ∧
    failedSingleClassAmounts value basis = some (1, (value : Int) - basis, value) := by
  refine ⟨ordinaryPureStock_public_positiveValue value basis elect positive, ?_⟩
  cases value with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ n => exact ordinaryStock_failedControl_public n basis

end Legal.USTax.Corporate
