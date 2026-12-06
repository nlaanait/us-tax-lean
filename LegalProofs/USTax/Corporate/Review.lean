import Std

namespace Legal.USTax.Corporate

inductive ReviewKind where
  | invalid | missing | gap | scope | invariant
  deriving BEq, Repr

structure FormationReview where
  kind : ReviewKind
  code : String
  authority : String
  message : String
  /-- A monetary denominator needed by the whole-unit evaluator. -/
  scaleFactor : Nat := 1
  deriving Repr, BEq

def review (kind : ReviewKind) (code authority message : String) : FormationReview :=
  {kind, code, authority, message}

/-- Smallest positive unit multiplier needed for a fraction with nonzero denominator. -/
def allocationFactor (denominator numerator : Nat) : Nat :=
  denominator / Nat.gcd denominator numerator

theorem allocationFactor_clears (denominator numerator : Nat) :
    denominator ∣ allocationFactor denominator numerator * numerator := by
  let g := Nat.gcd denominator numerator
  refine ⟨numerator / g, ?_⟩
  change denominator / g * numerator = denominator * (numerator / g)
  calc
    _ = denominator / g * (g * (numerator / g)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right denominator numerator)]
    _ = denominator * (numerator / g) := by
      rw [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left denominator numerator)]

def allocateAmount (amount weight total : Nat) : Except FormationReview Nat := do
  if amount == 0 then return 0
  if total == 0 then throw (review .invariant "zeroDenominator" "§351(h)(2)" "allocation has zero total weight")
  if amount * weight % total != 0 then
    throw {review .gap "fractionalAllocation" "§351(h)(2), §§358,362" "fractional monetary allocation" with
           scaleFactor := allocationFactor total (amount * weight)}
  return amount * weight / total

/-- An indivisible allocation with positive total weight always requests a
strictly finer unit. A factor of one would already clear the remainder. -/
theorem allocateAmount_error_refines (amount weight total : Nat) (positive : 0 < total)
    (why : FormationReview) (failed : allocateAmount amount weight total = .error why) :
    1 < why.scaleFactor := by
  by_cases zero : amount = 0
  · simp [allocateAmount,zero] at failed
    cases failed
  by_cases exactPart : amount * weight % total = 0
  · simp [allocateAmount,zero,Nat.ne_of_gt positive,exactPart] at failed
    cases failed
  simp [allocateAmount,zero,Nat.ne_of_gt positive,exactPart] at failed
  cases failed
  change 1 < allocationFactor total (amount * weight)
  have pos : 0 < allocationFactor total (amount * weight) := Nat.div_pos
    (Nat.gcd_le_left _ positive) (Nat.gcd_pos_of_pos_left _ positive)
  have clears := allocationFactor_clears total (amount * weight)
  apply Decidable.byContradiction
  intro small
  have one : allocationFactor total (amount * weight) = 1 := by omega
  rw [one, Nat.one_mul] at clears
  exact exactPart (Nat.mod_eq_zero_of_dvd clears)

/-- On any positive denominator the allocator returns exactly the unique
integral solution of the cross-multiplied allocation equation. -/
theorem allocateAmount_iff (amount weight total part : Nat) (h : 0 < total) :
    allocateAmount amount weight total = .ok part ↔ amount * weight = part * total := by
  by_cases ha : amount = 0
  · subst amount
    simp [allocateAmount, Nat.mul_eq_zero, Nat.ne_of_gt h, eq_comm]
    change (Except.ok part : Except FormationReview Nat) = .ok 0 ↔ part = 0
    simp
  by_cases hd : total ∣ amount * weight
  · simp [allocateAmount, ha, Nat.ne_of_gt h, Nat.mod_eq_zero_of_dvd hd]
    change (Except.ok (amount * weight / total) : Except FormationReview Nat) = .ok part ↔ _
    simp [Nat.div_eq_iff_eq_mul_left h hd]
  · have hm : amount * weight % total ≠ 0 := fun e => hd (Nat.dvd_of_mod_eq_zero e)
    have hn : amount * weight ≠ part * total := fun e => hd (e ▸ Nat.dvd_mul_left total part)
    simp [allocateAmount, ha, Nat.ne_of_gt h, hm, hn]
    intro e
    cases e

end Legal.USTax.Corporate
