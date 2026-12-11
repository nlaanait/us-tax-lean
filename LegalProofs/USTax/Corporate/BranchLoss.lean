import LegalProofs.USTax.Corporate.RelatedAcquisition
import LegalProofs.USTax.Corporate.AssumedExpense

namespace Legal.USTax.Corporate

/-- An actual branch tax year, including a short or fiscal year. Dates in the
loss record distinguish pre-2018 losses even within the same fiscal year. -/
structure BranchLossEvent where
  incurred : Nat
  loss : Nat
  deductionAllowed : Nat
  deriving Repr, BEq

structure BranchTaxYear where
  startDate : Nat
  endDate : Nat
  losses : List BranchLossEvent
  taxableIncome : Nat
  deriving Repr, BEq

structure BranchTransfer where
  owner : Nat
  branch : Nat
  lots : List Nat
  domesticCorporation : Bool
  substantiallyAll : Bool
  ownershipAfter : Control304
  otherDomesticUSShareholder : Bool
  shareholderPFIC : Bool
  controlledForeignCorporation : Bool
  /-- Complete branch income and loss history relevant to the computation,
  through the end of the transfer year. Omitted years have zero amounts. -/
  years : Option (List BranchTaxYear) := none
  /-- Separately determined §904(f)(3) amount and the part already included
  in the caller's lot-level transfer gains. -/
  recapture904 : Option Nat := none
  overlap904 : Option Nat := none
  legacyRecapture : Option Nat := none
  legacyComputation : Option String := none
  branchDescription : Option String := none
  lotDescriptions : Option (List (Nat × String)) := none
  deriving Repr, BEq

def BranchTransfer.scale (b : BranchTransfer) (k : Nat) : BranchTransfer :=
  let scaledYears := b.years.map fun years => years.map fun y =>
    {y with
      taxableIncome := k*y.taxableIncome
      losses := y.losses.map fun l => {l with loss := k*l.loss, deductionAllowed := k*l.deductionAllowed}}
  {b with
    years := scaledYears
    recapture904 := b.recapture904.map (k*·)
    overlap904 := b.overlap904.map (k*·)
    legacyRecapture := b.legacyRecapture.map (k*·)}

structure BranchYearPosting where
  year : BranchTaxYear
  allowedPost2017Loss : Nat
  laterIncomeApplied : Nat
  unrecoveredLoss : Nat
  deriving Repr, BEq

structure BranchScheduleI where
  line1 : Bool
  line2 : Option Bool
  line3 : Option Bool
  line4 : Option Nat
  deriving Repr, BEq

structure BranchAssetDisclosure where
  lot : Nat
  marketValue : Nat
  formerBasis : Nat
  description : Option String
  deriving Repr, BEq

/-- Branch portion of a Form 926 when that form is otherwise required.
Lines 12b–d have their own supplemental instructions, including a zero line 12d. -/
structure Branch926 where
  line12a : Bool
  line12b : Option Bool
  line12c : Option Bool
  line12d : Option Nat
  supplementRequired : Bool
  branchDescription : Option String
  property : List BranchAssetDisclosure
  missingItems : List String
  deriving Repr, BEq

structure BranchPosting where
  owner : Nat
  branch : Nat
  /-- Underlying tax acquisition results, before the adjustments here. -/
  lotGains : List (Nat × Option Nat)
  applies : Bool
  years : Option (List BranchYearPosting)
  recapture904 : Option Nat
  overlap904 : Option Nat
  legacyRecapture : Option Nat
  legacyComputation : Option String
  maximumLegacyGain : Nat
  gainAfterTransition : Option Nat
  usSourceIncome91 : Option Nat
  lowerIncome91 : Nat
  upperIncome91 : Option Nat
  basisAdjustmentsRequired91e : Option Bool
  form926IfRequired : Branch926
  scheduleI : Option BranchScheduleI
  additionalStatementRequired : Option Bool
  missingStatementItems : List String
  deriving Repr, BEq

private def branchYearPostings (date : Nat) (years : List BranchTaxYear) :
    Except FormationReview (List BranchYearPosting) := do
  let invalid := review .invalid "branchTaxYear" "§91(b)"
    "reconcile actual tax periods, dated branch losses, deductions allowed and transfer-year income"
  let mut lastEnd := 0
  let mut balance := 0
  let mut posted := []
  for y in years.mergeSort (fun a b => a.startDate ≤ b.startDate) do
    if !calendarDate y.startDate || !calendarDate y.endDate || y.startDate > y.endDate ||
        y.startDate ≤ lastEnd || y.startDate > date || y.losses.any (fun l =>
          !calendarDate l.incurred || l.incurred < y.startDate || l.incurred > y.endDate ||
            l.deductionAllowed > l.loss) then throw invalid
    let allowed := (y.losses.filterMap fun l =>
      if 20171231 < l.incurred && l.incurred < date then some l.deductionAllowed else none).sum
    let used := min balance y.taxableIncome
    balance := balance-used+allowed
    posted := ⟨y,allowed,used,balance⟩ :: posted
    lastEnd := y.endDate
  return posted.reverse

def branchInclusion (loss recapture otherGain legacy : Nat) :=
  (loss - recapture) - (otherGain - legacy)

/-- The transition reduction can restore only as much of the loss as the
separate recognized gain would otherwise absorb. -/
theorem branchInclusion_iff (loss recapture otherGain legacy income : Nat) :
    branchInclusion loss recapture otherGain legacy = income ↔
      (income : Int) = max 0 ((loss : Int) - recapture - max 0 ((otherGain : Int)-legacy)) := by
  unfold branchInclusion
  omega

/-- The smallest possible combined offset uses the least §904 gain and
the greatest feasible overlap at that gain. Each additional dollar of
§904 gain can displace at most one dollar of other gain. -/
def branchIncomeBounds (loss recapture total : Option Nat) (knownLotGains : Nat)
    (overlap legacy : Option Nat) : Nat × Option Nat :=
  let leastRecapture := recapture.getD (overlap.getD 0)
  let leastGain := max knownLotGains (overlap.getD 0)
  let shared := overlap.getD (min leastRecapture leastGain)
  let separate := leastGain-shared
  let upper := loss.map fun n => branchInclusion n leastRecapture separate (legacy.getD separate)
  let lower := match loss, recapture, total with
    | some n,some r,some g => branchInclusion n r (g-overlap.getD 0) (legacy.getD 0)
    | _,_,_ => 0
  (lower,upper)

/-- All completions of the missing §904, §367 and transition amounts
respect the reported interval, including a completely unknown loss history. -/
theorem branchIncomeBounds_sound (loss recapture total overlap legacy : Option Nat)
    (known actualLoss r g o pre : Nat)
    (hl : loss = none ∨ loss = some actualLoss) (hr : recapture = none ∨ recapture = some r)
    (hg : total = none ∨ total = some g) (ho : overlap = none ∨ overlap = some o)
    (hp : legacy = none ∨ legacy = some pre) (known_le : known ≤ g) (og : o ≤ g) (orr : o ≤ r) :
    let bounds := branchIncomeBounds loss recapture total known overlap legacy
    let income := branchInclusion actualLoss r (g-o) pre
    bounds.1 ≤ income ∧ ∀ high, bounds.2 = some high → income ≤ high := by
  rcases hl with h|h <;> rcases hr with r1|r1 <;> rcases hg with g1|g1 <;>
    rcases ho with o1|o1 <;> rcases hp with p1|p1 <;>
    simp [h,r1,g1,o1,p1,branchIncomeBounds,branchInclusion] <;> omega

theorem branchIncome_upper_monotone (loss r gain actual ceiling : Nat) (h : actual ≤ ceiling) :
    branchInclusion loss r gain actual ≤ branchInclusion loss r gain ceiling := by
  unfold branchInclusion
  omega

private def residualAmount (a b : Option Nat) : Option Nat :=
  if a == some 0 then some 0 else do return (← a) - (← b)

def BranchTransfer.post (b : BranchTransfer) (date : Nat) (foreign : Bool)
    (gains : List (Nat × Option Nat)) (assets : List BranchAssetDisclosure)
    (ordinarySale : Bool) (qualifiedLots : Option (List Nat) := none) : Except FormationReview BranchPosting := do
  let owner := b.ownershipAfter
  if !owner.valid then throw (review .invalid "branchOwnership" "§91(a), §951(b)"
    "supply attributed votes and value after the transfer as valid ownership fractions")
  let usShare := 10*owner.votes.owned ≥ owner.votes.outstanding || 10*owner.value.owned ≥ owner.value.outstanding
  let specified := ((b.domesticCorporation && usShare) || b.otherDomesticUSShareholder) && (!b.shareholderPFIC || b.controlledForeignCorporation)
  let line2 := b.substantiallyAll && specified
  let applies := b.domesticCorporation && foreign && line2 && usShare
  let years ← b.years.mapM (branchYearPostings date)
  let lotGain := (gains.mapM Prod.snd).map List.sum
  if b.overlap904.any (fun n => b.recapture904.any (· < n) || lotGain.any (· < n)) then
    throw (review .invalid "branchGainOverlap" "§91(b)(2)(B), (c)" "overlapping §904 gain must be contained in both recognized amounts")
  let overlap := b.overlap904.orElse fun _ => if b.recapture904 == some 0 || lotGain == some 0 then some 0 else none
  let recaptureAssets := assets.filter fun a => qualifiedLots.all (·.contains a.lot)
  let ceiling := if ordinarySale || !foreign then 0 else (recaptureAssets.map fun a => a.marketValue-a.formerBasis).sum
  if b.legacyRecapture.any (· > ceiling) then
    throw (review .invalid "branchLegacyRecapture" "Former §367(a)(3)(C), Reg. §1.367(a)-6(c)(2)"
      "prior-law branch recapture requires a covered outbound exchange and cannot exceed realized appreciation on the identified property")
  let legacy := if ceiling == 0 then some 0 else b.legacyRecapture
  let separate := residualAmount lotGain overlap
  let adjusted := residualAmount separate legacy
  let balance := years.map fun ys => (ys.getLast?.map (·.unrecoveredLoss)).getD 0
  let knownGains := (gains.filterMap Prod.snd).sum
  let bounds := branchIncomeBounds balance b.recapture904 lotGain knownGains overlap legacy
  -- An independent upper endpoint uses the largest legally possible old-law
  -- gain. Both endpoints coincide with the given legacy amount when supplied.
  let capped := branchIncomeBounds balance b.recapture904 lotGain knownGains overlap (some (legacy.getD ceiling))
  let (lower,upper) := if applies then (bounds.1,capped.2) else (0,some 0)
  let income := if upper == some lower then some lower else none
  let filing := if !b.domesticCorporation then none else some (⟨foreign,if foreign then some line2 else none,
    if foreign && line2 then some usShare else none,if applies then income else none⟩ : BranchScheduleI)
  let positive := if lower > 0 then some true else upper.map (fun h => h == 0) >>= fun zero =>
    if zero then some false else none
  let incomplete (v : Option String) := v.all fun s => s.trimAscii.isEmpty
  let missing := [
    (years.isNone,"branch losses and subsequent income by tax year"),
    (b.recapture904.isNone,"§904(f)(3) recapture"),(overlap.isNone,"§904 overlap with the asset gains"),
    (lotGain.isNone,"recognized gains by transferred property"),
    (legacy.isNone || (ceiling != 0 && incomplete b.legacyComputation),"former §367(a)(3)(C) transition computation")]
  let details := (missing.filter Prod.fst).map Prod.snd
  let supplement := foreign && line2 && b.domesticCorporation && usShare
  let more := [(incomplete b.branchDescription,"description of the foreign branch"),
    (assets.any (fun a => incomplete a.description),"description of each branch asset")]
  let form : Branch926 := ⟨foreign,if foreign then some line2 else none,
    if foreign && line2 then some (b.domesticCorporation && usShare) else none,
    if supplement then income else none,supplement,b.branchDescription,assets,
    if supplement then details ++ (more.filter Prod.fst).map Prod.snd else []⟩
  return ⟨b.owner,b.branch,gains,applies,years,b.recapture904,overlap,legacy,b.legacyComputation,
    ceiling,adjusted,income,lower,upper,positive,form,filing,positive,if positive == some false then [] else details⟩

end Legal.USTax.Corporate
