import LegalProofs.USTax.Corporate.AssumedExpense

namespace Legal.USTax.Corporate

/-- An identified block of a closely held issuer's single class of voting common.
For a partial surrender from one acquisition lot, enter the surrendered and
retained parcels separately with their respective adjusted bases. -/
structure SurrenderParcel where
  block : Nat
  shares : Nat
  acquired : Nat
  basis : Nat
  deriving Repr, BEq

structure RetainedParcel extends SurrenderParcel where
  /-- Entire retained parcel subsequently delivered in the exchange. -/
  exchangeLot : Option Nat := none
  /-- Established allocation of the transferred basis among retained parcels.
  The only remaining allocation follows by subtraction. -/
  allocatedBasis : Option Nat := none
  deriving Repr, BEq

inductive SurrenderFinding where
  | capitalContribution
  /-- An individual investor's established §1.165-5(i) abandonment; the final
  day of the regular taxable year fixes the deemed sale of each capital parcel. -/
  | abandonedInvestmentStock (taxYearEnd : Nat)
  deriving Repr, BEq

structure SurrenderHolder where
  owner : Nat
  date : Nat
  surrendered : List SurrenderParcel
  retained : List RetainedParcel
  /-- Established investment-protection purpose of the voluntary surrender. -/
  protectInvestment : Bool
  finding : Option SurrenderFinding := none
  deriving Repr, BEq

/-- Completed voluntary surrenders to the stock issuer, for no cash,
property, relief of debt, new shares or services. No intervening capital changes;
outside holders surrender nothing. Joint dominance is an established common
exercise of control, never inferred solely from a family relationship. -/
structure ShareSurrender where
  issuer : Nat
  issue : Nat
  outsideShares : Nat
  jointDominance : Bool
  holders : List SurrenderHolder
  deriving Repr, BEq

structure RetainedBasis where
  block : Nat
  shares : Nat
  acquired : Nat
  priorBasis : Nat
  exchangeLot : Option Nat
  addedBasis : Option Nat
  deriving Repr, BEq

structure SurrenderPosting where
  owner : Nat
  date : Nat
  outstandingAfter : Nat
  controllingSharesAfter : Nat
  surrenderedShares : Nat
  surrenderedBasis : Nat
  currentLoss : Option Nat
  taxDate : Option Nat
  shortTermCapitalLoss : Option Nat
  longTermCapitalLoss : Option Nat
  treatmentReview : Option FormationReview
  retainedTotalBasis : Option Nat
  retained : List RetainedBasis
  deriving Repr, BEq

def SurrenderHolder.remaining (h : SurrenderHolder) := (h.retained.map (·.shares)).sum
def SurrenderHolder.given (h : SurrenderHolder) := (h.surrendered.map (·.shares)).sum

def ShareSurrender.scale (s : ShareSurrender) (k : Nat) : ShareSurrender :=
  {s with holders := s.holders.map fun h => {h with
    surrendered := h.surrendered.map (fun p => {p with basis := k*p.basis})
    retained := h.retained.map (fun p => {p with basis := k*p.basis, allocatedBasis := p.allocatedBasis.map (k*·)})}}

/-- The aggregate reallocation belongs to the surrendering holder. Separately
identified tax lots can have different bases. Infer an individual increment
only when all nonnegative allocations consistent with the register agree. -/
def retainedIncrement (budget unknown : Nat) (assigned : Option Nat) : Option Nat :=
  assigned.orElse fun _ => if budget == 0 || unknown == 1 then some budget else none

def ShareSurrender.post (s : ShareSurrender) (formationDate : Nat) :
    Except FormationReview (List SurrenderPosting) := do
  let bad := review .invalid "surrenderRegister" "§§165, 263(a), Commissioner v. Fink"
    "reconcile the holder, dates, voting shares, tax blocks and ownership of the surrendered basis"
  if s.holders.isEmpty || !(s.holders.map (·.owner)).Nodup then throw bad
  let mut out := []
  for h in s.holders do
    let parcels := h.surrendered ++ h.retained.map (·.toSurrenderParcel)
    if h.surrendered.isEmpty || !calendarDate h.date || h.date ≥ formationDate ||
        !(parcels.map (·.block)).Nodup || parcels.any (fun b =>
          b.shares == 0 || !calendarDate b.acquired || b.acquired > h.date) then throw bad
    let group := (s.holders.map fun p => p.remaining + (if p.date > h.date then p.given else 0)).sum
    let outstanding := s.outsideShares + group
    let voting := if s.jointDominance then group else h.remaining
    let proRata := s.outsideShares == 0 && s.holders.all (fun p =>
      p.date == h.date && p.given*h.remaining == h.given*p.remaining)
    let fromCourt := h.protectInvestment && (2*voting > outstanding || proRata) && h.remaining > 0
    let endDate := h.finding.bind fun f => match f with | .abandonedInvestmentStock d => some d | _ => none
    let capital := fromCourt || h.finding == some .capitalContribution
    if (capital && h.remaining == 0) || endDate.any (fun d => fromCourt || !calendarDate d ||
        calendarDate (d+1) || d < h.date || d ≥ h.date+10000) then throw bad
    let basis := (h.surrendered.map (·.basis)).sum
    let known := (h.retained.filterMap (·.allocatedBasis)).sum
    let unknown := (h.retained.filter (·.allocatedBasis.isNone)).length
    if known > basis || (capital && unknown == 0 && known != basis) ||
        (!capital && h.retained.any (·.allocatedBasis.isSome)) then throw bad
    let noLoss := capital || basis == 0
    let retained := h.retained.map fun p =>
      {block := p.block, shares := p.shares, acquired := p.acquired, exchangeLot := p.exchangeLot,
       priorBasis := p.basis, addedBasis := if noLoss then retainedIncrement (basis-known) unknown p.allocatedBasis
         else endDate.map (fun _ => 0) : RetainedBasis}
    let long := endDate.map fun d => ((h.surrendered.filter (fun b => d > b.acquired+10000)).map (·.basis)).sum
    let initial := (h.retained.map (·.basis)).sum
    -- Fink's continuing dominant-owner holding does not settle a
    -- surrender that exhausts the former owner’s shares or ends control.
    -- A §1.165-5(i) finding requires actual investment abandonment.
    let why := if capital || endDate.isSome then none else
      some (review .missing "surrenderCharacter" "§§165, 263(a), Commissioner v. Fink"
        "establish capital contribution or actual investment abandonment when retained dominance and purpose do not settle the surrender")
    let row : SurrenderPosting := {
      owner := h.owner, date := h.date, outstandingAfter := outstanding, controllingSharesAfter := voting
      surrenderedShares := h.given, surrenderedBasis := basis
      currentLoss := if noLoss then some 0 else endDate.map (fun _ => basis)
      taxDate := if capital then some h.date else endDate
      shortTermCapitalLoss := if noLoss then some 0 else long.map (basis - ·)
      longTermCapitalLoss := if noLoss then some 0 else long
      treatmentReview := why
      retainedTotalBasis := if noLoss then some (initial+basis) else endDate.map (fun _ => initial)
      retained}
    out := out ++ [row]
  return out

end Legal.USTax.Corporate
