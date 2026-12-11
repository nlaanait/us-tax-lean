import LegalProofs.USTax.Corporate.Review

namespace Legal.USTax.Corporate

/-- Land is an ordinary fee interest in unimproved land. Equipment is personal
property. The two parties can put the same parcel to different uses. -/
inductive BarterKind where
  | equipment | usLand | foreignLand | usMoney | unknown
  deriving Repr, BEq, Inhabited

structure BarterUse where
  /-- Held for business or investment and not primarily for sale. -/
  relinquished : Option Bool := none
  replacement : Option Bool := none
  lossAllowed : Option Bool := none
  deriving Repr, BEq, Inhabited

/-- The referenced closing terms assign all cash paid to the owner and
all assumed debt to this swap. All issued shares are paid for solely by the
listed stock-subscription parcels, under a separate price. -/
structure BarterIndependentPrice where
  closingReference : String
  stockLots : List Nat
  deriving Repr, BEq, Inhabited

structure BarterFacts where
  surrenderedLot : Nat
  receivedLot : Nat
  surrenderedKind : BarterKind
  receivedKind : BarterKind
  transferor : BarterUse := {}
  corporation : BarterUse := {}
  unrelated : Option Bool := none
  /-- Taxpayer classification for the independent §267(b)(2) majority check. -/
  transferorIsIndividual : Option Bool := none
  foreignInterestsLikeKind : Option Bool := none
  independentPrice : Option BarterIndependentPrice := none
  deriving Repr, BEq

def BarterFacts.likeKind (f : BarterFacts) : Option Bool :=
  match f.surrenderedKind, f.receivedKind with
  | .equipment, _ | _, .equipment | .usMoney, _ | _, .usMoney => some false
  | .usLand, .usLand => some true
  | .foreignLand, .foreignLand => f.foreignInterestsLikeKind
  | .unknown, _ | _, .unknown => none
  | _, _ => some false

/-- At closing a negative finding about one element settles ineligibility.
Related-party chronology and avoidance under §1031(f) require further facts. -/
def BarterFacts.eligible (f : BarterFacts) (u : BarterUse) : Option Bool :=
  let conditions := [f.likeKind,u.relinquished,u.replacement]
  if conditions.contains (some false) then some false
  else if conditions.all (· == some true) && f.unrelated == some true then some true
  else none

structure BarterAmounts where
  recognized : Option Int
  replacementBasis : Nat
  deriving Repr, BEq

structure BarterSide where
  realized : Int
  qualifies1031 : Option Bool
  recognized : Option Int
  replacementBasis : Option Nat
  ifTaxable : Option BarterAmounts
  ifQualifying : Option BarterAmounts
  deriving Repr, BEq

/-- Arm’s-length, simultaneous property exchange. The cash leg is net and
unidirectional. Realized gain includes cash received and the basis of cash paid.
For qualifying land, §1031(b) recognizes gain up to cash received. §1031(c)
defers a loss. §1031(d) gives the replacement parcel its adjusted basis. -/
def barterSide (outgoingBasis replacementValue cashPaid cashReceived : Nat)
    (eligible lossAllowed : Option Bool) : BarterSide :=
  let cost := outgoingBasis + cashPaid
  let realized := (replacementValue + cashReceived : Nat) - (cost : Int)
  let gain := min realized.toNat cashReceived
  let ordinary : BarterAmounts := ⟨if realized ≥ 0 then some realized else
    lossAllowed.map (fun ok => if ok then realized else 0),replacementValue⟩
  let deferred : BarterAmounts := ⟨some gain,cost + gain - cashReceived⟩
  match eligible with
  | some q =>
    let result := if q then deferred else ordinary
    ⟨realized, some q, result.recognized, some result.replacementBasis, none, none⟩
  | none =>
    ⟨realized, none, if ordinary.recognized == deferred.recognized then ordinary.recognized else none,
      if ordinary.replacementBasis == deferred.replacementBasis then some ordinary.replacementBasis else none,
      some ordinary, some deferred⟩

structure BarterPosting where
  owner : Nat
  surrenderedLot : Nat
  receivedLot : Nat
  cashToOwner : Nat
  cashToCorporation : Nat
  transferor : BarterSide
  corporation : BarterSide
  liabilityAssumed : Nat := 0
  /-- Shares received as other property have their closing FMV basis under
  Reg. §1.1031(d)-1(c), or acquisition cost if §1031 does not apply. -/
  stockReceivedBasis : Option Nat := none
  deriving Repr, BEq

/-- The recognized gain and replacement basis of a qualifying owner preserve
the unrecognized appreciation or loss, including when an equalizing payment
exceeds the relinquished parcel’s basis. -/
theorem barter_deferred_difference (basis value paid received : Nat) :
    let side := barterSide basis value paid received (some true) none
    ∃ (b g : Nat), side.replacementBasis = some b ∧ side.recognized = some (g : Int) ∧
       (value : Int) - b = side.realized - g := by
  dsimp [barterSide]
  refine ⟨_,_,rfl,rfl,?_⟩
  omega

/-- When face-value domestic currency buys a parcel for its price, the buyer
takes cost basis and realizes and recognizes zero on the currency. -/
theorem cash_buyer_at_price (price : Nat) (lossAllowed : Option Bool) :
    let side := barterSide price price 0 0 (some false) lossAllowed
    side.realized = 0 ∧ side.recognized = some 0 ∧ side.replacementBasis = some price := by
  simp [barterSide]

end Legal.USTax.Corporate
