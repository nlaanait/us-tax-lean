import LegalProofs.USTax.Corporate.Review

namespace Legal.USTax.Corporate

/-- Full retirement of an identified fixed obligation. For a
recourse note the adjusted issue price includes previously accrued OID. For an
at-par nonrecourse loan the assigned shares are all of this loan's collateral. -/
inductive NoteRetirement where
  | recourse (adjustedIssuePrice : Nat) (excludedUnder108 : Option Nat)
  | nonrecoursePar (outstanding : Nat)
  deriving Repr, BEq

/-- Adjusted issue price or par balance, extra property proceeds on surrender of
nonrecourse collateral, gross discharge, and documented §108 exclusion. -/
def NoteRetirement.amounts (terms : NoteRetirement) (price : Nat) : Nat × Nat × Nat × Option Nat :=
  match terms with
  | .recourse aip ex => (aip,0,aip-price,ex)
  | .nonrecoursePar balance => (balance,balance-price,0,some 0)

/-- §1276 recharacterizes gain separately on each bond. -/
def marketDiscountIncome (realized : Option Int) (discount : Option Nat) : Option Nat :=
  if discount == some 0 || realized.any (· ≤ 0) then some 0
  else do return min (← realized).toNat (← discount)

/-- A corporate issuer repurchases a §249 convertible obligation. The optional
one-year interest figure certifies the absence of a disqualifying contingency.
Comparable premium is the amount established for the period under (d)(1);
zero is used when no comparable premium can be established under (e)(1). -/
structure ConvertibleCall where
  statedCall : Option Nat := none
  unconditionalYearInterest : Option Nat := none
  comparableCall : Nat
  provenExcessBorrowingCost : Nat
  deriving Repr, BEq

def ConvertibleCall.normal (c : ConvertibleCall) : Nat :=
  match c.statedCall, c.unconditionalYearInterest with
  | some stated, some interest => if stated ≤ interest then stated else c.comparableCall
  | _, _ => c.comparableCall

/-- §1276(b)(1) ratable accrual for a qualifying market-discount bond. The
holding period here ends no later than maturity. An election, defaulted bond,
or special OID accrual can instead use the separately established accrued amount. -/
structure RatableMarketDiscount where
  discountAtAcquisition : Nat
  daysHeld : Nat
  daysToMaturity : Nat
  previouslyAccounted : Nat
  deriving Repr, BEq

structure FounderNote where
  claimId : Nat
  retirement : NoteRetirement
  /-- Share FMV paid for this claim including the separately identified interest. -/
  shareValue : Nat
  interestPaid : Nat
  priorInterestIncome : Nat
  holderBasis : Option Nat := none
  /-- Remaining accrued market discount under §1276 after amounts previously included.
  Use zero when there is no market discount. -/
  accruedMarketDiscount : Option Nat := none
  ratableDiscount : Option RatableMarketDiscount := none
  /-- Character of the remaining realization after special ordinary-income rules.
  A capital loss is reported before limitations on recognition or deduction. -/
  residualCapital : Option Bool := none
  deductiblePremium : Option Nat := none
  convertibleCall : Option ConvertibleCall := none
  deriving Repr, BEq

structure FounderNotePosting where
  claimId : Nat
  retirementPrice : Nat
  propertyProceeds : Nat
  grossCancellation : Nat
  taxableCancellation : Option Nat
  premium : Nat
  premiumCeiling : Nat
  deductiblePremium : Option Nat
  interestIncome : Nat
  holderRealized : Option Int
  ordinaryMarketDiscount : Option Nat
  ordinaryResidual : Option Int
  capitalResidual : Option Int
  deriving Repr, BEq

def assessFounderNote (n : FounderNote) : Except FormationReview FounderNotePosting := do
  if n.priorInterestIncome > n.interestPaid || n.interestPaid > n.shareValue then
    throw (review .invalid "noteInterest" "Reg. §1.446-2" "reconcile interest paid and the portion previously included with this claim's share payment")
  let price := n.shareValue - n.interestPaid
  let (issue,extra,discharge,exclusion) := n.retirement.amounts price
  if exclusion.any (· > discharge) then
    throw (review .invalid "noteDischargeExclusion" "§108" "this note's exclusion exceeds its gross cancellation")
  let premium := price-issue
  let ceiling ← match n.convertibleCall with
    | none => pure premium
    | some c => do
      if c.provenExcessBorrowingCost > premium - c.normal then
        throw (review .invalid "convertibleBorrowingProof" "§249, Reg. §1.249-1(e)" "the demonstrated borrowing-cost exception exceeds the premium above a normal call")
      pure (min premium c.normal + c.provenExcessBorrowingCost)
  if n.deductiblePremium.any (· > ceiling) then
    throw (review .invalid "notePremiumDeduction" "Reg. §1.163-7(c)" "current deduction exceeds this note's permitted premium")
  let realized := n.holderBasis.map fun b => (price : Int)-b
  let discount ← match n.ratableDiscount with
    | none => pure n.accruedMarketDiscount
    | some d => do
      if n.accruedMarketDiscount.isSome || d.daysToMaturity == 0 || d.daysHeld > d.daysToMaturity then
        throw (review .invalid "noteDiscountPeriod" "§1276(b)(1)" "use one accrual method and a valid holding period ending by maturity")
      let accrued ← allocateAmount d.discountAtAcquisition d.daysHeld d.daysToMaturity
      if d.previouslyAccounted > accrued then
        throw (review .invalid "noteDiscountHistory" "§1276(a)(3), (b)" "previously accounted market discount exceeds accrued discount on this bond")
      pure (some (accrued-d.previouslyAccounted))
  let ordinary := marketDiscountIncome realized discount
  let remainder := do return (← realized) - ((← ordinary) : Int)
  let residual := fun (capital : Bool) => if remainder == some 0 || n.residualCapital == some (!capital)
    then some 0 else if n.residualCapital == some capital then remainder else none
  return {
    claimId := n.claimId, retirementPrice := price, propertyProceeds := n.shareValue + extra,
    grossCancellation := discharge, taxableCancellation := if discharge == 0 then some 0 else exclusion.map (discharge-·),
    premium, premiumCeiling := ceiling, deductiblePremium := if ceiling == 0 then some 0 else n.deductiblePremium,
    interestIncome := n.interestPaid-n.priorInterestIncome, holderRealized := realized,
    ordinaryMarketDiscount := ordinary, ordinaryResidual := residual false, capitalResidual := residual true}

end Legal.USTax.Corporate
