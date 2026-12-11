import LegalProofs.USTax.Corporate.AssumedExpense

namespace Legal.USTax.Corporate

/-- A fully paid tranche of ordinary stated interest on the named issuer's bond.
The date is when this amount accrued, independently of when it was paid. -/
structure CouponAccrual where
  accruedOn : Nat
  amount : Nat
  deriving Repr, BEq

inductive BondPrincipal where
  | outstanding
  /-- Adjusted issue price immediately before the principal surrender. An
  earlier documented payment is already reflected in this balance. -/
  | surrendered (stockValue adjustedIssuePrice : Nat) (recapitalization : Bool)
  deriving Repr, BEq, Inhabited

/-- Section 1278 status and documented accrual through disposition. Amounts
are supplied separately from adjusted basis. Accrued is gross of any prior
inclusions, which must already be reflected in basis as applicable. The
marketDiscount branch covers a bond subject to §1276, without a current
inclusion election under §1278(b). -/
inductive BondMarketDiscount where
  | excluded (recordReference : String)
  | marketDiscount (recordReference : String) (asOf : Nat) (accrued previouslyIncluded : Option Nat)
  deriving Repr, BEq

/-- A documented disposition of the flat-purchased debt, independently of
the stated interest that accrued while the creditor held it. -/
inductive BondArrearsTreatment where
  | integratedSurrender
  | taxableContinuingRetirement (partialPrincipalFor1276 : Bool)
  | taxableRetirementBeforeSurrender (partialPrincipalFor1276 : Bool)
  deriving Repr, BEq

structure BondArrearsEvidence where
  instrument : Nat
  asOf : Nat
  settlementReference : String
  federalTreatmentReference : String
  treatment : BondArrearsTreatment
  residualCapitalAsset : Option Bool := none
  deriving Repr, BEq

/-- A purchased domestic issuer security with identified purchased arrears,
paid in full in separately identified ordinary shares. Opening basis includes
purchased arrears and excludes any separately tracked previously taxed interest. -/
structure DatedIssuerSecurity where
  instrument : Nat
  issuer : Nat
  purchasedOn : Nat
  holdingPeriodStart : Nat
  openingBasis : Nat
  principal : BondPrincipal
  accruals : List CouponAccrual
  /-- Whether an actual tax loss is currently deductible after applicable limitations. -/
  currentLossAllowed : Option Bool := none
  marketDiscount : Option BondMarketDiscount := none
  arrearsEvidence : Option BondArrearsEvidence := none
  deriving Repr, BEq

/-- First holding day for a direct purchase with no tacked period. -/
def firstBondHoldingDay (purchase : Nat) : Nat :=
  let year := purchase / 10000
  let month := purchase / 100 % 100
  if purchase % 100 < Legal.daysIn year month then purchase + 1
  else if month < 12 then year*10000 + (month+1)*100 + 1
  else (year+1)*10000 + 101

def DatedIssuerSecurity.purchasedArrears (s : DatedIssuerSecurity) : Nat :=
  ((s.accruals.filter (fun a => a.accruedOn < s.holdingPeriodStart)).map (·.amount)).sum

def DatedIssuerSecurity.excludedInterest (s : DatedIssuerSecurity) : Nat :=
  ((s.accruals.filter (fun a => s.holdingPeriodStart ≤ a.accruedOn)).map (·.amount)).sum

theorem couponPartition (xs : List CouponAccrual) (first : Nat) :
    ((xs.filter (fun a => a.accruedOn < first)).map (·.amount)).sum +
      ((xs.filter (fun a => first ≤ a.accruedOn)).map (·.amount)).sum =
      (xs.map (·.amount)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a.accruedOn < first
    · simp [h, Nat.not_le.mpr h, List.map_cons, List.sum_cons] <;> omega
    · simp [h, Nat.le_of_not_gt h, List.map_cons, List.sum_cons] <;> omega

def DatedIssuerSecurity.principalStock (s : DatedIssuerSecurity) : Nat :=
  match s.principal with | .outstanding => 0 | .surrendered v _ _ => v


def DatedIssuerSecurity.hasEarlierArrearsRetirement (s : DatedIssuerSecurity) : Bool :=
  s.arrearsEvidence.any (fun e => match e.treatment with
    | .taxableRetirementBeforeSurrender _ => true
    | _ => false)

/-- Stock established as exchanged for the security. The separately paid
claim on an outstanding bond needs its own characterization. -/
def DatedIssuerSecurity.propertyStock (s : DatedIssuerSecurity) : Nat :=
  match s.principal with
  | .outstanding => 0
  | .surrendered principal _ _ =>
    if s.hasEarlierArrearsRetirement then principal else principal + s.purchasedArrears

def DatedIssuerSecurity.unincludedMarketDiscount (s : DatedIssuerSecurity) : Option Nat :=
  match s.marketDiscount with
  | some (.excluded _) => some 0
  | some (.marketDiscount _ _ (some accrued) (some included)) => some (accrued-included)
  | _ => none

def DatedIssuerSecurity.integratedArrearsSurrender (s : DatedIssuerSecurity) : Bool :=
  s.arrearsEvidence.any (·.treatment == .integratedSurrender)

def DatedIssuerSecurity.continuingTaxableRetirement (s : DatedIssuerSecurity) : Option Bool := do
  let evidence ← s.arrearsEvidence
  let .taxableContinuingRetirement isPartial := evidence.treatment | none
  return isPartial

/-- A continuing bond requires a documented taxable disposition or separate
claim treatment. Market-discount evidence is needed for the taxable posting. -/
def DatedIssuerSecurity.unresolvedPurchasedClaim (s : DatedIssuerSecurity) : Bool :=
  s.principal == .outstanding && s.purchasedArrears > 0 &&
    s.continuingTaxableRetirement.all (fun partialPrincipal =>
      partialPrincipal && s.unincludedMarketDiscount.isNone)

structure PurchasedArrearsRetirementPosting where
  stockFMV : Nat
  openingBasis : Nat
  partialPrincipalFor1276 : Bool
  basisRecovered : Nat
  remainingBondBasis : Nat
  marketDiscountOrdinary : Option Nat
  remainingUnincludedDiscount : Option Nat
  totalRecognized : Nat
  otherRecognizedGain : Option Nat
  residualCapitalAsset : Option Bool
  stockBasis : Nat
  deriving Repr, BEq

/-- Section 1276(a)(3) recognizes ordinary discount out of qualifying
partial principal before applying the balance against basis. A taxable
retirement under §1271(a)(1) outside (a)(3) applies §1276(a)(1) to gain. -/
def postPurchasedArrearsRetirement (payment opening : Nat) (discount : Option Nat)
    (partialPrincipal : Bool) (capitalAsset : Option Bool) : PurchasedArrearsRetirementPosting :=
  let upfront := if partialPrincipal then min payment (discount.getD 0) else 0
  let basisRecovered := min (payment - upfront) opening
  let excess := payment - upfront - basisRecovered
  let recognized := upfront + excess
  let ordinary := if partialPrincipal then some upfront else
    if excess == 0 then some 0 else discount.map (min excess)
  let remaining := discount.bind (fun d => ordinary.map (d - ·))
  let other := ordinary.map (recognized - ·)
  ⟨payment,opening,partialPrincipal,basisRecovered,opening-basisRecovered,
    ordinary,remaining,recognized,other,
    if other.any (· > 0) then capitalAsset else none,payment⟩

theorem postPurchasedArrearsRetirement_conserves (payment opening discount : Nat)
    (partialPrincipal : Bool) (capitalAsset : Option Bool) :
    let result := postPurchasedArrearsRetirement payment opening (some discount) partialPrincipal capitalAsset
    result.basisRecovered + result.remainingBondBasis = opening ∧
      result.basisRecovered + result.totalRecognized = payment ∧
      result.marketDiscountOrdinary.getD 0 + result.otherRecognizedGain.getD 0 = result.totalRecognized ∧
      result.remainingUnincludedDiscount.getD 0 + result.marketDiscountOrdinary.getD 0 = discount := by
  cases partialPrincipal <;> dsimp [postPurchasedArrearsRetirement]
  · by_cases h : payment - min payment opening = 0 <;> simp [h] <;> omega
  · omega

def DatedIssuerSecurity.purchasedArrearsRetirement (s : DatedIssuerSecurity) :
    Option PurchasedArrearsRetirementPosting := do
  let evidence ← s.arrearsEvidence
  let isPartial ← match evidence.treatment with
    | .integratedSurrender => none
    | .taxableContinuingRetirement flag | .taxableRetirementBeforeSurrender flag => some flag
  let discount := s.unincludedMarketDiscount
  if isPartial && discount.isNone then none else
    some (postPurchasedArrearsRetirement s.purchasedArrears s.openingBasis discount isPartial
      (s.arrearsEvidence.bind (·.residualCapitalAsset)))

def DatedIssuerSecurity.scale (s : DatedIssuerSecurity) (k : Nat) : DatedIssuerSecurity :=
  {s with
    openingBasis := k*s.openingBasis
    accruals := s.accruals.map fun a => {a with amount := k*a.amount}
    marketDiscount := s.marketDiscount.map fun m => match m with
      | .excluded ref => .excluded ref
      | .marketDiscount ref date accrued included => .marketDiscount ref date (accrued.map (k*·)) (included.map (k*·))
    principal := match s.principal with
      | .outstanding => .outstanding
      | .surrendered v a r => .surrendered (k*v) (k*a) r}

inductive BondTreatment where
  | principalOutstanding | section351 | section354 | taxable
  deriving Repr, BEq

structure BondPosting where
  instrument : Nat
  treatment : BondTreatment
  principalStockValue : Nat
  purchasedArrears : Nat
  excludedInterestStock : Nat
  currentInterest : Option Nat
  propertyStockValue : Nat
  propertyBasisBefore : Nat
  propertyStockBasis : Nat
  realizedOnProperty : Int
  recognizedOnProperty : Option Int
  remainingBondBasis : Nat
  issuerGrossCancellation : Nat
  purchasedArrearsRetirement : Option PurchasedArrearsRetirementPosting := none
  deriving Repr, BEq

/-- Post the ordinary §§351/354/1001 components before the separate
§1276 analysis. On surrender, the pre-holding-period arrears stay with the
security. The issuer acquires no surviving asset. -/
def DatedIssuerSecurity.post (s : DatedIssuerSecurity) (qualifies351 : Bool)
    (included : Option Nat) : BondPosting := Id.run do
  let pre := s.purchasedArrears
  let post := s.excludedInterest
  let income := if post == 0 then some 0 else included.map (post - ·)
  let property := s.propertyStock
  let retirement := s.purchasedArrearsRetirement
  let row : BondPosting := ⟨s.instrument,.principalOutstanding,0,pre,post,income,property,
    0,0,0,some 0,retirement.elim s.openingBasis (·.remainingBondBasis),0,retirement⟩
  let .surrendered principal adjusted recap := s.principal | return row
  let principalBasis := retirement.elim s.openingBasis (·.remainingBondBasis)
  let gain := (property : Int) - principalBasis
  let rule := if recap then BondTreatment.section354 else if qualifies351 then .section351 else .taxable
  let recognized := if rule != .taxable then some 0 else if gain ≥ 0 then some gain else
    s.currentLossAllowed.map fun allowed => if allowed then gain else 0
  return {row with
    treatment := rule, principalStockValue := principal, propertyBasisBefore := principalBasis
    propertyStockBasis := if rule == .taxable then property else principalBasis
    realizedOnProperty := gain, recognizedOnProperty := recognized, remainingBondBasis := 0
    issuerGrossCancellation := adjusted-principal}

theorem DatedIssuerSecurity.interest_independent_of_control
    (s : DatedIssuerSecurity) (included : Option Nat) :
    (s.post true included).currentInterest = (s.post false included).currentInterest := by
  cases h : s.principal <;> simp [DatedIssuerSecurity.post,h]

theorem DatedIssuerSecurity.no_asset_on_surrender (s : DatedIssuerSecurity)
    (q recap : Bool) (v price : Nat) (included : Option Nat)
    (h : s.principal = .surrendered v price recap) :
    (s.post q included).remainingBondBasis = 0 := by simp [DatedIssuerSecurity.post,h]

end Legal.USTax.Corporate
