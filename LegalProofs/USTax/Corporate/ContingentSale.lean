import LegalProofs.USTax.Corporate.Installment

namespace Legal.USTax.Corporate

/-- 2025, calendar years. Fixed terms use one entry per payment year. Nonuniform entries require
review of the contractual formula and its authority. A forecast is an
established eligible election under Reg. §15a.453-1(c)(6). -/
inductive ContingentTerms where
  | maximum (grossPrice : Nat)
  | fixedTerm (firstYear : Nat) (weights : List Nat)
  | indefinite (saleEstablished : Option Bool)
  | incomeForecast (totalPayments : Nat)
  deriving Repr, BEq

structure EarnoutYear where
  year : Nat
  /-- Price collected after closing. The separate interest amount excludes price. -/
  principal : Nat
  interest : Nat
  /-- Cumulative maximum price, or revised remaining forecast including this year's payments. -/
  revisedAmount : Option Nat := none
  deriving Repr, BEq

/-- Findings about the whole right in an asserted §453(g) sale. Contractual
deferred payments establish the installment-sale timing requirement. -/
structure ControlledContingentFacts where
  whollyContingent : Bool
  paymentAfterSaleYear : Bool
  closingFMVAscertainable : Bool
  deriving Repr, BEq

inductive ClosedRightCharacter where
  | ordinary | capitalShortTerm | capitalLongTerm
  deriving Repr, BEq

/-- Evidence of the particular valued nondebt right and its full surrender. -/
structure ClosedContingentLossEvidence where
  recordReference : String
  /-- Affirmative sale and closing-date valuation findings for a nondebt right. -/
  nondebtClosedTransaction : Bool
  closingLossAllowed : Bool
  closingCharacter : ClosedRightCharacter
  settlementDate : Nat
  settlementCharacter : ClosedRightCharacter
  settlementLossAllowed : Option Bool := none
  /-- The final buyer cost consists solely of the same cash principal outlays. -/
  buyerCashCostOnly : Bool := false
  deriving Repr, BEq

structure ClosedContingentLossPosting where
  lot : Nat
  closingDate : Nat
  closingAmountRealized : Nat
  closingRealized : Int
  closingRecognized : Int
  closingCharacter : ClosedRightCharacter
  rightBasis : Nat
  buyerInitialBasis : Option Nat
  settlementDate : Nat
  settlementPrincipal : Nat
  settlementRealized : Int
  settlementRecognized : Option Int
  settlementCharacter : ClosedRightCharacter
  interestByYear : List (Nat × Nat)
  buyerFinalBasis : Option Nat
  deriving Repr, BEq

structure Earnout where
  lot : Nat
  /-- Transfer-date value of the seller's right to future payments, including fixed deferred
  installments in the same contract. The legal price cap is a separate input. -/
  rightValue : Option Nat
  qualifyingDebt : Nat
  sellingCosts : Nat
  recapture : Nat
  terms : ContingentTerms
  years : List EarnoutYear
  /-- Documented termination/worthlessness in the last reported year. -/
  ended : Bool
  /-- Independently established amount included in buyer's initial cost for this right. -/
  buyerRightCost : Option Nat := none
  relatedBuyer : Option RelatedBuyer453 := none
  /-- Lower endpoint when rightValue is the upper closing FMV. The supported
  sensitivity case shifts closing FMV between this right and the issued stock. -/
  rightValueLower : Option Nat := none
  controlledContingentFacts : Option ControlledContingentFacts := none
  /-- Traced fixed cash paid for the independently priced parcel.
  A valued right and qualifying assumed debt can complete that same price. -/
  fixedCashAtClosing : Option Nat := none
  closedLoss : Option ClosedContingentLossEvidence := none
  deriving Repr, BEq

def Earnout.barred453g (e : Earnout) : Bool :=
  e.relatedBuyer.any (fun r => r.ordinary1239 && !r.avoidanceExceptionEstablished)

/-- Amount of independently valued consideration in the payment contract. -/
def Earnout.valuedRightAmount (e : Earnout) : Nat := e.rightValue.getD 0

def Earnout.tracedUnvaluedRight (e : Earnout) : Bool :=
  e.fixedCashAtClosing.isSome && e.rightValueLower.isNone &&
    e.barred453g &&
    e.controlledContingentFacts.any (fun f =>
      f.whollyContingent && f.paymentAfterSaleYear && !f.closingFMVAscertainable)

/-- Assign each payment contract to the leg that transfers its parcel. -/
def splitEarnoutsByLot (lots : List Nat) (rights : List Earnout) :=
  rights.partition (fun e => lots.contains e.lot)

/-- The two legs account for every monetary amount once, including the
right's closing value and its allocated qualifying mortgage. -/
theorem splitEarnoutsByLot_conserves (lots : List Nat) (rights : List Earnout) (amount : Earnout → Nat) :
    let (covered,other) := splitEarnoutsByLot lots rights
    (covered.map amount).sum + (other.map amount).sum = (rights.map amount).sum := by
  simpa [splitEarnoutsByLot, Function.comp_def, List.map_append] using
    ((List.filter_append_perm (fun e : Earnout => lots.contains e.lot) rights).map amount).sum_nat

theorem splitEarnoutsByLot_membership (lots : List Nat) (rights : List Earnout) (e : Earnout) :
    (e ∈ (splitEarnoutsByLot lots rights).1 ↔ e ∈ rights ∧ lots.contains e.lot = true) ∧
    (e ∈ (splitEarnoutsByLot lots rights).2 ↔ e ∈ rights ∧ lots.contains e.lot = false) := by
  simp [splitEarnoutsByLot]

/-- Bounds on the gain component of separately traced closing cash. Ratable
basis applied to the cash cannot exceed the total basis and selling costs.
The bounds need not be attainable under the ultimate allocation. -/
structure RelatedContingentCashComponent where
  lot : Nat
  sellerPropertyBasis : Nat
  closingCashGainLower : Nat
  closingCashGainUpper : Nat
  deriving Repr, BEq

def relatedClosingCash (lot basis sellingCosts cash : Nat) : RelatedContingentCashComponent :=
  ⟨lot, basis, cash - (basis + sellingCosts), cash⟩

theorem relatedClosingCash_bounds (lot basis sellingCosts cash applied : Nat)
    (available : applied ≤ basis + sellingCosts) :
    (relatedClosingCash lot basis sellingCosts cash).closingCashGainLower ≤ cash - applied ∧
    cash - applied ≤ (relatedClosingCash lot basis sellingCosts cash).closingCashGainUpper := by
  simp only [relatedClosingCash]
  omega

/-- Sale-year gain attributable to price principal in a cash-only sale with an
unascertainable right. The annual records exclude closing cash and interest. -/
structure RelatedSaleYearCash where
  lot : Nat
  year : Nat
  closingCash : Nat
  postClosingPrincipal : Nat
  sellerBasisWithCosts : Nat
  saleYearPrincipalGainLower : Nat
  saleYearPrincipalGainUpper : Nat
  deriving Repr, BEq

def relatedSaleYearCash (lot year closing other basis costs : Nat) : RelatedSaleYearCash :=
  ⟨lot,year,closing,other,basis+costs,closing+other-(basis+costs),closing+other⟩

theorem relatedSaleYearCash_bounds (lot year closing other basis costs applied : Nat)
    (available : applied ≤ basis + costs) :
    let r := relatedSaleYearCash lot year closing other basis costs
    r.saleYearPrincipalGainLower ≤ closing + other - applied ∧
    closing + other - applied ≤ r.saleYearPrincipalGainUpper ∧
    (0 < r.saleYearPrincipalGainLower ↔ basis + costs < closing + other) := by
  simp only [relatedSaleYearCash]
  omega

/-- Actual price receipts with bounds for their positive recognized gain
component. The annual and cumulative bounds use the same total pool of
adjusted basis and selling costs. A bound is not a ratable allocation. -/
structure RelatedContingentCollectionYear where
  lot : Nat
  year : Nat
  principal : Nat
  cumulativePrincipal : Nat
  sellerBasisWithCosts : Nat
  principalGainLower : Nat
  principalGainUpper : Nat
  cumulativePrincipalGainLower : Nat
  cumulativePrincipalGainUpper : Nat
  deriving Repr, BEq

def relatedContingentCollectionYear (lot year principal through budget : Nat) :
    RelatedContingentCollectionYear :=
  ⟨lot, year, principal, through, budget, principal-budget, principal, through-budget, through⟩

/-- The cumulative lower bound cannot spend the same basis a second time.
Applications are limited to price when measuring the positive gain component. -/
theorem relatedContingentCollectionYear_bounds (lot year earlier principal budget prior applied : Nat)
    (priorPaid : prior ≤ earlier) (paid : applied ≤ principal) (basis : prior + applied ≤ budget) :
    let y := relatedContingentCollectionYear lot year principal (earlier+principal) budget
    y.principalGainLower ≤ principal-applied ∧ principal-applied ≤ y.principalGainUpper ∧
    y.cumulativePrincipalGainLower ≤ (earlier-prior)+(principal-applied) ∧
    (earlier-prior)+(principal-applied) ≤ y.cumulativePrincipalGainUpper := by
  simp only [relatedContingentCollectionYear]
  omega

/-- Closing cash is counted once. The annual ledger supplies post-closing
principal exclusive of interest, beginning with a completed sale-year row. -/
def relatedContingentCollectionYears (lot saleYear closing basis costs : Nat)
    (years : List EarnoutYear) : List RelatedContingentCollectionYear :=
  (years.foldl (init := (closing, [])) fun (through, rows) row =>
    let total := through+row.principal
    if row.year == saleYear then (total,rows)
    else (total,relatedContingentCollectionYear lot row.year row.principal total (basis+costs) :: rows)
  ).2.reverse

/-- Every reported year of a traced zero-basis contract has an exact seller
amount, both for that year and cumulatively from closing. -/
theorem relatedContingent_zeroBasis_years (lot saleYear closing : Nat) (years : List EarnoutYear) :
    ∀ row ∈ relatedContingentCollectionYears lot saleYear closing 0 0 years,
      row.principalGainLower = row.principal ∧ row.principalGainUpper = row.principal ∧
      row.cumulativePrincipalGainLower = row.cumulativePrincipal ∧
      row.cumulativePrincipalGainUpper = row.cumulativePrincipal := by
  let exactYear := fun row : RelatedContingentCollectionYear =>
    row.principalGainLower = row.principal ∧ row.principalGainUpper = row.principal ∧
    row.cumulativePrincipalGainLower = row.cumulativePrincipal ∧
    row.cumulativePrincipalGainUpper = row.cumulativePrincipal
  let step := fun (acc : Nat × List RelatedContingentCollectionYear) (row : EarnoutYear) =>
    let total := acc.1 + row.principal
    if row.year == saleYear then (total,acc.2)
    else (total,relatedContingentCollectionYear lot row.year row.principal total 0 :: acc.2)
  have invariant (ys : List EarnoutYear) (acc : Nat × List RelatedContingentCollectionYear)
      (valid : ∀ r ∈ acc.2, exactYear r) : ∀ r ∈ (ys.foldl step acc).2, exactYear r := by
    induction ys generalizing acc with
    | nil => exact valid
    | cons hd tl ih =>
      apply ih
      dsimp only [step]
      split
      · exact valid
      · simp [exactYear,relatedContingentCollectionYear] at valid ⊢
        exact valid
  intro row member
  apply invariant years (closing,[]) (by simp) row
  simpa [relatedContingentCollectionYears,step] using member

structure RelatedContingentClosing where
  lot : Nat
  sellerPropertyBasis : Nat
  cash : Nat
  rightFMV : Nat
  sellingCosts : Nat
  ordinaryGain1239 : Nat
  sellerRightBasis : Nat
  buyerPropertyBasis : Option Nat
  deriving Repr, BEq

structure EarnoutYearPosting where
  year : Nat
  principalPayments : Nat
  interestIncome : Nat
  basisRecovered : Nat
  gain : Nat
  /-- Separate from recognized gain pending applicable loss character and limits. -/
  terminalLossBeforeLimits : Nat
  remainingBasis : Nat
  ordinaryGain1239 : Option Nat
  deriving Repr, BEq

structure EarnoutPosting where
  lot : Nat
  openingPayment : Nat
  deemedDebtPayment : Nat
  immediateRecapture : Nat
  closingGain : Nat
  buyerCostAtClosing : Option Nat
  years : List EarnoutYearPosting
  fixedNoteBasisAtIssue : Option Nat := none
  deriving Repr, BEq

def contingentIssue := review .gap "contingentInstallment" "Reg. §15a.453-1(c)" "resolve the sale, interest, special basis method or interaction affecting this contingent price"

def Earnout.scale (e : Earnout) (k : Nat) : Earnout :=
  {e with
    rightValue := e.rightValue.map (k*·), rightValueLower := e.rightValueLower.map (k*·),
    fixedCashAtClosing := e.fixedCashAtClosing.map (k*·),
    qualifyingDebt := k*e.qualifyingDebt,
    sellingCosts := k*e.sellingCosts, recapture := k*e.recapture, buyerRightCost := e.buyerRightCost.map (k*·)
    terms := match e.terms with
      | .maximum n => .maximum (k*n)
      | .incomeForecast n => .incomeForecast (k*n)
      | t => t
    years := e.years.map fun y => {y with
      principal := k*y.principal, interest := k*y.interest, revisedAmount := y.revisedAmount.map (k*·)}}

def Earnout.terminalYear (e : Earnout) (y : Nat) : Bool :=
  (e.ended && (e.years.getLast?.map (·.year)) == some y) ||
  match e.terms with
  | .fixedTerm first weights => y+1 == first+weights.length
  | _ => false

/-- Apply the recorded year-end maximum before checking cumulative principal.
Interest is stated separately and does not consume a selling-price cap. -/
private def checkedMaximumReceipt (originalYear : Bool) (ceiling cumulativePrice : Nat)
    (revision : Option Nat) : Except FormationReview Nat := do
  if revision.any (fun n => originalYear || n > ceiling) then
    throw (review .invalid "earnoutRevision" "Reg. §15a.453-1(c)(2)" "supply the original year-end maximum and only subsequent reductions")
  let revised := revision.getD ceiling
  if revised < cumulativePrice then
    throw (review .invalid "earnoutReceipts" "Reg. §15a.453-1(c)(2)" "total principal and excluded mortgage cannot exceed the revised gross maximum")
  return revised

def contingentClosingPriceIssue := review .invalid "earnoutClosingPrice" "§§1001, 453, Reg. §15a.453-1(c)"
  "reconcile the identified parcel's fixed cash, qualifying assumed debt and valued right against the actual purchase price and the separately priced consideration"

def contingentClosingPriceMissing := review .missing "earnoutClosingPriceEvidence" "§§1001, 453, Reg. §15a.453-1(c)"
  "establish the right's closing value or the fixed cash and unvalued-right findings; for a mixed price, establish whether a reported note is already included in the right's value and identify the parcel consideration allocated to stock"

def validateEarnoutRecords (e : Earnout) (saleYear value basis : Nat)
    (requireCollectionRecords := true) : Except FormationReview Unit := do
  if e.valuedRightAmount+e.qualifyingDebt > value || e.recapture > value-(basis+e.sellingCosts) ||
      (requireCollectionRecords && e.years.isEmpty) ||
      (e.years.map (·.year)) != (List.range e.years.length).map (saleYear+·) then
    throw (review .invalid "earnoutRecords" "§453, Reg. §15a.453-1(c)" "reconcile consideration, recapture and one payment record per completed year beginning with the sale year")
  if e.relatedBuyer.any (fun r => r.totalValue == 0 || r.ownedValue > r.totalValue) then
    throw (review .invalid "earnoutBuyer" "§453(g), §1239" "supply valid related buyer ownership measurements")
def validateEarnout (e : Earnout) (saleYear value basis : Nat)
    (requireCollectionRecords := true) (otherClosingConsideration : Nat := 0) :
    Except FormationReview Unit := do
  validateEarnoutRecords e saleYear value basis requireCollectionRecords
  let fixedPrice : Option Nat ← match e.rightValue, e.fixedCashAtClosing with
    | some right, none => pure (some (value-right))
    | some right, some cash =>
      if cash + e.qualifyingDebt + right + otherClosingConsideration != value then throw contingentClosingPriceIssue
      pure (some (cash + e.qualifyingDebt + otherClosingConsideration))
    | none, some cash =>
      if cash + e.qualifyingDebt > value || !e.tracedUnvaluedRight then throw contingentIssue
      pure (some (cash + e.qualifyingDebt))
    | none, none => pure none
  if e.ended && e.years.length ≤ 1 && !e.tracedUnvaluedRight then throw contingentIssue
  match e.terms with
  | .maximum cap =>
    let controlled := e.barred453g && e.controlledContingentFacts.any (·.paymentAfterSaleYear)
    if cap == 0 || cap < fixedPrice.getD e.qualifyingDebt || (controlled && fixedPrice == some cap) then
      throw (review .invalid "earnoutCap" "Reg. §15a.453-1(c)(2)" "maximum gross selling price must cover fixed consideration and leave room for any stated deferred price")
    if fixedPrice.isSome && !e.barred453g && cap ≤ basis+e.sellingCosts && e.closedLoss.isNone then
      throw {contingentIssue with message :=
        "The original maximum cannot produce an installment gain. Establish whether the valued right is nondebt property included at closing under §1001 or a debt instrument subject to issue-price rules, the loss allowance, and the dated final settlement and its character."}
    if e.barred453g || fixedPrice.isNone then
      let mut ceiling := cap
      -- With no closing price yet, impossible cumulative receipts can
      -- still be rejected using qualifying debt as the known lower bound.
      let mut paid := fixedPrice.getD e.qualifyingDebt
      for y in e.years do
        paid := paid+y.principal
        ceiling ← checkedMaximumReceipt (y.year == saleYear) ceiling paid y.revisedAmount
  | .fixedTerm first ws =>
    if ws.isEmpty || ws.any (· == 0) || first < saleYear || first+ws.length ≤ saleYear+1 ||
        saleYear+e.years.length > first+ws.length ||
        (fixedPrice.isNone && e.years.any (fun y => y.revisedAmount.isSome || (y.year < first && y.principal > 0))) then
      throw (review .invalid "earnoutTerm" "Reg. §15a.453-1(c)(3)" "specify the payment years, positive contractual weights and a report ending within the term")
  | .indefinite none => throw (review .missing "earnoutSaleFinding" "Reg. §15a.453-1(c)(4)" "establish whether the indefinite arrangement is a sale or a royalty or rent")
  | .indefinite (some true) => pure ()
  | .indefinite (some false) => throw contingentIssue
  | .incomeForecast n => if n == 0 then throw contingentIssue

  if e.qualifyingDebt != 0 && !e.tracedUnvaluedRight then
    match e.terms with
    | .maximum _ => pure ()
    | _ => throw contingentIssue
  if fixedPrice.isNone then throw contingentClosingPriceMissing

/-- Available basis allocated to actual receipts. A low payment cannot create
an interim loss. A concluded obligation exposes any residual loss separately. -/
def earnoutRecovery (payment allowance : Nat) := min payment allowance

def earnoutRecognized (recapture payment recovered : Nat) := recapture + (payment - recovered)

theorem earnoutRecognized_conserves (recapture payment recovered : Nat)
    (h : recovered ≤ payment) :
    earnoutRecognized recapture payment recovered + recovered = recapture + payment := by
  unfold earnoutRecognized
  omega

theorem earnoutRecovery_conserves (payment allowance remaining : Nat) (h : allowance ≤ remaining) :
    earnoutRecovery payment allowance + (remaining - earnoutRecovery payment allowance) = remaining := by
  unfold earnoutRecovery
  omega

/-- For a stated maximum the basis share is proportional to the remaining
collectible price, capped at the payment when unrecovered basis exceeds price. -/
def maximumBasisShare (basis price principal : Nat) :=
  allocateAmount (min price basis) principal price

theorem maximumBasisShare_ratable (basis price principal recovered : Nat) (h : 0 < price) :
    maximumBasisShare basis price principal = .ok recovered ↔
      min price basis * principal = recovered * price :=
  allocateAmount_iff _ _ _ _ h

theorem maximumBasisShare_fullyRecovers (basis price principal : Nat)
    (positivePrice : 0 < price) (noGainAtMaximum : price ≤ basis) :
    maximumBasisShare basis price principal = .ok principal := by
  apply (maximumBasisShare_ratable _ _ _ _ positivePrice).mpr
  rw [Nat.min_eq_left noGainAtMaximum, Nat.mul_comm]

/-- Ordinary fixed periods allocate the initial pool by the stated contractual
weights (or equally when uniform), carrying unused allowance forward. -/
def annualFixedAllowance (initial carry year start : Nat) (ws : List Nat) :=
  carry + (if year < start then 0 else initial * ws.getD (year - start) 0 / ws.sum)

private theorem allocateAmount_quotient {n w d a : Nat} (h : allocateAmount n w d = .ok a) :
    a = n*w/d := by
  by_cases hd : d = 0
  · subst d
    by_cases hn : n = 0
    · subst n
      cases h
      simp
    · simp [allocateAmount, hn] at h
      cases h
  have pos := Nat.pos_of_ne_zero hd
  have eq := (allocateAmount_iff n w d a pos).mp h
  rw [eq, Nat.mul_div_cancel _ pos]

/-- Each year's closing pool reconciles to its opening pool, including any
loss separately exposed at termination. The ledger is in chronological order. -/
inductive RecoveryLedger (terms : ContingentTerms) (terminal : Nat → Bool) (initial : Nat) : List EarnoutYearPosting → Nat → Nat → Prop where
  | opening : RecoveryLedger terms terminal initial [] initial 0
  | post {rows pool carry nextCarry} (prior : RecoveryLedger terms terminal initial rows pool carry) (row : EarnoutYearPosting)
      (balance : row.basisRecovered + row.terminalLossBeforeLimits + row.remainingBasis = pool)
      (release : row.terminalLossBeforeLimits = if terminal row.year then pool-row.basisRecovered else 0)
      (closed : terminal row.year = true → row.remainingBasis = 0)
      (annual : ∀ start ws, terms = .fixedTerm start ws →
        let allowance := annualFixedAllowance initial carry row.year start ws
        row.basisRecovered = min pool (min row.principalPayments allowance) ∧
        nextCarry = allowance - row.basisRecovered) :
      RecoveryLedger terms terminal initial (rows ++ [row]) row.remainingBasis nextCarry

theorem RecoveryLedger.total {terms terminal initial rows pool carry} (ledger : RecoveryLedger terms terminal initial rows pool carry) :
    (rows.map (fun r => r.basisRecovered + r.terminalLossBeforeLimits)).sum + pool = initial := by
  induction ledger with
  | opening => simp
  | post prior row balance release closed annual ih => simp only [List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]; omega

private def certifiedEarnoutFlows (e : Earnout) (saleYear basis closingPrice : Nat)
    (buyerCost : Option Nat) (closedIn : Option Nat := none) (allowPreTermOpening : Bool := false) :
    Except FormationReview
      {p : EarnoutPosting // ∃ pool carry, RecoveryLedger e.terms (fun year => closedIn == some year || e.terminalYear year)
        (basis + e.sellingCosts + e.recapture - min e.qualifyingDebt (basis + e.sellingCosts + e.recapture))
        p.years pool carry ∧ (p.years.map (·.interestIncome)).sum = (e.years.map (·.interest)).sum} := do
  let adjusted := basis + e.sellingCosts + e.recapture
  let debtRecovery := min e.qualifyingDebt adjusted
  let initial := adjusted-debtRecovery
  let deemed := e.qualifyingDebt-debtRecovery
  let opening := closingPrice+deemed
  let terminal := fun year => closedIn == some year || e.terminalYear year
  let Ledger := {s : List EarnoutYearPosting × Nat × Nat // RecoveryLedger e.terms terminal initial s.1 s.2.1 s.2.2}
  let rec post (ledger : Ledger) (paid ceiling closingGain : Nat) (years : List EarnoutYear) :
      Except FormationReview {p : EarnoutPosting // ∃ pool carry,
        RecoveryLedger e.terms terminal initial p.years pool carry ∧
        (p.years.map (·.interestIncome)).sum =
          (ledger.val.1.map (·.interestIncome)).sum + (years.map (·.interest)).sum} := do
    match hy : years with
    | [] => return ⟨⟨e.lot,opening,deemed,e.recapture,closingGain,buyerCost,ledger.val.1,none⟩,
        ledger.val.2.1, ledger.val.2.2, ledger.property, by simp [hy]⟩
    | y :: rest =>
      let mut ceiling := ceiling
      let mut closingGain := closingGain
      let remaining := ledger.val.2.1
      let carry := ledger.val.2.2
      let first := y.year == saleYear
      let atClose := if first then opening else 0
      let payment := atClose+y.principal
      let ratio := match e.terms with | .maximum _ | .incomeForecast _ => true | _ => false
      let allowed : {a : Nat // ∀ start ws, e.terms = .fixedTerm start ws →
          a = annualFixedAllowance initial carry y.year start ws} ← match ht : e.terms with
        | .maximum _ => do
          ceiling ← checkedMaximumReceipt first ceiling (paid+payment+debtRecovery) y.revisedAmount
          pure ⟨ceiling-debtRecovery-paid, by simp [ht]⟩
        | .fixedTerm start weights => do
          -- A separately fixed disposition-year payment can precede
          -- the opening of a controlled contingent term. Contingent
          -- principal itself must still fall inside the reported term.
          if y.revisedAmount.isSome ||
              (y.year < start && (y.principal > 0 || (!allowPreTermOpening && atClose > 0))) then
            throw (review .invalid "earnoutPaymentYear" "Reg. §15a.453-1(c)(3)" "fixed-term principal must fall within the stated term without a price revision")
          let share := if y.year < start then 0 else weights.getD (y.year - start) 0
          match ha : allocateAmount initial share weights.sum with
          | .error why => throw why
          | .ok part =>
            pure ⟨carry + part, by
              intro start' ws eq
              rw [ht] at eq
              cases eq
              rw [allocateAmount_quotient ha]
              by_cases early : y.year < start <;> simp [annualFixedAllowance, share, early]⟩
        | .indefinite _ => do
          if y.revisedAmount.isSome then throw contingentIssue
          pure ⟨← allocateAmount remaining 1 (max 1 (15-(y.year-saleYear))), by simp [ht]⟩
        | .incomeForecast _ => do
          if first && y.revisedAmount.isSome then throw contingentIssue
          ceiling := y.revisedAmount.getD ceiling
          if payment > ceiling || (ceiling == 0 && remaining > 0 && !e.ended) then throw contingentIssue
          pure ⟨ceiling, by simp [ht]⟩
      let allowance := allowed.val
      let basisFor := fun n => if ratio then
        maximumBasisShare remaining allowance n
        else pure (earnoutRecovery n allowance)
      let raw ← if ratio then maximumBasisShare remaining allowance payment else pure 0
      let recovered := min remaining (if ratio then raw else earnoutRecovery payment allowance)
      if first then closingGain := e.recapture + atClose - (← basisFor atClose)
      let nextCarry := allowance-recovered
      let residual := remaining-recovered
      let loss := if terminal y.year then residual else 0
      let gain := earnoutRecognized (if first then e.recapture else 0) payment recovered
      let row : EarnoutYearPosting := ⟨y.year,payment,y.interest,recovered,gain,loss,residual-loss,
        e.relatedBuyer.map fun f => if f.ordinary1239 then gain else 0⟩
      have balance : row.basisRecovered + row.terminalLossBeforeLimits + row.remainingBasis = remaining := by
        dsimp only [row]
        have hr : recovered ≤ remaining := Nat.min_le_left _ _
        have hl : loss ≤ residual := by simp [loss]; split <;> omega
        dsimp only [residual] at *
        omega
      let next : Ledger := ⟨(ledger.val.1 ++ [row], row.remainingBasis, nextCarry), .post ledger.property row balance rfl (by
          intro h
          simp [row, loss, h]) (by
          intro start ws ht
          have hr : ratio = false := by simp [ratio, ht]
          simp [row, recovered, nextCarry, hr, earnoutRecovery, allowance, allowed.property start ws ht, carry, remaining])⟩
      if let .incomeForecast _ := e.terms then ceiling := ceiling-payment
      let result ← post next (paid+payment) ceiling closingGain rest
      return ⟨result.val, by
        obtain ⟨pool,carry,h,total⟩ := result.property
        exact ⟨pool,carry,h,by simpa [hy,next,row,Nat.add_assoc] using total⟩⟩
  let ceiling := match e.terms with | .maximum n | .incomeForecast n => n | _ => 0
  let result ← post ⟨([], initial, 0), .opening⟩ 0 ceiling 0 e.years
  return ⟨result.val, by simpa using result.property⟩

private def postEarnoutFlows (e : Earnout) (saleYear basis closingPrice : Nat)
    (buyerCost : Option Nat) (closedIn : Option Nat := none) (allowPreTermOpening : Bool := false) :=
  (certifiedEarnoutFlows e saleYear basis closingPrice buyerCost closedIn allowPreTermOpening).map Subtype.val

def controlledAllocationUnsupported (e : Earnout) (saleYear basis fixed : Nat) : Bool :=
  -- Equal, contract-weighted and forecast recovery all allocate zero
  -- when the seller has no adjusted basis, expense or recapture.
  e.qualifyingDebt != 0 || (basis + e.sellingCosts + e.recapture > 0 && match e.terms with
    | .fixedTerm start ws => ws.any (fun w => some w != ws.head?) || (saleYear < start && fixed > 0)
    | .incomeForecast _ => true
    | _ => false)

/-- §453(g)(1)(B)(ii) requires ratable recovery. Reg. §15a.453-1(c)(3)
gives installment-method examples with equal years and with a varying
contract formula. A covered related sale instead uses mandatory current
recognition for fixed amounts under §453(g)(1)(B)(i). Keep the competing
allocation open where the two methods diverge. -/
def controlledAllocationIssue := review .gap "controlledContingentRatable" "§453(g)(1)(B)(i)–(ii), Reg. §15a.453-1(c)"
  "determine the mandatory ratable recovery schedule: whether contract weights, consideration before the contingent period, assumed debt, or a forecast alters the annual basis allocated under §453(g)(1)(B)(ii)"

/-- Fixed sale consideration enters the disposition-year computation. Only
collections on the unvalued right enter later principal payments. -/
def postControlledFlows (e : Earnout) (saleYear basis cash : Nat) : Except FormationReview EarnoutPosting :=
  if controlledAllocationUnsupported e saleYear basis cash then .error controlledAllocationIssue else
    postEarnoutFlows e saleYear basis cash ((e.buyerRightCost.filter (· == 0)).map (cash + ·))
      (allowPreTermOpening := basis + e.sellingCosts + e.recapture == 0)

private theorem postControlledFlows_ledger_interest {e : Earnout} {year basis fixed : Nat} {p : EarnoutPosting}
    (h : postControlledFlows e year basis fixed = .ok p) :
    ∃ pool carry, RecoveryLedger e.terms e.terminalYear (basis + e.sellingCosts + e.recapture) p.years pool carry ∧ (p.years.map (·.interestIncome)).sum = (e.years.map (·.interest)).sum := by
  unfold postControlledFlows at h
  split at h
  · contradiction
  next supported =>
    have debt : e.qualifyingDebt = 0 := by
      simp [controlledAllocationUnsupported] at supported
      exact supported.1
    unfold postEarnoutFlows at h
    cases hc : certifiedEarnoutFlows e year basis fixed ((e.buyerRightCost.filter (· == 0)).map (fixed + ·))
        none (basis + e.sellingCosts + e.recapture == 0) with
    | error r => simp [hc, Except.map] at h
    | ok result =>
      simp [hc, Except.map] at h
      subst p
      simpa [debt] using result.property

theorem postControlledFlows_ledger {e : Earnout} {year basis fixed : Nat} {p : EarnoutPosting}
    (h : postControlledFlows e year basis fixed = .ok p) :
    ∃ pool carry, RecoveryLedger e.terms e.terminalYear (basis + e.sellingCosts + e.recapture) p.years pool carry := by
  obtain ⟨pool,carry,ledger,_⟩ := postControlledFlows_ledger_interest h
  exact ⟨pool,carry,ledger⟩

/-- When the adjusted opening pool is zero, no annual recovery method
can take basis from a payment, release a terminal loss, or leave a remainder. -/
theorem RecoveryLedger.zeroRows {terms terminal rows pool carry}
    (ledger : RecoveryLedger terms terminal 0 rows pool carry) :
    ∀ row ∈ rows, row.basisRecovered = 0 ∧ row.terminalLossBeforeLimits = 0 ∧ row.remainingBasis = 0 := by
  induction ledger with
  | opening => simp
  | @post rows pool carry nextCarry prior row balance release closed annual ih =>
    have total := prior.total
    intro current membership
    simp only [List.mem_append, List.mem_singleton] at membership
    rcases membership with earlier | rfl
    · exact ih current earlier
    · omega

theorem postControlledFlows_zeroRecovery {e : Earnout} {year basis fixed : Nat} {p : EarnoutPosting}
    (zero : basis + e.sellingCosts + e.recapture = 0)
    (posted : postControlledFlows e year basis fixed = .ok p) :
    ∀ row ∈ p.years, row.basisRecovered = 0 ∧ row.terminalLossBeforeLimits = 0 ∧ row.remainingBasis = 0 := by
  obtain ⟨pool,carry,ledger⟩ := postControlledFlows_ledger posted
  rw [zero] at ledger
  exact ledger.zeroRows

/-- An at-par fixed note is a disposition-year receipt. The subsequent
earnout schedule contains only contingent principal. -/
def postControlledFinancedFlows (e : Earnout) (year basis cash face : Nat) :=
  (postControlledFlows e year basis (cash + face)).map fun sale =>
    {sale with fixedNoteBasisAtIssue := if face > 0 then some face else none}

/-- The public financed-flow caller checks these same inputs before it
enters the posting branch, so the helper's unsupported-allocation review
is excluded along that call. -/
theorem postControlledFinancedFlows_supported (e : Earnout) (year basis cash face : Nat)
    (supported : controlledAllocationUnsupported e year basis (cash + face) = false) :
    postControlledFinancedFlows e year basis cash face =
      (postEarnoutFlows e year basis (cash + face)
        ((e.buyerRightCost.filter (· == 0)).map (cash + face + ·))
        (allowPreTermOpening := basis + e.sellingCosts + e.recapture == 0)).map fun sale =>
          {sale with fixedNoteBasisAtIssue := if face > 0 then some face else none} := by
  simp [postControlledFinancedFlows, postControlledFlows, supported]

theorem postControlledFinancedFlows_ledger {e : Earnout} {year basis cash face : Nat} {p : EarnoutPosting}
    (h : postControlledFinancedFlows e year basis cash face = .ok p) :
    p.fixedNoteBasisAtIssue = (if face > 0 then some face else none) ∧
    ∃ pool carry, RecoveryLedger e.terms e.terminalYear (basis + e.sellingCosts + e.recapture)
      p.years pool carry := by
  cases hs : postControlledFlows e year basis (cash + face) with
  | error why => simp [postControlledFinancedFlows, hs, Except.map] at h
  | ok sale =>
    simp [postControlledFinancedFlows, hs, Except.map] at h
    subst p
    exact ⟨rfl, postControlledFlows_ledger (p := sale) hs⟩

/-- Post interest in receipt-year order. A new year carries forward the last
reported basis balance without consuming any contingent basis allowance. -/
private def addReceiptInterest (year amount balance : Nat) (ordinary : Option Nat) :
    List EarnoutYearPosting → List EarnoutYearPosting
  | [] => [⟨year,0,amount,0,0,0,balance,ordinary⟩]
  | row :: rows =>
    if year == row.year then {row with interestIncome := row.interestIncome + amount} :: rows
    else if year < row.year then ⟨year,0,amount,0,0,0,balance,ordinary⟩ :: row :: rows
    else row :: addReceiptInterest year amount row.remainingBasis ordinary rows

private theorem addReceiptInterest_sum (year amount balance ordinary rows) :
    ((addReceiptInterest year amount balance ordinary rows).map (·.interestIncome)).sum =
      (rows.map (·.interestIncome)).sum + amount := by
  induction rows generalizing balance with
  | nil => simp [addReceiptInterest]
  | cons row rows ih =>
    simp only [addReceiptInterest]
    split
    · simp; omega
    · split <;> simp [ih] <;> omega

private def postNoteReceipts (ordinary : Option Nat) (rows : List EarnoutYearPosting) :
    List NoteReceipt → List EarnoutYearPosting
  | [] => rows
  | r :: rs => postNoteReceipts ordinary
      (if r.interestIncome = 0 then rows else
        addReceiptInterest (r.date / 10000) r.interestIncome 0 ordinary rows) rs

private theorem postNoteReceipts_sum (ordinary rows rs) :
    ((postNoteReceipts ordinary rows rs).map (·.interestIncome)).sum =
      (rows.map (·.interestIncome)).sum + (rs.map (·.interestIncome)).sum := by
  induction rs generalizing rows with
  | nil => simp [postNoteReceipts]
  | cons r rs ih =>
    simp only [postNoteReceipts, ih, List.map_cons, List.sum_cons]
    split <;> simp_all [addReceiptInterest_sum, Nat.add_assoc]

def controlledInterestYears (e : Earnout) (sale : EarnoutPosting) (receipts : List NoteReceipt) :=
  postNoteReceipts (e.relatedBuyer.map fun _ => 0) sale.years receipts

theorem controlledInterestYears_total {e : Earnout} {year basis cash face : Nat} {sale : EarnoutPosting}
    (hs : postControlledFinancedFlows e year basis cash face = .ok sale) (receipts : List NoteReceipt) :
    ((controlledInterestYears e sale receipts).map (·.interestIncome)).sum =
      (e.years.map (·.interest)).sum + (receipts.map (·.interestIncome)).sum := by
  cases h : postControlledFlows e year basis (cash + face) with
  | error why => simp [postControlledFinancedFlows, h, Except.map] at hs
  | ok base =>
    simp [postControlledFinancedFlows, h, Except.map] at hs
    subst sale
    obtain ⟨_,_,_,total⟩ := postControlledFlows_ledger_interest h
    simp [controlledInterestYears, postNoteReceipts_sum, total]

/-- A three-year contract with arbitrary fixed cash, at-par note and annual
collections. Every year adds ten to the unused allowance. Termination
releases precisely the basis still outstanding after the third payment. -/
theorem postControlledFlows_three_years (cash face first second third : Nat) :
    let fixed := cash + face
    let amount := fixed + first
    let a := min 30 (min amount 10)
    let b := min (30-a) (min second ((10-a)+10))
    let c := min (30-a-b) (min third (((10-a)+10-b)+10))
    let e : Earnout := {
      lot := 0, rightValue := none, qualifyingDebt := 0,
      sellingCosts := 2, recapture := 2, ended := false, buyerRightCost := some 0,
      terms := .fixedTerm 2025 [1,1,1],
      years := [⟨2025,first,0,none⟩,⟨2026,second,0,none⟩,⟨2027,third,0,none⟩]}
    (postControlledFinancedFlows e 2025 26 cash face).toOption.map (fun p =>
      (p.openingPayment, p.fixedNoteBasisAtIssue, p.immediateRecapture, p.closingGain,
       p.years.map fun r => (r.principalPayments,r.basisRecovered,r.gain,
         r.terminalLossBeforeLimits,r.remainingBasis))) =
      some (fixed,(if face > 0 then some face else none),2,2+fixed-min fixed 10,
        [(amount,a,2+(amount-a),0,30-a),
         (second,b,second-b,0,30-a-b),
         (third,c,third-c,30-a-b-c,0)]) := by
  dsimp only
  simp [postControlledFinancedFlows, postControlledFlows, controlledAllocationUnsupported, postEarnoutFlows, certifiedEarnoutFlows, certifiedEarnoutFlows.post,
    Earnout.terminalYear, allocateAmount, earnoutRecovery, earnoutRecognized,
    Except.map, Except.bind, Except.pure, Bind.bind, Pure.pure, Option.map, Except.toOption, Nat.min_def]

theorem postControlledFlows_assumedDebt (e : Earnout) (year basis fixed : Nat)
    (debt : 0 < e.qualifyingDebt) :
    (postControlledFlows e year basis fixed).toOption = none := by
  simp [postControlledFlows, controlledAllocationUnsupported, Nat.ne_of_gt debt, Except.toOption]

/-- Apply section 1001 to cash and the independently valued right, then
recover the right's own basis against the documented final surrender. -/
def postClosedContingentLoss (e : Earnout) (f : ClosedContingentLossEvidence)
    (date value basis : Nat) : Except FormationReview ClosedContingentLossPosting := do
  validateEarnout e (date/10000) value basis
  let invalid := review .invalid "closedContingentLossFacts" "§§1001, 165, 453"
    "reconcile the documented nondebt right, valuation, maximum price, loss findings and single final surrender"
  let records : Option (Nat × Nat × EarnoutYear) := do
    let right ← e.rightValue
    let .maximum cap := e.terms | none
    return (right,cap,← e.years.getLast?)
  let some (right,cap,final) := records | throw invalid
  let cash := value-right
  if f.recordReference.trimAscii.isEmpty || !f.nondebtClosedTransaction || right == 0 ||
      value ≥ basis+e.sellingCosts || cap > basis+e.sellingCosts || right > cap-cash ||
      e.qualifyingDebt+e.recapture != 0 || e.relatedBuyer.isSome || e.rightValueLower.isSome ||
      e.controlledContingentFacts.isSome ||
      !e.ended || !calendarDate f.settlementDate || final.year != f.settlementDate/10000 ||
      final.year ≤ date/10000 || final.principal > cap-cash || e.years.any (·.revisedAmount.isSome) ||
      (e.years.dropLast).any (·.principal != 0) then throw invalid
  let close : Int := (value : Int)-basis-e.sellingCosts
  let settled : Int := (final.principal : Int)-right
  return ⟨e.lot,date,value,close,(if f.closingLossAllowed then close else 0),f.closingCharacter,
    right,e.buyerRightCost.map (cash+·),f.settlementDate,final.principal,settled,
    (if settled ≥ 0 then some settled else f.settlementLossAllowed.map (fun allows => if allows then settled else 0)),
    f.settlementCharacter,e.years.map (fun y => (y.year,y.interest)),
    (if f.buyerCashCostOnly then some (cash+final.principal) else none)⟩

def postEarnout (e : Earnout) (saleYear value basis : Nat) (otherClosingConsideration : Nat := 0) :
    Except FormationReview EarnoutPosting := do
  if e.barred453g then throw contingentIssue
  validateEarnout e saleYear value basis (otherClosingConsideration := otherClosingConsideration)
  let some right := e.rightValue | throw contingentIssue
  postEarnoutFlows e saleYear basis (value-right-e.qualifyingDebt) (e.buyerRightCost.map (value-right+·))

private def fixationDate (o : AssumedExpense) : Option Nat := do
  let .contingentWhenFixed (.dated d) := o.sellerPrice | none
  return d

private def lapseDate (o : AssumedExpense) : Option Nat := do
  let .lapsed d ← o.installmentPriceEvent | none
  return d

/-- The whole fixed cohort must allocate to the statutory change in price of
each asset. This prevents two separately collected tranches from using the
same marginal increase, including an asset otherwise unaffected by the sale. -/
def validateConditionalAllocations (s : ExpenseSchedule) (assets : List (Nat × Nat)) :
    Except FormationReview Unit := do
  let tranches := s.obligations.filter AssumedExpense.conditional
  let floorPrice := (assets.map Prod.snd).sum - (tranches.map (·.price)).sum
  let issue := review .invalid "conditionalAssetAllocation" "§1060, Reg. §1.338-7" "trace the full fixed cohort exactly once to transferred assets and reconcile its marginal price by class"
  for o in tranches do
    let some rows := o.installmentAllocation | continue
    if !(rows.map Prod.fst).Nodup || rows.any (fun (id,_) => !(assets.lookup id).isSome) ||
        (rows.map Prod.snd).sum != o.price || (lapseDate o).isSome then throw issue
    let some day := fixationDate o | throw issue
    let cohort := tranches.filter (fun r => fixationDate r == some day)
    if cohort.any (·.installmentAllocation.isNone) || tranches.any (fun r => r.sellerPrice == .contingentWhenFixed .unknown) then throw issue
    let before := floorPrice + ((tranches.filter (fun r => (fixationDate r).any (· < day))).map (·.price)).sum
    let afterPrice := before + (cohort.map (·.price)).sum
    for (id,v) in assets do
      let atPrice := costForLot s.allocation assets id v
      let specified := (cohort.map (fun r => ((r.installmentAllocation.getD []).lookup id).getD 0)).sum
      if specified != (← atPrice afterPrice) - (← atPrice before) then throw issue

/-- For an increase, apply the marginal residual allocation when the tranche
fixes. A lapse instead removes value from the highest class then in the maximum.
Across a class boundary these two marginal allocations can differ. -/
private def marginalTranche (s : ExpenseSchedule) (assets : List (Nat × Nat)) (lot value floorPrice : Nat)
    (rows : List AssumedExpense) (o : AssumedExpense) : Except FormationReview Nat := do
  let gross := (assets.map Prod.snd).sum
  let atPrice := costForLot s.allocation assets lot value
  match o.installmentPriceEvent with
  | some (.lapsed date) =>
    let before := gross - ((rows.filter (fun r => (lapseDate r).any (· < date))).map (·.price)).sum
    let together := ((rows.filter (fun r => lapseDate r == some date)).map (·.price)).sum
    allocateAmount ((← atPrice before) - (← atPrice (before-together))) o.price together
  | some (.received _) =>
    let some day := fixationDate o | return 0 -- validated against the receipt date below
    let sameDay := rows.filter (fun r => fixationDate r == some day)
    let before := floorPrice + ((rows.filter (fun r => (fixationDate r).any (· < day))).map (·.price)).sum
    let together := (sameDay.map (·.price)).sum
    let increase := (← atPrice (before+together)) - (← atPrice before)
    if rows.any (fun r => r.sellerPrice == .contingentWhenFixed .unknown) ||
        (increase != 0 && increase != together && sameDay.any (fun r => r.installmentPriceEvent != o.installmentPriceEvent)) then
      throw (review .missing "conditionalTrancheAllocation" "§1060, Reg. §1.338-7" "establish fixation order or the asset allocation of simultaneously fixed price tranches collected at different times")
    allocateAmount increase o.price together
  | _ => pure 0

/-- Each asset's original contingent ceiling and its own collection/lapse
amounts. Within one class, relative FMV makes the allocation independent of
fixation order. Across classes, use the marginal change in consideration. -/
def conditionalTranches (s : ExpenseSchedule) (assets : List (Nat × Nat)) (lot value : Nat) :
    Except FormationReview (Nat × List AssumedExpense) := do
  let tranches := s.obligations.filter AssumedExpense.conditional
  let contingent := (tranches.map (·.price)).sum
  let floorPrice := (assets.map Prod.snd).sum - contingent
  let fixed ← costForLot s.allocation assets lot value floorPrice
  let ceiling := value-fixed
  if ceiling == 0 then return (0,[])
  let crossesClasses : Bool := match s.allocation with
    | .relativeValues => false
    | .residual classes =>
      let lastClass := classes.foldl (fun top (id,c) => if (assets.lookup id).getD 0 > 0 then max top c else top) 0
      let earlier := (assets.filterMap fun (id,v) => if classes.lookup id != some lastClass then some v else none).sum
      tranches.length > 1 && floorPrice < earlier
  let rows ← tranches.mapM fun o => do
    let share ← if let some splits := o.installmentAllocation then pure ((splits.lookup lot).getD 0)
      else if crossesClasses then marginalTranche s assets lot value floorPrice tranches o
      else allocateAmount ceiling o.price contingent
    return {o with price := share}
  return (ceiling,rows)

/-- Actual price paid at closing before any deemed payment of excess mortgage. -/
def conditionalOpening (value qualifying face contingent collected : Nat) :=
  value - qualifying - face - contingent + collected

/-- Capped conditional assumption accompanying a fixed at-par note. Amounts are
principal net of interest. Canceled tranches reduce the cap for that year and
subsequent years. A still-unpaid fixed note and an unresolved contingent price
have separate collection histories. The buyer's independent cost is passed in. -/
def postConditionalNote (s : ExpenseSchedule) (contingent : Nat) (conditions : List AssumedExpense) (l : FinancedLot) (date value basis : Nat)
    (buyerCost : Option Nat) : Except FormationReview EarnoutPosting := do
  if contingent > l.otherDebt then
    throw (review .invalid "conditionalDebtTrace" "Reg. §15a.453-1(b)(2),(c)(2)" "include each conditional nonqualifying price tranche in the nonqualifying liability allocation")
  if s.throughDate % 10000 != 1231 then
    throw (review .missing "conditionalYearEnd" "Reg. §15a.453-1(c)(1)–(2)" "supply a calendar year-end through which the selling-price ceiling and payments are established")
  if l.method != .eligible || l.barred453g then throw contingentIssue
  let mut receipts := l.receipts.filter (·.date ≤ s.throughDate)
  let mut lapses : List (Nat × Nat) := []
  for o in conditions do
    let some fact := o.installmentPriceEvent |
      throw (review .missing "conditionalReceipt" "§453(c), Reg. §15a.453-1(b)(3)" "establish actual or constructive receipt, continued nonpayment, or lapse of the conditional price")
    let fixed := match o.sellerPrice with | .contingentWhenFixed ev => ev | _ => .unknown
    let admissible := fun d => calendarDate d && date ≤ d && d ≤ s.throughDate
    match fact with
    | .received d =>
      if !admissible d || fixed.occurred d != some true then
        throw (review .invalid "conditionalReceiptDate" "Reg. §15a.453-1(b)(3)" "identify a receipt within the report on or after both closing and fixation of the price")
      receipts := ⟨d,o.price,0⟩ :: receipts
    | .outstanding => pure ()
    | .lapsed d =>
      if !admissible d || fixed.occurred s.throughDate != some false ||
          o.payment.occurred s.throughDate != some false then
        throw (review .invalid "conditionalLapse" "Reg. §15a.453-1(c)(2)" "a canceled tranche cannot be fixed consideration or a settled expense within the report")
      lapses := (d/10000,o.price) :: lapses
  let first := date/10000
  let atClose := ((receipts.filter (·.date == date)).map (·.principal)).sum
  let canceled := fun y => ((lapses.filter (fun r => r.1 ≤ y)).map Prod.snd).sum
  let initialCap := value - canceled first
  let ended := ((receipts.map (·.principal)).sum + canceled (s.throughDate/10000) == l.principal+contingent)
  let lastReceipt := receipts.foldl (fun y r => if r.principal > 0 then max y (r.date/10000) else y) first
  let finalYear := if ended then lapses.foldl (fun y r => if r.2 > 0 then max y r.1 else y) lastReceipt else s.throughDate/10000
  let years := (List.range (s.throughDate/10000+1-first)).map fun i =>
    let y := first+i
    let rs := receipts.filter (fun r => r.date/10000 == y)
    let revised := if i > 0 && canceled y != canceled (y-1) then some (value - canceled y) else none
    (⟨y, (rs.map (·.principal)).sum - (if i == 0 then atClose else 0),
      (rs.map (·.interestIncome)).sum, revised⟩ : EarnoutYear)
  if initialCap ≤ basis+l.sellingCosts || l.recapture > initialCap-(basis+l.sellingCosts) ||
      (ended && finalYear == first) then throw contingentIssue
  let schedule : Earnout := {
    lot := l.lot, rightValue := some 0, qualifyingDebt := l.qualifyingDebt, sellingCosts := l.sellingCosts,
    recapture := l.recapture, terms := .maximum initialCap, years, ended := false, relatedBuyer := l.relatedBuyer}
  let posting ← postEarnoutFlows schedule first basis (conditionalOpening value l.qualifyingDebt l.principal contingent atClose) buyerCost (if ended then some finalYear else none)
  let installmentBasis := basis+l.sellingCosts+l.recapture
  let excluded := min installmentBasis l.qualifyingDebt
  let noteBasis ← allocateAmount (installmentBasis-excluded) l.principal (initialCap-excluded)
  return {posting with fixedNoteBasisAtIssue := some noteBasis}

end Legal.USTax.Corporate
