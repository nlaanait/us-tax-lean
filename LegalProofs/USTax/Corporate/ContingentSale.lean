import LegalProofs.USTax.Corporate.Installment

namespace Legal.USTax.Corporate

/-- 2025, calendar years. Weights reflect the applicable contractual arithmetic
component, with equal weights for an ordinary fixed term. A forecast is an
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
  /-- Traced fixed cash paid for a separate operating parcel under an
  affirmatively unascertainable contingent contract. -/
  fixedCashAtClosing : Option Nat := none
  deriving Repr, BEq

def Earnout.barred453g (e : Earnout) : Bool :=
  e.relatedBuyer.any (fun r => r.ordinary1239 && !r.avoidanceExceptionEstablished)

/-- Amount of independently valued consideration in the payment contract. -/
def Earnout.valuedRightAmount (e : Earnout) : Nat := e.rightValue.getD 0

def Earnout.tracedUnvaluedRight (e : Earnout) : Bool :=
  e.fixedCashAtClosing.isSome && e.qualifyingDebt == 0 && e.rightValueLower.isNone &&
    e.buyerRightCost.isNone && e.barred453g &&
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

def validateEarnout (e : Earnout) (saleYear value basis : Nat)
    (requireCollectionRecords := true) : Except FormationReview Unit := do
  let fixedPrice ← match e.rightValue, e.fixedCashAtClosing with
    | some right, none => pure (value-right)
    | none, some cash =>
      if cash > value || !e.tracedUnvaluedRight then throw contingentIssue
      pure cash
    | _,_ => throw contingentIssue
  if e.valuedRightAmount+e.qualifyingDebt > value || e.recapture > value-(basis+e.sellingCosts) ||
      (requireCollectionRecords && e.years.isEmpty) ||
      (e.years.map (·.year)) != (List.range e.years.length).map (saleYear+·) then
    throw (review .invalid "earnoutRecords" "§453, Reg. §15a.453-1(c)" "reconcile consideration, recapture and one payment record per completed year beginning with the sale year")
  if e.relatedBuyer.any (fun r => r.totalValue == 0 || r.ownedValue > r.totalValue) then
    throw (review .invalid "earnoutBuyer" "§453(g), §1239" "supply valid related buyer ownership measurements")
  if e.ended && e.years.length ≤ 1 then throw contingentIssue
  match e.terms with
  | .maximum cap =>
    let controlled := e.barred453g && e.controlledContingentFacts.any (·.paymentAfterSaleYear)
    if cap < fixedPrice || cap == 0 || (controlled && cap == fixedPrice) then
      throw (review .invalid "earnoutCap" "Reg. §15a.453-1(c)(2)" "maximum gross selling price must cover fixed consideration and leave room for any stated deferred price")
    if !e.barred453g && cap ≤ basis+e.sellingCosts then throw contingentIssue
    if e.barred453g then
      let mut ceiling := cap
      let mut paid := fixedPrice
      for y in e.years do
        paid := paid+y.principal
        ceiling ← checkedMaximumReceipt (y.year == saleYear) ceiling paid y.revisedAmount
  | .fixedTerm first ws =>
    if ws.isEmpty || ws.any (· == 0) || first < saleYear || first+ws.length ≤ saleYear+1 ||
        saleYear+e.years.length > first+ws.length then
      throw (review .invalid "earnoutTerm" "Reg. §15a.453-1(c)(3)" "specify the payment years, positive contractual weights and a report ending within the term")
  | .indefinite none => throw (review .missing "earnoutSaleFinding" "Reg. §15a.453-1(c)(4)" "establish whether the indefinite arrangement is a sale or a royalty or rent")
  | .indefinite (some true) => pure ()
  | .indefinite (some false) => throw contingentIssue
  | .incomeForecast n => if n == 0 then throw contingentIssue
  if e.qualifyingDebt != 0 then
    match e.terms with
    | .maximum _ => pure ()
    | _ => throw contingentIssue

/-- Available basis allocated to actual receipts. A low payment cannot create
an interim loss. A concluded obligation exposes any residual loss separately. -/
def earnoutRecovery (payment allowance : Nat) := min payment allowance

private def postEarnoutFlows (e : Earnout) (saleYear basis closingPrice : Nat)
    (buyerCost : Option Nat) (closedIn : Option Nat := none) : Except FormationReview EarnoutPosting := do
  let adjusted := basis + e.sellingCosts + e.recapture
  let debtRecovery := min e.qualifyingDebt adjusted
  let initial := adjusted-debtRecovery
  let deemed := e.qualifyingDebt-debtRecovery
  let opening := closingPrice+deemed
  let mut remaining := initial
  let mut carry := 0
  let mut paid := 0
  let mut ceiling := match e.terms with | .maximum n | .incomeForecast n => n | _ => 0
  let mut closingGain := 0
  let mut rows := []
  for y in e.years do
    let first := y.year == saleYear
    let atClose := if first then opening else 0
    let payment := atClose+y.principal
    let mut ratio := false
    let allowance ← match e.terms with
      | .maximum _ => do
        ceiling ← checkedMaximumReceipt first ceiling (paid+payment+debtRecovery) y.revisedAmount
        ratio := true
        pure (ceiling-debtRecovery-paid)
      | .fixedTerm start weights => do
        if y.revisedAmount.isSome || (y.year < start && payment > 0) then
          throw (review .invalid "earnoutPaymentYear" "Reg. §15a.453-1(c)(3)" "fixed-term principal must fall within the stated term and use its allocation weights")
        let w := if y.year < start then 0 else weights[y.year-start]?.getD 0
        pure (carry + (← allocateAmount initial w weights.sum))
      | .indefinite _ => do
        if y.revisedAmount.isSome then throw contingentIssue
        pure (← allocateAmount remaining 1 (max 1 (15-(y.year-saleYear))))
      | .incomeForecast _ => do
        if first && y.revisedAmount.isSome then throw contingentIssue
        ceiling := y.revisedAmount.getD ceiling
        if payment > ceiling || (ceiling == 0 && remaining > 0 && !e.ended) then throw contingentIssue
        ratio := true
        pure ceiling
    let basisFor := fun n => if ratio then
      allocateAmount (min allowance remaining) n allowance
      else pure (earnoutRecovery n allowance)
    let recovered ← basisFor payment
    if first then closingGain := e.recapture + atClose - (← basisFor atClose)
    carry := allowance-recovered
    remaining := remaining-recovered
    let loss := if closedIn == some y.year || e.terminalYear y.year then remaining else 0
    remaining := remaining-loss
    let gain := (if first then e.recapture else 0)+payment-recovered
    rows := rows ++ [⟨y.year,payment,y.interest,recovered,gain,loss,remaining,
      e.relatedBuyer.map fun f => if f.ordinary1239 then gain else 0⟩]
    paid := paid+payment
    if let .incomeForecast _ := e.terms then ceiling := ceiling-payment
  return ⟨e.lot,opening,deemed,e.recapture,closingGain,buyerCost,rows,none⟩

def postEarnout (e : Earnout) (saleYear value basis : Nat) : Except FormationReview EarnoutPosting := do
  if e.barred453g then throw contingentIssue
  validateEarnout e saleYear value basis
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
