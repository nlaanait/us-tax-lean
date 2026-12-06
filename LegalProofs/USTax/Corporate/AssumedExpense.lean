import LegalProofs.Calendar
import LegalProofs.USTax.Corporate.Review

namespace Legal.USTax.Corporate

def calendarDate (date : Nat) : Bool :=
  let year := date / 10000
  let month := date / 100 % 100
  let day := date % 100
  year > 0 && month ≥ 1 && month ≤ 12 && day ≥ 1 && day ≤ Legal.daysIn year month

/-- After the schedule's reporting date, or a genuinely unknown event. -/
inductive ExpenseEvent where
  | dated (date : Nat) | afterReport | unknown
  deriving Repr, BEq

def ExpenseEvent.occurred (cutoff : Nat) : ExpenseEvent → Option Bool
  | .dated d => some (d ≤ cutoff)
  | .afterReport => some false
  | .unknown => none

private def reachedBoth (a b : Option Bool) : Option Bool :=
  if a == some false || b == some false then some false else do return (← a) && (← b)

/-- The cash-net-price case requires the factual payment through a reduced
purchase price in Commercial Security Bank. A promise to pay alone does not
establish that finding. Under §404(a)(5), employee inclusion is separately dated. -/
inductive SellerExpenseMethod where
  | cash (paidThroughPrice : Option Bool)
  | accrual (allEvents : ExpenseEvent) (performance : ExpenseEvent)
  | deferredCompensation (inclusionYearEnd : ExpenseEvent)
  deriving Repr, BEq

/-- A financed fixed cost is an unconditional purchase debt counted at delivery.
Other cash costs require payment. For an accrual buyer, all events and its own
economic performance must both occur; a payment liability takes payment as its
performance event. Each row represents one indivisible cost or performance tranche. -/
inductive BuyerCostMethod where
  | financedPurchaseDebt | cashPayment
  | accrual (allEvents : ExpenseEvent) (performance : ExpenseEvent)
  | accrualPaymentLiability (allEvents : ExpenseEvent)
  deriving Repr, BEq

inductive AssumedPriceRule where
  | closing | contingentWhenFixed (resolution : ExpenseEvent) | installment
  deriving Repr, BEq

/-- An all-or-nothing, capped addition to price, classified as nonqualifying
for §453. The dated event is the seller's actual or constructive receipt,
which can differ from either fixing the price or paying the expense creditor. -/
inductive ConditionalReceipt where
  | received (date : Nat)
  | outstanding
  | lapsed (date : Nat)
  deriving Repr, BEq

structure AssumedExpense where
  id : Nat
  /-- Consideration under the documented sale, separately from the expense
  payable. Financing interest and other post-sale operating expenses are excluded. -/
  price : Nat
  expense : Nat
  previouslyDeducted : Nat
  sellerPrice : AssumedPriceRule
  installmentPriceEvent : Option ConditionalReceipt := none
  /-- Tax-price allocation among lots of this fixed tranche. Needed when
  simultaneously fixed tranches cross classes and collect at different times. -/
  installmentAllocation : Option (List (Nat × Nat)) := none
  sellerMethod : SellerExpenseMethod
  buyerMethod : BuyerCostMethod
  payment : ExpenseEvent
  /-- Where §267(a)(2) applies, the related payee’s inclusion is an additional timing floor. -/
  payeeInclusion267 : Option ExpenseEvent := none
  expresslyAssumed : Bool
  businessExpense : Bool
  deriving Repr, BEq

def AssumedExpense.conditional (x : AssumedExpense) : Bool :=
  match x.sellerPrice with | .contingentWhenFixed _ => true | _ => false

inductive ExpenseAllocation where
  | relativeValues
  | residual (classes : List (Nat × Nat))
  deriving Repr, BEq

structure ExpenseSchedule where
  throughDate : Nat
  tradeOrBusiness : Bool
  avoidanceDetermination : Bool
  allocation : ExpenseAllocation
  obligations : List AssumedExpense
  deriving Repr, BEq

/-- Preserve the asset classes of a residual leg after a separately priced
acquisition, a court allocation, or removal of a previously extinguished right. -/
def ExpenseSchedule.keepLots (s : ExpenseSchedule) (kept : List Nat) : ExpenseSchedule :=
  match s.allocation with
  | .relativeValues => s
  | .residual classes => {s with allocation := .residual (classes.filter fun (id,_) => kept.contains id)}

structure MoneyBounds where
  lower : Nat
  upper : Nat
  deriving Repr, BEq

def amountAt (n : Nat) : Option Bool → MoneyBounds
  | some true => ⟨n,n⟩ | some false => ⟨0,0⟩ | none => ⟨0,n⟩

structure ExpenseTiming where
  sellerConsideration : MoneyBounds
  sellerDeduction : MoneyBounds
  buyerCapitalized : MoneyBounds
  deriving Repr, BEq

structure AssumedExpensePosting where
  id : Nat
  closingDate : Nat
  throughDate : Nat
  closing : ExpenseTiming
  throughReport : ExpenseTiming
  deriving Repr, BEq

def expenseTiming (x : AssumedExpense) (accelerate : Bool) (cutoff : Nat) : Except FormationReview ExpenseTiming := do
  let event := ExpenseEvent.occurred cutoff
  let included ← match x.sellerPrice with
    | .closing => pure (some true)
    | .contingentWhenFixed resolved => pure (event resolved)
    | .installment => throw (review .missing "purchaseNoteRecords" "§453, §1001" "identify the deferred purchase consideration and its allocation to the assets sold")
  let paid := event x.payment
  let net := x.expense - x.previouslyDeducted
  let (ordinary,early) := match x.sellerMethod with
    | .cash throughPrice => (paid,reachedBoth included throughPrice)
    | .accrual fixed perf =>
      (reachedBoth (event fixed) (event perf),reachedBoth (event fixed) (reachedBoth included (some accelerate)))
    | .deferredCompensation yearEnd => (reachedBoth paid (event yearEnd),some false)
  let matching := x.payeeInclusion267.elim (some true) event
  let ordinaryAmount := amountAt net (reachedBoth ordinary matching)
  let earlyAmount := amountAt (min x.price net) (reachedBoth early matching)
  let deduction := (⟨max ordinaryAmount.lower earlyAmount.lower,max ordinaryAmount.upper earlyAmount.upper⟩ : MoneyBounds)
  let capitalized := match x.buyerMethod with
    | .financedPurchaseDebt => some true
    | .cashPayment => paid
    | .accrual fixed perf => reachedBoth (event fixed) (event perf)
    | .accrualPaymentLiability fixed => reachedBoth (event fixed) paid
  return ⟨amountAt x.price included,deduction,amountAt x.price capitalized⟩

def expensePreviouslyDeductedPrice (obligations : List AssumedExpense) : Nat :=
  (obligations.map fun x => if x.previouslyDeducted == 0 then 0
    else if x.previouslyDeducted == x.expense then x.price else x.previouslyDeducted).sum

def validateExpenses (s : ExpenseSchedule) (close deductible countedDebt : Nat) (lots : List Nat)
    (separateContracts : Bool := false) : Except FormationReview Unit := do
  let prior := expensePreviouslyDeductedPrice s.obligations
  if !calendarDate s.throughDate || s.throughDate < close || s.obligations.isEmpty ||
      !(s.obligations.map (·.id)).Nodup || (s.obligations.map (·.price)).sum != deductible + prior || prior > countedDebt then
    throw (review .invalid "assumedExpenseSchedule" "§1001, §1012" "reconcile distinct obligations, the reporting date and the total assumed sale consideration")
  if let .residual classes := s.allocation then
    let ids := classes.map Prod.fst
    if !ids.Nodup || ids.length != lots.length || !lots.all ids.contains ||
        classes.any (fun (_,rank) => rank < 1 || rank > 7) then
      throw (review .invalid "purchaseAssetClasses" "§1060, Reg. §1.338-6" "identify one residual-method class I through VII for every purchased lot")
  if !separateContracts && s.tradeOrBusiness && lots.length > 1 && s.allocation == .relativeValues then
    throw (review .missing "businessPurchaseClasses" "§1060" "supply the statutory asset classes for this multiasset business acquisition")
  for x in s.obligations do
    let events := [x.payment] ++ x.payeeInclusion267.toList ++ (match x.sellerMethod with
      | .cash _ => [] | .accrual f p => [f,p] | .deferredCompensation i => [i]) ++
      (match x.buyerMethod with | .accrual f p => [f,p] | .accrualPaymentLiability f => [f] | _ => []) ++
      (match x.sellerPrice with | .contingentWhenFixed r => [r] | _ => [])
    if events.any (fun e => match e with | .dated d => !calendarDate d | _ => false) ||
        x.previouslyDeducted > x.expense || x.price == 0 ||
        (x.previouslyDeducted > 0 && x.previouslyDeducted < x.expense && x.price != x.expense) then
      throw (review .invalid "assumedExpenseFacts" "§461, §1001" "verify event dates, positive price and prior deductions for this expense")
    if let .dated paid := x.payment then
      if paid < close then throw (review .invalid "assumedExpensePaid" "§1001" "the purchaser's settlement of an assumed expense predates its assumption")

def postAssumedExpense (s : ExpenseSchedule) (close : Nat) (x : AssumedExpense) : Except FormationReview AssumedExpensePosting := do
  -- The other all-events conditions must already have been met at the sale.
  let fixedAtSale := match x.sellerMethod with | .accrual f _ => f.occurred close | _ => some false
  let eligibleAtSale := reachedBoth fixedAtSale (x.payeeInclusion267.elim (some true) (ExpenseEvent.occurred close))
  let saleRule := s.tradeOrBusiness && x.expresslyAssumed && x.businessExpense && !s.avoidanceDetermination
  let atDate := fun cutoff => do
    let baseline ← expenseTiming x false cutoff
    if !saleRule || eligibleAtSale == some false then return baseline
    let accelerated ← expenseTiming x true cutoff
    if eligibleAtSale == some true then return accelerated
    return {baseline with sellerDeduction := ⟨baseline.sellerDeduction.lower,accelerated.sellerDeduction.upper⟩}
  return ⟨x.id,close,s.throughDate,← atDate close,← atDate s.throughDate⟩

/-- Allocation for a total no greater than the acquisition-date asset values.
Earlier residual classes fill first; assets of a partially filled class share
according to relative values. The documented ratable method uses one class. -/
def costForLot (method : ExpenseAllocation) (values : List (Nat × Nat)) (lot value price : Nat) :
    Except FormationReview Nat := do
  let rank := fun id => match method with
    | .relativeValues => 1 | .residual classes => (classes.lookup id).getD 7
  let earlier := (values.filterMap fun (id,v) => if rank id < rank lot then some v else none).sum
  let group := (values.filterMap fun (id,v) => if rank id == rank lot then some v else none).sum
  allocateAmount (min (price-earlier) group) value group

structure ExpenseAssetAmounts where
  proceeds : MoneyBounds
  realizedLower : Int
  realizedUpper : Int
  corporateBasis : MoneyBounds
  deriving Repr, BEq

structure ExpenseAssetPosting where
  lot : Nat
  closing : ExpenseAssetAmounts
  throughReport : ExpenseAssetAmounts
  deriving Repr, BEq

def allocateExpenseAssets (s : ExpenseSchedule) (rows : List AssumedExpensePosting)
    (lots : List (Nat × Nat × Nat)) : Except FormationReview (List ExpenseAssetPosting) := do
  let values := lots.map fun (id,v,_) => (id,v)
  let upfront := (values.map Prod.snd).sum - (s.obligations.map (·.price)).sum
  let totals := fun (view : AssumedExpensePosting → ExpenseTiming) =>
    let bounds := fun (f : ExpenseTiming → MoneyBounds) =>
      let amounts := rows.map fun row => f (view row)
      (⟨upfront + (amounts.map (·.lower)).sum, upfront + (amounts.map (·.upper)).sum⟩ : MoneyBounds)
    (bounds ExpenseTiming.sellerConsideration,bounds ExpenseTiming.buyerCapitalized)
  let closing := totals AssumedExpensePosting.closing
  let later := totals AssumedExpensePosting.throughReport
  lots.mapM fun (id,v,basis) => do
    let atPrice := fun (price : MoneyBounds) => do
      return (⟨← costForLot s.allocation values id v price.lower,
               ← costForLot s.allocation values id v price.upper⟩ : MoneyBounds)
    let atDate := fun (p : MoneyBounds × MoneyBounds) => do
      let proceeds ← atPrice p.1
      return (⟨proceeds,(proceeds.lower : Int)-basis,(proceeds.upper : Int)-basis,← atPrice p.2⟩ : ExpenseAssetAmounts)
    return ⟨id,← atDate closing,← atDate later⟩

end Legal.USTax.Corporate
