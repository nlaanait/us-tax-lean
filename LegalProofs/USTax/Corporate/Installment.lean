import LegalProofs.USTax.Corporate.AssumedExpense

namespace Legal.USTax.Corporate

/-- Fixed-price, at-par purchaser debt. Collections are actual or constructive
receipts. Interest is the separately determined taxable interest for the year. -/
structure NoteReceipt where
  date : Nat
  principal : Nat
  interestIncome : Nat
  deriving Repr, BEq

inductive InstallmentMethod where
  | eligible | electedOut | mandatoryCurrent
  deriving Repr, BEq

/-- §1239(c) stock value after applicable attribution. Numerator and denominator
use a common unit. Other §1239(b) relationships may independently suffice. -/
structure RelatedBuyer453 where
  ownedValue : Nat
  totalValue : Nat
  otherwiseRelated1239 : Bool
  depreciableToBuyer : Bool
  avoidanceExceptionEstablished : Bool
  deriving Repr, BEq

def RelatedBuyer453.ordinary1239 (f : RelatedBuyer453) : Bool :=
  f.depreciableToBuyer && (f.otherwiseRelated1239 || 2*f.ownedValue > f.totalValue)

structure FinancedLot where
  lot : Nat
  principal : Nat
  qualifyingDebt : Nat
  otherDebt : Nat
  sellingCosts : Nat
  recapture : Nat
  method : InstallmentMethod
  receipts : List NoteReceipt
  relatedBuyer : Option RelatedBuyer453 := none
  deriving Repr, BEq

structure PurchaseNote where
  due : Nat
  /-- Affirmatively adopt the 1984 proposed treatment for a §351(b) exchange. -/
  useProposed351 : Bool
  lots : List FinancedLot
  /-- Whether §§1245(b)(3), 1250(d)(3) limit recapture in this transfer,
  including the applicable transferee exemptions. Required only if decisive. -/
  carryoverRecaptureLimit : Option Bool := none
  deriving Repr, BEq

def PurchaseNote.principal (n : PurchaseNote) := (n.lots.map (·.principal)).sum

def PurchaseNote.keepLots (s : PurchaseNote) (ids : List Nat) : Option PurchaseNote :=
  let kept := {s with lots := s.lots.filter (fun l => ids.contains l.lot)}
  if kept.principal == 0 then none else some kept

def FinancedLot.unfinanced (id : Nat) : FinancedLot := ⟨id,0,0,0,0,0,.eligible,[],none⟩

def FinancedLot.barred453g (l : FinancedLot) : Bool :=
  l.relatedBuyer.any fun f => f.ordinary1239 && !f.avoidanceExceptionEstablished

def FinancedLot.hasDeferredPrincipal (l : FinancedLot) (date : Nat) : Bool :=
  (l.receipts.filterMap fun r => if r.date / 10000 == date / 10000 then some r.principal else none).sum < l.principal

def PurchaseNote.scale (s : PurchaseNote) (k : Nat) : PurchaseNote :=
  {s with lots := s.lots.map fun l => {l with
    principal := k*l.principal, qualifyingDebt := k*l.qualifyingDebt, otherDebt := k*l.otherDebt,
    sellingCosts := k*l.sellingCosts, recapture := k*l.recapture,
    receipts := l.receipts.map fun r => {r with principal := k*r.principal, interestIncome := k*r.interestIncome}}}

structure InstallmentYear where
  year : Nat
  payments : Nat
  interestIncome : Nat
  gain : Int
  remainingPrincipal : Nat
  remainingNoteBasis : Nat
  /-- Under the proposed §351 treatment, before depreciation or later disposition. -/
  corporateBasisBeforeRecovery : Option Nat := none
  ordinaryGain1239 : Option Nat := none
  deriving Repr, BEq

structure InstallmentPosting where
  lot : Nat
  method : String
  contractPrice : Nat
  installmentProfit : Nat
  deemedDebtPayment : Nat
  immediateRecapture : Nat
  closingGain : Int
  issueNoteBasis : Nat
  closingNoteBasis : Nat
  years : List InstallmentYear
  deriving Repr, BEq

def validatePurchaseNote (s : PurchaseNote) (date otherBoot debt : Nat) (assets : List (Nat × Nat × Nat)) :
    Except FormationReview Unit := do
  let ids := s.lots.map (·.lot)
  if s.principal == 0 || s.principal > otherBoot || !calendarDate s.due || s.due / 10000 ≤ date / 10000 ||
      !ids.Nodup || ids.length != assets.length || !assets.all (fun a => ids.contains a.1) ||
      (s.lots.map (fun l => l.qualifyingDebt + l.otherDebt)).sum != debt then
    throw (review .invalid "purchaseNoteTerms" "§453(b), (f)" "reconcile the at-par purchaser note, its maturity, every sold lot and all assumed debts")
  for l in s.lots do
    let some (_,price,basis) := assets.find? (fun a => a.1 == l.lot) | continue
    if l.relatedBuyer.any (fun f => f.totalValue == 0 || f.ownedValue > f.totalValue) then
      throw (review .invalid "relatedBuyerValue" "§1239(c), §453(g)" "enter a positive total stock value and an attributed interest within it")
    if l.principal+l.qualifyingDebt+l.otherDebt > price || l.recapture > price-(basis+l.sellingCosts) ||
        (l.receipts.map (·.principal)).sum > l.principal ||
        l.receipts.any (fun r => !calendarDate r.date || r.date < date || r.principal+r.interestIncome == 0) then
      throw (review .invalid "purchaseNoteAmounts" "§453(c), (i)" "verify the consideration, recapture, receipt dates and principal collected for the asset")

/-- Qualifying debt up to adjusted installment basis recovers basis.
The balance is a payment in the disposition year. -/
def installmentTerms (price adjusted qualifying : Nat) : Nat × Nat :=
  (price - min qualifying adjusted, qualifying - adjusted)

structure NoteCollectionYear where
  year : Nat
  principal : Nat
  interestIncome : Nat
  remainingPrincipal : Nat
  deriving Repr, BEq

structure KnownNoteCollections where
  lot : Nat
  principalAtIssue : Nat
  years : List NoteCollectionYear
  deriving Repr, BEq

/-- The note ledger does not allocate collections to gain or tax basis.
Separately stated interest does not reduce outstanding principal. -/
def FinancedLot.knownCollections (l : FinancedLot) (date : Nat) : KnownNoteCollections := Id.run do
  let years := (date / 10000 :: l.receipts.map (·.date / 10000)).eraseDups.mergeSort
  let mut balance := l.principal
  let mut rows := []
  for year in years do
    let receipts := l.receipts.filter (fun r => r.date / 10000 == year)
    let principal := (receipts.map (·.principal)).sum
    balance := balance - principal
    rows := rows ++ [⟨year,principal,(receipts.map (·.interestIncome)).sum,balance⟩]
  return ⟨l.lot,l.principal,rows⟩

/-- Post a fixed-price sale. The caller supplies the net gain after selling costs,
the profit subject to deferred recognition, and the immediate consideration.
A payment timeline reports closing separately from later same-year collections. -/
def installmentTimeline (l : FinancedLot) (date contract profit deemed openingPayment : Nat)
    (immediate : Int) (label : String) : Except FormationReview InstallmentPosting := do
  let share := fun n => allocateAmount profit n contract
  let gainAt (n : Nat) : Except FormationReview Int := do
    let installment ← share (openingPayment+n)
    return immediate + (installment : Int)
  let principalAtClose := (l.receipts.filterMap fun r => if r.date == date then some r.principal else none).sum
  let closingGain ← gainAt principalAtClose
  let noteBasis := fun paid => do
    let remaining := l.principal-paid
    return remaining - (← share remaining)
  let saleYear := date/10000
  let mut rows := []
  let mut prior : Int := 0
  let mut paid := 0
  for row in (l.knownCollections date).years do
    paid := paid + row.principal
    let cumulative ← gainAt paid
    let ordinary := l.relatedBuyer.map fun f => if f.ordinary1239 then (cumulative-prior).toNat else 0
    rows := rows ++ [⟨row.year,row.principal + (if row.year == saleYear then openingPayment else 0),
      row.interestIncome,cumulative-prior,row.remainingPrincipal,← noteBasis paid,none,ordinary⟩]
    prior := cumulative
  return ⟨l.lot,label,contract,profit,deemed,l.recapture,closingGain,← noteBasis 0,← noteBasis principalAtClose,rows⟩

def taxableInstallment (l : FinancedLot) (date price basis : Nat) : Except FormationReview InstallmentPosting := do
  let gain := (price : Int) - basis - l.sellingCosts
  let adjusted := basis + l.sellingCosts + l.recapture
  let (contract,deemed) := installmentTerms price adjusted l.qualifyingDebt
  let openingPayment := price - l.principal - l.qualifyingDebt + deemed
  if l.method != .eligible || l.barred453g || gain ≤ 0 || !l.hasDeferredPrincipal date then
    let reason := if l.barred453g then "relatedDepreciable453g" else if l.method == .electedOut then "electedOut" else "current"
    return ← installmentTimeline l date contract 0 deemed openingPayment gain reason
  installmentTimeline l date contract (price-adjusted) deemed openingPayment l.recapture "taxableInstallment"

/-- Cash-equivalent gain is determined before applying depreciation recapture.
The limited ordinary part can never exceed that gain. An uncapped transfer
recognizes any additional statutory recapture immediately. -/
def qualifiedRecapture (potential otherGain : Nat) (limitApplies : Option Bool) : Option Nat :=
  if potential ≤ otherGain then some potential else limitApplies.map (fun limited =>
    if limited then otherGain else potential)

def proposedInstallment (l : FinancedLot) (date boot recognizedIfPaid basis : Nat)
    (currentLiabilityGain : Nat := 0) :
    Except FormationReview InstallmentPosting := do
  let post ← installmentTimeline l date boot (recognizedIfPaid-l.recapture) 0 (boot-l.principal)
    (l.recapture+currentLiabilityGain) "proposed351_1984"
  let mut assetBasis := basis
  let mut years := []
  for y in post.years do
    assetBasis := assetBasis + y.gain.toNat
    years := years ++ [{y with corporateBasisBeforeRecovery := some assetBasis}]
  return {post with years}

end Legal.USTax.Corporate
