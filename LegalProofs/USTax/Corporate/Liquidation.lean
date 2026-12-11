import Std

namespace Legal.USTax.Corporate

/-- Holdings from a completed domestic formation. Each lot tracks its current owner's tax basis. -/
structure Books where
  assets : List (Nat × Nat)
  stock : List (Nat × Nat)
  taxableAssetResult : Int := 0
  deriving Repr, Inhabited

structure LiquidatingLot where
  id : Nat
  recipient : Nat
  value : Nat
  debt : Nat := 0
  /-- §336(d) determination for a loss lot. -/
  allowedLoss : Option Nat := none
  deriving Inhabited, Repr

structure ParentLiquidation where
  parent : Nat
  /-- §1504(a)(2) voting power and value, excluding §1504(a)(4) stock. -/
  votesOwned : Nat
  votesOutstanding : Nat
  valueOwned : Nat
  valueOutstanding : Nat
  continuousFromPlan : Bool
  timelyCompleteCancellation : Bool
  paymentForStock : Bool
  deriving Repr

inductive LiquidationIssue where
  | lotCover
  | parentOwnership
  | parentPayment
  | unknownAsset
  | unknownShareholder
  | overencumbered
  | lossDetermination
  | excessLoss
  deriving Repr, BEq

structure LiquidationResult where
  corporateResult : Int
  shareholderResult : List (Nat × Int)
  /-- Asset bases in the hands of each distributee. -/
  received : List (Nat × Nat × Nat)
  deriving Repr

/-- Complete liquidation of a solvent domestic C corporation, no §338 election, no §332(d)
special entity. For a §332 liquidation, nonparent minority lots require separate §336(d)(3)
loss treatment. Every outstanding shareholder's single class is cancelled. -/
def assessLiquidation (b : Books) (lots : List LiquidatingLot) (parent : Option ParentLiquidation := none) :
    Except LiquidationIssue LiquidationResult := do
  if !(lots.map (·.id)).Nodup || lots.length != b.assets.length then throw .lotCover
  let mut parentId := none
  if let some p := parent then
    if p.votesOutstanding == 0 || p.valueOutstanding == 0 || p.votesOwned > p.votesOutstanding ||
      p.valueOwned > p.valueOutstanding then throw .parentOwnership
    if p.votesOwned * 5 ≥ 4 * p.votesOutstanding && p.valueOwned * 5 ≥ 4 * p.valueOutstanding &&
      p.continuousFromPlan && p.timelyCompleteCancellation && p.paymentForStock then
      if !lots.any (fun l => l.recipient == p.parent && l.value > l.debt) then throw .parentPayment
      parentId := some p.parent
  let mut result : Int := 0
  let mut received := []
  for l in lots do
    let some (_,basis) := b.assets.find? (fun a => a.1 == l.id) | throw .unknownAsset
    if !b.stock.any (fun s => s.1 == l.recipient) then throw .unknownShareholder
    if l.debt > l.value then throw .overencumbered
    let carry := parentId == some l.recipient
    if !carry then
      if l.value ≥ basis then result := result + (l.value - basis)
      else if parentId.isNone then
        let some allowed := l.allowedLoss | throw .lossDetermination
        if allowed > basis - l.value then throw .excessLoss
        result := result - allowed
    received := (l.recipient, l.id, if carry then basis else l.value) :: received
  let shareholders := b.stock.map fun (i,basis) =>
    let proceeds : Nat := ((lots.filter (fun l => l.recipient == i)).map (fun l => l.value - l.debt)).sum
    (i, if parentId == some i then 0 else (proceeds : Int) - basis)
  return ⟨result,shareholders,received.reverse⟩

/-- When the distribution loss is fully allowable, basis and recognition
use the same cash and stock ledger. The target uses purchase basis and
the stockholder uses the FMV at the actual liquidation date. -/
theorem assessLiquidation_cashAndSharesWithFullLoss (owner cash stockPurchase stockDistributed oldBasis : Nat)
    :
    assessLiquidation
      {assets := [(0,cash),(1,stockPurchase)], stock := [(owner,oldBasis)]}
      [{id := 0, recipient := owner, value := cash}, {id := 1, recipient := owner, value := stockDistributed, allowedLoss := some (stockPurchase - stockDistributed)}]
      = .ok ⟨(stockDistributed : Int) - stockPurchase,
        [(owner,(cash : Int) + stockDistributed - oldBasis)],
        [(owner,0,cash),(owner,1,stockDistributed)]⟩ := by
  by_cases ge : stockPurchase ≤ stockDistributed <;>
    simp [assessLiquidation, ge, Except.pure, pure, Except.bind, bind] <;> omega

end Legal.USTax.Corporate
