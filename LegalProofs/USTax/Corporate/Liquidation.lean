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
  deriving Repr, BEq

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

/-- Under a qualifying §332 liquidation with one corporate parent and one
minority individual receiving cash and acquired stock, §337(a) gives zero
corporate gain or loss on the parent's assets with §334(b)(1) carryover basis,
while §336(a)/§336(d)(3) recognizes gain (and disallows loss) on the minority
stock distribution with §334(a) FMV basis. -/
theorem assessLiquidation_section332_parentAndMinority
    (parentId minorityId : Nat) (hDistinct : parentId ≠ minorityId)
    (parent : ParentLiquidation) (hParentId : parent.parent = parentId)
    (hVotesPos : 0 < parent.votesOutstanding) (hValuePos : 0 < parent.valueOutstanding)
    (hVotesLe : parent.votesOwned ≤ parent.votesOutstanding)
    (hValueLe : parent.valueOwned ≤ parent.valueOutstanding)
    (hVotes80 : 4 * parent.votesOutstanding ≤ parent.votesOwned * 5)
    (hValue80 : 4 * parent.valueOutstanding ≤ parent.valueOwned * 5)
    (hCont : parent.continuousFromPlan = true)
    (hCancel : parent.timelyCompleteCancellation = true)
    (hPay : parent.paymentForStock = true)
    (pCash pStockPurchase pStockDist pOldBasis : Nat)
    (mCash mStockPurchase mStockDist mOldBasis : Nat)
    (hParentPaid : 0 < pCash ∨ 0 < pStockDist) :
    assessLiquidation
      { assets := [(0, pCash), (1, pStockPurchase), (2, mCash), (3, mStockPurchase)],
        stock := [(parentId, pOldBasis), (minorityId, mOldBasis)] }
      [ { id := 0, recipient := parentId, value := pCash },
        { id := 1, recipient := parentId, value := pStockDist },
        { id := 2, recipient := minorityId, value := mCash },
        { id := 3, recipient := minorityId, value := mStockDist,
          allowedLoss := some (mStockPurchase - mStockDist) } ]
      (some parent)
    = .ok ⟨if mStockPurchase ≤ mStockDist then (mStockDist : Int) - mStockPurchase else 0,
        [(parentId, 0), (minorityId, (mCash : Int) + mStockDist - mOldBasis)],
        [(parentId, 0, pCash), (parentId, 1, pStockPurchase),
         (minorityId, 2, mCash), (minorityId, 3, mStockDist)]⟩ := by
  have hNe : minorityId ≠ parentId := Ne.symm hDistinct
  have hPaidBool : (decide (0 < pCash) || decide (0 < pStockDist)) = true := by
    rcases hParentPaid with hc | hs
    · simp [hc]
    · simp [hs]
  by_cases hGain : mStockPurchase ≤ mStockDist <;>
    simp [assessLiquidation, hParentId, hVotes80, hValue80, hCont, hCancel, hPay, hDistinct, hNe,
      hGain, Except.pure, pure, Except.bind, bind,
      show ¬ (parent.votesOutstanding = 0) by omega,
      show ¬ (parent.valueOutstanding = 0) by omega,
      show ¬ (parent.votesOwned > parent.votesOutstanding) by omega,
      show ¬ (parent.valueOwned > parent.valueOutstanding) by omega] <;>
    first | omega | (rcases hParentPaid with hc | hs <;> simp_all <;> omega)

/-- When two domestic individuals receive cash and acquired stock with fully
allowable distribution losses, corporate recognition equals the sum of the
two stock distribution gains or losses and each holder takes FMV basis. -/
theorem assessLiquidation_proRataTwoIndividuals
    (s1 s2 : Nat) (hDistinct : s1 ≠ s2)
    (s1Cash s1StockPurchase s1StockDist s1OldBasis : Nat)
    (s2Cash s2StockPurchase s2StockDist s2OldBasis : Nat) :
    assessLiquidation
      { assets := [(0, s1Cash), (1, s1StockPurchase), (2, s2Cash), (3, s2StockPurchase)],
        stock := [(s1, s1OldBasis), (s2, s2OldBasis)] }
      [ { id := 0, recipient := s1, value := s1Cash },
        { id := 1, recipient := s1, value := s1StockDist,
          allowedLoss := some (s1StockPurchase - s1StockDist) },
        { id := 2, recipient := s2, value := s2Cash },
        { id := 3, recipient := s2, value := s2StockDist,
          allowedLoss := some (s2StockPurchase - s2StockDist) } ]
      none
    = .ok ⟨((s1StockDist : Int) - s1StockPurchase) + ((s2StockDist : Int) - s2StockPurchase),
        [(s1, (s1Cash : Int) + s1StockDist - s1OldBasis),
         (s2, (s2Cash : Int) + s2StockDist - s2OldBasis)],
        [(s1, 0, s1Cash), (s1, 1, s1StockDist),
         (s2, 2, s2Cash), (s2, 3, s2StockDist)]⟩ := by
  have hNe : s2 ≠ s1 := Ne.symm hDistinct
  by_cases h1 : s1StockPurchase ≤ s1StockDist <;>
    by_cases h2 : s2StockPurchase ≤ s2StockDist <;>
    simp [assessLiquidation, hDistinct, hNe, h1, h2, Except.pure, pure, Except.bind, bind] <;>
    omega

/-- Under §336(d)(1)(A)(i), a non-pro-rata liquidating distribution of
depreciated property to a §267(b) related shareholder produces zero recognized
corporate loss (`allowedLoss := some 0`), while the unrelated shareholder's
loss remains allowable under §336(a). -/
theorem assessLiquidation_nonProRataSection336d1
    (s1 s2 : Nat) (hDistinct : s1 ≠ s2)
    (s1Cash s1StockPurchase s1StockDist s1OldBasis : Nat)
    (s2Cash s2StockPurchase s2StockDist s2OldBasis : Nat)
    (hLoss1 : s1StockDist < s1StockPurchase)
    (hLoss2 : s2StockDist < s2StockPurchase) :
    assessLiquidation
      { assets := [(0, s1Cash), (1, s1StockPurchase), (2, s2Cash), (3, s2StockPurchase)],
        stock := [(s1, s1OldBasis), (s2, s2OldBasis)] }
      [ { id := 0, recipient := s1, value := s1Cash },
        { id := 1, recipient := s1, value := s1StockDist, allowedLoss := some 0 },
        { id := 2, recipient := s2, value := s2Cash },
        { id := 3, recipient := s2, value := s2StockDist,
          allowedLoss := some (s2StockPurchase - s2StockDist) } ]
      none
    = .ok ⟨-((s2StockPurchase - s2StockDist : Nat) : Int),
        [(s1, (s1Cash : Int) + s1StockDist - s1OldBasis),
         (s2, (s2Cash : Int) + s2StockDist - s2OldBasis)],
        [(s1, 0, s1Cash), (s1, 1, s1StockDist),
         (s2, 2, s2Cash), (s2, 3, s2StockDist)]⟩ := by
  have hNe : s2 ≠ s1 := Ne.symm hDistinct
  simp [assessLiquidation, hDistinct, hNe,
    show ¬ (s1StockPurchase ≤ s1StockDist) by omega,
    show ¬ (s2StockPurchase ≤ s2StockDist) by omega,
    Except.pure, pure, Except.bind, bind]

/-- Consolidated-group corporate distributee participating in a Reg. §1.1502-34
aggregated §332 complete liquidation. -/
structure ConsolidatedMemberLiquidation where
  member : Nat
  votesOwned : Nat
  valueOwned : Nat
  continuousFromPlan : Bool
  timelyCompleteCancellation : Bool
  paymentForStock : Bool
  deriving Repr, BEq

structure ConsolidatedLiquidationResult where
  corporateResult : Int
  deferredIntercompanyGain : Nat
  shareholderResult : List (Nat × Int)
  received : List (Nat × Nat × Nat)
  section332Members : List Nat
  section337Distributee : Option Nat
  deriving Repr

/-- Complete liquidation with a consolidated corporate group under Reg. §1.1502-34
and §337(c). Aggregated ≥80% group members receive §332(a) nonrecognition and
§334(b)(1) carryover basis; at the target level, only a direct ≥80% distributee
qualifies under §337(a), while gains to <80% consolidated members are deferred
intercompany gains (Reg. §1.1502-13(j)) and losses are disallowed under §336(d)(3). -/
def assessConsolidatedLiquidation (b : Books) (lots : List LiquidatingLot)
    (votesOutstanding valueOutstanding : Nat)
    (members : List ConsolidatedMemberLiquidation) :
    Except LiquidationIssue ConsolidatedLiquidationResult := do
  if !(lots.map (·.id)).Nodup || lots.length != b.assets.length then throw .lotCover
  let totalVotes := (members.map (·.votesOwned)).sum
  let totalValue := (members.map (·.valueOwned)).sum
  if members.isEmpty || !(members.map (·.member)).Nodup ||
      votesOutstanding == 0 || valueOutstanding == 0 ||
      totalVotes > votesOutstanding || totalValue > valueOutstanding then
    throw .parentOwnership
  let groupQualifies :=
    totalVotes * 5 ≥ 4 * votesOutstanding &&
    totalValue * 5 ≥ 4 * valueOutstanding &&
    members.all (fun m => m.continuousFromPlan && m.timelyCompleteCancellation && m.paymentForStock)
  if groupQualifies then
    if !members.all (fun m => lots.any (fun l => l.recipient == m.member && l.value > l.debt)) then
      throw .parentPayment
  let sec332Ids := if groupQualifies then members.map (·.member) else []
  let sec337Direct := if groupQualifies then
      (members.find? (fun m =>
        m.votesOwned * 5 ≥ 4 * votesOutstanding && m.valueOwned * 5 ≥ 4 * valueOutstanding)).map (·.member)
    else none
  let mut result : Int := 0
  let mut deferred : Nat := 0
  let mut received := []
  for l in lots do
    let some (_, basis) := b.assets.find? (fun a => a.1 == l.id) | throw .unknownAsset
    if !b.stock.any (fun s => s.1 == l.recipient) then throw .unknownShareholder
    if l.debt > l.value then throw .overencumbered
    let isSec332 := sec332Ids.contains l.recipient
    let isSec337 := sec337Direct == some l.recipient
    if !isSec337 then
      if l.value ≥ basis then
        let g := l.value - basis
        result := result + g
        if isSec332 then deferred := deferred + g
      else if sec332Ids.isEmpty then
        let some allowed := l.allowedLoss | throw .lossDetermination
        if allowed > basis - l.value then throw .excessLoss
        result := result - allowed
    received := (l.recipient, l.id, if isSec332 then basis else l.value) :: received
  let shareholders := b.stock.map fun (i, basis) =>
    let proceeds : Nat := ((lots.filter (fun l => l.recipient == i)).map (fun l => l.value - l.debt)).sum
    (i, if sec332Ids.contains i then 0 else (proceeds : Int) - basis)
  return ⟨result, deferred, shareholders, received.reverse, sec332Ids, sec337Direct⟩

/-- Under Reg. §1.1502-34 and §337(c), when two 50%-50% consolidated members
receive liquidating distributions from a target with one appreciated lot (`b0 ≤ v0`)
and one loss lot (`v1 < b1`), both members qualify for §332(a) nonrecognition and
§334(b)(1) carryover basis, neither is a direct 80% §337(a) distributee, the gain
is recognized and deferred as an intercompany gain, and the loss is disallowed under
§336(d)(3). -/
theorem assessConsolidatedLiquidation_twoMembers5050
    (m1 m2 : Nat) (hDistinct : m1 ≠ m2)
    (b0 v0 b1 v1 s1 s2 : Nat)
    (hb0 : b0 ≤ v0) (hv0 : 0 < v0)
    (hb1 : v1 < b1) (hv1 : 0 < v1) :
    assessConsolidatedLiquidation
      { assets := [(0, b0), (1, b1)], stock := [(m1, s1), (m2, s2)] }
      [ { id := 0, recipient := m1, value := v0 },
        { id := 1, recipient := m2, value := v1 } ]
      100 100
      [ { member := m1, votesOwned := 50, valueOwned := 50,
          continuousFromPlan := true, timelyCompleteCancellation := true,
          paymentForStock := true },
        { member := m2, votesOwned := 50, valueOwned := 50,
          continuousFromPlan := true, timelyCompleteCancellation := true,
          paymentForStock := true } ]
    = .ok ⟨(v0 : Int) - b0, v0 - b0,
        [(m1, 0), (m2, 0)],
        [(m1, 0, b0), (m2, 1, b1)],
        [m1, m2],
        none⟩ := by
  simp [assessConsolidatedLiquidation, hDistinct, Ne.symm hDistinct,
    hb0, hv0, hv1, show ¬ (b1 ≤ v1) by omega,
    Except.pure, pure, Except.bind, bind]
  omega

end Legal.USTax.Corporate
