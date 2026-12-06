import LegalProofs.USTax.Corporate.ExactFormation

namespace Legal.USTax.Corporate

/-- Holdings from a completed domestic formation. Each lot tracks its current owner's tax basis. -/
structure Books where
  assets : List (Nat × Nat)
  stock : List (Nat × Nat)
  taxableAssetResult : Int := 0
  deriving Repr, Inhabited

private def checkOpeningBalances (x : Exchange) : Except String Unit := do
  let unknown := x.holdings.any fun h =>
    if x.parties.any (fun p => p.id == h.owner) || (x.surrenderIssuerNewShares.isSome &&
        x.priorShareSurrender.any (fun s => s.holders.any (·.owner == h.owner))) then false else
    let issued : Nat := (x.cashUnderwritings.filterMap fun u =>
      let holder := if u.principalResale.isSome && x.integration != .bindingSale then u.underwriter else u.purchaser
      if holder == h.owner && u.stockClass == h.stockClass then some u.shares else none).sum
    issued != h.shares
  if !x.existingAssets.isEmpty || unknown then
    throw "opening books requires the opening balances of all pre-existing owners and assets"
  return ()

private def booksFromFormation (x : Exchange) (result : FormationResult) (units : Nat := 1)
    (registeredOwners : List Nat := []) : Except String Books := do
  match result with
  | .shareSurrender issuer issue rows other =>
    let adjusted ← (applySurrenderBasis x issuer issue rows units).mapError (·.message)
    let registered := if x.surrenderIssuerNewShares.isSome then rows.map (·.owner) else registeredOwners
    let mut books ← booksFromFormation adjusted other units registered
    if x.surrenderIssuerNewShares.isNone then return books
    if x.priorShareSurrender.any (·.outsideShares > 0) then
      throw "opening books requires the old shareholders’ bases outside the surrender register"
    for r in rows do
      let some basis := r.retainedTotalBasis | throw "determine the basis of the retained issuer shares before opening books"
      let stock := books.stock
      let existing := (stock.find? (fun (id,_) => id == r.owner)).elim 0 Prod.snd
      books := {books with stock := (stock.filter (fun (id,_) => id != r.owner)) ++ [(r.owner,existing+basis)]}
    return books
  | .abandonedProperty rows other =>
    let remaining := withoutAbandonments x rows
    checkOpeningBalances remaining
    booksFromFormation remaining other units registeredOwners
  | .operatingAssetPurchase purchases other =>
    let (sold,remaining) ← (separateOperatingPurchases x).mapError (·.message)
    if sold.any (·.cash > 0) then
      throw "opening books requires the source of the cash used before the stock issuance"
    let mut books ← booksFromFormation {remaining with existingAssets := x.existingAssets} other units registeredOwners
    for p in sold do
      let some row := purchases.find? (·.owner == p.id) | throw "missing operating purchase posting"
      for l in p.lots do
        let basis := (row.assetResults.find? (·.1 == l.id)).map (·.2.2)
        let basis := basis.orElse fun _ => (row.cashSaleLosses.find? (·.lot == l.id)).bind (·.corporateBasis)
        let basis := basis.orElse fun _ => do
          let b := (← (← row.expenseAssets).find? (·.lot == l.id)).closing.corporateBasis
          if b.lower == b.upper then some b.lower else none
        let some b := basis | throw "determine the purchased parcel’s cost basis before opening books"
        books := {books with assets := books.assets ++ [(l.id,b)]}
    return books
  | .propertyBarters rows pending companion =>
    if !pending.isEmpty then throw "opening corporate books requires the asset and cash allocation for each barter"
    let owners := rows.map (·.owner)
    if x.holdings.any (fun h => owners.contains h.owner) then
      throw "opening corporate books requires the basis of the barter seller’s previously held shares"
    let (sellers,others) := x.parties.partition (fun p => owners.contains p.id)
    if rows.any (·.cashToOwner > 0) && x.parties.any (fun p => p.lots.any (·.exposure == .money)) then
      throw "identify which corporate cash lot funded the barter before opening the remaining cash balances"
    let mut books ← match companion with
      | some issue => booksFromFormation {x with parties := others} issue units registeredOwners
      | none => pure ⟨[],[],0⟩
    for r in rows do
      let some basis := r.corporation.replacementBasis | throw "determine the corporate replacement basis for the barter"
      let some gain := r.corporation.recognized | throw "determine the corporation’s recognized gain or loss on the barter"
      books := {books with
        assets := books.assets ++ [(r.surrenderedLot,basis)],
        taxableAssetResult := books.taxableAssetResult+gain}
    let posted := rows.map (·.surrenderedLot)
    let cash := sellers.flatMap fun p => (p.lots.filter (fun l => l.exposure == .money && !posted.contains l.id)).map
      (fun l => (l.id,l.value*units))
    return {books with assets := books.assets ++ cash}
  | .principalUnderwriting issuance resales =>
    let mut books ← booksFromFormation x issuance units registeredOwners
    for r in resales do
      let some basis := r.originalBasis | throw "opening stock ledger requires the underwriter's initial basis"
      let balance := ((books.stock.find? fun (owner,_) => owner == r.underwriter).map Prod.snd).getD 0
      if balance < basis then throw "principal resale exceeds the underwriter's opening stock basis"
      let updated := books.stock.map fun (owner,b) =>
        (owner, if owner == r.underwriter then b-basis else if owner == r.purchaser then b+r.purchaserBasis else b)
      let stock := if updated.any (fun (owner,_) => owner == r.purchaser) then updated else updated ++ [(r.purchaser,r.purchaserBasis)]
      books := {books with stock}
    let stillOwns := fun owner =>
      let atControl : Nat := (x.holdings.filterMap fun h => if h.owner == owner then some h.shares else none).sum
      if x.integration == .bindingSale then atControl > 0 else
      let bought : Nat := (resales.filterMap fun r => if r.purchaser == owner then some r.shares else none).sum
      let sold : Nat := (resales.filterMap fun r => if r.underwriter == owner then some r.shares else none).sum
      atControl + bought > sold
    return {books with stock := books.stock.filter fun (owner,_) => stillOwns owner}
  | .qualified entries =>
    let priorAdditions := fun (s : Settlement) => s.founderServices.flatMap fun r =>
      r.retainedBasisAdditions.filterMap fun (block,amount) =>
        if block matches .preexistingClass _ then amount else none
    if entries.any (fun e => !(priorAdditions e).isEmpty && !registeredOwners.contains e.owner) then
      throw "opening books requires the original basis of preexisting shares that received a founder contribution"
    if entries.any (·.hasDualBasisShares) then
      throw "§1015(a): opening a single-basis stock ledger would discard the donee’s separate loss basis"
    let subsidiaries := entries.flatMap fun s => s.founderServices.filterMap (·.subsidiary)
    let adjustments ← subsidiaries.flatMapM fun award => do
      let some lots := award.lotAdjustments | throw "opening books requires the stock lots underlying the parent’s basis increase in its subsidiary"
      return lots
    let gains ← entries.mapM fun s => do
      let some gain := s.corporateBootGain |
        throw "determine the issuer’s recognized boot gain before opening completed books"
      return gain
    let assets := entries.flatMap fun s => s.lots.map fun r =>
      (r.lot,r.corporateBasis + ((adjustments.filter (·.lot == r.lot)).map (·.basisIncrease)).sum)
    return { assets,
             stock := entries.map fun s => (s.owner,s.aggregateStockBasis + s.serviceIncome + s.claimConsideration + s.interestConsideration + (priorAdditions s).sum),
             taxableAssetResult := Int.ofNat gains.sum }
  | _ => throw "opening carryover books requires a qualified exchange"

/-- The original issuance can be assessed without opening completed stock
books after a founder's separate basis or disposition remains unresolved. -/
theorem pendingFounderActivity_requiresSeparateBooks (x : Exchange)
    (qualified : List Settlement) (taxable : List TaxableSettlement)
    (known : List FounderTransferPosting) (units : Nat) :
    booksFromFormation x (.qualifiedPending qualified known) units =
      .error "opening carryover books requires a qualified exchange" ∧
    booksFromFormation x (.pendingFounderFormation qualified taxable known) units =
      .error "opening carryover books requires a qualified exchange" := ⟨rfl,rfl⟩

-- A qualified exchange can establish the transferor's basis while its issuer gain is pending.
#guard
  let x : Exchange := {
    date := 20250630
    holdings := [⟨0,0,100,1⟩]
    parties := [{id := 0, stockValue := 100, lots := [⟨0,.operating 0,100,40,true,20200101⟩]}]
  }
  match form x with
  | .ok (.qualified [entry]) =>
    (booksFromFormation x (.qualified [{entry with corporateBootGain := none}]) matches .error _) &&
      (booksFromFormation x (.qualified [entry])).toOption.map (·.taxableAssetResult) == some 0
  | _ => false

def openBooks (x : Exchange) : Except String Books := do
  checkOpeningBalances x
  booksFromFormation x (← form x)

/-- Carry the monetary denominator with the ledger for subsequent transactions.
All further proceeds or distributions must use the same scaled monetary unit. -/
def openBooksExact (x : Exchange) : Except String (Nat × Books) := do
  checkOpeningBalances x
  let exact ← (assessExact x).mapError (·.message)
  return (exact.denominator, ← booksFromFormation x exact.result exact.denominator)

/-- Ordinary §1001 realization before character-specific limitations. Each lot leaves the ledger once. -/
def sellAsset (b : Books) (id proceeds : Nat) (netDeductibleLoss : Option Nat := none) : Except String Books := do
  let some (_,basis) := b.assets.find? (fun l => l.1 == id) | throw "asset no longer held"
  let result ← if proceeds ≥ basis then pure ((proceeds : Int) - basis) else do
    let some allowed := netDeductibleLoss | throw "determine loss character and §1211/§1231 limits"
    if allowed > basis - proceeds then throw "deductible loss exceeds realized loss"
    pure (-(allowed : Int))
  return {b with assets := b.assets.filter (fun l => l.1 != id),
                 taxableAssetResult := b.taxableAssetResult + result}

structure Payout where
  dividend : Nat
  returnedBasis : Nat
  capitalGain : Nat
  propertyBasis : Nat
  deriving Repr, BEq

/-- §§301(c), 316. Single distribution at year end. E&P are tax E&P, including all
current-year §312 adjustments before this distribution. Current E&P covers dividends
even with accumulated deficits; a current deficit at year end offsets accumulated E&P. -/
def dividendCapacity (current accumulated : Int) : Nat :=
  max current.toNat (current + accumulated).toNat

def waterfall (amount ep stockBasis propertyBasis : Nat) : Payout :=
  let dividend := min amount ep
  let returned := min (amount - dividend) stockBasis
  ⟨dividend, returned, amount - dividend - returned, propertyBasis⟩

/-- Distribution of cash and/or a held property lot. Validate the entire distribution before
posting. The shareholder assumes the stated liability on that property. -/
def distribute (b : Books) (owner cash : Nat) (property : Option (Nat × Nat))
    (debt : Nat) (currentEP accumulatedEP : Int) : Except String (Books × Payout) := do
  let some (_,stockBasis) := b.stock.find? (fun s => s.1 == owner) | throw "unknown shareholder"
  let mut after := b
  let mut value := 0
  if let some (id,fmv) := property then
    let some (_,basis) := b.assets.find? (fun a => a.1 == id) | throw "unknown distributed property"
    value := fmv
    let gain := max fmv debt - basis  -- §311(b), liability floor; no corporate loss
    after := {b with assets := b.assets.filter (fun a => a.1 != id),
                     taxableAssetResult := b.taxableAssetResult + gain}
  else if debt > 0 then throw "distribution liability requires distributed property"
  let out := waterfall (cash + value - debt) (dividendCapacity currentEP accumulatedEP) stockBasis value
  after := {after with stock := after.stock.map fun (i,old) =>
              (i, if i == owner then old - out.returnedBasis else old)}
  return (after,out)

structure CashEvent where
  date : Nat
  owner : Nat
  amount : Nat
  /-- For a deficit year: cumulative current E&P through the day before this distribution. -/
  deficitToDate : Option Int := none
  deriving Repr

/-- Reg. §1.316-2(b), all cash distributions of the year, one recipient per payment date.
Allocate positive current E&P proportionately, then draw accumulated E&P chronologically. -/
def cashDistributionYear (b : Books) (events : List CashEvent) (current accumulated : Int) :
    Except String (Books × List Payout) := do
  let sorted := events.mergeSort (fun a b => a.date ≤ b.date)
  if !(events.map (·.date)).Nodup then throw "same-date distributions require pro rata grouping"
  let total := (events.map (·.amount)).sum
  let currentAvailable := min total current.toNat
  let mut after := b
  let mut priorEPUsed := 0
  let mut records := []
  for ev in sorted do
    if !calendarDate ev.date || ev.date / 10000 != 2025 || ev.amount == 0 then throw "invalid 2025 cash payment"
    let some (_,basis) := after.stock.find? (fun h => h.1 == ev.owner) | throw "unknown shareholder"
    if currentAvailable * ev.amount % total != 0 then throw "use a finer monetary unit for E&P allocation"
    let fromCurrent := currentAvailable * ev.amount / total
    let cumulative ← if current < 0 then
        ev.deficitToDate.elim (throw "establish or prorate current E&P to distribution date") pure
      else pure 0
    let fromPrior := min (ev.amount - fromCurrent) ((accumulated + cumulative).toNat - priorEPUsed)
    let out := waterfall ev.amount (fromCurrent + fromPrior) basis 0
    after := {after with stock := after.stock.map fun (i,v) => (i,if i == ev.owner then v-out.returnedBasis else v)}
    priorEPUsed := priorEPUsed + fromPrior
    records := out :: records
  return (after,records.reverse)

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

structure LiquidationResult where
  corporateResult : Int
  shareholderResult : List (Nat × Int)
  /-- Asset bases in the hands of each distributee. -/
  received : List (Nat × Nat × Nat)
  deriving Repr

/-- Complete liquidation of a solvent domestic C corporation, no §338 election, no §332(d)
special entity. For a §332 liquidation, nonparent minority lots require separate §336(d)(3)
loss treatment. Every outstanding shareholder's single class is cancelled. -/
def liquidate (b : Books) (lots : List LiquidatingLot) (parent : Option ParentLiquidation := none) :
    Except String LiquidationResult := do
  if !(lots.map (·.id)).Nodup || lots.length != b.assets.length then throw "distribute every asset once"
  let mut parentId := none
  if let some p := parent then
    if p.votesOutstanding == 0 || p.valueOutstanding == 0 || p.votesOwned > p.votesOutstanding ||
      p.valueOwned > p.valueOutstanding then throw "invalid parent holdings"
    if p.votesOwned * 5 ≥ 4 * p.votesOutstanding && p.valueOwned * 5 ≥ 4 * p.valueOutstanding &&
      p.continuousFromPlan && p.timelyCompleteCancellation && p.paymentForStock then
      if !lots.any (fun l => l.recipient == p.parent && l.value > l.debt) then throw "no payment for parent stock"
      parentId := some p.parent
  let mut result : Int := 0
  let mut received := []
  for l in lots do
    let some (_,basis) := b.assets.find? (fun a => a.1 == l.id) | throw "unknown asset"
    if !b.stock.any (fun s => s.1 == l.recipient) then throw "unknown shareholder"
    if l.debt > l.value then throw "encumbered property above FMV needs separate shareholder analysis"
    let carry := parentId == some l.recipient
    if !carry then
      if l.value ≥ basis then result := result + (l.value - basis)
      else if parentId.isNone then
        let some allowed := l.allowedLoss | throw "§336(d): determine allowable loss on distributed lot"
        if allowed > basis - l.value then throw "allowable loss exceeds realized loss"
        result := result - allowed
    received := (l.recipient, l.id, if carry then basis else l.value) :: received
  let shareholders := b.stock.map fun (i,basis) =>
    let proceeds : Nat := ((lots.filter (fun l => l.recipient == i)).map (fun l => l.value - l.debt)).sum
    (i, if parentId == some i then 0 else (proceeds : Int) - basis)
  return ⟨result,shareholders,received.reverse⟩

/-- §305(a),(b). An ordinary common-on-common pro rata stock dividend capitalizes existing
basis (§307). Other issues require the listed §305(b) determinations. Whole common shares. -/
def stockDividendBasis (oldShares newShares oldBasis : Nat) (taxableException : Bool) :
    Except String (Nat × Nat) := do
  if taxableException then throw "§305(b): post the FMV as a §301 distribution"
  if oldShares == 0 then throw "missing outstanding common shares"
  let total := oldShares + newShares
  if oldBasis * newShares % total != 0 then throw "use a finer basis unit"
  let issued := oldBasis * newShares / total
  return (oldBasis - issued, issued)

/-- §306(a)(1), domestic nonredemption sale, single block, no statutory exception.
Ordinary income is limited to the dividend the stock would have carried at distribution. -/
def sell306 (basis proceeds originalDividend : Nat) : Nat × Nat :=
  let ordinary := min proceeds originalDividend
  (ordinary, proceeds - ordinary - basis)

/-- §304(a)(1),(b)(2), brother-sister acquisition already determined to have dividend effect
under §302 with §318 attribution. Apply acquiring-corporation E&P first. -/
def relatedPurchaseDividend (price acquiringEP issuingEP stockBasis : Nat) : Payout :=
  waterfall price (acquiringEP + issuingEP) stockBasis 0

end Legal.USTax.Corporate
