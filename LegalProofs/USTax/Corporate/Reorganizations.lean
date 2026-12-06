import LegalProofs.USTax.Corporate.Transactions

namespace Legal.USTax.Corporate

/-- Direct domestic transactions only. Each constructor records facts for its statutory type.
D control is an externally established finding: acquisitive and divisive D use different control
rules. G/insolvency and D require the qualifying distribution in the plan. -/
inductive Reorganization where
  | merger (statutory : Bool)
  | stockPurchase (acquirer : Nat) (target : List Holding) (votingStockOnly : Bool)
  | assetPurchase (substantiallyAll targetDistributes : Bool)
      (targetFMV votingStockFMV boot liabilities : Nat)
  | assetTransfer (transferorGroupControls qualifyingDistribution : Bool)
  | recapitalization (sameCorporation capitalRestructuring : Bool)
  | changeOfForm (oneContinuingCorporation sameOwnersAndProportions regRequirements : Bool)
  | insolvency (courtSupervised qualifyingDistribution : Bool)
  deriving Repr

/-- Common case-specific findings include continuity where required, plan, business purpose,
parties to the reorganization and any regulatory exclusions. An unresolved finding is explicit. -/
def reorganizationType (r : Reorganization) (commonRequirements : Option Bool) : Except String String := do
  if (← commonRequirements.elim (throw "establish applicable reorganization findings") pure) == false then
    throw "reorganization prerequisites fail"
  let (ok, label) := match r with
    | .merger statutory => (statutory,"A")
    | .stockPurchase buyer cap sole => (sole && controls [buyer] cap,"B")
    | .assetPurchase allAssets distributed total voting boot debt =>
        (allAssets && distributed && total > 0 && voting > 0 &&
         voting + boot + debt ≤ total && votingConsiderationC voting boot total,"C")
    | .assetTransfer control dist => (control && dist,"D")
    | .recapitalization same restructuring => (same && restructuring,"E")
    | .changeOfForm single same reg => (single && same && reg,"F")
    | .insolvency court dist => (court && dist,"G")
  if !ok then throw "transaction fails the claimed §368(a)(1) type"
  return label

structure StockExchangeResult where
  dividend : Nat
  exchangeGain : Nat
  replacementBasis : Nat
  deriving Repr, BEq

/-- §§354, 356(a),(c), 358. One shareholder block, common stock and cash only,
qualified exchange and settled dividend-effect finding. -/
def reorganizeStock (r : Reorganization) (common : Option Bool) (oldBasis newStock cash : Nat)
    (dividendEffect : Bool) (ratableEP : Nat) : Except String StockExchangeResult := do
  let _ ← reorganizationType r common
  if newStock == 0 then throw "all-cash shareholder requires taxable exchange analysis"
  if let .stockPurchase .. := r then
    if cash > 0 then throw "§368(a)(1)(B) requires solely qualifying voting stock"
  let row := (MergerBlock.mk 0 (newStock+cash) oldBasis none).post cash
  let div := if dividendEffect then min row.recognized ratableEP else 0
  return ⟨div, row.recognized-div, row.replacementBasis⟩

structure AcquisitionPosting where
  targetRecognized : Nat
  buyerBooks : Books
  shareholder : StockExchangeResult
  deriving Repr

/-- §§354,356,358,361,362(b). One domestic target asset, one shareholder, common stock and
cash only; all boot is distributed under the plan. Target transfers no liabilities, retained
boot or nonqualifying appreciated property. The shareholder surrenders every target share.
This consumes the target's inside basis and its shareholder's outside basis independently. -/
def assetReorganization (r : Reorganization) (common : Option Bool)
    (target : Books) (assetId assetFMV owner buyerStockFMV cash : Nat)
    (dividendEffect : Bool) (ratableEP : Nat) : Except String AcquisitionPosting := do
  let label ← reorganizationType r common
  if !["A","C","D","F","G"].contains label then throw "requires an asset reorganization"
  if let .assetPurchase _ _ targetValue voting other debt := r then
    if targetValue != assetFMV || voting != buyerStockFMV || other != cash || debt != 0 then
      throw "type-C qualification and settlement describe different consideration"
  let [(id,inside)] := target.assets | throw "single-asset model requires exactly one target asset"
  let [(holder,outside)] := target.stock | throw "single-shareholder settlement required"
  if assetId != id || owner != holder || assetFMV != buyerStockFMV + cash then throw "unreconciled exchange"
  let posting ← reorganizeStock r common outside buyerStockFMV cash dividendEffect ratableEP
  return ⟨0,{assets := [(id,inside)], stock := [(owner,posting.replacementBasis)]}, posting⟩

structure Separation where
  parent : Nat
  controlledTable : List Holding
  distributedAllOrControlWithValidRetention : Bool
  bothActiveFiveYears : Bool
  prohibitedAcquisition : Bool
  device : Bool
  corporateBusinessPurpose : Bool
  disqualifiedDistributionOrAcquisitionPlan : Bool
  deriving Repr

/-- §355 spin-off, no boot or stock surrender, distributed and retained common stock.
Allocate shareholder basis by relative FMV under Reg. §1.358-2. -/
def spinOff (s : Separation) (oldBasis retainedValue distributedValue : Nat) : Except String (Nat × Nat) := do
  if !controls [s.parent] s.controlledTable || !s.distributedAllOrControlWithValidRetention ||
    !s.bothActiveFiveYears || s.prohibitedAcquisition || s.device || !s.corporateBusinessPurpose then
    throw "§355(a),(b): spin-off qualification fails"
  if s.disqualifiedDistributionOrAcquisitionPlan then throw "§355(d)/(e): separate corporate gain calculation"
  let total := retainedValue + distributedValue
  if retainedValue == 0 || distributedValue == 0 || oldBasis * distributedValue % total != 0 then
    throw "require positive values and exact basis allocation"
  let newBasis := oldBasis * distributedValue / total
  return (oldBasis - newBasis,newBasis)

/-- Residual purchase-price allocation (§§338,1060; Reg. §1.338-6). Classes I–VI use
FMV caps, class VII receives the residual. ADSP/AGUB or consideration and the class
of each asset must already be established. Each amount uses the same monetary unit. -/
structure PurchaseAsset where
  id : Nat
  taxClass : Nat
  value : Nat
  deriving Repr

def allocateAcquisition (price : Nat) (assets : List PurchaseAsset) : Except String (List (Nat × Nat)) := do
  if !(assets.map (·.id)).Nodup || assets.any (fun a => a.taxClass < 1 || a.taxClass > 7) then
    throw "duplicate asset or invalid residual-method class"
  let mut remaining := price
  let mut result := []
  for cls in [1:8] do
    let members := assets.filter (fun a => a.taxClass == cls)
    if members.isEmpty then continue
    let total := (members.map (·.value)).sum
    let spend := if cls == 7 then remaining else min total remaining
    if cls == 1 && spend != total then throw "consideration below cash requires separate analysis"
    for a in members do
      let allocated ← if members.length == 1 then pure spend else do
        if total == 0 || spend * a.value % total != 0 then throw "need exact class allocation"
        pure (spend * a.value / total)
      result := (a.id, allocated) :: result
    remaining := remaining - spend
  if remaining != 0 then throw "missing class VII residual asset"
  return result.reverse

structure Attributes where
  pre2018Loss : Nat := 0
  post2017Loss : Nat := 0
  unused382 : Nat := 0
  deriving Repr, Inhabited

/-- §381(a) domestic §332 liquidation or A/C/D/F/G asset acquisition under §361.
The caller has determined eligibility, including the acquisitive-D requirements.
E&P deficits, credits and other §381(c) attributes require separate tracking. -/
def succeedLosses (qualifyingType : String) (target buyer : Attributes) : Except String Attributes := do
  if !["332","A","C","D-acquisitive","F","G"].contains qualifyingType then throw "§381(a) succession unavailable"
  if target.unused382 + buyer.unused382 > 0 then throw "layered ownership-change limits must be retained separately"
  return ⟨target.pre2018Loss + buyer.pre2018Loss, target.post2017Loss + buyer.post2017Loss, 0⟩

/-- §382(g). Each row is a founder/5-percent shareholder (including public groups) with
current percentage by value and its low in the statutory testing period, in basis points.
The historical minima are per shareholder and need not occur on the same date. -/
def ownershipChange (stakes : List (Nat × Nat × Nat)) : Except String Bool := do
  if !(stakes.map Prod.fst).Nodup || stakes.any (fun (_,cur,low) => cur > 10000 || low > cur) ||
    (stakes.map (fun (_,cur,_) => cur)).sum > 10000 then throw "invalid testing-period ownership"
  return (stakes.map (fun (_,cur,low) => cur-low)).sum > 5000

def annual382Limit (equityValue longTermRateBp daysAfter daysInYear unused : Nat) : Except String Nat := do
  if daysInYear == 0 || daysAfter > daysInYear then throw "invalid §382 change-year allocation"
  return unused + equityValue * longTermRateBp * daysAfter / (10000 * daysInYear)

/-- §383(a), single pre-change excess credit, ordinary flat §11 tax, no other
credit limitation or competing pre-change items. remainingLimit is the §382 amount
left after losses and amounts with higher priority under Reg. §1.383-1. -/
def credit383 (credit remainingLimit taxableBeforeCredit : Nat) : Nat :=
  min credit (taxableBeforeCredit * 21 / 100 - (taxableBeforeCredit - remainingLimit) * 21 / 100)

/-- §384(a) for an acquisition within the statute in the recognition period. The
restricted preacquisition loss belongs to the other corporation. Its own built-in gains
and the continuous common-control exception are handled separately. -/
def usableLoss384 (income recognizedBuiltIn otherCompanyLoss : Nat) (commonControlException : Bool) : Nat :=
  min otherCompanyLoss (if commonControlException then income else income - recognizedBuiltIn)

inductive InstrumentClassification where
  | debt | stock | disputed
  deriving Repr, BEq

/-- §385: preserve the legal determination of an ambiguous instrument. The Code identifies
factors and permits regulations. A tally of factors does not establish legal classification. -/
def classifyInstrument (reviewed : Option InstrumentClassification) : Except String InstrumentClassification :=
  match reviewed with
  | some .stock => .ok .stock
  | some .debt => .ok .debt
  | _ => .error "§385: resolve debt/equity character, including instrument terms and applicable regulations"

/-- §338 qualified stock purchase by a corporation over a single 12-month acquisition period.
Percentages are purchases meeting §338(h)(3) after statutory stock exclusions; a §338(h)(10)
election additionally requires eligible sellers and their timely joint election. -/
def deemedAcquisition (purchasedVotes purchasedValue : Nat)
    (corporateBuyer withinTwelveMonths timelyJointElection eligibleSeller : Bool)
    (agub : Nat) (assets : List PurchaseAsset) : Except String (List (Nat × Nat)) := do
  if purchasedVotes > 10000 || purchasedValue > 10000 then throw "invalid stock percentages"
  if !corporateBuyer || !withinTwelveMonths || purchasedVotes < 8000 || purchasedValue < 8000 then
    throw "§338(d)(3): no qualified stock purchase"
  if !eligibleSeller || !timelyJointElection then throw "§338(h)(10) joint election unavailable"
  allocateAcquisition agub assets

end Legal.USTax.Corporate
