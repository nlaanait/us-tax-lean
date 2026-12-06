import LegalProofs.USTax.Corporate.Review

/-! Domestic formation in 2025. IRC §§351(e)(1), 721(b), Reg. §1.351-1(c)(1)–(7).
The asset classification includes statutory look-through and the held-for-investment finding.
Security identifiers distinguish issues, while the portfolio concentration tests group by issuer. -/
namespace Legal.USTax.Corporate

inductive InstrumentKind where
  | corporateStock | otherCorporateEquity | debt | cashItemReceivable | otherIndebtedness | option | forwardContract
  | futuresContract | notionalPrincipalContract | derivative
  deriving BEq, DecidableEq, Repr, Inhabited

inductive SecurityUse where
  | investment | ordinaryCustomerSale | bankingInsuranceBrokerage
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Targets of a ready conversion or exchange under §351(e)(1)(B)(iv).
The last constructor requires an applicable regulatory designation under (viii). -/
inductive ConversionTarget where
  | money | instrument | foreignCurrency | listedFund | eligibleMetal | designatedAsset
  deriving BEq, DecidableEq, Repr, Inhabited

inductive InterestKind where
  | ric | reit | commonTrustFund | publiclyTradedPartnership
  | readilyConvertible (target : ConversionTarget)
  /-- (vi), directly or indirectly. No numerical safe harbor is assumed. -/
  | otherEntity (substantiallyAllListed : Option Bool)
  | diversifiedInvestmentCompanyStock -- Established §368(a)(2)(F)(ii) look-through.
  deriving BEq, DecidableEq, Repr, Inhabited

inductive Exposure where
  | operating (identity : Nat)
  | security (issuer issue : Nat)
  | money
  /-- The issue ID distinguishes instruments for the identical-asset comparison.
  The acquisition-purpose finding affects only the portfolio concentration denominator. -/
  | governmentSecurity (issue : Nat) (acquiredForTest : Bool)
  | unknownInvestment
  | instrument (kind : InstrumentKind) (issuer issue : Nat) (use : SecurityUse)
  | currency (identity : Nat)
  | preciousMetal (identity : Nat) (activeBusinessAfter : Option Bool)
  | interest (entity issue : Nat) (kind : InterestKind)
  deriving BEq, DecidableEq, Repr, Inhabited

structure Position where
  owner : Nat
  exposure : Exposure
  value : Nat
  deriving Repr, Inhabited

/-- Identity for the identical-property test. Instrument use, transfer purpose
and the findings used to classify an interest do not change the identity of an issue. -/
def Exposure.identity : Exposure → Exposure
  | .governmentSecurity i _ => .governmentSecurity i false
  | .instrument .corporateStock i j _ | .interest i j .diversifiedInvestmentCompanyStock => .security i j
  | .instrument k i j _ => .instrument k i j .investment
  | .preciousMetal i _ => .preciousMetal i none
  | .interest i j _ => .interest i j (.otherEntity none)
  | e => e

def Exposure.stockIssuer? : Exposure → Option Nat
  | .security i _ | .instrument .corporateStock i _ _ | .interest i _ .diversifiedInvestmentCompanyStock => some i
  | _ => none

/-- Listed investment value in the §351(e) asset test. Legacy security, cash
and opaque investment constructors denote holdings already classified as investment.
Clause (vi)'s substantially-all-assets finding can include indirect holdings. -/
def Exposure.investmentAsset : Exposure → Option Bool
  | .operating _ => some false
  | .instrument _ _ _ u => some (u == .investment)
  | .preciousMetal _ active => active.map (!·)
  | .interest _ _ (.readilyConvertible .designatedAsset) => none
  | .interest _ _ (.otherEntity substantial) => substantial
  | _ => some true

inductive ConcentrationAsset where
  | issuer (id : Nat)
  | cashItem | government (acquiredForTest : Bool) | otherAsset | nonsecurity
  deriving BEq, Repr, Inhabited

structure ConcentrationPart where
  asset : ConcentrationAsset
  value : Nat
  deriving Repr

/-- Constituent amounts attributable to a reference value of the holding.
Amounts and reference value are relative units. Gross assets can exceed NAV. -/
structure PortfolioProfile where
  exposure : Exposure
  referenceValue : Nat
  parts : List ConcentrationPart
  deriving Repr

structure ValuedAsset where
  exposure : Exposure
  value : Nat
  deriving Repr

structure EntityAssets where
  entity : Nat
  assets : List ValuedAsset
  deriving Repr

structure OwnershipFraction where
  owned : Nat
  total : Nat
  deriving Repr

def OwnershipFraction.valid (f : OwnershipFraction) := f.total > 0 && f.owned ≤ f.total
def OwnershipFraction.ratio (f : OwnershipFraction) := (f.owned : Rat)/f.total

structure SubsidiaryStake where
  parent : Nat
  corporation : Nat
  votes : OwnershipFraction
  value : OwnershipFraction
  /-- Economic entitlement to underlying assets, established for the share classes. -/
  assetShare : OwnershipFraction
  deriving Repr

def SubsidiaryStake.controlled (s : SubsidiaryStake) :=
  2*s.votes.owned ≥ s.votes.total || 2*s.value.owned ≥ s.value.total

structure SubsidiaryStructure where
  root : Nat
  companies : List EntityAssets
  stakes : List SubsidiaryStake
  deriving Repr

structure PlannedInvestmentCompany where
  ricOrReit : Bool
  assets : List ValuedAsset
  deriving Repr

/-- The record describes the contract for the identified property transferred by one owner. -/
structure InvestmentContract where
  bindingSince : Nat
  written : Bool
  continuouslyBinding : Bool
  fixesPropertyAmount : Bool
  pursuant : Bool
  deriving Repr

def InvestmentContract.protects (c : InvestmentContract) : Bool :=
  c.bindingSince ≤ 19970608 && c.written && c.continuouslyBinding && c.fixesPropertyAmount && c.pursuant

theorem contractProtection_iff (c : InvestmentContract) :
    c.protects = true ↔ c.bindingSince ≤ 19970608 ∧ c.written = true ∧ c.continuouslyBinding = true ∧
      c.fixesPropertyAmount = true ∧ c.pursuant = true := by
  simp [InvestmentContract.protects, and_assoc]

/-- Findings for the pre-amendment regulation. Marketability includes qualifying conversion rights. -/
structure HistoricalSecurity where
  exposure : Exposure
  nonconvertibleDebt : Bool
  marketableStockOrSecurity : Bool
  heldForInvestment : Bool
  currencyIsCash : Option Bool := none
  deriving Repr

/-- This selection records an adopted legal interpretation for an identified federal
tax noncorporate entity. The Senate Finance report (S. Rep. 105-33, p. 131 n.69)
and JCS-23-97 (pp. 183–184 n.204) contemplate interim use of the §731 analogy.
Section 1.731-2(c)(3) itself governs partnership distributions. -/
inductive NoncorporatePoolTreatment where
  | interimLegislativeHistory2025
  | noApplicablePartialLookThrough2025
  deriving Repr, BEq

structure NoncorporatePoolOpinion where
  entity : Nat
  treatment : NoncorporatePoolTreatment
  reference : String
  deriving Repr

/-- Documented economic rights of a particular transferred noncorporate interest. -/
structure NoncorporatePoolInterestTerms where
  owner : Nat
  lot : Nat
  entity : Nat
  ratable : Bool
  reference : String
  deriving Repr

structure InvestmentFacts where
  historicalSecurities : Option (List HistoricalSecurity) := none
  /-- Collective legal finding under (c)(5), with all insignificant transfers considered together. -/
  insignificant : List Nat := []
  /-- Subsequent diversification plan within (c)(5). -/
  laterDiversification : Bool := false
  ricOrReit : Bool := false
  /-- Established change in direct or indirect exposure on admission to an existing company. -/
  existingPoolDiversifies : Option Bool := none
  /-- Actual later circumstances required by a plan existing at the transfer date. -/
  plannedCompany : Option PlannedInvestmentCompany := none
  /-- Direct ownership and gross company assets at the applicable testing date. -/
  subsidiaryStructure : Option SubsidiaryStructure := none
  /-- Complete balances for direct and indirect §351(e)(1)(B)(vi) findings.
  These are separate from the transferee's controlled-subsidiary attribution. -/
  underlyingEntities : Option (List EntityAssets) := none
  /-- Entity-specific opinions that adopt the noncorporate interim interpretation.
  The complete balance belongs in `underlyingEntities`. -/
  noncorporatePoolOpinions : Option (List NoncorporatePoolOpinion) := none
  noncorporatePoolInterestTerms : Option (List NoncorporatePoolInterestTerms) := none
  portfolioProfiles : Option (List PortfolioProfile) := none
  /-- Issuer to a common §1563(a) group identifier. Group IDs and standalone
  issuer IDs occupy separate namespaces. -/
  issuerGroups : Option (List (Nat × Nat)) := none
  deriving Inhabited

private def profileAllowed : Exposure → Bool
  | .instrument .corporateStock .. | .instrument .debt .. | .instrument .cashItemReceivable .. | .money | .operating _ |
    .governmentSecurity .. | .unknownInvestment => false
  | .security .. => false
  | _ => true

private def validateInvestmentFacts (facts : InvestmentFacts) : Except FormationReview Unit := do
  if !((facts.underlyingEntities.getD []).map (·.entity)).Nodup then
    throw (review .invalid "duplicateEntityBalance" "§351(e)(1)(B)(vi)" "supply one complete balance for each underlying entity")
  let opinions := facts.noncorporatePoolOpinions.getD []
  if !(opinions.map (·.entity)).Nodup || opinions.any (fun o => o.reference.trimAscii.isEmpty) then
    throw (review .invalid "noncorporatePoolOpinion" "§351(e)(1)(B)(vi)–(vii)" "supply one independently documented interpretation with a reference per noncorporate entity")
  let historical := facts.historicalSecurities.getD []
  if !(historical.map (·.exposure)).Nodup || historical.any (fun h =>
      match h.exposure with
      | .currency _ => h.currencyIsCash.isNone || h.marketableStockOrSecurity || h.nonconvertibleDebt
      | _ => h.currencyIsCash.isSome || (match h.exposure with
      | .security .. | .instrument .corporateStock .. | .instrument .otherCorporateEquity .. |
        .interest _ _ .diversifiedInvestmentCompanyStock | .interest _ _ .ric | .interest _ _ .reit => h.nonconvertibleDebt
      | .instrument .. | .governmentSecurity .. | .unknownInvestment | .interest .. => false
      | _ => true)) then
    throw (review .invalid "historicalSecurityFacts" "Reg. §1.351-1(c)(1)–(3)" "supply one consistent historical classification per security or interest")
  let profiles := facts.portfolioProfiles.getD []
  if !(profiles.map (fun p => p.exposure.identity)).Nodup || profiles.any (fun p =>
      !profileAllowed p.exposure || p.referenceValue == 0 || p.parts.isEmpty || p.parts.any (fun a => a.value == 0)) then
    throw (review .invalid "portfolioProfile" "§368(a)(2)(F)(ii),(iv)" "supply one positive reference value and identified constituent amounts for each instrument requiring classification")
  if !((facts.issuerGroups.getD []).map Prod.fst).Nodup then
    throw (review .invalid "portfolioIssuerGroup" "§368(a)(2)(F)(ii)" "an issuer cannot have multiple controlled-group assignments")

private def portfolioParts (lot : Position) (facts : InvestmentFacts) : Option (List (ConcentrationAsset × Rat)) := do
  if let some row := (facts.portfolioProfiles.getD []).find? (fun p => p.exposure.identity == lot.exposure.identity) then
    return row.parts.map fun a => (a.asset, (lot.value : Rat)*a.value/row.referenceValue)
  let asset ← match lot.exposure with
    | .security i _ | .instrument .corporateStock i _ _ | .instrument .debt i _ _ => some (.issuer i)
    | .money | .instrument .cashItemReceivable .. => some .cashItem
    | .governmentSecurity _ flag => some (.government flag)
    | .operating _ => some .nonsecurity
    | _ => none
  return [(asset, lot.value)]

private def portfolioDiversified (lots : List Position) (facts : InvestmentFacts) : Option Bool := Id.run do
  let rows := lots.map fun l => portfolioParts l facts
  let parts := (rows.filterMap id).flatten
  if parts.any (fun (a,_) => a == .nonsecurity) then return some false
  if rows.any Option.isNone then return none
  let total := (parts.filterMap fun (a,v) => match a with
    | .issuer _ | .government false | .otherAsset => some v | _ => none).sum
  if total == 0 then return some false
  let positions := parts.filterMap fun (a,v) => match a with
    | .issuer i =>
      let group := (facts.issuerGroups.getD []).lookup i
      some ((group.isSome,group.getD i), v)
    | _ => none
  let weights := (positions.map Prod.fst).eraseDups.map fun key =>
    (positions.filterMap fun (k,v) => if k == key then some v else none).sum
  let ranked := weights.mergeSort (· ≥ ·)
  return some (4 * ranked.headD 0 ≤ total && 2 * (ranked.take 5).sum ≤ total)

private def allDiversified (lots : List Position) (owners : List Nat) (facts : InvestmentFacts) : Option Bool :=
  let outcomes := owners.map fun i => portfolioDiversified (lots.filter (fun p => p.owner == i)) facts
  if outcomes.contains (some false) then some false
  else if outcomes.all (· == some true) then some true else none

/-- Only the underlying classes in clauses (i)–(v) and (viii) enter these
balances. A lower-tier interest with a homogeneous balance has a determinate
character. A mixed lower-tier interest needs further tracing before election. -/
private def statutoryConstituent (homogeneous : List (Nat × Bool)) (e : Exposure) : Option Bool :=
  match e with
  | .interest child _ (.otherEntity _) => homogeneous.lookup child
  | .instrument .. => some true
  | _ => e.investmentAsset

/-- Uniform underlying compositions settle the two endpoints of "substantially
all". A mixed or missing balance needs a legal finding. A partly listed entity
never becomes a wholly listed underlying asset merely because its own interest
qualifies under clause (vi), which refers only to (i)–(v) and (viii). -/
private def knownCompositions (entities : List EntityAssets) (known : List (Nat × Bool)) :
    Nat → List (Nat × Bool)
  | 0 => known
  | fuel+1 => Id.run do
    let newRows := entities.filterMap fun row => do
      if (known.lookup row.entity).isSome then none else
        let valued := row.assets.filter (fun a => a.value > 0)
        if valued.isEmpty then none else
          let classes := valued.map fun a => statutoryConstituent known a.exposure
          if classes.all (· == some true) then some (row.entity,true)
          else if classes.all (· == some false) then some (row.entity,false)
          else none
    if newRows.isEmpty then return known
    return knownCompositions entities (newRows ++ known) fuel

private def resolveEntityAssets (entities : List EntityAssets) (assets : List ValuedAsset) :
    Except FormationReview (List ValuedAsset) := do
  if entities.isEmpty then return assets
  let compositions := knownCompositions entities [] entities.length
  assets.mapM fun a => do
    let .interest id issue (.otherEntity finding) := a.exposure | return a
    let homogeneous := compositions.lookup id
    if homogeneous.any (fun b => finding.any (· != b)) then
      throw (review .invalid "conflictingEntityComposition" "§351(e)(1)(B)(vi)" "substantially-all finding contradicts the complete direct and indirect holdings")
    return {a with exposure := .interest id issue (.otherEntity (finding.orElse fun _ => homogeneous))}

private def fullInterimInclusion (listed total : Nat) : Bool := 10*listed ≥ 9*total

private def interimShare (listed total : Nat) : Rat :=
  if fullInterimInclusion listed total then 1
  else if 5*listed ≥ total then (listed : Rat)/total
  else 0

/-- Columns are total assets, established investment value, additional uncertain
value, and the part of the uncertainty attributable to elected noncorporate treatment.
Investment value is measured using the FMV of the interest in the transferee's hands. -/
private def assetColumns (facts : InvestmentFacts) (assets : List (ValuedAsset × Bool))
    (scenario : Option (Nat × Option NoncorporatePoolTreatment) := none) :
    Except FormationReview (List Rat) := do
  let entities := facts.underlyingEntities.getD []
  let homogeneous := knownCompositions entities [] entities.length
  let opinions := facts.noncorporatePoolOpinions.getD []
  let mut known : Rat := 0
  let mut uncertain : Rat := 0
  let mut pendingElected : Rat := 0
  for (a,ratable) in assets do
    if a.value == 0 then continue
    if let .interest entity _ (.otherEntity finding) := a.exposure then
      let treatment := (opinions.find? (fun o => o.entity == entity)).map (·.treatment) |>.orElse
        (fun _ => (scenario.filter (·.1 == entity)).bind Prod.snd)
      let underlying := (entities.find? (fun row => row.entity == entity)).map (·.assets) |>.getD []
      let classified := (underlying.filter (fun u => u.value > 0)).map fun u =>
        (statutoryConstituent homogeneous u.exposure, u.value)
      let total := (classified.map Prod.snd).sum
      let listed := (classified.filterMap fun (c,v) => if c == some true then some v else none).sum
      let untraced := (classified.filterMap fun (c,v) => if c.isNone then some v else none).sum
      if treatment == some .interimLegislativeHistory2025 then
        if total > 0 &&
            (finding == some true && !fullInterimInclusion (listed+untraced) total ||
             finding == some false && fullInterimInclusion listed total) then
          throw (review .invalid "conflictingNoncorporatePoolOpinion" "§351(e)(1)(B)(vi)–(vii)" "the substantially-all finding conflicts with the adopted 90-percent interim interpretation")
        if finding == some true then
          known := known + a.value
        else
          let lower := if total == 0 then 0 else interimShare listed total
          let upper := if total == 0 then 1 else interimShare (listed+untraced) total
          if ratable || upper == 0 || lower == 1 then
            known := known + a.value * lower
            pendingElected := pendingElected + a.value * (upper-lower)
          else
            uncertain := uncertain + a.value
        continue
      if finding == some false && treatment != some .noApplicablePartialLookThrough2025 then
        -- The balance can rule out the interim rule at the entity level.
        -- Within the eligible range only substantiated ratable rights
        -- justify imposing the entity percentage on a particular interest.
        let eligibleShare := interimShare (listed+untraced) total
        let upper := if total == 0 then 1
          else if ratable || eligibleShare == 0 then eligibleShare else 1
        uncertain := uncertain + a.value * upper
        continue
    match a.exposure.investmentAsset with
    | some true => known := known + a.value
    | some false => pure ()
    | none => uncertain := uncertain + a.value
  return [((assets.map (·.1.value)).sum : Nat),known,uncertain,pendingElected]

/-- Unknown old-law classifications are bounded by treating the position as wholly
ordinary or wholly qualifying. Omitting a debt from both columns lies between those cases. -/
private def historicalColumns (records : List HistoricalSecurity) (assets : List ValuedAsset) : List Nat := Id.run do
  let mut total := 0
  let mut known := 0
  let mut uncertain := 0
  for a in assets do
    if a.exposure == .money then continue
    let h := records.find? (·.exposure == a.exposure)
    if h.any (fun r => r.nonconvertibleDebt || r.currencyIsCash == some true) then continue
    total := total + a.value
    let counted : Option Bool := match a.exposure with
      | .operating _ | .preciousMetal .. => some false
      | .currency _ => h.map (fun _ => false)
      | .interest _ _ .ric | .interest _ _ .reit => some (h.all (·.heldForInvestment))
      | .instrument k _ _ u =>
        if u == .investment then h.map (fun r => r.marketableStockOrSecurity && r.heldForInvestment)
        else if k == .corporateStock || k == .otherCorporateEquity || h.isSome then some false else none
      | _ => h.map (fun r => r.marketableStockOrSecurity && r.heldForInvestment)
    match counted with
    | some true => known := known + a.value
    | some false => pure ()
    | none => uncertain := uncertain + a.value
  return [total,known,uncertain,0]

def strictInvestmentThreshold {α : Type} [OfNat α 4] [OfNat α 5] [Mul α] [Add α]
    [LT α] [LE α] [DecidableLT α] [DecidableLE α] (total known unknown : α) : Option Bool :=
  if 5*known > 4*total then some true
  else if 5*(known+unknown) ≤ 4*total then some false else none

/-- Any exact completion within the supplied valuation interval gives the
same asset-threshold decision whenever the interval evaluator decides. -/
theorem strictAssetThreshold_of_interval (total known unknown actual : Rat)
    (lower : known ≤ actual) (upper : actual ≤ known + unknown)
    (decision : Bool) (resolved : strictInvestmentThreshold total known unknown = some decision) :
    (decide (5 * actual > 4 * total)) = decision := by
  unfold strictInvestmentThreshold at resolved
  split at resolved
  · rename_i above
    have actualAbove : 4 * total < 5 * actual :=
      Rat.not_le.mp fun h => Rat.not_le.mpr above
        (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left lower (by decide)) h)
    have yes : true = decision := Option.some.inj resolved
    simp [actualAbove, ← yes]
  · split at resolved
    · rename_i below
      have actualBelow : 5 * actual ≤ 4 * total :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left upper (by decide)) below
      have no : false = decision := Option.some.inj resolved
      simp [Rat.not_lt.mpr actualBelow, ← no]
    · contradiction

/-- Omitting an uncertain nonnegative operating contribution maximizes the
investment percentage for a direct portfolio of securities and operating assets. -/
theorem directPortfolio_belowInvestmentThreshold (securities operating : Nat) :
    securities ≤ 4 * operating ↔ ∀ retained : Nat,
      strictInvestmentThreshold (securities + operating + retained) securities 0 = some false := by
  constructor
  · intro bound retained
    have below : 5 * securities ≤ 4 * (securities + operating + retained) := by omega
    simp [strictInvestmentThreshold, Nat.not_lt.mpr below, below]
  · intro every
    have base := every 0
    apply Decidable.byContradiction
    intro exceeds
    have above : 4 * (securities + operating) < 5 * securities := by omega
    simp [strictInvestmentThreshold, above] at base

private def equityIssuer (e : Exposure) : Option Nat :=
  match e with
  | .instrument .otherCorporateEquity i _ _ |
    .interest i _ .reit | .interest i _ .ric => some i
  | _ => e.stockIssuer?

private def subsidiaryIssuer (e : Exposure) : Option Nat :=
  match e with | .instrument .debt i _ _ => some i | _ => equityIssuer e

/-- Each company owns its directly counted assets plus its ratable shares of
controlled subsidiaries. Eliminate the ownership coefficients once for all
valuation columns. This also handles convergent cross-holdings exactly. -/
private def consolidatedColumns (rows : List (List Rat)) : Except FormationReview (List Rat) := do
  let mut matrix := rows.toArray
  for j in [:rows.length] do
    let some pivot := (List.range rows.length).find? (fun i => i ≥ j && matrix[i]![j]! != 0)
      | throw (review .invalid "subsidiaryValuation" "Reg. §1.351-1(c)(4)" "ownership shares do not determine a unique ratable asset valuation")
    matrix := matrix.swapIfInBounds j pivot
    let factor := matrix[j]![j]!
    let row := matrix[j]!.map (· / factor)
    matrix := matrix.set! j row
    for i in [:rows.length] do
      if i != j then
        let coefficient := matrix[i]![j]!
        if coefficient != 0 then
          matrix := matrix.set! i (List.zipWith (fun a b => a-coefficient*b) matrix[i]! row)
  return matrix[0]!.drop rows.length

private def subsidiaryColumns (rootAssets : List (ValuedAsset × Bool)) (g : SubsidiaryStructure)
    (columns : List (ValuedAsset × Bool) → Except FormationReview (List Rat)) :
    Except FormationReview (List Rat) := do
  if !(g.companies.map (·.entity)).Nodup || g.companies.any (fun c => c.entity == g.root) ||
      !(g.stakes.map (fun s => (s.parent,s.corporation))).Nodup || g.stakes.any (fun s =>
        s.parent == s.corporation || !s.votes.valid || !s.value.valid || !s.assetShare.valid) then
    throw (review .invalid "subsidiaryOwnership" "Reg. §1.351-1(c)(4)" "identify unique companies and direct stakes with valid voting, value and economic ownership fractions")
  for child in (g.stakes.map (·.corporation)).eraseDups do
    let stakes := g.stakes.filter (fun s => s.corporation == child)
    if (stakes.map (fun s => s.assetShare.ratio)).sum > 1 ||
       (stakes.map (fun s => s.votes.ratio)).sum > 1 || (stakes.map (fun s => s.value.ratio)).sum > 1 then
      throw (review .invalid "subsidiaryOwnershipTotal" "Reg. §1.351-1(c)(4)" "direct owners' interests exceed one hundred percent")
  let edges := g.stakes.filter (·.controlled)
  let mut nodes := [g.root]
  for _ in [:edges.length] do
    let reached := edges.filterMap fun s => if nodes.contains s.parent then some s.corporation else none
    let next := (nodes ++ reached).eraseDups
    if next.length == nodes.length then break
    nodes := next
  let rows ← nodes.mapM fun parent => do
    let assets ← if parent == g.root then pure rootAssets else do
      let some c := g.companies.find? (fun c => c.entity == parent)
        | throw (review .missing "subsidiaryAssets" "Reg. §1.351-1(c)(4)" "supply gross underlying holdings for each controlled subsidiary")
      pure (c.assets.map fun a => (a,false))
    let children := edges.filter (fun s => s.parent == parent)
    if children.any (fun s => !assets.any (fun a => equityIssuer a.1.exposure == some s.corporation)) then
      throw (review .invalid "subsidiaryHolding" "Reg. §1.351-1(c)(4)" "parent balance lacks the reported subsidiary position")
    let direct := assets.filter (fun a => !children.any (fun s => subsidiaryIssuer a.1.exposure == some s.corporation))
    let coefficients := nodes.map fun child =>
      let fraction := (children.find? (fun s => s.corporation == child)).map (fun s => s.assetShare.ratio)
      (if parent == child then 1 else 0) - fraction.getD 0
    return coefficients ++ (← columns direct)
  consolidatedColumns rows

/-- Match one item of identified ratable-rights evidence to one direct
position. Identical positions of the same owner are interchangeable for the
value sum, but a certificate cannot cover a second occurrence. -/
private def directRatableFlags (assets certificates : List Position) : List Bool := Id.run do
  let mut remaining := certificates
  let mut flags := []
  for a in assets do
    let same := fun b : Position => b.owner == a.owner && b.exposure == a.exposure && b.value == a.value
    let found := remaining.any same
    if found then remaining := remaining.eraseP same
    flags := found :: flags
  return flags.reverse

/-- Unknown metal use or entity composition affects only a threshold the unknown
holdings could change. Post-transfer plans use the scheduled company composition. -/
def investmentAssetTest (after : List Position) (facts : InvestmentFacts) (historical := false)
    (scenario : Option (Nat × Option NoncorporatePoolTreatment) := none)
    (ratablePositions : List Position := []) : Except FormationReview (Option Bool) := do
  let assets := (facts.plannedCompany.map (·.assets)).getD (after.map fun p => ⟨p.exposure,p.value⟩)
  let flags := if facts.plannedCompany.isSome then List.replicate assets.length false
    else directRatableFlags after ratablePositions
  let entities := facts.underlyingEntities.getD []
  let resolve := fun xs => if historical then pure xs else resolveEntityAssets entities xs
  let columns := if historical then fun xs =>
    pure ((historicalColumns (facts.historicalSecurities.getD []) (xs.map Prod.fst)).map (fun (n : Nat) => (n : Rat)))
    else fun xs => assetColumns facts xs scenario
  let assets ← resolve assets
  let marked := assets.zip flags
  let ric := (facts.plannedCompany.map (·.ricOrReit)).getD facts.ricOrReit
  if ric then return some true
  let v ← if let some g := facts.subsidiaryStructure then do
    let companies ← g.companies.mapM fun c => do
      return {c with assets := ← resolve c.assets}
    subsidiaryColumns marked {g with companies} columns
  else columns marked
  let total := v[0]!
  let known := v[1]!
  let uncertain := v[2]!
  let pendingElected := v[3]!
  let result := strictInvestmentThreshold total known (uncertain+pendingElected)
  if result.isNone && pendingElected > 0 &&
      ((strictInvestmentThreshold total known uncertain).isSome ||
       (strictInvestmentThreshold total (known+pendingElected) uncertain).isSome) then
    throw (review .missing "noncorporatePoolBalance" "§351(e)(1)(B)(vi)–(vii)" "supply the complete noncorporate pool FMVs and trace its uncertain investments")
  return result

/-- The alternative treatment is the only unresolved investment input in
this case. Both numerators are exact, even in whole input monetary units. -/
structure NoncorporatePoolAlternatives where
  entity : Nat
  totalAssetValue : Nat
  withoutPartial : Rat
  interimPartial : Rat
  deriving Repr, BEq

def noncorporatePoolAlternatives (after : List Position) (facts : InvestmentFacts)
    (ratable : List Position := []) :
    Except FormationReview (Option NoncorporatePoolAlternatives) := do
  if facts.ricOrReit || facts.plannedCompany.isSome || facts.subsidiaryStructure.isSome ||
      !(facts.noncorporatePoolOpinions.getD []).isEmpty then return none
  let [pool] := facts.underlyingEntities.getD [] | return none
  let holdings := after.filterMap fun a => match a.exposure with
    | .interest entity _ (.otherEntity (some false)) =>
      if a.value > 0 then some entity else none
    | _ => none
  if holdings.isEmpty || holdings.any (· != pool.entity) then return none
  let constituents := pool.assets.filter (·.value > 0)
  if constituents.isEmpty || constituents.any (fun a =>
      (statutoryConstituent [] a.exposure).isNone) then return none
  let poolValue := (constituents.map (·.value)).sum
  let listed := (constituents.filterMap fun a =>
    if statutoryConstituent [] a.exposure == some true then some a.value else none).sum
  if 5*listed < poolValue || fullInterimInclusion listed poolValue then return none
  let assets ← resolveEntityAssets [pool] (after.map fun p => ⟨p.exposure,p.value⟩)
  let marked := assets.zip (directRatableFlags after ratable)
  let without ← assetColumns facts marked (some (pool.entity,some .noApplicablePartialLookThrough2025))
  let interim ← assetColumns facts marked (some (pool.entity,some .interimLegislativeHistory2025))
  if without[2]! != 0 || without[3]! != 0 || interim[2]! != 0 || interim[3]! != 0 then return none
  return some ⟨pool.entity,(after.map (·.value)).sum,without[1]!,interim[1]!⟩

/-- A missing subsidiary balance matters only if diversification is established.
Malformed evidence remains an error even when another test could decide. -/
private def assetAssessment (after : List Position) (facts : InvestmentFacts) (historical : Bool)
    (scenario : Option (Nat × Option NoncorporatePoolTreatment) := none)
    (ratablePositions : List Position := []) :
    Except FormationReview (Except FormationReview (Option Bool)) :=
  match investmentAssetTest after facts historical scenario ratablePositions with
  | .error r => if r.kind == .missing then .ok (.error r) else .error r
  | .ok v => .ok (.ok v)

private def combineInvestmentTests (historical : Bool) (assetType : Except FormationReview (Option Bool)) (diversifies : Bool) : Except FormationReview Bool := do
  if !diversifies then return false
  let resolved ← assetType
  if historical && resolved.isNone then
    throw (review .missing "historicalMarketability" "Reg. §1.351-1(c)(1)–(3)" "identify excluded debt and the investment use and marketability of the historical holdings")
  let some result := resolved | throw (review .missing "investmentAssetUse" "§351(e)(1)(B)(iv)–(viii)"
    "establish the applicable designation, the metal's use, or the entity's composition, class economics and applicable look-through treatment")
  return result

private def concentrationFinding (v : Option Bool) : Except FormationReview Bool := do
  let some b := v | throw (review .missing "portfolioConstituents" "Reg. §1.351-1(c)(6), §368(a)(2)(F)" "identify the portfolio's cash items, attributed issuer holdings and Government securities for the 25 and 50 percent tests")
  return b

def assessInvestmentCompany (contributions after : List Position) (facts : InvestmentFacts) (historical := false)
    (scenario : Option (Nat × Option NoncorporatePoolTreatment) := none)
    (ratablePositions : List Position := []) : Except FormationReview Bool := do
  validateInvestmentFacts facts
  let assetType ← assetAssessment after facts historical scenario ratablePositions
  if let .ok (some false) := assetType then return false
  if facts.laterDiversification then return ← combineInvestmentTests historical assetType true
  let lots := contributions.filter (fun l => l.value > 0 && !facts.insignificant.contains l.owner)
  if lots.isEmpty || facts.insignificant.any (fun i => !contributions.any (fun l => l.owner == i)) then
    throw (review .invalid "insignificantOwners" "§351(e)(1)" "invalid collective insignificant-contribution finding")
  let owners := (lots.map (·.owner)).eraseDups
  if owners.length ≤ 1 then return false
  if lots.any (fun l => l.exposure == .unknownInvestment) then
    throw (review .missing "issueIdentity" "§351(e)(1)" "Reg. §1.351-1(c)(5): identify the contributed issues and issuers")
  let reference := lots.filter (fun l => l.owner == owners.head!)
  let total := fun (xs : List Position) => (xs.map (·.value)).sum
  let weight := fun (xs : List Position) (e : Exposure) =>
    total (xs.filter (fun l => l.exposure.identity == e.identity))
  let identical := owners.all fun i =>
    let portfolio := lots.filter (fun l => l.owner == i)
    lots.all fun l => weight portfolio l.exposure * total reference ==
                      weight reference l.exposure * total portfolio
  if identical then return false
  return ← combineInvestmentTests historical assetType (!(← concentrationFinding (allDiversified lots owners facts)))

def assessExistingPool (incoming after : List Position) (facts : InvestmentFacts) (historical := false)
    (ratablePositions : List Position := []) : Except FormationReview Bool := do
  validateInvestmentFacts facts
  let assetType ← assetAssessment after facts historical (ratablePositions := ratablePositions)
  if let .ok (some false) := assetType then return false
  if facts.laterDiversification then return ← combineInvestmentTests historical assetType true
  let lots := incoming.filter (fun p => p.value > 0 && !facts.insignificant.contains p.owner)
  if lots.isEmpty || facts.insignificant.any (fun i => !incoming.any (fun p => p.owner == i)) then
    throw (review .invalid "existingPoolContributors" "§351(e)(1)" "significant incoming holdings and documented owners are required")
  let owners := (lots.map (·.owner)).eraseDups
  let diversified := allDiversified lots owners facts
  let post := (facts.plannedCompany.map (·.assets)).getD (after.map fun p => ⟨p.exposure,p.value⟩)
  let exposures := lots.map (fun p => p.exposure.identity) ++
    (post.filter (fun p => p.value > 0)).map (fun p => p.exposure.identity)
  let identical := exposures.all fun e => e != .unknownInvestment && e == exposures.headD .unknownInvestment
  if identical || diversified == some true then
    if facts.existingPoolDiversifies == some true then
      throw (review .invalid "contradictoryPoolFinding" "§351(e)(1)" "diversification finding contradicts identified exposures or diversified portfolios")
    return false
  let some finding := facts.existingPoolDiversifies | throw (review .missing "poolExposureChange" "§351(e)(1)" "establish whether the exchange changes the transferors' direct or indirect investment exposure")
  if finding then
    let _ ← concentrationFinding diversified
  return ← combineInvestmentTests historical assetType finding

def investmentCompany (contributions after : List Position) (facts : InvestmentFacts) : Except String Bool :=
  (assessInvestmentCompany contributions after facts).mapError (·.message)

/-- Count the combined voting power and the shares of each outstanding nonvoting class. -/
structure Holding where
  owner : Nat
  stockClass : Nat
  shares : Nat
  votesPerShare : Nat
  deriving Repr, Inhabited, BEq, DecidableEq

def controls (owners : List Nat) (table : List Holding) : Bool := Id.run do
  let group := table.filter (fun h => owners.contains h.owner)
  let votes := fun (hs : List Holding) => (hs.map fun h => h.shares * h.votesPerShare).sum
  if votes table == 0 || 5 * votes group < 4 * votes table then return false
  let nonvoting := table.filter (fun h => h.votesPerShare == 0)
  return nonvoting.all fun h =>
    let count := fun (hs : List Holding) =>
      ((hs.filter (fun row => row.stockClass == h.stockClass)).map (·.shares)).sum
    5 * count group ≥ 4 * count table

theorem controls_permute {a b : List Nat} (p : a.Perm b) (table : List Holding) :
    controls a table = controls b table := by
  have same : ∀ i : Nat, a.contains i = b.contains i := by
    intro i
    simp only [List.contains_eq_mem]
    by_cases ha : i ∈ a
    · simp [ha, p.mem_iff.mp ha]
    · have hb : i ∉ b := fun h => ha (p.mem_iff.mpr h)
      simp [ha, hb]
  simp only [controls, same]

private theorem weighted_subset (a b : List Nat) (small : ∀ id, a.contains id = true → b.contains id = true)
    (table : List Holding) (weight : Holding → Nat) :
    ((table.filter fun h => a.contains h.owner).map weight).sum ≤
      ((table.filter fun h => b.contains h.owner).map weight).sum := by
  induction table with
  | nil => simp
  | cons h rest ih =>
    by_cases ha : a.contains h.owner
    · have hb := small h.owner ha
      simpa only [List.filter_cons,ha,hb,ite_true,ite_false,Bool.false_eq_true,List.map_cons,List.sum_cons] using Nat.add_le_add_left ih (weight h)
    · by_cases hb : b.contains h.owner
      · simp only [List.filter_cons,ha,hb,ite_true,ite_false,Bool.false_eq_true,List.map_cons,List.sum_cons]
        omega
      · simpa only [List.filter_cons,ha,hb,ite_true,ite_false,Bool.false_eq_true,List.map_cons,List.sum_cons] using ih

/-- On a fixed post-issuance register, adding eligible owners preserves any passing vote and nonvoting-class tests. -/
theorem controls_grows (a b : List Nat) (small : ∀ id, a.contains id = true → b.contains id = true)
    (table : List Holding) (ok : controls a table = true) : controls b table = true := by
  simp only [controls, Id.run, Bool.or_eq_true] at ok ⊢
  split at ok
  · contradiction
  · rename_i ha
    have votes := weighted_subset a b small table (fun h => h.shares * h.votesPerShare)
    split
    · rename_i hb
      rcases hb with zero | ratio
      · exact False.elim (ha (Or.inl zero))
      · have hv := not_or.mp ha
        simp only [decide_eq_true_eq] at hv ratio
        omega
    · dsimp [pure] at ok ⊢
      simp only [List.all_eq_true] at ok ⊢
      intro h hh
      specialize ok h hh
      have count := weighted_subset a b small (table.filter fun row => row.stockClass == h.stockClass) Holding.shares
      simp only [List.filter_filter, Bool.and_comm] at count ok ⊢
      change ((table.filter (fun row => row.stockClass == h.stockClass && a.contains row.owner)).map (fun x => x.shares)).sum ≤
        ((table.filter (fun row => row.stockClass == h.stockClass && b.contains row.owner)).map (fun x => x.shares)).sum at count
      simp only [decide_eq_true_eq] at ok ⊢
      omega

end Legal.USTax.Corporate
