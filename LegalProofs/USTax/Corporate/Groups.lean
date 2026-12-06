import LegalProofs.USTax.Corporate.Annual

namespace Legal.USTax.Corporate

structure GroupHolding where
  owner : Nat
  subsidiary : Nat
  voteBp : Nat
  valueBp : Nat
  deriving Repr

/-- §1504(a). Eligible domestic stock only (excluding §1504(a)(4) stock).
Ownership percentages are of the subsidiary and the cap table is for one date. -/
def affiliated (parent : Nat) (eligible : List Nat) (stakes : List GroupHolding) :
    Except String (List Nat) := do
  if !eligible.Nodup || !eligible.contains parent then throw "invalid eligible group"
  for s in stakes do
    let rows := stakes.filter (fun h => h.subsidiary == s.subsidiary)
    if s.owner == s.subsidiary || (rows.map (·.voteBp)).sum > 10000 ||
      (rows.map (·.valueBp)).sum > 10000 then throw "invalid group cap table"
  let mut members := [parent]
  for _ in eligible do
    let prev := members
    for id in eligible do
      let held := stakes.filter (fun h => h.subsidiary == id && prev.contains h.owner)
      if !members.contains id && (held.map (·.voteBp)).sum ≥ 8000 &&
          (held.map (·.valueBp)).sum ≥ 8000 then members := id :: members
  return members

structure MatchedSale where
  seller : Nat
  buyer : Nat
  originalBasis : Nat
  intercompanyPrice : Nat
  deriving Repr

/-- Reg. §1.1502-13 ordinary inventory sold within the elected group and later sold
outside in one lot. No intervening events, group exits or character redeterminations. -/
def matchInventory (members : List Nat) (sale : MatchedSale) (outsideSale : Option Nat) :
    Except String (Int × Int) := do
  if sale.seller == sale.buyer || !members.contains sale.seller || !members.contains sale.buyer then
    throw "both distinct counterparties must be members throughout"
  match outsideSale with
  | none => return (0,0)
  | some proceeds => return ((sale.intercompanyPrice : Int) - sale.originalBasis,
                             (proceeds : Int) - sale.intercompanyPrice)

/-- Reg. §1.1502-32, one wholly-owned subsidiary, one stock block.
Negative balance is the excess loss account tracked under §1.1502-19. -/
def adjustedSubsidiaryBasis (opening taxableResult : Int) (exemptIncome nondeductible distributions : Nat) : Int :=
  opening + taxableResult + exemptIncome - nondeductible - distributions

inductive OutboundAsset where
  | ordinaryBusinessProperty
  | stockOrSecurity
  | intangible
  deriving Repr

/-- §367(a)(1), outbound exchange otherwise described by §351. Ordinary appreciated
tangible property only. Rights within §367(d) and stock exceptions need their own facts. -/
def outboundGain (kind : OutboundAsset) (value basis : Nat) : Except String Nat :=
  match kind with
  | .ordinaryBusinessProperty => .ok (outboundRecognition 0 value basis)
  | .stockOrSecurity => .error "§367(a)(2), Reg. §1.367(a)-3: establish stock transfer and agreement"
  | .intangible => .error "§367(d): determine contingent annual payments and useful life"

inductive ForeignPayment where
  | dividend | royalty | interest | services
  deriving BEq, Repr

/-- Gross-basis FDAP payment to a documented foreign corporation. Source and any treaty
rate reflect established entitlement (beneficial owner, LOB and applicable article).
Portfolio interest exemption requires independently established §881(c) conditions. -/
def withholding (kind : ForeignPayment) (amount : Nat) (usSource eci portfolioExempt : Bool)
    (treatyBasisPoints : Option Nat := none) : Except String Nat := do
  if portfolioExempt && kind != .interest then throw "portfolio exemption applies only to interest"
  if eci then throw "effectively connected income requires net-basis treatment and documentation"
  if !usSource || portfolioExempt then return 0
  let rate := treatyBasisPoints.getD 3000
  if rate > 3000 then throw "invalid reduced treaty rate"
  return amount * rate / 10000

structure CfcShare where
  /-- US shareholder's determined pro rata amounts, one CFC/year, after exclusions. -/
  testedResult : Int
  qbai : Nat
  subpartF : Nat
  deriving Repr

/-- Form 8992 method for calendar 2025 (pre-2026 §951A). Specified interest is
the independently determined net specified interest expense. -/
def cfcInclusions (year : Nat) (shares : List CfcShare) (specifiedInterest : Nat) :
    Except String (Nat × Nat) := do
  if year != 2025 then throw "§951A calculation version covers calendar 2025"
  if shares.any (fun s => s.testedResult ≤ 0 && s.qbai != 0) then throw "QBAI requires a tested-income CFC"
  let net := (shares.map CfcShare.testedResult).sum.toNat
  let deemedReturn := (shares.map (·.qbai)).sum / 10 - specifiedInterest
  return ((shares.map (·.subpartF)).sum, net - deemedReturn)

structure CreditBasket where
  category : Nat
  foreignTaxableIncome : Nat
  creditableTax : Nat
  deriving Repr

/-- §§901, 904(a),(d) separate category limits. Inputs are adjusted foreign-source taxable
income and eligible taxes after sourcing, deductions, carryovers and any category haircut. -/
def foreignTaxCredit (worldTaxable regularTax : Nat) (baskets : List CreditBasket) : Except String Nat := do
  if !(baskets.map (·.category)).Nodup then throw "aggregate each §904 category before applying the cap"
  if (baskets.map (·.foreignTaxableIncome)).sum > worldTaxable then throw "resolve domestic loss allocations"
  if worldTaxable == 0 then return 0
  return (baskets.map fun b => min b.creditableTax (regularTax * b.foreignTaxableIncome / worldTaxable)).sum

/-- 2025 consolidated regular tax for one intercompany inventory lot. Each
member's book result excludes both legs of the inventory sale. The group has an
effective election and unchanged membership for the entire year. Deductions and
credits in the return input are already reconciled at group level. -/
def inventoryGroupReturn (parent : Nat) (eligible : List Nat) (stakes : List GroupHolding)
    (memberIncome : List (Nat × Int)) (sale : MatchedSale) (outside : Option Nat)
    (base : ReturnInputs) : Except String ReturnLines := do
  if base.bookBeforeTax != 0 then throw "supply each member's book amount exactly once"
  let group ← affiliated parent eligible stakes
  let ids := memberIncome.map Prod.fst
  if !ids.Nodup || ids.length != group.length || !ids.all group.contains then throw "missing or duplicate member"
  let (seller,buyer) ← matchInventory group sale outside
  federalReturn {assets := [], stock := [], taxableAssetResult := seller + buyer}
    {base with bookBeforeTax := (memberIncome.map Prod.snd).sum}

/-- §482 primary/correlative income adjustments for a settled arm's-length amount.
Positive seller delta is paired with the same reduction to buyer income only for an
immediately deductible and accepted correlative adjustment. -/
def transferPricing (bookPrice : Nat) (armLength : Option Nat) (deductibleCorrelative : Bool) :
    Except String (Int × Int) := do
  let some determined := armLength | throw "§482: pricing method and comparable range required"
  if !deductibleCorrelative then throw "§482: establish correlative treatment, capitalization or timing"
  let difference := (determined : Int) - bookPrice
  return (difference, -difference)

/-- Calendar 2025 domestic C corporation with only Subpart F and GILTI foreign inclusions,
no FDII, §78 dividends, NOLs, DRD or capital-loss offsets. Category inputs are after §250
expense allocation and any §960 haircut. The book result excludes both foreign inclusions. -/
def cfcReturn (base : ReturnInputs) (shares : List CfcShare) (interest : Nat)
    (baskets : List CreditBasket) : Except String ReturnLines := do
  if !base.lossLots.isEmpty || base.qualifiedDomesticDividends != 0 || base.foreignCredit != 0 || base.deduction250 != 0 then
    throw "§250/§172/DRD or additional foreign credits require coordinated calculation"
  let (subpart,gilti) ← cfcInclusions base.year shares interest
  let before := {base with bookBeforeTax := base.bookBeforeTax + subpart + gilti}
  let uncapped ← federalReturn default before
  let deduction := min gilti uncapped.taxableIncome.toNat / 2
  let adjusted := {before with deduction250 := deduction}
  let provisional ← federalReturn default adjusted
  let allowed ← foreignTaxCredit provisional.taxableIncome.toNat provisional.regularTax baskets
  federalReturn default {adjusted with foreignCredit := allowed}

end Legal.USTax.Corporate
