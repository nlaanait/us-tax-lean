import LegalProofs.USTax.Corporate.Reorganizations
import LegalProofs.USTax.Entity.Corp

namespace Legal.USTax.Corporate

/-- Calendar-year C corporation, 5-year GDS personal property, half-year convention,
full business use, no §179, no disposal, no long-production-period property.
The supplied acquisition date accounts for the written binding contract rule. -/
def depreciation2025 (cost acquired placedYear : Nat) (bonusEligible electOut : Bool) :
    Except String Nat := do
  if !calendarDate acquired || acquired / 10000 > placedYear || placedYear != 2025 then
    throw "first-year 2025 property required"
  let rate := if !bonusEligible || electOut then 0 else if acquired > 20250119 then 100 else 40
  let bonus := cost * rate / 100
  return bonus + (cost - bonus) * 20 / 100

structure Interest where
  current : Nat := 0
  carried : Nat := 0
  interestIncome : Nat := 0
  adjustedTaxableIncome : Int := 0
  floorPlan : Nat := 0
  exempt : Bool := false
  deriving Inhabited

def allowableInterest (i : Interest) : Nat :=
  let total := i.current + i.carried
  if i.exempt then total else min total (i.interestIncome + i.adjustedTaxableIncome.toNat * 30 / 100 + i.floorPlan)

structure LossLot where
  year : Nat
  remaining : Nat
  deriving Repr, BEq

/-- 2025 Form 1120 lines 28–30. One eligible domestic dividend category at a time,
no §250, no life insurance/farming exceptions. Pre-change losses subject to one
§382 limit must be isolated from unrestricted losses by the caller. -/
structure ReturnInputs where
  year : Nat
  /-- Book result before federal tax and before the separately supplied transaction events.
  Includes book depreciation, book interest expense, and gross domestic dividends. -/
  bookBeforeTax : Int
  bookDepreciation : Nat := 0
  taxDepreciation : Nat := 0
  permanentAddbacks : Nat := 0
  exemptIncome : Nat := 0
  interest : Interest := {}
  qualifiedDomesticDividends : Nat := 0
  dividendOwnershipPct : Nat := 0
  /-- Eligible affiliated dividend under §243(a)(3),(b), including required affiliation period. -/
  affiliatedDividend : Option Bool := none
  lossLots : List LossLot := []
  lossLimit382 : Option Nat := none
  /-- Independently computed §250 deduction (special deductions). -/
  deduction250 : Nat := 0
  /-- Credit after §904 basket limits, independently determined §59A tax and allowed credits. -/
  foreignCredit : Nat := 0
  beat : Nat := 0
  otherAllowedCredits : Nat := 0
  /-- None means a §59(k) nonapplicability finding; some means applicable with resolved §56A AFSI. -/
  afsi : Option Int := none
  camtForeignCredit : Nat := 0

structure ReturnLines where
  beforeSpecial : Int
  drd : Nat
  deduction250 : Nat
  nolDeduction : Nat
  taxableIncome : Int
  regularTax : Nat
  camt : Nat
  federalTax : Nat
  disallowedInterest : Nat
  lossesRemaining : List LossLot
  deriving Repr

def federalReturn (books : Books) (a : ReturnInputs) : Except String ReturnLines := do
  if a.year != 2025 then throw "Form 1120 version covers calendar year 2025"
  if a.interest.floorPlan > a.interest.current then throw "floor plan interest exceeds current expense"
  if a.dividendOwnershipPct > 100 then throw "invalid ownership"
  if a.dividendOwnershipPct ≥ 80 && a.qualifiedDomesticDividends > 0 && a.affiliatedDividend.isNone then
    throw "resolve affiliated-group status and §243(b) before choosing DRD"
  if a.lossLots.any (fun l => l.year ≥ a.year) then throw "loss carryforward must predate the return year"
  let allowed := allowableInterest a.interest
  let line28 := a.bookBeforeTax + books.taxableAssetResult + a.bookDepreciation + a.permanentAddbacks +
    a.interest.current - allowed - a.taxDepreciation - a.exemptIncome
  if a.affiliatedDividend == some true && a.dividendOwnershipPct < 80 then throw "inconsistent affiliation finding"
  let affiliated := a.affiliatedDividend == some true
  let rate := if affiliated then 100 else if a.dividendOwnershipPct ≥ 20 then 65 else 50
  let full := a.qualifiedDomesticDividends * rate / 100
  let drd := if affiliated || line28 - full < 0 then full else min full (line28.toNat * rate / 100)
  if a.deduction250 > 0 && (!a.lossLots.isEmpty || drd > 0) then
    throw "coordinate §250 limitation with DRD and loss vintages"
  if a.deduction250 > (line28 - drd).toNat then throw "§250 deduction exceeds taxable income"
  let beforeNOL := (line28 - drd).toNat
  let sorted := a.lossLots.mergeSort (fun l r => l.year ≤ r.year)
  let mut available := min (a.lossLimit382.getD beforeNOL) beforeNOL
  let mut oldUsed := 0
  let mut newUsed := 0
  let mut remaining := []
  for l in sorted do
    if l.year < 2018 && a.year > l.year + 20 then continue
    let cap := if l.year < 2018 then beforeNOL - oldUsed else (beforeNOL - oldUsed) * 80 / 100 - newUsed
    let use := min l.remaining (min cap available)
    available := available - use
    if l.year < 2018 then oldUsed := oldUsed + use else newUsed := newUsed + use
    if l.remaining > use then remaining := {l with remaining := l.remaining-use} :: remaining
  let taxable := line28 - drd - a.deduction250 - oldUsed - newUsed
  let regular := (Legal.USTax.Entity.corpTax taxable).toNat
  if a.foreignCredit > regular then throw "§904 credit exceeds regular tax"
  if a.afsi.isNone && a.camtForeignCredit != 0 then throw "CAMT credit needs applicable corporation"
  let regularAfterFTC := regular - a.foreignCredit
  let tentative := (a.afsi.getD 0).toNat * 15 / 100 - a.camtForeignCredit
  let camt := tentative - (regularAfterFTC + a.beat)
  let tax := regularAfterFTC + a.beat + camt
  if a.otherAllowedCredits > tax then throw "allowed nonrefundable credits exceed tax"
  return ⟨line28, drd, a.deduction250, oldUsed+newUsed, taxable, regular, camt, tax-a.otherAllowedCredits,
          a.interest.current + a.interest.carried - allowed, remaining.reverse⟩

/-- §59(k) domestic corporation, three full calendar testing years, after group aggregation
and statutory AFSI adjustments. A prior applicable corporation remains subject absent a
separate termination determination. Foreign-parented groups also need the US $100m test. -/
def camtApplicable (prior : Bool) (groupAFSI : List Int) (usAFSI : Option (List Int)) :
    Except String Bool := do
  if prior then return true
  if groupAFSI.length != 3 then throw "need three full testing years or short-period rules"
  if let some us := usAFSI then
    if us.length != 3 then throw "need three US testing years"
    return groupAFSI.sum > 3000000000 && us.sum ≥ 300000000
  return groupAFSI.sum > 3000000000

end Legal.USTax.Corporate
