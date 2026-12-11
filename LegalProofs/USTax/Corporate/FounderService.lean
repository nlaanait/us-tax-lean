import LegalProofs.USTax.Corporate.AssumedExpense
import LegalProofs.USTax.Corporate.ShareSurrender
import LegalProofs.USTax.Corporate.RelatedAcquisition

namespace Legal.USTax.Corporate

/-- First established event after an issuer transfers substantially nonvested shares
for its own services. Sale is an arm's-length disposition. -/
inductive AwardEvent83 where
  | vest (date marketValue : Nat)
  | sale (date proceeds : Nat)
  | forfeiture (date : Nat)
  deriving Repr, BEq, Inhabited

def AwardEvent83.date : AwardEvent83 → Nat
  | .vest d _ | .sale d _ | .forfeiture d => d

/-- A direct award for which the service provider pays zero. Grant value ignores
lapse restrictions. Election validity is a finding under §83(b) and Reg. §1.83-2. -/
structure ServiceAward83 where
  block : Nat
  grantValue : Nat
  validElection : Bool
  firstEvent : Option AwardEvent83 := none
  stockClass : Nat
  shares : Nat
  deriving Repr, Inhabited

structure AwardPosting83 where
  block : Nat
  closingIncome : Nat
  employeeOwnsAtClosing : Bool
  closingBasis : Nat
  holdingPeriodRunsAfter : Option Nat
  eventDate : Option Nat
  eventCompensation : Option Nat
  dispositionRealization : Option Int
  remainingBasisAfterEvent : Option Nat
  deriving Repr, BEq

def ServiceAward83.post (a : ServiceAward83) (closing : Nat) (paid : Nat := 0)
    (forfeitureRefund : Nat := 0) : AwardPosting83 := Id.run do
  let income := if a.validElection then a.grantValue - paid else 0
  let stockBasis := if a.validElection then paid + income else 0
  let period := if a.validElection then some closing else none
  let row : AwardPosting83 := ⟨a.block,income,a.validElection,stockBasis,period,a.firstEvent.map AwardEvent83.date,none,none,none⟩
  match a.firstEvent with
  | none => return row
  | some (.vest date value) =>
    return {row with
      eventCompensation := some (if a.validElection then 0 else value - paid),
      remainingBasisAfterEvent := some (if a.validElection then stockBasis else paid + (value - paid)),
      holdingPeriodRunsAfter := period.orElse fun _ => some date}
  | some (.sale _ proceeds) =>
    return {row with
      eventCompensation := some (if a.validElection then 0 else proceeds - paid),
      dispositionRealization := if a.validElection then some ((proceeds : Int) - stockBasis) else none,
      remainingBasisAfterEvent := some 0}
  | some (.forfeiture _) =>
    return {row with eventCompensation := some 0, dispositionRealization := some ((forfeitureRefund : Int) - paid), remainingBasisAfterEvent := some 0}

theorem ServiceAward83.vest_income_once (a : ServiceAward83) (d v closing : Nat)
    (h : a.firstEvent = some (.vest d v)) :
    (a.post closing).closingIncome + ((a.post closing).eventCompensation.getD 0) =
      (if a.validElection then a.grantValue else v) := by
  cases a with | mk b g e ev c n => cases e <;> simp_all [ServiceAward83.post]

theorem ServiceAward83.elected_paid_basis (a : ServiceAward83) (date paid : Nat)
    (h : a.validElection = true) :
    (a.post date paid).closingBasis = max a.grantValue paid := by
  cases a with
  | mk b v elect ev cls n =>
    simp only at h
    subst elect
    cases ev with
    | none => simp [ServiceAward83.post]; omega
    | some event => cases event <;> simp [ServiceAward83.post] <;> omega

inductive FounderServiceRecipient where
  | payingFounder | issuer
  /-- Vested X stock supplied by an individual shareholder for a direct,
  controlled corporate employer Y on separate-company facts, with no payment
  for the shares. The table is Y's outstanding stock at the service transfer. -/
  | controlledSubsidiary (parent employer : Nat) (holdings : List Holding)
  deriving Repr, BEq

/-- Amount allowable in the service recipient's transfer-year tax accounts
after expense character, accounting method and applicable limits. -/
inductive FounderExpenseTreatment where
  | ordinaryCurrent | noCurrentDeduction | currentPortion (amount : Nat)
  deriving Repr, BEq

inductive FounderBasisBlock where
  | original (stockClass : Nat) | fromTransfer (index : Nat) | preexistingClass (stockClass : Nat)
  deriving Repr, BEq, DecidableEq

structure SubsidiaryServiceLot where
  lot : Nat
  stockClass : Nat
  shares : Nat
  basisIncrease : Nat
  deriving Repr, BEq

/-- Attribution for an ordinary §302 redemption of the payer's own issuer
stock. Other grounds include any independently established waiver or meaningful
reduction. The special §304 attribution rules do not govern these fractions. -/
structure PayerOwnership302 where
  votesBefore : Fraction304
  votesAfter : Fraction304
  commonBefore : Fraction304
  commonAfter : Fraction304
  ownsAnyStockAfter : Bool
  disqualifyingSeries : Bool
  otherExchangeGround : Option Bool := none
  deriving Repr, BEq

def PayerOwnership302.valid (r : PayerOwnership302) : Bool :=
  [r.votesBefore,r.votesAfter,r.commonBefore,r.commonAfter].all Fraction304.valid &&
    (r.ownsAnyStockAfter || r.votesAfter.owned + r.commonAfter.owned == 0)

def PayerOwnership302.exchange (r : PayerOwnership302) : Option Bool :=
  (⟨r.votesBefore,r.votesAfter,r.commonBefore,r.commonAfter,r.ownsAnyStockAfter,
    r.disqualifyingSeries,r.otherExchangeGround,none,none⟩ : RedemptionFacts304).exchangeTreatment

structure PayerCashFacts where
  ownership : Option PayerOwnership302 := none
  /-- Earnings and profits available for this distribution after §316 allocation. -/
  availableEP : Option Nat := none
  /-- Identified single-basis redeemed interest, entirely traced to the block
  the payer supplied. Other source lots require their own basis tracing. -/
  basisFromContributedBlock : Option Nat := none
  deriving Repr, BEq

structure PayerCashPosting where
  distribution : Nat
  exchangeTreatment : Option Bool
  dividend : Option Nat
  basisUsed : Option Nat
  gainAboveBasis : Option Nat
  exchangeRealization : Option Int
  deriving Repr, BEq

def PayerCashFacts.post (f : PayerCashFacts) (paid : Nat) : PayerCashPosting :=
  let exchange := f.ownership.bind PayerOwnership302.exchange
  match exchange with
  | none => ⟨paid,none,none,none,none,none⟩
  | some true => ⟨paid,exchange,some 0,f.basisFromContributedBlock,some 0,
      f.basisFromContributedBlock.map fun b => (paid : Int) - b⟩
  | some false =>
    let dividend := f.availableEP.map (min paid)
    let excess := dividend.map (paid - ·)
    let recovery := excess.bind fun n => if n == 0 then some 0 else f.basisFromContributedBlock.map (min n)
    let gain := do return (← excess) - (← recovery)
    ⟨paid,exchange,dividend,recovery,gain,none⟩

/-- On §301 treatment these three amounts exhaust the payment for any
available E&P and any established basis of the stock receiving the distribution. -/
theorem PayerCashFacts.distribution_accounts (f : PayerCashFacts) (price ep basis : Nat)
    (hc : f.ownership.bind PayerOwnership302.exchange = some false)
    (he : f.availableEP = some ep) (hb : f.basisFromContributedBlock = some basis) :
    let r := f.post price
    (do return (← r.dividend) + (← r.basisUsed) + (← r.gainAboveBasis)) = some price := by
  simp [PayerCashFacts.post,hc,he,hb]
  split <;> rename_i h <;> simp_all <;> omega

/-- A single unencumbered tangible investment asset delivered by the employee at the
award closing. The asset passes immediately from the issuer to the founder.
The taxable-disposition finding excludes a separate nonrecognition exchange. -/
structure FounderPriceProperty where
  asset : Nat
  marketValue : Nat
  employeeBasis : Nat
  /-- An affirmative or negative finding on separate taxable disposition.
  Omit when the treatment of the price parcel is unestablished. -/
  separateTaxableDisposition : Option Bool := none
  /-- Established holding-period start of the property itself. -/
  holdingPeriodStartsAfter : Option Nat := none
  /-- Whether the exchanged property is a capital or §1231 asset eligible for
  §1223(1) holding-period tacking. -/
  tackable : Option Bool := none
  collectible408m : Option Bool := none
  deriving Repr, BEq

structure FounderPricePropertyPosting where
  asset : Nat
  marketValue : Nat
  employeeRealization : Int
  employeeRecognizedGain : Nat
  employeeLossAfter267 : Option Nat
  issuerReceiptBasis : Nat
  issuerDistributionGain : Nat
  founderReceiptBasis : Nat
  founderAcquired : Nat
  employeeLongTerm : Option Bool
  /-- The long-term collectible classification under §1(h)(5), before netting. -/
  employeeLongTermCollectible : Option Bool
  deriving Repr, BEq

def awardPriceCompanionScope := review .gap "awardPriceCompanionScope" "§§83, 351, 358, 362, 1223"
  "determine the independent award when the issuer portfolio, binding disposition, or companion regime affects the result"

def awardPriceExchangeEvidence := review .missing "awardPriceExchangeEvidence" "§§83, 351, 358, 362, Reg. §1.1032-1(d)"
      "supply an affirmative separate taxable disposition finding or the identified property shares and exchange-closing facts"

/-- §1.1032-1(d) distinguishes cost and carryover basis. For a separate
taxable acquisition the issuer pays market value. Both bases coincide for
a standalone at-cost asset. Immediate redistribution leaves no §311(b) gain. -/
def FounderPriceProperty.post (p : FounderPriceProperty) (closing : Nat) (lossDisallowed267 : Option Bool) :
    Except FormationReview FounderPricePropertyPosting := do
  if p.marketValue != p.employeeBasis && p.separateTaxableDisposition != some true then
    throw awardPriceExchangeEvidence
  let realized := (p.marketValue : Int) - p.employeeBasis
  let loss := p.employeeBasis - p.marketValue
  let allowed := if loss == 0 then some 0 else lossDisallowed267.map fun barred => if barred then 0 else loss
  let long := p.holdingPeriodStartsAfter.map fun start => decide (closing > start + 10000)
  let collectible := if long == some false || p.collectible408m == some false then some false
    else if long == some true then p.collectible408m else none
  return ⟨p.asset,p.marketValue,realized,p.marketValue-p.employeeBasis,allowed,p.marketValue,0,
    p.marketValue,closing,long,collectible⟩

theorem FounderPriceProperty.at_cost (asset value closing : Nat) (route barred : Option Bool) :
    (FounderPriceProperty.mk asset value value route none none none).post closing barred =
      .ok ⟨asset,value,0,0,some 0,value,0,value,closing,none,none⟩ := by
  simp [FounderPriceProperty.post] <;> rfl

/-- Before annual loss limits, a separate taxable transfer with no §267
disallowance accounts for the whole economic gain or loss of this parcel. -/
theorem FounderPriceProperty.taxable_gain_less_loss (p : FounderPriceProperty) (closing : Nat)
    (taxable : p.separateTaxableDisposition = some true) :
    (p.post closing (some false)).toOption.map (fun r =>
      (r.employeeRecognizedGain : Int) - (r.employeeLossAfter267.getD 0 : Int)) =
      some ((p.marketValue : Int) - p.employeeBasis) := by
  simp [FounderPriceProperty.post,taxable, Except.pure, pure]
  split <;> simp [Except.toOption] <;> omega

/-- A complete issuer portfolio immediately before receiving the price parcel.
Items with uncertain classification belong in other assets for the statutory
upper bound. Earlier contributed assets count only if still present. -/
structure AwardPricePortfolio where
  closing : Nat
  operatingAssetsValue : Nat
  otherAssetsValue : Nat
  deriving Repr, BEq

/-- Identifies property physically delivered to the shareholder at the
award closing under the already effective payment terms. -/
structure AwardPriceShareholderDelivery where
  parcels : List Nat
  closingReference : String
  deriving Repr, BEq

/-- Section 83 income fixed despite an unresolved price-asset exchange. -/
structure KnownAwardPriceCompensation where
  closing : Nat
  employeeCompensation : Nat
  deriving Repr, BEq

/-- Identified property shares within a mixed employee award. The issuer
receives unencumbered parcels under the payment
rule of Reg. §1.83-6(d)(1) before immediately distributing it to the founder.
The share count identifies the property price within the mixed award. -/
structure AwardPriceExchange where
  propertyShares : Nat
  /-- Contract and settlement records establish a separate closing after the original issue. -/
  independentClosingAfterFounderIssuance : Bool
  /-- Transfer date for the paid and service shares. Defaults to the original
  exchange date for existing inputs. -/
  closing : Option Nat := none
  /-- Established fair market value of one awarded share on the closing date. -/
  closingShareValue : Option Nat := none
  /-- Evidence that the original class price also applies on this date. -/
  sameShareValueAsOriginal : Option Bool := none
  domesticOperatingIssuer : Bool
  noBindingStockDisposition : Bool
  /-- Tax ownership immediately after the identified award closing. -/
  postAwardTaxHoldings : Option (List Holding) := none
  portfolioBeforePayment : Option AwardPricePortfolio := none
  /-- Documented qualifying investment assets among the portfolio's other
  assets, measured immediately before payment and retained through closing. -/
  retainedInvestmentAssetsValue : Option Nat := none
  actualShareholderDelivery : Option AwardPriceShareholderDelivery := none
  /-- Complete classified investment value in the retained nonoperating assets. -/
  retainedInvestmentAssetsTotal : Option Nat := none
  /-- Established investment-asset FMV within the paid property while at the issuer. -/
  investmentValueInPaidProperty : Option Nat := none
  /-- Aggregate §1001 FMV of the identified paid nonvested stock as actually
  transferred. Restrictions on the consideration are reflected here. -/
  paidRestrictedSharesFairValue : Option Nat := none
  /-- Whether any price property is the issuer's own stock. -/
  issuerStockInPaidProperty : Option Bool := none
  /-- Joint §362(e)(2)(C) election for this separate award exchange. -/
  reduceStock : Option Bool := none
  /-- Established diversification under Reg. §1.351-1(c), including indirect
  diversification and any plan of subsequent diversification. -/
  diversifiesInterests : Option Bool := none
  /-- The employee tendered relatively small property in comparison with
  already-owned stock and shares received for services. -/
  linkedRelativelySmallProperty : Option Bool := none
  /-- The primary purpose of the employee's tender was to qualify other
  transferors' exchanges. Relevant only to relatively small property. -/
  linkedPrimaryPurposeQualifiesOthers : Option Bool := none
  deriving Repr, BEq

/-- For the separate award, determine §351 from ownership and the investment
company test. Conservative asset bounds resolve either end; the middle
requires further evidence on the portfolio. -/
def AwardPriceExchange.controlAndPortfolio (e : AwardPriceExchange)
    (employee parcelValue : Nat) (portfolio : AwardPricePortfolio) : Option Bool := do
  let tax ← e.postAwardTaxHoldings
  if !controls [employee] tax then return false
  if e.diversifiesInterests == some false then return true
  if parcelValue + portfolio.otherAssetsValue ≤ 4 * portfolio.operatingAssetsValue then return true
  if e.diversifiesInterests == some true && e.retainedInvestmentAssetsValue.any (fun assets =>
      5 * assets > 4 * (portfolio.operatingAssetsValue + portfolio.otherAssetsValue + parcelValue)) then
    return false
  none

def AwardPriceExchange.classifiedRetainedInvestments (e : AwardPriceExchange)
    (portfolio : AwardPricePortfolio) : Option Nat :=
  e.retainedInvestmentAssetsTotal.orElse fun _ =>
    if portfolio.otherAssetsValue == 0 then some 0 else none

/-- Test the stock of investment assets after the price leaves and while
the issuer holds it. Both ratios require complete investment values. -/
def AwardPriceExchange.portfolioInstants (e : AwardPriceExchange)
    (price : Nat) (portfolio : AwardPricePortfolio) : Option (Bool × Bool) := do
  let retained ← e.classifiedRetainedInvestments portfolio
  let paid ← e.investmentValueInPaidProperty
  let retainedFMV := portfolio.operatingAssetsValue + portfolio.otherAssetsValue
  return (decide (5*retained > 4*retainedFMV), decide (5*(retained+paid) > 4*(retainedFMV+price)))

theorem AwardPriceExchange.failed_control_independent_of_portfolio
    (e : AwardPriceExchange) (employee parcelValue : Nat) (portfolio : AwardPricePortfolio)
    (tax : List Holding) (register : e.postAwardTaxHoldings = some tax)
    (noControl : controls [employee] tax = false) :
    e.controlAndPortfolio employee parcelValue portfolio = some false := by
  simp [AwardPriceExchange.controlAndPortfolio, register, noControl]

theorem AwardPriceExchange.no_diversification_with_control
    (e : AwardPriceExchange) (employee parcelValue : Nat) (portfolio : AwardPricePortfolio)
    (tax : List Holding) (register : e.postAwardTaxHoldings = some tax)
    (control : controls [employee] tax = true)
    (noDiversification : e.diversifiesInterests = some false) :
    e.controlAndPortfolio employee parcelValue portfolio = some true := by
  simp [AwardPriceExchange.controlAndPortfolio, register, control, noDiversification]

def FounderPriceProperty.propertyStockBasis (p : FounderPriceProperty) (reduceStock : Bool) : Nat :=
  if reduceStock then min p.employeeBasis p.marketValue else p.employeeBasis

private def FounderPriceProperty.postQualified (p : FounderPriceProperty)
    (closing : Nat) (reduceStock : Bool := false) : FounderPricePropertyPosting :=
  let inside := if reduceStock then p.employeeBasis else min p.employeeBasis p.marketValue
  ⟨p.asset,p.marketValue,(p.marketValue : Int) - p.employeeBasis,0,some 0,inside,
    p.marketValue-inside,p.marketValue,closing,none,none⟩

theorem FounderPriceProperty.single_loss_preserved_once (p : FounderPriceProperty)
    (closing : Nat) (elect : Bool) (loss : p.marketValue ≤ p.employeeBasis) :
    (p.postQualified closing elect).issuerReceiptBasis + p.propertyStockBasis elect =
      p.marketValue + p.employeeBasis := by
  cases elect <;> simp [postQualified, propertyStockBasis, Nat.min_eq_right loss, Nat.add_comm]

/-- The loss limitation is tested once for all property transferred by this
employee in the independent exchange, not separately for each asset. -/
def awardPriceNetLoss (ps : List FounderPriceProperty) : Nat :=
  (ps.map (·.employeeBasis)).sum - (ps.map (·.marketValue)).sum

def awardPriceStockBasis (ps : List FounderPriceProperty) (elect : Bool) : Nat :=
  (ps.map (·.employeeBasis)).sum - (if elect then awardPriceNetLoss ps else 0)

/-- §362(e)(2)(B): allocate only the net built-in loss, in proportion to
each individual built-in loss. The protective election leaves inside bases
unchanged. Fractions use the evaluator's exact monetary-unit retry. -/
def postQualifiedPriceProperties (ps : List FounderPriceProperty)
    (closing : Nat) (elect : Bool) : Except FormationReview (List FounderPricePropertyPosting) := do
  let net := awardPriceNetLoss ps
  let losses := (ps.map fun p => p.employeeBasis - p.marketValue).sum
  ps.mapM fun p => do
    let cut ← if elect then pure 0 else allocateAmount net (p.employeeBasis - p.marketValue) losses
    let inside := p.employeeBasis - cut
    let posting := p.postQualified closing true
    return {posting with
      issuerReceiptBasis := inside
      issuerDistributionGain := p.marketValue - inside}

/-- Under §1223(1), property-share holding-period tacking applies only when the
exchanged parcel is an eligible capital or §1231 asset with a known start date.
An ineligible parcel starts at closing; an unresolved eligibility or start date
withholds the holding-period start. -/
def propertySharesHoldingStart (p : FounderPriceProperty) (closing : Nat) : Option Nat :=
  match p.tackable with
  | some true => p.holdingPeriodStartsAfter
  | some false => some closing
  | none => none

theorem propertySharesHoldingStart_cases (p : FounderPriceProperty) (closing : Nat) :
    (p.tackable = some true → propertySharesHoldingStart p closing = p.holdingPeriodStartsAfter) ∧
    (p.tackable = some false → propertySharesHoldingStart p closing = some closing) ∧
    (p.tackable = none → propertySharesHoldingStart p closing = none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [propertySharesHoldingStart, h]

/-- For an appreciated price parcel, the independently taxable sale and
the qualified transfer followed by the issuer's distribution recognize the
same appreciation in different hands. The founder receives a fresh FMV
basis on either route. -/
theorem FounderPriceProperty.appreciation_by_recipient (p : FounderPriceProperty)
    (closing : Nat) (appreciated : p.employeeBasis ≤ p.marketValue) :
    let q := p.postQualified closing
    (({p with separateTaxableDisposition := some true} : FounderPriceProperty).post closing none).toOption.map
      (fun sold => (sold.employeeRecognizedGain,sold.issuerDistributionGain,sold.founderReceiptBasis)) =
      some (q.issuerDistributionGain,q.employeeRecognizedGain,q.founderReceiptBasis) ∧
    q.issuerReceiptBasis + q.issuerDistributionGain = p.marketValue ∧
    q.issuerDistributionGain = p.marketValue - p.employeeBasis := by
  constructor
  · simp [FounderPriceProperty.post,FounderPriceProperty.postQualified,Nat.min_eq_left appreciated,Except.toOption,Except.pure,pure]
  · simp [postQualified, Nat.min_eq_left appreciated]; omega

/-- Substantially nonvested issuer shares supplied for services
to the issuer. Fiscal months describe regular twelve-month tax years. -/
structure RestrictedFounderAward where
  validElection : Bool
  firstEvent : Option AwardEvent83 := none
  providerYearEndMonth : Option Nat := none
  issuerYearEndMonth : Option Nat := none
  forfeitedToPayingFounder : Option Bool := none
  /-- Total issuer benefit allowable under §1.83-6(c), including capitalized
  amounts and disregarding reasonableness. Only relevant upon forfeiture. -/
  forfeitureBenefit : Option Nat := none
  /-- Purchase price refunded in cash by the person to whom the shares are
  forfeited. Separate termination pay is outside this contract amount. -/
  forfeiturePriceRefund : Option Nat := none
  amountPaidToPayingFounder : Nat := 0
  priceProperties : List FounderPriceProperty := []
  priceExchange : Option AwardPriceExchange := none
  /-- Same individual and issuer for every price parcel in this closing. -/
  priceLossDisallowed267 : Option Bool := none
  payerCashFacts : Option PayerCashFacts := none
  deriving Repr, BEq

def RestrictedFounderAward.totalPrice (a : RestrictedFounderAward) : Nat :=
  a.amountPaidToPayingFounder + (a.priceProperties.map FounderPriceProperty.marketValue).sum

def AwardEvent83.scale (event : AwardEvent83) (k : Nat) := match event with
  | .vest d v => AwardEvent83.vest d (k*v)
  | .sale d v => .sale d (k*v)
  | .forfeiture d => .forfeiture d

def RestrictedFounderAward.employeeAward (a : RestrictedFounderAward) (block cls shares value : Nat) :
    ServiceAward83 := ⟨block,value,a.validElection,a.firstEvent,cls,shares⟩

/-- YYYYMM of the regular tax year ending in the given month that contains ym. -/
private def containingYear (ym month : Nat) := (ym / 100 + (if ym % 100 > month then 1 else 0))*100 + month

/-- Relative-FMV portions of the single property-share block. A portion need
not consist of a whole number of shares; its fraction is marketValue divided
by the sum of the portions' market values. -/
structure AwardPropertySharePortion where
  asset : Nat
  marketValue : Nat
  stockBasis : Nat
  holdingPeriodRunsAfter : Option Nat
  deriving Repr, BEq

/-- Section 83(b) forfeiture of the service shares apart from the fully
priced property shares. No compensation basis becomes a forfeiture loss. -/
structure FounderServiceShareForfeiture where
  shares : Nat
  amountPaid : Nat
  refund : Nat
  recognizedLoss : Nat
  saleOrExchange : Bool
  deriving Repr, BEq

structure RestrictedFounderPosting where
  employee : AwardPosting83
  inclusionDate : Option Nat
  providerTaxYearEnd : Option Nat
  /-- §83(h) matching year if a deduction is allowable. -/
  issuerDeductionTaxYearEnd : Option Nat
  eventIssuerDeduction : Option Nat
  /-- Gross income in the forfeiture year. Returned shares cost the payer zero
  and take the basis included in that shareholder's gross income. -/
  issuerForfeitureIncome : Option Nat
  payerForfeitureIncome : Option Nat
  /-- Cash-only legacy output. Mixed or property-only payments use payerDistribution. -/
  payerCash : Option PayerCashPosting := none
  payerDistribution : Option PayerCashPosting := none
  priceProperties : List FounderPricePropertyPosting := []
  priceSection351 : Option Bool := none
  propertySharePortions : List AwardPropertySharePortion := []
  propertySharesHoldingPeriodRunsAfter : Option Nat := none
  serviceSharesHoldingPeriodRunsAfter : Option Nat := none
  priceHoldingPeriodReview : Option FormationReview := none
  forfeitureIsSaleOrExchange : Option Bool := none
  serviceShareForfeiture : Option FounderServiceShareForfeiture := none
  propertyShareForfeitureRefund : Option Nat := none
  forfeitureBasisReview : Option FormationReview := none
  payerBasisInForfeitedStock : Option Nat := none
  deriving Repr, BEq

structure FounderServiceFacts where
  serviceRecipient : FounderServiceRecipient
  expense : Option FounderExpenseTreatment := none
  restrictedIssuerAward : Option RestrictedFounderAward := none
  /-- Established additions to each retained block. Preexisting shares outside
  the issuance ledger are grouped by class. -/
  assignments : List (FounderBasisBlock × Nat) := []
  /-- Optional complete allocation to Y stock acquired by X in this formation. -/
  subsidiaryLots : Option (List SubsidiaryServiceLot) := none
  deriving Repr, BEq

def FounderServiceFacts.scale (f : FounderServiceFacts) (k : Nat) : FounderServiceFacts :=
  {f with
    restrictedIssuerAward := f.restrictedIssuerAward.map fun a => {a with
      forfeiturePriceRefund := a.forfeiturePriceRefund.map (k*·)
      amountPaidToPayingFounder := k*a.amountPaidToPayingFounder
      priceProperties := a.priceProperties.map fun p => {p with marketValue := k*p.marketValue, employeeBasis := k*p.employeeBasis}
      priceExchange := a.priceExchange.map fun e => {e with
        closingShareValue := e.closingShareValue.map (k*·)
        retainedInvestmentAssetsValue := e.retainedInvestmentAssetsValue.map (k * ·)
        investmentValueInPaidProperty := e.investmentValueInPaidProperty.map (k * ·)
        retainedInvestmentAssetsTotal := e.retainedInvestmentAssetsTotal.map (k * ·)
        paidRestrictedSharesFairValue := e.paidRestrictedSharesFairValue.map (k * ·)
        portfolioBeforePayment := e.portfolioBeforePayment.map fun p => {p with
          operatingAssetsValue := k*p.operatingAssetsValue
          otherAssetsValue := k*p.otherAssetsValue}}
      payerCashFacts := a.payerCashFacts.map fun f => {f with
        availableEP := f.availableEP.map (k*·)
        basisFromContributedBlock := f.basisFromContributedBlock.map (k*·)}
      firstEvent := a.firstEvent.map (·.scale k), forfeitureBenefit := a.forfeitureBenefit.map (k*·)}
    subsidiaryLots := f.subsidiaryLots.map fun ls => ls.map fun l => {l with basisIncrease := k*l.basisIncrease}
    assignments := f.assignments.map fun (id,n) => (id,k*n)
    expense := f.expense.map fun e => match e with
      | .currentPortion n => .currentPortion (k*n) | other => other}

structure SubsidiaryServicePosting where
  parent : Nat
  employer : Nat
  employerDeduction : Option Nat
  employerRecognizedOnParentStock : Nat
  parentBasisIncreaseInEmployer : Nat
  lotAdjustments : Option (List SubsidiaryServiceLot)
  deriving Repr, BEq

structure FounderServicePosting where
  transferIndex : Nat
  payer : Nat
  provider : Nat
  serviceRecipient : FounderServiceRecipient
  compensationIncome : Nat
  providerStockBasis : Nat
  issuerDeduction : Option Nat
  payingFounderDeduction : Option Nat
  issuerRecognizedOnOwnStock : Nat
  contributedBasis : Option Nat
  contributedGainBasis : Option Nat := none
  contributedLossBasis : Option Nat := none
  retainedBasisAdditions : List (FounderBasisBlock × Option Nat)
  basisReview : Option FormationReview
  subsidiary : Option SubsidiaryServicePosting := none
  restrictedAward : Option RestrictedFounderPosting := none
  deriving Repr, BEq

/-- The service beneficiary takes the allowable current expense. A missing
expense determination propagates only to that beneficiary. -/
def FounderServiceRecipient.currentDeductions : FounderServiceRecipient → Option Nat → Option Nat × Option Nat
  | .issuer, amount => (amount, some 0)
  | .controlledSubsidiary .., _ => (some 0,some 0)
  | .payingFounder, amount => (some 0, amount)

theorem FounderServiceRecipient.deduction_incidence (r : FounderServiceRecipient) (allowed : Option Nat) :
    (r.currentDeductions allowed).1 = (if r == .issuer then allowed else some 0) ∧
    (r.currentDeductions allowed).2 = (if r == .payingFounder then allowed else some 0) := by
  cases r <;> exact ⟨rfl,rfl⟩

/-- The founder contributes the basis of the X shares. X's separate deemed
cash contribution to Y equals their fair market value. -/
def SubsidiaryServicePosting.ofAward (parent employer value : Nat) (expense : Option Nat)
    (lots : Option (List SubsidiaryServiceLot)) : SubsidiaryServicePosting :=
  ⟨parent,employer,expense,0,value,lots⟩

theorem SubsidiaryServicePosting.basis_independent_of_expense (parent employer value : Nat)
    (expense : Option Nat) (lots : Option (List SubsidiaryServiceLot)) :
    (ofAward parent employer value expense lots).parentBasisIncreaseInEmployer = value ∧
    (ofAward parent employer value expense lots).employerRecognizedOnParentStock = 0 := ⟨rfl,rfl⟩

private def subsidiaryPosting (f : FounderServiceFacts) (payer provider value : Nat) (current : Option Nat)
    (stockLots : List (Nat × Exposure)) : Except FormationReview (Option SubsidiaryServicePosting) := do
  let bad := review .invalid "subsidiaryServiceTrace" "Reg. §1.1032-3(c),(e) Example 9, §368(c)"
    "reconcile two distinct corporations, the employer's controlled stock, and any identified parent-owned lots"
  let .controlledSubsidiary parent employer hs := f.serviceRecipient | do
    if f.subsidiaryLots.isSome then throw bad
    return none
  if parent == employer || [payer,provider].any (fun o => o == parent || o == employer) ||
      !(hs.map (fun h => (h.owner,h.stockClass))).Nodup || hs.any (fun h => h.shares == 0 ||
        h.owner == employer || hs.any (fun r => r.stockClass == h.stockClass && r.votesPerShare != h.votesPerShare)) ||
      !controls [parent] hs then throw bad
  if let some ls := f.subsidiaryLots then
    let owned := hs.filter (·.owner == parent)
    let stock := stockLots.filter (fun (_,e) => e.stockIssuer? == some employer)
    if !(ls.map (·.lot)).Nodup || stock.length != ls.length ||
        (ls.map (·.basisIncrease)).sum != value || ls.any (fun l => l.shares == 0 ||
          !(stock.lookup l.lot).any (fun e => e.identity == .security employer l.stockClass) ||
          !owned.any (·.stockClass == l.stockClass)) ||
        owned.any (fun h => ((ls.filter (·.stockClass == h.stockClass)).map (·.shares)).sum != h.shares) then throw bad
  return some (.ofAward parent employer value current f.subsidiaryLots)

def FounderServiceFacts.post (f : FounderServiceFacts) (index payer provider value : Nat)
    (basis : Option (Nat × Nat)) (retained : List FounderBasisBlock)
    (stockLots : List (Nat × Exposure) := []) (closing : Nat := 0) (cls : Nat := 0) (shares : Nat := 0)
    (directVoteFloor : Option Fraction304 := none) (priceSection351 : Option Bool := none)
    (omitUncharacterizedPrice : Bool := false) :
    Except FormationReview FounderServicePosting := do
  let employee := f.restrictedIssuerAward.map fun a => (a.employeeAward index cls shares value).post closing a.totalPrice (a.forfeiturePriceRefund.getD 0)
  let missingPriceRoute := priceSection351.isNone && f.restrictedIssuerAward.any
    (fun a => a.priceProperties.any (fun p => p.separateTaxableDisposition != some true))
  let employee := employee.map fun old =>
    if missingPriceRoute then {old with holdingPeriodRunsAfter := none}
    else if priceSection351 != some true then old else
    let basis := f.restrictedIssuerAward.elim old.closingBasis fun a =>
      old.closingIncome + awardPriceStockBasis a.priceProperties (a.priceExchange.any (·.reduceStock == some true))
    {old with
      closingBasis := basis
      remainingBasisAfterEvent := old.remainingBasisAfterEvent.map fun _ =>
        if f.restrictedIssuerAward.any (fun a => a.firstEvent.any fun | .vest .. => true | _ => false)
        then basis else 0
      dispositionRealization := if f.restrictedIssuerAward.any (fun a =>
          a.firstEvent.any fun | .forfeiture .. => true | _ => false) then none
        else old.dispositionRealization.map (· + (old.closingBasis : Int) - basis)
      holdingPeriodRunsAfter := none}
  let closingIncome := (employee.map (·.closingIncome)).getD value
  let eventIncome := employee.bind (·.eventCompensation)
  let taxableAmount := if let some a := f.restrictedIssuerAward then
      if a.validElection then some closingIncome else eventIncome
    else some value
  let allowed := taxableAmount.bind fun amount => if amount == 0 then some 0 else
    f.expense.map fun e => match e with
      | .ordinaryCurrent => amount | .noCurrentDeduction => 0 | .currentPortion n => n
  if (f.expense.any fun | .currentPortion n => taxableAmount.any (· < n) | _ => false) then
    throw (review .invalid "founderServiceExpense" "Reg. §1.83-6(a)"
      "the deduction cannot exceed compensation included for the covered transfer")
  let singleBasis := basis.bind fun (g,l) => if g == l then some g else none
  -- A positively priced deemed redemption can absorb the whole contributed
  -- block when it is the payer's entire interest and §302 exchange treatment
  -- is established. For dual basis use the §1015 basis for the realized result.
  let completeRedemption := retained.isEmpty && f.restrictedIssuerAward.any fun a =>
    a.totalPrice > 0 && a.payerCashFacts.any (fun c =>
      c.ownership.any (fun o => !o.ownsAnyStockAfter && o.exchange == some true))
  let payerDistribution := f.restrictedIssuerAward.bind fun a =>
    if a.totalPrice == 0 && a.priceProperties.isEmpty then none
    else
      let ordinary := (a.payerCashFacts.getD {}).post a.totalPrice
      some (if completeRedemption then
        let used := basis.map fun (g,l) => max l (min a.totalPrice g)
        {ordinary with
          basisUsed := used
          exchangeRealization := used.map fun b => (a.totalPrice : Int) - b}
        else ordinary)
  let unspentBasis := if completeRedemption && basis.isSome then some 0 else
    singleBasis.bind fun b => match payerDistribution with
    | none => some b
    | some cash => cash.basisUsed.map (b - ·)
  let current := if employee.any (!·.employeeOwnsAtClosing) then some 0 else allowed
  let mut restricted := none
  if let some a := f.restrictedIssuerAward then
    let forfeit := a.firstEvent.any fun | .forfeiture _ => true | _ => false
    if (completeRedemption && a.payerCashFacts.any (fun c =>
        c.basisFromContributedBlock.any (fun n => basis.any (fun (g,l) => n != g || g != l)))) ||
        !(a.priceProperties.map FounderPriceProperty.asset).Nodup ||
        (a.priceLossDisallowed267.isSome && a.priceProperties.isEmpty) ||
        a.priceProperties.any (fun p => p.holdingPeriodStartsAfter.any (fun d => !calendarDate d || d > closing)) ||
        (a.totalPrice == 0 && a.priceProperties.isEmpty && a.payerCashFacts.isSome) ||
        a.payerCashFacts.any (fun c => c.ownership.any (fun o => !o.valid ||
            (!o.ownsAnyStockAfter && !retained.isEmpty) || directVoteFloor.any (fun floor =>
              o.votesAfter.owned * floor.outstanding < floor.owned * o.votesAfter.outstanding)) ||
          c.basisFromContributedBlock.any (fun n => singleBasis.any (· < n))) ||
        f.serviceRecipient != .issuer || !calendarDate closing || shares == 0 ||
        [a.providerYearEndMonth,a.issuerYearEndMonth].any (fun m => m.any (fun n => n == 0 || n > 12)) ||
        a.firstEvent.any (fun e => !calendarDate e.date || e.date ≤ closing) ||
        (!forfeit && (a.forfeitedToPayingFounder.isSome || a.forfeitureBenefit.isSome || a.forfeiturePriceRefund.isSome)) ||
        a.forfeiturePriceRefund.any (· > a.totalPrice) ||
        a.forfeitureBenefit.any (fun n => n > closingIncome || current.any (· > n)) then
      throw (review .invalid "restrictedFounderTrace" "§83, Reg. §1.83-6(a),(c),(d)"
        "reconcile the issuer award, later event, fiscal months and any forfeiture-specific facts")
  -- The payer allocation and beneficiary trace do not depend on the
  -- employee’s property-exchange characterization. Validate them first.
  let corporate := f.serviceRecipient != .payingFounder
  let subsidiary ← subsidiaryPosting f payer provider value current stockLots
  let assigned := f.assignments
  let bad := review .invalid "founderServiceBasisTrace" "Reg. §1.83-6(d)"
    "attribute the contributed basis once among the paying shareholder's surviving stock blocks"
  if !corporate then
    if !assigned.isEmpty then throw bad
  if corporate && (!(assigned.map Prod.fst).Nodup || assigned.any (fun (b,_) => !retained.contains b)) then throw bad
  let budget := unspentBasis
  let known := (assigned.map Prod.snd).sum
  let unknown := retained.length-assigned.length
  if corporate && budget.any (fun n => known > n || (!retained.isEmpty && unknown == 0 && known != n)) then throw bad
  if let some a := f.restrictedIssuerAward then
    let forfeit := a.firstEvent.any fun | .forfeiture _ => true | _ => false
    let property ← if priceSection351 == some true then
        postQualifiedPriceProperties a.priceProperties closing (a.priceExchange.any (·.reduceStock == some true))
      else if priceSection351 == some false then
        a.priceProperties.mapM fun p => {p with separateTaxableDisposition := some true}.post closing a.priceLossDisallowed267
      else
        -- A caller retaining a pending independent-award result may still
        -- need the payer allocation and ownership to validate later transfers.
        let parcels := if omitUncharacterizedPrice then a.priceProperties.filter
          (fun p => p.marketValue == p.employeeBasis || p.separateTaxableDisposition == some true)
          else a.priceProperties
        parcels.mapM (·.post closing a.priceLossDisallowed267)
    let portions ← if priceSection351 == some true then do
        let stockBasis := awardPriceStockBasis a.priceProperties (a.priceExchange.any (·.reduceStock == some true))
        a.priceProperties.mapM fun p => do
          let basis ← allocateAmount stockBasis p.marketValue a.totalPrice
          return (⟨p.asset,p.marketValue,basis,propertySharesHoldingStart p closing⟩ : AwardPropertySharePortion)
      else pure []
    if let some emp := employee then
      let inclusion := if a.validElection then some closing else
        a.firstEvent.bind fun | .vest d _ | .sale d _ => some d | .forfeiture _ => none
      let providerEnd := inclusion.bind fun d => a.providerYearEndMonth.map (containingYear (d/100))
      let issuerEnd := providerEnd.bind fun ym => a.issuerYearEndMonth.map (containingYear ym)
      let recapture := a.forfeitureBenefit.orElse fun _ =>
        if closingIncome == 0 || current == some closingIncome then some closingIncome else none
      let payerIncome := if a.forfeitedToPayingFounder == some false then some 0 else
        unspentBasis.bind fun n => if n == 0 || a.forfeitedToPayingFounder == some true then some n else none
      restricted := some {
        payerBasisInForfeitedStock :=
          if forfeit && a.forfeitedToPayingFounder == some true && priceSection351 != some true then
            payerIncome.map (· + a.forfeiturePriceRefund.getD 0) else none
        payerCash := if property.isEmpty then payerDistribution else none
        payerDistribution, priceProperties := property
        priceSection351, propertySharePortions := portions
        propertySharesHoldingPeriodRunsAfter := do
          let first ← portions.head?
          let start ← first.holdingPeriodRunsAfter
          if portions.all (fun p => p.holdingPeriodRunsAfter == some start) then some start else none
        serviceSharesHoldingPeriodRunsAfter := if priceSection351 == some true then some closing else none
        priceHoldingPeriodReview := if missingPriceRoute then some awardPriceExchangeEvidence
          else if priceSection351 == some true &&
            a.priceProperties.any (fun p => (propertySharesHoldingStart p closing).isNone) then some
          (review .missing "awardPropertyStockHoldingPeriod" "§§83(f), 1223, Reg. §1.83-4(a)"
            "establish §1223(1) asset eligibility and holding period separately for shares attributed to the exchanged parcel and services")
          else none
        forfeitureIsSaleOrExchange := if forfeit && priceSection351 != some true then some a.validElection else none,
        serviceShareForfeiture := if forfeit && priceSection351 == some true && a.validElection then
          a.priceExchange.map (fun e => ⟨shares-e.propertyShares,0,0,0,true⟩)
          else none,
        propertyShareForfeitureRefund := if forfeit && priceSection351 == some true then
          a.forfeiturePriceRefund else none,
        forfeitureBasisReview := if forfeit && priceSection351 == some true then
          if a.forfeitedToPayingFounder.isNone then some
            (review .missing "awardPriceForfeitureDestination" "§§83, 302, 1001"
              "identify whether the paid shares return to the issuing corporation or to the paying founder")
          else if a.forfeiturePriceRefund.isNone then some
            (review .missing "awardPriceForfeitureRefund" "§§83, 358, 1001"
              "establish the cash price refunded for the paid shares, including an express zero refund")
          else
            -- The paid shares have §358 basis from a qualifying exchange.
            -- Once the actual refund and destination are known, federal
            -- authority must settle the amount-paid forfeiture rule and
            -- any issuer redemption separately from the service shares.
            let message := if a.forfeitedToPayingFounder == some true then
              "determine whether the known return of the paid shares uses the §83(b) amount-paid measure or ordinary realization against their §358 basis"
              else
                "determine whether the known issuer reacquisition of the paid shares follows the §83(b) amount-paid forfeiture measure or §§302 and 301, and how §358 basis is recovered or retained"
            some {awardPriceCompanionScope with message}
          else none,
        employee := emp, inclusionDate := inclusion, providerTaxYearEnd := providerEnd,
        issuerDeductionTaxYearEnd := issuerEnd, eventIssuerDeduction := eventIncome.bind fun n =>
          if n == 0 then some 0 else allowed,
        issuerForfeitureIncome := if forfeit then recapture else none,
        payerForfeitureIncome := if forfeit then payerIncome else none}
  let deductions := f.serviceRecipient.currentDeductions current
  let row : FounderServicePosting := {
    transferIndex := index, payer, provider, serviceRecipient := f.serviceRecipient,
    subsidiary, restrictedAward := restricted, compensationIncome := closingIncome, providerStockBasis := (employee.map (·.closingBasis)).getD closingIncome,
    issuerDeduction := deductions.1,
    payingFounderDeduction := deductions.2,
    issuerRecognizedOnOwnStock := 0, contributedBasis := some 0, retainedBasisAdditions := [], basisReview := none}
  if !corporate then return row
  let additions := retained.map fun b => (b,budget.bind fun n =>
    (assigned.lookup b).orElse fun _ => retainedIncrement (n-known) unknown none)
  let why := if payerDistribution.any (·.basisUsed.isNone) then
      some (review .missing "payerCashRedemption" "§§301, 302, 316, Reg. §1.83-6(d)(1)"
        "establish section 302 character, available earnings and profits or the basis trace for the deemed distribution to the shareholder")
    else if !completeRedemption &&
        (basis.any (fun (g,l) => g != l) || (retained.isEmpty && budget.any (· > 0))) then
      -- Fink assigns surrendered basis to surviving shares. The deemed
      -- capital contribution under §1.83-6(d) can have no surviving payer
      -- shares, and a gift-source block can have two applicable bases.
      -- The independent question also covers an eventual qualifying
      -- exchange of the surviving stock with a dual-basis adjustment.
      some (review .gap "founderServiceCarryover" "Reg. §1.83-6(d), §§1015, 1016"
        (if retained.isEmpty then
          "determine recovery of the remaining contributed basis when the compensation transfer exhausts the payer's issuer stock"
        else
          "determine how the separate gift-source gain and loss bases adjust the paying shareholder's surviving stock"))
    else if budget.isNone || additions.any (·.2.isNone) then
      some (review .missing "founderServiceAllocation" "Reg. §1.83-6(d)"
        "identify the transferred basis and its documented allocation among the paying shareholder's retained stock")
    else none
  return {row with
    contributedBasis := singleBasis
    contributedGainBasis := basis.map Prod.fst
    contributedLossBasis := basis.map Prod.snd
    retainedBasisAdditions := additions
    basisReview := why}

end Legal.USTax.Corporate
