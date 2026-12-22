import LegalProofs.USTax.Estate.Rates
import LegalProofs.USTax.Corporate.FounderService
import LegalProofs.USTax.Corporate.PropertyBarter
import LegalProofs.USTax.Corporate.IssuerSecurity
import LegalProofs.USTax.Corporate.Reporting
import LegalProofs.USTax.Corporate.CourtAttributes
import LegalProofs.USTax.Corporate.FounderDebt
import LegalProofs.USTax.Corporate.ContingentSale
import LegalProofs.USTax.Corporate.AssetMerger
import LegalProofs.USTax.Corporate.Liquidation
import LegalProofs.USTax.Corporate.CrossBorder

/-! Domestic 2025 formations. All amounts use one common (user-selected) monetary unit.
The exchange is contemporaneous and at arm's length. Qualifying stock classes can be valued separately for each recipient. Input holdings are the legally relevant post-exchange
ownership, including prior shares and shares for services. All valuations and §357(d)
assumptions of debt are established facts. The exact entry point returns a common denominator for fractional monetary postings. -/
namespace Legal.USTax.Corporate

structure Lot where
  id : Nat
  exposure : Exposure
  value : Nat
  basis : Nat
  /-- Capital or §1231 asset for the shareholder holding-period rule. -/
  tackable : Bool := true
  acquired : Nat
  deriving Inhabited, Repr

/-- §351(g)(2)–(3), terms at issue. Each redemption right is tested individually.
The growth, marketability, compensation and likelihood findings must be established. -/
structure RedemptionRight where
  holderPutOrMandatory : Bool
  probableIssuerCall : Bool
  withinTwentyYears : Bool
  remoteContingency : Bool
  deathDisabilityOnly : Bool
  serviceSeparationException : Bool
  deriving Repr, Inhabited

def nonqualifiedPreferred (limitedPreferred noMeaningfulGrowth indexedRate publiclyTraded : Bool)
    (rights : List RedemptionRight) : Bool :=
  limitedPreferred && noMeaningfulGrowth &&
  (indexedRate || rights.any fun r =>
    (r.holderPutOrMandatory || r.probableIssuerCall) && r.withinTwentyYears &&
    !r.remoteContingency && !(r.deathDisabilityOnly && !publiclyTraded) && !r.serviceSeparationException)

/-- The counterparty's relationship to the issuing corporation at issue. -/
inductive PreferredParty where
  | issuer | related267b | related707b | unrelated
  deriving Inhabited, Repr, BEq

inductive PurchaseTerm where
  | holderPut | mandatoryPurchase | issuerCall (moreLikelyThanNot : Bool)
  deriving Inhabited, Repr

inductive PurchaseEvent where
  | death | disability | mentalIncompetency | separation (employer : PreferredParty) | other
  deriving Inhabited, Repr

def separationOnly (events : List PurchaseEvent) : Bool :=
  !events.isEmpty && events.all fun e => match e with
    | .separation employer => employer != .unrelated
    | _ => false

/-- An intervening issue received for, or distributed on, the preceding shares.
Similarity is a finding about the actual rights in the two instruments. -/
structure ReplacementServiceRight where
  issuedOn : Nat
  similarToPrior : Bool
  events : List PurchaseEvent
  deriving Inhabited, Repr

/-- Reg. §1.356-7(c). The identified surrendered stock can be common or
preferred. Each employer or service recipient is relative to its own issuer. -/
structure ServiceStockExchange where
  surrenderedLot : Nat
  originalServiceRecipient : PreferredParty
  originallyReasonable : Bool
  originalEvents : List PurchaseEvent
  interveningIssues : List ReplacementServiceRight
  similarToSurrendered : Bool
  statusAtEffectiveDate : Option Bool := none
  deriving Inhabited, Repr

def ServiceStockExchange.carriesCompensation (h : ServiceStockExchange) (earlierStatus : Bool) : Bool :=
  let hasEarlier := h.interveningIssues.any (·.issuedOn < 20001002)
  let origin := if hasEarlier then h.statusAtEffectiveDate.getD earlierStatus else
    h.originalServiceRecipient != .unrelated && h.originallyReasonable && separationOnly h.originalEvents
  origin && h.interveningIssues.all (fun i => i.issuedOn < 20001002 ||
    (i.similarToPrior && separationOnly i.events)) && h.similarToSurrendered

/-- All alternative triggering events for one contractual right. An empty list
means the right has no event restriction. Earliest exercise is contractual. -/
structure DatedPreferredRight where
  kind : PurchaseTerm
  purchaser : PreferredParty
  earliestExercise : Nat
  remoteAtIssue : Bool
  events : List PurchaseEvent
  serviceRecipient : Option PreferredParty := none
  reasonableCompensation : Bool := false
  replacement : Option ServiceStockExchange := none
  deriving Inhabited, Repr

def DatedPreferredRight.classify (r : DatedPreferredRight) (issueDate : Nat) (earlierStatus : Bool := false) : RedemptionRight :=
  let eligible := r.purchaser != .unrelated
  let personal := r.events.all fun e => match e with
    | .death | .disability | .mentalIncompetency => true
    | _ => false
  { holderPutOrMandatory := eligible && (match r.kind with | .issuerCall _ => false | _ => true)
    probableIssuerCall := eligible && (match r.kind with | .issuerCall probable => probable | _ => false)
    withinTwentyYears := issueDate ≤ r.earliestExercise && r.earliestExercise < issueDate + 200000
    remoteContingency := r.remoteAtIssue
    deathDisabilityOnly := !r.events.isEmpty && personal
    serviceSeparationException := separationOnly r.events &&
      ((r.reasonableCompensation && r.serviceRecipient.any (· != .unrelated)) ||
        r.replacement.any (·.carriesCompensation earlierStatus)) }

/-- TRA 1997 §1014(f)(2). Each record refers to this transaction.
A filed request need not have resulted in a favorable ruling. -/
inductive PreferredTransition where
  | writtenAgreement (bindingFrom : Nat) (continuouslyBinding : Bool)
  | rulingRequest (filedOn : Nat)
  | publicAnnouncement (announcedOn : Nat)
  | secFiling (filedOn : Nat) (requiredSolelyByTransaction : Bool)
  deriving Repr, Inhabited

def PreferredTransition.date : PreferredTransition → Nat
  | .writtenAgreement d _ | .rulingRequest d | .publicAnnouncement d | .secFiling d _ => d

def PreferredTransition.applies (r : PreferredTransition) : Bool :=
  r.date ≤ 19970608 && match r with
    | .writtenAgreement _ continuous => continuous
    | .secFiling _ required => required
    | _ => true

structure IssuedClass where
  stockClass : Nat
  shares : Nat
  value : Nat
  deriving Inhabited, Repr, BEq

/-- A preferred issue supplied in addition to the already-classified stock amounts.
The value, class and share count identify the instrument in the ownership table. -/
structure PreferredIssue extends IssuedClass where
  limitedPreferred : Bool
  noMeaningfulGrowth : Bool
  indexedRate : Bool
  acquiredOrRelinquishedIssuerTradable : Bool
  plannedTradability : Bool
  rights : List RedemptionRight
  datedRights : Option (List DatedPreferredRight) := none
  /-- Number of shares of this class issued pursuant to the same continuously
  binding agreement as the identified §1002(b)(2) property. The remaining
  shares are issued in the independent transaction. -/
  bindingContractShares : Option Nat := none
  deriving Repr, Inhabited

/-- Covered issue-date classification with a completion for each right's earlier service history. -/
def PreferredIssue.nonqualifiedAt (i : PreferredIssue) (d : Nat) (transition : Bool)
    (history : DatedPreferredRight → Bool) : Bool :=
  !transition && nonqualifiedPreferred i.limitedPreferred i.noMeaningfulGrowth i.indexedRate
    (i.acquiredOrRelinquishedIssuerTradable || i.plannedTradability)
    (i.rights ++ (i.datedRights.getD []).map (fun r => r.classify d (history r)))

/-- A previously recognized loss, supplied as an established fact. Reconcile the
then-basis and subsequent net adjustments to the basis at the exchange. -/
structure PriorLotLoss where
  date : Nat
  amount : Nat
  basisBefore : Nat
  laterAdjustment : Option Int := none
  deriving Repr, BEq

/-- Direct ownership of outstanding §1504 stock, and the share of lifetime
gross receipts from eligible sources, both measured immediately before loss.
For ordinary corporate stock held on separate returns, excluding purchases
solely to convert the character of a pre-existing capital loss. -/
structure Affiliation165 where
  direct : Control304
  operatingReceipts : Fraction304
  deriving Repr, BEq

def Affiliation165.ordinary (a : Affiliation165) : Bool :=
  5*a.direct.votes.owned ≥ 4*a.direct.votes.outstanding &&
  5*a.direct.value.owned ≥ 4*a.direct.value.outstanding &&
  10*a.operatingReceipts.owned > 9*a.operatingReceipts.outstanding

/-- An established, uncompensated permanent surrender for no consideration.
The nondepreciable business property has ceased to be useful and qualifies
under Reg. §1.165-2. The loss date can differ from the overt act. Stock is an
investment capital asset except for the tested §165(g)(3) affiliation rule. -/
inductive AbandonedUse where
  | business (lossSustained : Nat)
  | investmentStock
  | domesticCorporateStock (affiliation : Affiliation165)
  | personalUse
  deriving Repr, BEq

structure AbandonmentPosting where
  owner : Nat
  lot : Nat
  basisBefore : Nat
  relinquished : Nat
  taxDate : Nat
  ordinaryLoss : Nat
  shortTermCapitalLoss : Nat
  longTermCapitalLoss : Nat
  personalLossDisallowed : Nat
  deriving Repr, BEq

def abandonmentPost (owner : Nat) (l : Lot) (d : Nat) (use : AbandonedUse)
    (fiscalYearEnd : Option Nat := none) : AbandonmentPosting :=
  let initial : AbandonmentPosting := ⟨owner,l.id,l.basis,d,d,0,0,0,0⟩
  let yearEnd := fiscalYearEnd.getD ((d/10000)*10000+1231)
  let stock := if yearEnd > l.acquired+10000 then {initial with taxDate := yearEnd,longTermCapitalLoss := l.basis}
    else {initial with taxDate := yearEnd,shortTermCapitalLoss := l.basis}
  match use with
  | .business lossDate => {initial with taxDate := lossDate,ordinaryLoss := l.basis}
  | .investmentStock => stock
  | .domesticCorporateStock a => if a.ordinary then {initial with ordinaryLoss := l.basis} else stock
  | .personalUse => {initial with personalLossDisallowed := l.basis}

inductive ZeroValueTitle where
  | conveyed
  /-- Independently established bona fide exchange for identified issuer stock.
  A conveyance alone does not establish this finding. -/
  | exchangedForStock (stockClass shares : Nat)
  /-- One jointly exchanged package. Enter this title once, on a member lot.
  The other package members carry their own title and basis history. -/
  | exchangedForStockAsPackage (lots : List Nat) (allotments : List (Nat × Nat))
  | extinguished (date : Nat)
  | abandoned (date : Nat) (use : AbandonedUse) (fiscalYearEnd : Option Nat := none)
  deriving Repr, BEq

structure ZeroValueFact where
  lot : Nat
  title : ZeroValueTitle
  priorLoss : Option PriorLotLoss := none
  deriving Repr, BEq

private structure ZeroStockExchange where
  anchor : Nat
  lots : List Nat
  allotments : List (Nat × Nat)

private def ZeroValueFact.stockExchange (f : ZeroValueFact) : Option ZeroStockExchange :=
  match f.title with
  | .exchangedForStock c shares => some ⟨f.lot,[f.lot],[(c,shares)]⟩
  | .exchangedForStockAsPackage lots allotments => some ⟨f.lot,lots,allotments⟩
  | _ => none

/-- Separate coupon payment for one identified bond in a holder's continuing portfolio. -/
structure ContinuingCouponPayment where
  security : DatedIssuerSecurity
  accruedInterest : Nat
  interestPreviouslyIncluded : Option Nat
  deriving Repr, BEq

/-- Character of the exact indebtedness exchanged, as established outside the evaluator. -/
inductive AcquiredClaimCharacter where
  | evidencedBySecurity
  | independentNonsecurityDebt
  deriving Repr, BEq

/-- An external legal determination and its transaction records for the exact
claim settled in the issuer's common stock. The claim is distinct from the
unretired principal and the separate accrued-interest payment. -/
structure AcquiredClaimFinding where
  holder : Nat
  issuer : Nat
  bond : Nat
  obligation : Nat
  claimAcquiredOn : Nat
  claimHoldingPeriodStart : Nat
  closing : Nat
  character : AcquiredClaimCharacter
  determinationReference : String
  obligationReference : String
  closingReference : String
  claimStock : IssuedClass
  earnedInterestStock : Option IssuedClass
  deriving Repr, BEq

/-- Reconcile a holder's previously owned shares, independently issued
property shares and the coupon shares outside the determinations. A prior
stock block requires an independent non-nominality finding before its owner
can supply control through the disputed claim or a separate property issue. -/
structure AcquiredClaimStockLedger where
  registerReference : String
  priorStock : List Holding
  otherCouponStock : List IssuedClass
  nonNominalFindingReference : Option String
  deriving Repr, BEq

/-- An externally established taxable exchange of the exact nonsecurity
claim, with the fully adjusted joint basis apportioned at closing. The claim
basis includes required OID and prior discount adjustments. This allocation
does not settle the characterization of gain or any separate interest. -/
structure PurchasedClaimTaxableAllocation where
  holder : Nat
  issuer : Nat
  bond : Nat
  obligation : Nat
  asOf : Nat
  claimAdjustedBasis : Nat
  remainingBondAdjustedBasis : Nat
  basisReference : String
  taxableExchangeReference : String
  lossAllowed : Option Bool := none
  deriving Repr, BEq

/-- The balance sheet and holder basis for a separate stock-only claim
retirement. The quoted amounts concern the obligation transferred, not the
continuing bond. The reference establishes the basis and discount records. -/
structure PurchasedClaimSettlement where
  obligation : Nat
  claimAdjustedBasis : Nat
  remainingBondAdjustedBasis : Nat
  adjustedIssuePrice : Nat
  excludedCancellation : Nat
  unincludedMarketDiscount : Nat
  residualCapitalAsset : Bool
  recordReference : String
  lossAllowed : Option Bool := none
  /-- Identifies this disposed claim itself as a market-discount bond under
  §1278, wholly extinguished in the exchange with the issuer. -/
  retiredMarketDiscountBondReference : Option String := none
  deriving Repr, BEq

/-- One fully retired issuer obligation. Principal is separated from stated
interest paid in full. Adjusted issue price and creditor basis exclude that interest. -/
structure IssuerDebtFacts where
  adjustedIssuePrice : Option Nat := none
  creditorBasis : Option Nat := none
  interestPreviouslyIncluded : Option Nat := none
  excludedCancellation : Option Nat := none
  datedSecurity : Option DatedIssuerSecurity := none
  /-- One contributor can hold multiple separately identified continuing bonds. -/
  continuingCouponPayments : Option (List ContinuingCouponPayment) := none
  acquiredClaimFindings : Option (List AcquiredClaimFinding) := none
  acquiredClaimStockLedger : Option AcquiredClaimStockLedger := none
  purchasedClaimTaxableAllocations : Option (List PurchasedClaimTaxableAllocation) := none
  purchasedClaimSettlements : Option (List PurchasedClaimSettlement) := none
  deriving Repr, BEq, Inhabited

structure MarketDiscountPosting where
  unincludedAccrued : Nat
  ordinaryInterestRecognized : Nat
  deferredToStock : Option Nat
  /-- The recapitalization projection assumes that §1276(d)(1)(B)'s
  §1245 analogy can work with the substituted-stock rule in §1276(c)(2)(B).
  Independent authority for applying the analogy to the particular stock remains open. -/
  stockDeferralAuthority : Option String := none
  deriving Repr, BEq

structure IssuerDebtPosting where
  claimStockValue : Nat
  interestStockValue : Nat
  creditorRealized : Option Int
  currentInterestIncome : Option Nat
  issuerGrossCancellation : Option Nat
  issuerTaxableCancellation : Option Nat
  security : Option BondPosting := none
  securities : Option (List BondPosting) := none
  marketDiscount : Option MarketDiscountPosting := none
  deriving Repr, BEq

structure DistributedAssetPosting where
  lot : Nat
  recipientBasis : Nat
  corporateRealized : Int
  /-- Present on the §351(f) route. A taxable loss requires its own deduction analysis. -/
  recognized311 : Option Nat
  deriving Repr, BEq

def DistributedAsset.post (a : DistributedAsset) (qualified : Bool) : DistributedAssetPosting :=
  ⟨a.lot,a.value,(a.value : Int)-a.basis,if qualified then some (a.value-a.basis) else none⟩

/-- Issue-date FMV of unexercised rights granted by the acquirer to buy its own stock.
Both are property consideration for §351 and excluded from §317(a) property. -/
structure IssuerPurchaseRights where
  stockRights : Nat
  warrants : Nat
  deriving Repr, BEq

def IssuerPurchaseRights.value (r : IssuerPurchaseRights) := r.stockRights + r.warrants

inductive FounderOriginalContract where
  | historical | current | consolidated
  deriving Inhabited, Repr, BEq

structure FounderContractAcquisitionOrder where
  first : FounderOriginalContract
  /-- Record establishing actual share acquisition order, including order
  within one date. The date of the underlying agreement does not set it. -/
  closingReference : String
  deriving Inhabited, Repr, BEq

/-- A physical stock register entry for a share with two economic sources. -/
structure ContractShareCertificate where
  stockClass : Nat
  /-- Register entry tying the two remaining economic components to one
  actually delivered whole share, alongside the two pure-contract lots. -/
  consolidationReference : String
  deriving Repr, Inhabited

/-- Part of the opening register independently shown to precede both price
blocks, without a tax-basis record. An unsupported or contemporary excess
does not establish an earlier FIFO priority. -/
structure FounderPriorUnpricedStock where
  stockClass : Nat
  shares : Nat
  closingReference : String
  deriving Repr, Inhabited

/-- Allocation of the covered property's price between two documented
transfers. The uncovered transfer receives the balance. Monetary refinement never
changes an asset identifier, class identifier or share count. -/
structure ContractPrice where
  cash : Option Nat := none
  ratableCash : Option Bool := none
  distributedLots : Option (List Nat) := none
  classShares : Option (List (Nat × Nat)) := none
  classValues : Option (List (Nat × Nat)) := none
  /-- Issue-date values of issuer rights and warrants assigned to the covered contract. -/
  coveredRights : Option IssuerPurchaseRights := none
  /-- All already-classified §351(g) stock belongs to the independent
  transaction. The covered agreement may separately deliver old-law stock. -/
  independentPreferred : Option Bool := none
  /-- Value of classified §351(g) stock separately priced under the covered
  property delivery. The remaining value belongs to the current-law leg. -/
  coveredNonqualifiedPreferred : Option Nat := none
  /-- The covered property delivery assumes precisely these scheduled
  expenses. All remaining obligations follow the current-law delivery. -/
  coveredExpenseIds : Option (List Nat) := none
  /-- Affirmative evidence that both parcel deliveries and all allotted shares
  were concurrent and conditioned on completion of one documented issuance.
  False records the absence of this evidence, without certifying separate closings. -/
  oneCoordinatedClosing : Option Bool := none
  firstAcquiredStock : Option FounderContractAcquisitionOrder := none
  shareCertificates : Option (List ContractShareCertificate) := none
  priorUnpricedStock : Option (List FounderPriorUnpricedStock) := none
  deriving Repr, Inhabited

private def ContractPrice.preferredAllocation (c : ContractPrice) (total : Nat) : Option Nat :=
  if total == 0 || c.independentPreferred == some true then some 0 else c.coveredNonqualifiedPreferred

/-- Third-party loan consideration in a separately priced operating-asset sale.
The buyer agreed to pay the recourse amount or took the collateral subject to
the nonrecourse amount. Expense obligations are documented separately. -/
structure OperatingPurchaseDebt where
  recourseAssumed : Nat
  nonrecourseSubjectTo : Nat
  /-- When the seller participates in a later issue, these are the parcels
  independently sold immediately before it. -/
  purchasedLots : Option (List Nat) := none
  /-- Expense obligations attributable to this contract. Defaults to the
  owner's entire expense schedule. -/
  expenseIds : Option (List Nat) := none
  deriving Repr, BEq

def OperatingPurchaseDebt.total (d : OperatingPurchaseDebt) := d.recourseAssumed + d.nonrecourseSubjectTo

/-- Cash, third-party loans, and the agreed price of expense obligations
together settle the gross price. Previously deducted expenses count in debt. -/
def OperatingPurchaseDebt.saleAmounts (d : OperatingPurchaseDebt) (value expenses prior : Nat) :
    Nat × Nat × Nat := (value - (d.total + expenses), d.total + prior, expenses - prior)

theorem OperatingPurchaseDebt.saleAmounts_reconcile (d : OperatingPurchaseDebt)
    (value expenses prior : Nat) (withinPrice : d.total + expenses ≤ value) (priorPaid : prior ≤ expenses) :
    let (cash, debt, deductible) := d.saleAmounts value expenses prior
    cash + debt + deductible = value ∧ debt + deductible = d.total + expenses := by
  simp only [saleAmounts]
  omega

/-- The contract identifies the positive-FMV parcels subject to one
undivided stock and boot price. Zero-FMV stock allotments are traced separately. -/
structure PooledZeroValuePrice where
  positiveLots : List Nat
  closingReference : String
  deriving Repr

structure Transferor where
  id : Nat
  /-- Separately contracted operating-property swaps, identifying each pair of lots. -/
  propertyBarters : Option (List BarterFacts) := none
  operatingPurchaseDebt : Option OperatingPurchaseDebt := none
  lots : List Lot
  investmentContract : Option InvestmentContract := none
  /-- Omission covers the entire documented transfer. Explicit IDs permit separate contracts for
  identified property within the transferor's larger contribution. -/
  investmentContractLots : Option (List Nat) := none
  investmentContractPrice : Option ContractPrice := none
  zeroValueFacts : Option (List ZeroValueFact) := none
  pooledZeroValuePrice : Option PooledZeroValuePrice := none
  /-- FMV of qualifying stock issued for property, separately from shares for services. -/
  stockValue : Nat
  issuedClasses : List IssuedClass := []
  preferredIssues : List PreferredIssue := []
  issuerPurchaseRights : Option IssuerPurchaseRights := none
  /-- Total grant-date value of stock issued for services, including any detailed awards. -/
  services : Nat := 0
  restrictedServiceAwards : Option (List ServiceAward83) := none
  /-- FMV of vested shares issued for non-security claims and post-acquisition accrued interest,
  §351(d)(2)–(3); these receipts are separately classified outside the property exchange. -/
  nonsecurityClaim : Nat := 0
  accruedInterest : Nat := 0
  issuerDebtFacts : Option IssuerDebtFacts := none
  /-- Reg. §1.351-1(a)(1)(ii), nominal property added primarily to qualify others. -/
  nominalForQualification : Bool := false
  /-- Taxable loss lots cleared under §§267,1091 and other character restrictions.
  An unspecified loss is returned for review instead of allowed automatically. -/
  allowableLossLots : List Nat := []
  /-- Adjudicated §267(a)(1) current loss disallowances on domestic cash
  purchases of operating assets. Controlled-group deferral is a separate rule. -/
  section267CashLossLots : Option (List Nat) := none
  cash : Nat := 0
  otherBoot : Nat := 0
  /-- Adjusted basis of the single unencumbered property lot the corporation distributes as boot. -/
  bootBasisToCorporation : Option Nat := none
  distributedAssets : Option (List DistributedAsset) := none
  nonqualifiedPreferred : Nat := 0
  debt : Nat := 0
  /-- Established §358 allocation of counted liabilities to lots for unequal-basis multiasset
  transfers. Each pair is (lot id, allocated liability). -/
  debtAllocation : List (Nat × Nat) := []
  /-- §357(c)(3) obligations whose payment gives a deduction and did not create basis. -/
  deductibleDebt : Nat := 0
  /-- When the same owner separately abandons property, identify the exchange
  lots whose consideration includes deductible obligations. Sparse positive
  rows reconcile to deductibleDebt, separately from counted liabilities. -/
  abandonmentDeductibleDebt : Option (List (Nat × Nat)) := none
  expenseSchedule : Option ExpenseSchedule := none
  purchaseNote : Option PurchaseNote := none
  earnouts : Option (List Earnout) := none
  /-- Established §358(h)(2) exception after the applicable regulations. -/
  transferredBusinessException : Option Bool := none
  /-- Portion of deductible liabilities to which no §358(h)(2) exception applies. -/
  nonexcepted358hAmount : Option Nat := none
  /-- Established §357(b) purpose finding, applicable to all assumed liabilities. -/
  avoidance : Bool := false
  /-- Joint §362(e)(2)(C) election. -/
  reduceStock : Bool := false
  deriving Inhabited, Repr

inductive Integration where
  | independent
  | bindingSale  -- cap table reflects the binding disposition
  | qualifiedSuccessive -- legal finding under Rev. Rul. 2003-51
  | unresolved
  deriving BEq, Repr, Inhabited

structure ShareDistribution where
  corporateTransferor : Nat
  shareholder : Nat
  stockClass : Nat
  shares : Nat
  /-- Source record showing delivery from this transferor's own current
  issuer allotment when it also receives the same class from another owner. -/
  ownIssueSource : Option String := none
  deriving Repr, Inhabited

/-- The established reason for shifting newly issued shares between property contributors
under Reg. §1.351-1(b). Compensation is for vested shares paid for services to the payer. -/
inductive FounderTransferPurpose where
  | gift | compensation | debtPayment | unresolved
  deriving Repr, BEq

/-- A bona fide fixed debt retired in full, without interest, fees or a separate gift.
For nonrecourse debt the transferred shares constitute all collateral. -/
inductive FounderDebtTerms where
  | recourse (excludedUnder108 : Option Nat)
  | nonrecourseCollateral
  deriving Repr, BEq

/-- Additional consideration on a founder's fixed-debt settlement, in input
monetary units. Interest is ordinary interest on the founder loan, and services
are vested compensation. The gift component is an established bargain gift. -/
structure FounderDebtAllocation where
  cashFromCreditor : Nat := 0
  vestedServices : Nat := 0
  interest : Nat := 0
  interestPreviouslyIncluded : Nat := 0
  gift : Nat := 0
  deriving Repr, BEq, Inhabited

def FounderDebtAllocation.additionalValue (a : FounderDebtAllocation) :=
  a.cashFromCreditor + a.vestedServices + a.interest + a.gift

/-- The entire residual share payment is the contractual repurchase price of
one nonconvertible debt instrument. Stated interest is accounted for separately. -/
structure FounderRepurchase where
  adjustedIssuePrice : Nat
  /-- Documented portion of the premium currently deductible after §163 limits. -/
  deductiblePremium : Option Nat := none
  deriving Repr, BEq

/-- Evidence of timely adequate lot identification under Reg. §1.1012-1(c).
A certificate identifies the delivered lot. An agent's written confirmation
records the disposition-time instruction. -/
inductive FounderContractIdentification where
  | certificate (delivered : String)
  | brokerConfirmation (writtenReference : String)
  deriving Repr, BEq

private def FounderContractIdentification.valid : FounderContractIdentification → Bool
  | .certificate entry | .brokerConfirmation entry => !entry.trimAscii.isEmpty

structure FounderShareTransfer where
  payer : Nat
  recipient : Nat
  shares : Nat
  purpose : FounderTransferPurpose := .unresolved
  /-- Established increase under §1015(d), if any, for gift tax actually paid. -/
  giftTaxBasisIncrease : Nat := 0
  /-- Full settlement of fixed principal only, without accrued interest. -/
  principalDischarged : Option Nat := none
  creditorBasis : Option Nat := none
  stockClass : Option Nat := none
  /-- Absent selects the original property issuance. Otherwise the zero-based
  index identifies the earlier founder transfer supplying the shares. -/
  sourceTransfer : Option Nat := none
  debtTerms : Option FounderDebtTerms := none
  debtAllocation : Option FounderDebtAllocation := none
  repurchase : Option FounderRepurchase := none
  notePayments : Option (List FounderNote) := none
  /-- A zero-price service transfer. The legacy compensation purpose is for services to the payer. -/
  serviceFacts : Option FounderServiceFacts := none
  /-- Identified original stock acquired for the covered or current-law
  property delivery. An earlier founder transfer uses sourceTransfer. -/
  sourceContract : Option FounderOriginalContract := none
  sourceIdentification : Option FounderContractIdentification := none
  deriving Repr, BEq

structure PrincipalResale where
  issuerCash : Nat
  resaleDate : Nat
  /-- Intervening adjustments attributable to the identified shares, including prior dealer marks. -/
  basisAdjustment : Int
  sellingCosts : Option Nat := none
  purchaserCosts : Option Nat := none
  deriving Repr, BEq

structure PrincipalResalePosting where
  underwriter : Nat
  purchaser : Nat
  cashLot : Nat
  stockClass : Nat
  shares : Nat
  resaleDate : Nat
  issuerCash : Nat
  proceeds : Int
  originalBasis : Option Nat
  adjustedBasis : Option Nat
  realized : Option Int
  purchaserBasis : Nat
  deriving Repr, BEq

/-- Actual cash paid for issuer stock via an underwriter. Cash, stock and ownership
are recorded once. This adapter covers separately identified cash purchasers. -/
structure CashUnderwriting where
  purchaser : Nat
  underwriter : Nat
  cashLot : Nat
  cash : Nat
  stockClass : Nat
  shares : Nat
  agent : Bool
  transitory : Bool
  principalResale : Option PrincipalResale := none
  deriving Repr

/-- An identified portion allocated under the plan, with equitable basis already
apportioned if it is less than a whole lot (Reg. §1.61-6(a)). -/
structure CourtSlice where
  lot : Nat
  value : Nat
  basis : Nat
  deriving Repr, BEq

/-- Full retirement of one recourse principal claim, without unpaid interest.
The §108(d)(2) discharge finding is distinct from a §368(a)(3)(A) similar case. -/
structure CourtClaim where
  adjustedIssuePrice : Nat
  holderBasis : Nat
  security : Bool
  title11Discharge : Bool
  otherExcluded : Option Nat := none
  allowableHolderLoss : Option Bool := none
  deriving Repr, BEq

/-- Cash received from the acquirer for these assets and immediately distributed
to this creditor. E&P is the holder's ratable available amount under §356(a)(2). -/
structure CourtCash where
  amount : Nat
  dividendEffect : Option Bool := none
  ratableEP : Option Nat := none
  deriving Repr, BEq

/-- Ordinary property the debtor owned before the exchange and directly
delivers to the creditor on a recourse principal claim. No other encumbrance,
qualified issuer instrument, or independent nonrecognition provision applies. -/
structure CourtCollateral extends DistributedAsset where
  lossAllowed : Option Bool := none
  deriving Repr, BEq

structure CourtCollateralPosting where
  lot : Nat
  creditorBasis : Nat
  debtorRealized : Int
  debtorRecognized : Option Int
  deriving Repr, BEq

def CourtCollateral.post (a : CourtCollateral) : CourtCollateralPosting :=
  let realization := (a.value : Int) - a.basis
  let recognition := if realization ≥ 0 then some realization else
    a.lossAllowed.map fun allowed => if allowed then realization else 0
  ⟨a.lot,a.value,realization,recognition⟩

structure CourtPriorEligibleBlock where
  block : Nat
  stockClass : Nat
  shares : Nat
  value : Nat
  basis : Nat
  deriving Repr, BEq

structure CourtDeemedStockRecapitalization where
  noDeemedTransferToOtherParty : Bool
  reference : Option String := none
  priorEligibleBlocks : Option (List CourtPriorEligibleBlock) := none
  receivedStockEconomicallyEligible : Option Bool := none
  deriving Repr, BEq

/-- A documented at-par acquirer obligation that is a security for §354.
The old face principal and the claim's fair value are recorded separately
from its adjusted issue price and the creditor's basis. -/
structure CourtReplacementSecurity where
  lot : Nat
  oldStatedPrincipal : Nat
  newStatedPrincipal : Nat
  surrenderedFairValue : Nat
  /-- The plan and payment records attribute all consideration to this
  surrendered security and exclude any separate payment or shareholder benefit. -/
  exclusiveExchangeReference : Option String := none
  deemedStockRecapitalization : Option CourtDeemedStockRecapitalization := none
  deriving Repr, BEq

structure CourtPayment where
  claimId : Nat
  debtor : Nat
  creditor : Nat
  stockClass : Nat
  shares : Nat
  assets : List CourtSlice
  /-- Adjudicated homogeneous lot from which a proportionate interest was transferred. -/
  proRataLot : Option Nat := none
  claim : Option CourtClaim := none
  cash : Option CourtCash := none
  /-- Identified acquirer-origin assets immediately delivered to this creditor. -/
  propertyLots : Option (List Nat) := none
  debtorCollateral : Option (List CourtCollateral) := none
  /-- Debtor asset portions exchanged for one class of acquirer common-stock
  warrants delivered to this creditor. Separate from the stock/cash price. -/
  commonWarrantAssets : Option (List CourtSlice) := none
  /-- At-par acquirer notes delivered to the creditor with identified whole
  debtor source parcels. A parcel can also fund stock or cash. The first ID
  is the note in propertyLots and the second is its source in assets. -/
  noteAssetSources : Option (List (Nat × Nat)) := none
  /-- Other delivered notes are classified as other property. The identified
  replacement security is eligible under §354 up to old stated principal. -/
  replacementSecurity : Option CourtReplacementSecurity := none
  deriving Repr, BEq

def CourtPayment.totalPrice (p : CourtPayment) := (p.assets.map (·.value)).sum
def CourtPayment.cashPaid (p : CourtPayment) := (p.cash.map (·.amount)).getD 0
def CourtPayment.property (p : CourtPayment) (issued : List DistributedAsset) :=
  issued.filter fun a => (p.propertyLots.getD []).contains a.lot
def CourtPayment.bootPaid (p : CourtPayment) (issued : List DistributedAsset) :=
  p.cashPaid + ((p.property issued).map (·.value)).sum
def CourtPayment.value (p : CourtPayment) (issued : List DistributedAsset := []) :=
  p.totalPrice - p.bootPaid issued

def CourtPayment.collateralValue (p : CourtPayment) :=
  ((p.debtorCollateral.getD []).map (·.value)).sum

def CourtPayment.warrantValue (p : CourtPayment) := ((p.commonWarrantAssets.getD []).map (·.value)).sum

def CourtPayment.claimPayment (p : CourtPayment) := p.totalPrice + p.warrantValue + p.collateralValue

def CourtPayment.creditorBoot (p : CourtPayment) (issued : List DistributedAsset) :=
  p.bootPaid issued + p.collateralValue

/-- Findings for a direct domestic G asset transfer with stock and optional
§356 consideration delivered under the plan. The first finding includes the parties, plan, business purpose,
continuity and applicable exclusions. The court-jurisdiction finding is on the exchange. -/
structure CourtGConditions where
  corporatePartiesAndContinuity : Bool
  courtApprovedPlan : Bool
  substantiallyAllAssets : Bool
  distributesAllProperties : Bool
  /-- Sole debtor in the G transfer. Other property exchanges have independently
  established ordinary treatment under the same integrated cap table. -/
  debtor : Option Nat := none
  /-- Each at-par acquirer note first allocated to retained debtor property
  and then actually distributed to an old shareholder as other property.
  The IDs are the financed debtor lot and the shareholder's acquirer asset.
  This trace asserts the note is nonsecurity consideration under §354. -/
  retainedNoteDistributions : Option (List (Nat × Nat)) := none
  deriving Repr

structure CourtAssetPosting extends CourtSlice where
  recognized : Option Int
  corporateBasis : Option Nat
  deriving Repr, BEq

structure CourtReplacementSecurityPosting extends CourtReplacementSecurity where
  basis : Option Nat
  amountTreatedAsBoot : Option Nat
  deriving Repr, BEq

/-- Aggregate basis at the initial deemed issuance, before any deemed
transfer and recapitalization under Reg. §1.358-2(a)(2)(iii)(A). -/
structure CourtDeemedStockInitialBasis where
  actualStockBasis : Nat
  deemedStockValue : Nat
  deemedStockBasis : Nat
  replacementSecurityBasis : Nat
  initialWarrantBasis : Option Nat := none
  deriving Repr, BEq

structure CourtDeemedStockBlockPosting where
  block : Nat
  stockClass : Nat
  shares : Nat
  value : Nat
  priorBasis : Nat
  addedDeemedBasis : Nat
  finalBasis : Nat
  deriving Repr, BEq

structure CourtDeemedStockFinalBasis where
  deemedTransferToOtherParty : Bool
  deemedTransferredValue : Nat
  deemedTransferredBasis : Nat
  recapitalizedToReceivedStockBasis : Nat
  finalReceivedStockBasis : Nat
  finalReplacementSecurityBasis : Nat
  priorBlockPostings : List CourtDeemedStockBlockPosting
  totalFinalStockBasis : Nat
  finalWarrantBasis : Option Nat := none
  deriving Repr, BEq

structure CourtPaymentPosting where
  typeG : Option Bool
  debtor : Nat
  creditor : Nat
  claimId : Nat
  stockClass : Nat
  shares : Nat
  stockValue : Nat
  cashPaid : Nat
  assets : List CourtAssetPosting
  /-- No price movement between issuance and delivery under the plan. For G
  the shares are qualified property under §361(c)(2)–(3). -/
  debtorShareDispositionRecognized : Option Int
  creditorRealized : Option Int
  creditorRecognized : Option Int
  creditorStockBasis : Option Nat
  commonWarrantValue : Nat
  creditorWarrantBasis : Option Nat
  /-- Denominator of the creditor instrument bases in courtPost. The
  exact public evaluator normalizes them into its common monetary units. -/
  creditorBasisDenominator : Nat
  creditorDividend : Option Nat
  creditorExchangeGain : Option Int
  grossDischarge : Option Nat
  taxableDischarge : Option Nat
  creditorProperty : List DistributedAssetPosting
  debtorCollateral : List CourtCollateralPosting
  noteAssetSources : Option (List (Nat × Nat)) := none
  replacementSecurity : Option CourtReplacementSecurityPosting := none
  creditorBasisReview : Option FormationReview := none
  initialDeemedStockBasis : Option CourtDeemedStockInitialBasis := none
  finalDeemedStockBasis : Option CourtDeemedStockFinalBasis := none
  deriving Repr, BEq

/-- One stock block immediately before the transfer. The surrounding register identifies its class. -/
structure PriorCommonBlock where
  block : Nat
  shares : Nat
  value : Nat
  basis : Nat
  acquired : Nat
  deriving Repr, BEq

/-- One class of nonparticipating preferred shares with a fixed liquidation
preference per share. Net liquidation proceeds and going-concern share values
are distinct valuations. The facts concern the charter in force on the transfer. -/
structure FixedSeniorFacts where
  stockClass : Nat
  priorityPerShare : Nat
  netLiquidationBefore : Int
  netLiquidationAfter : Int
  onlyFixedLiquidationPreference : Bool
  commonIssueLeavesClassRightsUnchanged : Bool
  priorBlocks : List PriorCommonBlock
  /-- Going-concern value of the newly acquired common-stock component
  attributable to each contributed parcel, when separately documented. -/
  commonComponentByLot : Option (List (Nat × Nat)) := none
  deriving Repr, BEq

structure LiquidationProceeds where
  preferred : Nat
  common : Nat
  deriving Repr, BEq

def fixedLiquidation (priority : Nat) (net : Int) : LiquidationProceeds :=
  ⟨min priority net.toNat,net.toNat-priority⟩

theorem fixedLiquidation_uses_net (priority : Nat) (net : Int) :
    (fixedLiquidation priority net).preferred + (fixedLiquidation priority net).common = net.toNat := by
  simp [fixedLiquidation]
  omega

/-- A shareholder capital contribution to an already wholly owned domestic
corporation. Common stock is held as a capital asset. A separate schedule
identifies any outstanding nonparticipating fixed preferred shares. -/
structure SoleOwnerFacts where
  owner : Nat
  stockClass : Nat
  solventBefore : Bool
  priorBlocks : Option (List PriorCommonBlock) := none
  /-- Documented value of the equity added by each separately valued parcel,
  after any debt borne by it. This schedule concerns the holding period. -/
  equityByLot : Option (List (Nat × Nat)) := none
  /-- A new common share would leave the sole owner's economic rights unchanged. -/
  commonIssueEconomicallyUnchanged : Option Bool := none
  /-- Complete registers for economically identical continuing shares across class
  labels. The class-rights finding covers equal participation in the contributed
  equity, with no distinct preference, conversion, dividend or voting premium. -/
  equalRightsClassBlocks : Option (List (Nat × List PriorCommonBlock)) := none
  deriving Repr

structure AddedHoldingPeriod where
  lot : Nat
  value : Nat
  acquired : Nat
  deriving Repr, BEq

/-- Under the class-rights treatment of FSA 200028004, the existing common
blocks receive the contribution basis. A known acquisition date alone does not
measure the value of each split holding-period component under §1223. -/
structure CommonCapitalBlock where
  prior : PriorCommonBlock
  addedBasis : Nat
  closingBasis : Nat
  addedPeriods : Option (List AddedHoldingPeriod)
  deriving Repr, BEq

structure FixedSeniorPosting where
  commonClass : Nat
  preferredClass : Nat
  priority : Nat
  beforeTransfer : LiquidationProceeds
  afterTransfer : LiquidationProceeds
  common : Option (List CommonCapitalBlock)
  periodReview : Option FormationReview
  preferred : List PriorCommonBlock
  /-- For each parcel, the acquisition date of the common-stock component. -/
  sourceDates : List (Nat × Nat)
  deriving Repr, BEq

structure ContinuingStockBlock where
  prior : PriorCommonBlock
  basisIncrease : Nat
  finalBasis : Nat
  addedPeriods : List AddedHoldingPeriod
  addedEquityValue : Nat
  /-- Known even without a per-lot split if all increments start on one date. -/
  commonPeriodStart : Option Nat
  periodReview : Option FormationReview
  stockClass : Option Nat := none
  deriving Repr, BEq

/-- Ordinary §2503(b) annual exclusion for one donor/donee pair, without
gift splitting. The opening history ends immediately before this exchange.
The list identifies every present interest in the ordered founder transfers. -/
structure FounderGiftHistory where
  donor : Nat
  donee : Nat
  unitsPerDollar : Nat
  earlierPresentGifts : Nat
  presentInterestTransfers : List Nat
  deriving Repr, BEq

structure FounderGiftExclusion where
  presentInterest : Bool
  excluded : MoneyBounds
  aboveExclusion : MoneyBounds
  deriving Repr, BEq

/-- A previously uncharacterized transfer can leave a range of unused
exclusion. A determined gift consumes only the exclusion still available. -/
def founderGiftExclusion (present : Bool) (available : MoneyBounds) (gift : Nat) : FounderGiftExclusion :=
  let cut : MoneyBounds := if present then ⟨min gift available.lower,min gift available.upper⟩ else ⟨0,0⟩
  ⟨present,cut,⟨gift-cut.upper,gift-cut.lower⟩⟩

theorem founderGiftExclusion_exact (available gift : Nat) :
    (founderGiftExclusion true ⟨available,available⟩ gift).aboveExclusion =
      ⟨gift-available,gift-available⟩ := by
  simp [founderGiftExclusion]
  omega

theorem founderGiftExclusion_bounds (lo left hi gift : Nat) (lower : lo ≤ left) (upper : left ≤ hi) :
    (founderGiftExclusion true ⟨lo,hi⟩ gift).aboveExclusion.lower ≤ gift-left ∧
    gift-left ≤ (founderGiftExclusion true ⟨lo,hi⟩ gift).aboveExclusion.upper := by
  simp [founderGiftExclusion]
  omega

theorem consecutiveGiftExclusions (left first second : Nat) :
    min first left + min second (left-first) = min (first+second) left := by omega

/-- Finding on the substance of the linked transfers. A prior agreement alone
does not establish that the two individuals actually exchanged their stock. -/
inductive RedemptionCharacter where
  | shareholderExchange | separateSteps | unresolved
  deriving Repr, BEq

/-- Distinguish an unexercised purchase right from a primary duty that the
issuer actually discharged. Available E&P is measured for that distribution. -/
inductive InKindPurchaseTerms where
  | declinedPurchaseOption
  | dischargedPrimaryObligation (price : Nat) (availableEP : Option Nat)
  deriving Repr, BEq

structure InKindObligationPosting where
  distributionAmount : Option Nat := none
  dividend : Option Nat := none
  nondividendAmount : Option Nat := none
  obligationReview : Option FormationReview := none
  deriving Repr, BEq

structure DirectPurchaseObligationPosting where
  shareholder : Nat
  issuer : Nat
  paymentDate : Nat
  payment : InKindObligationPosting
  /-- Section 1012 cost of the old block before any §301(c)(2) adjustment. -/
  unadjustedPurchasedStockCost : Option Nat := none
  deriving Repr, BEq

/-- The allocation of a §302(d) distribution after its character is established.
The applicable stock basis can differ from the surrendered block's former basis. -/
structure InKindDistributionPosting where
  amount : Nat
  dividend : Option Nat := none
  nondividend : Option Nat := none
  basisReduction : Option Nat := none
  gainAboveBasis : Option Nat := none
  allocationReview : Option FormationReview := none
  deriving Repr, BEq

/-- Domestic ordinary shares exchanged for one traced block of another company's
stock. Holdings in Exchange are measured after formal issuance, before redemption.
The holder surrenders the whole redeemed block. Values on the later date are
independent of their values at issuance. -/
structure InKindRedemption where
  contributor : Nat
  departing : Nat
  acquirer : Nat
  sourceIssuer : Nat
  sourceIssue : Nat
  contributedLot : Nat
  redeemedBlock : Nat
  stockClass : Nat
  redeemedShares : Nat
  redeemedBasis : Nat
  redemptionDate : Nat
  propertyValueAtRedemption : Nat
  character : RedemptionCharacter
  /-- Affirmative findings for the separate redemption under §§302(c), 318 and 355. -/
  attributedSharesAfter : Nat
  qualifies355 : Bool
  personalPurchaseObligation : Bool
  equalizingCash : Nat
  purchaseTerms : Option InKindPurchaseTerms := none
  /-- Closing records trace this part of the cash paid to the seller to the
  issuer's independent funds in discharge of the contributor's duty. This
  funding does not decide the tax characterization of the identified stock. -/
  issuerCashForPurchaseDuty : Option Nat := none
  /-- True means the shareholder exchanging for the departed block, or the
  issuer redeeming it, pays the documented cash. False means the departing
  holder pays cash in a separately established exchange. -/
  cashPaidToDeparting : Option Bool := none
  exchangeTreatment302 : Option Bool := none
  departingOwnership302 : Option PayerOwnership302 := none
  departingAvailableEP : Option Nat := none
  stockBasisAvailable301 : Option Nat := none
  redeemedAcquired : Option Nat := none
  /-- A separate corporate §355(c), (d), (e), or §361 finding. -/
  corporationNonrecognition355 : Option Bool := none
  bootDividendEffect355 : Option Bool := none
  /-- Additional parties' actual issues close after the direct stock swap. -/
  companionIssueAfterSwap : Option Bool := none
  /-- Indicate whether an otherwise realized loss is currently allowable. -/
  contributorLossAllowed : Option Bool := none
  departingLossAllowed : Option Bool := none
  deriving Repr, BEq

/-- Contributed blocks of a wholly delivered issuer. The departing owner's
original block comes back to that owner. Only the other blocks change owners. -/
structure ConduitStockBlock where
  owner : Nat
  lot : Nat
  shares : Nat
  basis : Option Nat := none
  redeemedSharesReceived : Nat
  deriving Repr, BEq

structure ConduitDividend where
  owner : Nat
  amount : Nat
  adjudicated : Bool
  deriving Repr, BEq

/-- Findings for an actual independent redemption of the conduit stock. -/
structure ConduitDistributionFacts where
  distributedStockValue : Nat
  departingStockBasis : Nat
  exchangeTreatment302 : Bool
  availableEP : Option Nat := none
  stockBasisAvailable301 : Option Nat := none
  departingLossAllowed : Option Bool := none
  /-- Independently established increase in issuer stock basis from cash. -/
  capitalContributionBasisIncrease : Option Nat := none
  deriving Repr, BEq

structure ConduitDistributionPosting where
  corporateBasis : Option Nat
  corporateGain : Option Nat
  departingStockBasis : Nat
  departingPropertyBasis : Nat
  departingAcquired : Nat
  departingRealized : Option Int
  departingRecognized : Option Int
  departingDistribution : Option InKindDistributionPosting
  basisReview : Option FormationReview
  deriving Repr, BEq

structure ConduitDirectValue where
  owner : Nat
  acquiredStockValue : Nat
  buyerCashPaid : Nat
  lossAllowed : Option Bool := none
  deriving Repr, BEq

structure ConduitDirectPosting where
  owner : Nat
  acquiredStockBasis : Nat
  amountRealized : Nat
  recognized : Option Int
  deriving Repr, BEq

structure StockConduitRedemption where
  character : RedemptionCharacter
  acquirer : Nat
  stockClass : Nat
  sourceIssuer : Nat
  sourceIssue : Nat
  sourceSharesOutstanding : Nat
  departing : Nat
  redeemedBlock : Nat
  redeemedShares : Nat
  redemptionDate : Nat
  blocks : List ConduitStockBlock
  equalizingCash : Nat
  /-- Independently established dividend amounts, with prior assessed amounts
  distinguished from amounts decided by the adjudicating court. -/
  constructiveDividends : Option (List ConduitDividend) := none
  /-- Separate actual stock issuances by owners outside the conduit. -/
  companionIssueAfterSwap : Option Bool := none
  /-- An identified international schedule covers only the independently
  priced later issue. The shareholder swap has a separate domestic record. -/
  foreignScopeConfinedToLaterIssue : Option Bool := none
  separateDistribution : Option ConduitDistributionFacts := none
  directValues : Option (List ConduitDirectValue) := none
  deriving Repr, BEq

structure RedemptionOutcome where
  contributor : Nat
  departing : Nat
  deliveredLot : Nat
  surrenderedBlock : Nat
  contributorReceivesOldBlock : Bool
  /-- Basis and acquisition date of the particular V block when received. -/
  contributorStockBasis : Option Nat
  contributorStockAcquired : Option Nat
  contributorRealized : Int
  contributorRecognized : Option Int
  departingRealized : Option Int
  departingRecognized : Option Int
  departingPropertyBasis : Option Nat
  departingPropertyAcquired : Option Nat
  corporateBasisBeforeDistribution : Option Nat
  corporateGain : Option Nat
  finalHoldings : List Holding
  purchaseObligation : Option InKindObligationPosting := none
  departingDistribution : Option InKindDistributionPosting := none
  redemptionReview : Option FormationReview := none
  corporationReview : Option FormationReview := none
  departingBootDividend : Option Nat := none
  departingBootGain : Option Nat := none
  bootReview : Option FormationReview := none
  deriving Repr, BEq

/-- Domestic forward subsidiary merger at an earlier, independently priced
closing. The target receives only the specified parent shares. The main
exchange is the subsequent contribution to the parent, with its own cap table. -/
structure ForwardTriangularMerger where
  target : Nat
  survivor : Nat
  parent : Nat
  date : Nat
  /-- Gross FMV of the target's recorded pre-merger inventory. Amount
  reconciliation alone does not establish title or identify zero-FMV assets. -/
  targetGrossAssetValue : Nat
  targetLots : List Lot
  /-- Complete outstanding S share register at the merger closing. -/
  parentHoldingsInSurvivor : List Holding
  parentSharesIssued : Nat
  parentVotesPerShare : Nat
  parentStockValue : Nat
  /-- The corporate records establish U.S. organization of all three parties. -/
  domesticParties : Option Bool
  /-- Reviewed merger instrument and governing statute vest the target's
  merger inventory and liabilities in S and end the target's legal existence. -/
  statutorySuccession : Option Bool
  /-- On the same facts a hypothetical direct merger into the parent meets
  §368(a)(1)(A), including continuity and business purpose. -/
  hypotheticalParentMerger : Option Bool
  /-- Reviewed interdependent arrangements encompass only the merger, with
  a separately negotiated and priced parent stock issue afterward. -/
  independentlyNegotiated : Option Bool
  /-- Reviewed §368(a)(2)(D) finding. An affirmative finding can resolve
  a non-total inventory; an adverse finding controls even if FMVs reconcile. -/
  substantiallyAllTargetProperties : Option Bool := none
  assumedLiabilities : Option Nat := none
  bootValue : Option Nat := none
  bootProvidedByParent : Option Bool := none
  parentBasisInSurvivorBefore : Option Nat := none
  deriving Repr

/-- Domestic reverse subsidiary merger at an earlier, independently priced
closing under §368(a)(1)(A), (a)(2)(E). The transitory or operating
subsidiary merges into surviving target T; P acquires §368(c) control of T
in the transaction for P voting stock, and T holds substantially all of its
own and the merged subsidiary's properties. The main exchange is the
subsequent contribution to P, with its own cap table. -/
structure ReverseTriangularMerger where
  target : Nat
  mergedSubsidiary : Nat
  parent : Nat
  date : Nat
  targetGrossAssetValue : Nat
  targetLots : List Lot
  /-- Complete outstanding T share register immediately after the merger. -/
  targetHoldingsAfter : List Holding
  /-- T shares acquired by P in the merger in exchange for P voting stock. -/
  targetSharesAcquiredForVotingStock : List Holding
  parentSharesIssued : Nat
  parentVotesPerShare : Nat
  parentStockValue : Nat
  bootValue : Option Nat := none
  domesticParties : Option Bool
  statutorySuccession : Option Bool
  substantiallyAllTargetProperties : Option Bool := none
  substantiallyAllSubsidiaryProperties : Option Bool := none
  independentlyNegotiated : Option Bool
  assumedLiabilities : Option Nat := none
  bootProvidedByParent : Option Bool := none
  parentBasisInSubsidiaryBefore : Option Nat := none
  targetShareholderAggregateBasis : Option Nat := none
  useShareholderCarryoverBasis : Option Bool := none
  deriving Repr

/-- Surrendered target stock block in a domestic Type B reorganization. -/
structure TypeBBlock where
  block : Nat
  stockClass : Nat
  shares : Nat
  votesPerShare : Nat
  value : Nat
  basis : Nat
  acquired : Nat
  tackable : Bool := true
  deriving Repr, BEq

/-- Exchanging target shareholder in a domestic Type B reorganization. -/
structure TypeBShareholder where
  owner : Nat
  acquirerSharesReceived : Nat
  acquirerStockClass : Nat := 0
  blocks : List TypeBBlock
  deriving Repr, BEq

/-- Domestic stock-for-stock reorganization under §368(a)(1)(B). May run
standalone (empty companion exchange) or at an earlier, independently
negotiated closing preceding a subsequent §351 contribution to acquirer. -/
structure TypeBReorganization where
  target : Nat
  acquirer : Nat
  date : Nat
  targetHoldingsBefore : List Holding
  targetHoldingsAfter : List Holding
  shareholders : List TypeBShareholder
  acquirerSharesIssued : Nat
  acquirerVotesPerShare : Nat
  acquirerStockValue : Nat
  bootValue : Option Nat := none
  domesticParties : Option Bool := none
  solelyVotingPlanRequirements : Option Bool := none
  independentlyNegotiated : Option Bool := none
  parent : Option Nat := none
  parentHoldingsInAcquirer : Option (List Holding) := none
  parentBasisInAcquirerBefore : Option Nat := none
  deriving Repr

structure TypeBBlockPosting where
  block : Nat
  realized : Int
  recognized : Nat
  acquirerStockValue : Nat
  replacementBasis : Nat
  acquirerCarryoverBasis : Nat
  stockAcquired : Nat
  assetAcquired : Nat
  deriving Repr, BEq

structure TypeBHolderPosting where
  owner : Nat
  acquirerSharesReceived : Nat
  acquirerStockClass : Nat
  acquirerStockValue : Nat
  recognized : Nat
  aggregateStockBasis : Nat
  blockPostings : List TypeBBlockPosting
  deriving Repr, BEq

structure TypeBPosting where
  target : Nat
  acquirer : Nat
  date : Nat
  bootValue : Nat
  targetHolders : List TypeBHolderPosting
  acquiredTargetBasis : Nat
  acquirerControlVotesOwned : Nat
  acquirerControlVotesTotal : Nat
  parent : Option Nat := none
  parentBasisInAcquirerAfter : Option Nat := none
  deriving Repr, BEq

/-- Surrendered stock or security block in a domestic Type E recapitalization. -/
structure TypeEBlock where
  block : Nat
  isSecurity : Bool := false
  principalAmount : Option Nat := none
  value : Nat
  basis : Nat
  acquired : Nat
  tackable : Bool := true
  isNonqualifiedPreferred : Option Bool := none
  deriving Repr, BEq

/-- Exchanging shareholder or security holder in a domestic Type E recapitalization. -/
structure TypeEHolder where
  owner : Nat
  stockValue : Nat
  newSecurityValue : Option Nat := none
  newSecurityPrincipal : Option Nat := none
  cash : Option Nat := none
  nonqualifiedPreferred : Option Nat := none
  dividendEffect : Option Bool := none
  ratableEP : Option Nat := none
  blocks : List TypeEBlock
  acquirerWarrants : Option Nat := none
  accruedInterestAttributable : Option Nat := none
  deriving Repr, BEq

/-- Domestic single-corporation recapitalization under §368(a)(1)(E) and
Reg. §1.368-2(e). No COI, COBE, or §368(c) control is required (Rev. Rul. 77-415).
May run standalone or at an earlier, independently negotiated closing preceding
a subsequent §351 contribution. -/
structure TypeERecapitalization where
  issuer : Nat
  date : Nat
  holders : List TypeEHolder
  domesticIssuer : Option Bool := none
  recapitalizationPlanRequirements : Option Bool := none
  independentlyNegotiated : Option Bool := none
  deriving Repr

structure TypeEBlockPosting where
  block : Nat
  realized : Int
  qualifyingValue : Nat
  boot : Nat
  recognized : Nat
  replacementBasis : Nat
  bootBasis : Nat
  stockAcquired : Nat
  warrantValue : Option Nat := none
  warrantBasis : Option Nat := none
  deriving Repr, BEq

structure TypeEPendingBlock where
  block : Nat
  qualifyingValue : Nat
  boot : Nat
  surrenderedBasis : Nat
  realized : Int
  warrantValue : Option Nat := none
  deriving Repr, BEq

structure TypeEHolderPosting where
  owner : Nat
  stockValue : Nat
  qualifyingSecurityValue : Nat
  excessPrincipalBoot : Nat
  cash : Nat
  nonqualifiedPreferred : Option Nat := none
  boot : Nat
  blockPostings : List TypeEBlockPosting
  pendingBlocks : List TypeEPendingBlock
  recognized : Option Nat
  dividend : Option Nat
  exchangeGain : Option Nat
  aggregateReplacementBasis : Option Nat
  aggregateBootBasis : Option Nat
  acquirerWarrants : Option Nat := none
  accruedInterestIncome : Option Nat := none
  accruedInterestBasis : Option Nat := none
  nonqualifiedPreferredNonrecognition : Option Nat := none
  deriving Repr, BEq

structure TypeEPosting where
  issuer : Nat
  date : Nat
  issuerGain : Nat
  shareholders : List TypeEHolderPosting
  totalBoot : Nat
  totalRecognized : Option Nat
  deriving Repr, BEq

/-- Surrendered target stock block in a domestic Type F reorganization. -/
structure TypeFBlock where
  block : Nat
  stockClass : Nat
  shares : Nat
  votesPerShare : Nat
  value : Nat
  basis : Nat
  acquired : Nat
  tackable : Bool := true
  deriving Repr, BEq

/-- Exchanging target shareholder in a domestic Type F reorganization. -/
structure TypeFShareholder where
  owner : Nat
  acquirerSharesReceived : Nat
  blocks : List TypeFBlock
  deriving Repr, BEq

/-- Functionally unrelated cash distribution accompanying a Type F reorganization
under Reg. §1.368-2(m)(3)(iii) (assessed separately under §§301/302; does not
disqualify Type F treatment). -/
structure TypeFSeparateDistribution where
  owner : Nat
  cash : Nat
  deriving Repr, BEq

/-- Domestic mere-change reorganization under §368(a)(1)(F) and Reg. §1.368-2(m). -/
structure TypeFReorganization where
  target : Nat
  acquirer : Nat
  date : Nat
  targetLots : List Lot
  targetHoldingsBefore : List Holding
  acquirerHoldingsAfter : List Holding
  shareholders : List TypeFShareholder
  acquirerSharesIssued : Nat
  acquirerStockValue : Nat
  bootValue : Option Nat := none
  domesticParties : Option Bool := none
  noPriorAcquirerAttributes : Option Bool := none
  targetLiquidates : Option Bool := none
  singleAcquiringCorporation : Option Bool := none
  singleAcquiredCorporation : Option Bool := none
  independentlyNegotiated : Option Bool := none
  separateDistributions : Option (List TypeFSeparateDistribution) := none
  nominalFacilitatingShare : Option Holding := none
  deriving Repr

structure TypeFAssetBasis where
  lot : Nat
  basis : Nat
  assetAcquired : Nat
  deriving Repr, BEq

structure TypeFBlockPosting where
  block : Nat
  realized : Int
  recognized : Nat
  acquirerStockValue : Nat
  replacementBasis : Nat
  stockAcquired : Nat
  deriving Repr, BEq

structure TypeFHolderPosting where
  owner : Nat
  acquirerSharesReceived : Nat
  acquirerStockValue : Nat
  recognized : Nat
  aggregateStockBasis : Nat
  blockPostings : List TypeFBlockPosting
  deriving Repr, BEq

structure TypeFPosting where
  target : Nat
  acquirer : Nat
  date : Nat
  taxYearCloses : Bool
  targetExchangeGain : Nat
  acquiredAssets : List TypeFAssetBasis
  shareholders : List TypeFHolderPosting
  separateDistributions : Option (List TypeFSeparateDistribution) := none
  totalSeparateDistribution : Option Nat := none
  deriving Repr, BEq

/-- Surrendered target stock block in a domestic triangular Type C reorganization. -/
structure TriangularTypeCBlock where
  block : Nat
  value : Nat
  basis : Nat
  acquired : Nat
  tackable : Bool := true
  deriving Repr, BEq

/-- Exchanging target shareholder in a domestic triangular Type C reorganization. -/
structure TriangularTypeCShareholder where
  owner : Nat
  parentSharesReceived : Nat
  cash : Option Nat := none
  nonqualifiedPreferred : Option Nat := none
  dividendEffect : Option Bool := none
  ratableEP : Option Nat := none
  blocks : List TriangularTypeCBlock
  deriving Repr, BEq

structure TriangularTypeCBlockPosting where
  block : Nat
  realized : Int
  parentStockValue : Nat
  boot : Nat
  recognized : Nat
  replacementBasis : Nat
  bootBasis : Nat
  stockAcquired : Nat
  deriving Repr, BEq

structure TriangularTypeCPendingBlock where
  block : Nat
  parentStockValue : Nat
  boot : Nat
  surrenderedBasis : Nat
  realized : Int
  deriving Repr, BEq

structure TriangularTypeCHolderPosting where
  owner : Nat
  parentSharesReceived : Nat
  parentStockValue : Nat
  cash : Nat
  nonqualifiedPreferred : Option Nat := none
  boot : Nat
  blockPostings : List TriangularTypeCBlockPosting
  pendingBlocks : List TriangularTypeCPendingBlock
  recognized : Option Nat
  dividend : Option Nat
  exchangeGain : Option Nat
  aggregateReplacementBasis : Option Nat
  aggregateBootBasis : Option Nat
  deriving Repr, BEq

/-- Domestic triangular Type C asset reorganization under §368(a)(1)(C), (a)(2)(B),
(a)(2)(C), (a)(2)(G). May run standalone or at an earlier closing before an
independent §351 contribution to parent P. -/
structure TriangularTypeCMerger where
  target : Nat
  acquiringSubsidiary : Nat
  parent : Nat
  date : Nat
  targetGrossAssetValue : Nat
  targetLots : List Lot
  /-- Complete outstanding S share register at the reorganization closing. -/
  parentHoldingsInSubsidiary : List Holding
  parentSharesIssued : Nat
  parentVotesPerShare : Nat
  parentStockValue : Nat
  bootValue : Option Nat := none
  assumedLiabilities : Option Nat := none
  domesticParties : Option Bool := none
  substantiallyAllTargetProperties : Option Bool := none
  completeTargetDistribution : Option Bool := none
  noSubsidiaryStockIssued : Option Bool := none
  independentlyNegotiated : Option Bool := none
  shareholders : Option (List TriangularTypeCShareholder) := none
  parentBasisInSubsidiaryBefore : Option Nat := none
  bootProvidedByParent : Option Bool := none
  deriving Repr

structure TriangularTypeCPosting where
  target : Nat
  acquiringSubsidiary : Nat
  parent : Nat
  date : Nat
  targetExchangeGain : Nat
  parentStockValue : Nat
  bootValue : Nat
  assumedLiabilities : Nat
  acquiredAssets : List MergerAssetBasis
  parentControlVotesOwned : Nat
  parentControlVotesTotal : Nat
  parentBasisInSubsidiaryAfter : Option Nat := none
  shareholders : Option (List TriangularTypeCHolderPosting) := none
  deriving Repr, BEq

/-- Identifies the foreign transaction that is outside the domestic release.
If domesticCandidateLot is present the same transferor also has a distinct
domestic parcel whose exchange for domestic stock needs a finding. -/
structure SeparateForeignAssetTransfer where
  owner : Nat
  recipient : Nat
  domesticIssuer : Nat
  lot : Lot
  domesticCandidateLot : Option Nat := none
  deriving Repr

deriving instance BEq for Position, Lot

/-- Separately priced issue of common shares to the employee for a tangible
parcel. The operating issuer's holdings are measured at this property issue. -/
structure AwardPropertySubscription where
  awardIndex : Nat
  closing : Nat
  parcel : Lot
  stock : IssuedClass
  holdings : List Holding
  operatingAssets : List Position
  separatelyContracted : Bool
  existingPoolDiversifies : Option Bool := none
  deriving Repr, BEq

/-- Facts for the identified stock sold, apart from merger consideration. -/
structure BindingOldShareTaxFacts where
  /-- The buyer is neither the issuer nor an acquiring corporation to which
  §304 applies, and the cash sale is taxable independently of the plan. -/
  separateTaxableSale : Option Bool := none
  soldBlockBasis : Option Nat := none
  sellerCosts : Option Nat := none
  buyerCosts : Option Nat := none
  capitalLossAllowed : Option Bool := none
  deriving Repr

structure BindingOldShareDisposition where
  seller : Nat
  buyer : Nat
  stockClass : Nat
  shares : Nat
  settledOn : Nat
  cashPaidToSeller : Nat
  sellerAdjustedBasis : Option Nat
  sellerCosts : Option Nat
  buyerCosts : Option Nat
  sellerNetProceeds : Option Int
  sellerRealized : Option Int
  sellerRecognized : Option Int
  buyerBasis : Option Nat
  deriving Repr, BEq

/-- Closing evidence for a separately paid, binding sale of identified
preexisting shares. The pre-issue register precedes both the issuance and sale. -/
structure BindingOldShareSale where
  seller : Nat
  buyer : Nat
  stockClass : Nat
  shares : Nat
  cashPaidToSeller : Nat
  settledOn : Nat
  closingReference : Option String := none
  preIssueHoldings : List Holding
  taxFacts : Option BindingOldShareTaxFacts := none
  deriving Repr

/-- The negotiated price can differ from independently established issue FMV.
The cited records establish both the property exchange value and the separate
cash purchase price before the payment is excluded from issuer consideration. -/
inductive NewShareSalePriceEvidence where
  | issueFairValue
  | separatePrices (issueClassValue : Nat) (propertyPriceReference stockSaleReference : String)
  deriving Repr

/-- Shares from the issuer's new issue, sold under the binding agreement.
The original issue register precedes delivery to the cash buyer. -/
structure BindingNewShareSale where
  sale : BindingOldShareSale
  originalIssueHoldings : List Holding
  priceEvidence : NewShareSalePriceEvidence
  deriving Repr

/-- A separately dated cash transfer of existing debt. The legal borrower is
distinct from the cash buyer in the supported purchase. Monetary price and seller
basis come from the single identified lot and its transferor's cash ledger. -/
structure CashDebtPurchase where
  seller : Nat
  lot : Nat
  buyer : Nat
  obligor : Nat
  issuedOn : Nat
  closing : Nat
  closingReference : String
  continuesOutstanding : Option Bool := none
  /-- Domestic obligor and a dollar-denominated debt instrument. -/
  domesticDollarDebt : Option Bool := none
  /-- Independent domestic taxable buyer and seller, with no separate nonrecognition route. -/
  independentTaxableParties : Option Bool := none
  buyerUnrelatedToObligor : Option Bool := none
  buyerForOwnAccount : Option Bool := none
  buyerIsFormationCorporation : Option Bool := none
  excludesInterestAndArrears : Option Bool := none
  /-- Accrued and still unincluded market discount through this closing,
  after prior inclusions and principal payments. Zero is an affirmative finding. -/
  remainingMarketDiscount : Option Nat := none
  deriving Repr

/-- A separate domestic cash purchase of a noncorporate interest from an
owner receiving neither actual nor constructive property stock for this sale.
Closing cash and the lot's FMV come from the reconciled consideration ledger. -/
structure CashNoncorporateInterestPurchase where
  seller : Nat
  lot : Nat
  buyer : Nat
  entity : Nat
  closing : Nat
  closingReference : String
  domesticNoncorporateInterest : Bool
  separateCashOnlyNoStock : Bool
  buyerForOwnAccount : Bool
  /-- Whether this parcel is an asset of the formation corporation immediately
  after the property closing. An omitted finding leaves both views open. -/
  retainedByFormation : Option Bool := none
  deriving Repr, BEq

/-- Actual lot tendered to the second issuer. The corresponding lot in
the successor's transferor ledger supplies FMV at tender and the actual
issue date. The first exchange determines basis and the tax holding period. -/
structure SuccessiveStockDelivery where
  owner : Nat
  stockClass : Nat
  sourceContract : Option FounderOriginalContract := none
  lot : Nat
  shares : Nat
  deriving Inhabited, Repr

structure SuccessiveIssue where
  firstIssuer : Nat
  secondIssuer : Nat
  secondDate : Nat
  /-- Evidence the two registers were effective in this order, including
  contemporaneous closings conducted on the same date. -/
  sequenceReference : String
  stockDeliveries : List SuccessiveStockDelivery
  parties : List Transferor
  holdings : List Holding
  investment : InvestmentFacts := {}
  existingAssets : Option (List Position) := none
  postLookThrough : Option (List Position) := none
  reporting : Option ReportingFacts := none
  deriving Inhabited

/-- Two actually separate issuances by the same corporation. The first
closing consists only of the identified contract owner's priced tranche.
All other stock deliveries in the exchange belong to the second closing.
The share ledger contains no intervening dispositions or issuances. -/
structure SeparateContractClosings where
  owner : Nat
  historicalFirst : Bool
  firstDate : Nat
  independentClosingsReference : String
  openingHoldings : Option (List Holding) := none
  firstHoldings : Option (List Holding) := none
  /-- An explicit empty list establishes that no nontransferred assets enter
  the first closing portfolio. Omission leaves that portfolio unknown. -/
  firstExistingAssets : Option (List Position) := none
  /-- First closing investment facts, including any later plan then in
  effect. The outer exchange supplies the later closing's facts. -/
  firstInvestment : Option InvestmentFacts := none
  firstPostLookThrough : Option (List Position) := none
  firstReporting : Option ReportingFacts := none
  /-- One entry per earlier parcel. A present value is its later FMV and null
  records disposal before the later closing. The outer portfolio supplies
  remaining assets, excluding these individually traced parcels. -/
  earlierLotValuesAtSecond : Option (List (Nat × Option Nat)) := none
  deriving Inhabited

structure SuccessiveCarryForward where
  owner : Nat
  lot : Nat
  basis : Nat
  acquired : Nat
  deriving Repr, BEq

structure Exchange where
  /-- Include the evaluated control view and consideration in public postings. -/
  auditSection351 : Option Bool := none
  awardPropertySubscription : Option AwardPropertySubscription := none
  priorShareSurrender : Option ShareSurrender := none
  /-- The surrender was to the formation issuer itself. Actual shares issued
  at the later closing reconcile its earlier capital ledger to the cap table. -/
  surrenderIssuerNewShares : Option (List Holding) := none
  date : Nat  -- YYYYMMDD
  parties : List Transferor
  holdings : List Holding
  /-- Optional legal-title register immediately after issuance, before applying the
  tax ownership rule to issuer awards. Reconciles to the ordinary tax holdings. -/
  recordHoldingsForAwards : Option (List Holding) := none
  /-- Stock shifted from the proportionate issuance to the actual distribution.
  Holdings and each stockValue in the input are the final, actual amounts. -/
  reporting : Option ReportingFacts := none
  inKindRedemption : Option InKindRedemption := none
  stockConduitRedemption : Option StockConduitRedemption := none
  soleOwnerContribution : Option SoleOwnerFacts := none
  soleOwnerFixedSenior : Option FixedSeniorFacts := none
  preferredTransition : Option PreferredTransition := none
  founderTransfers : List FounderShareTransfer := []
  ordinaryGiftHistories : Option (List FounderGiftHistory) := none
  cashUnderwritings : List CashUnderwriting := []
  relatedAcquisition : Option RelatedAcquisition := none
  stockSaleSeries : Option StockSaleSeries304 := none
  /-- A separate cash debt leg. Existing assets are the residual post-closing
  assets: omit the purchased parcel and cash already disbursed for it. -/
  cashDebtPurchase : Option CashDebtPurchase := none
  /-- Existing assets are the residual post-closing assets, excluding the
  separately purchased parcel and any cash already disbursed for it. -/
  cashNoncorporateInterestPurchase : Option CashNoncorporateInterestPurchase := none
  /-- Distinct cash acquisitions with one common formation asset inventory.
  Existing assets exclude all transferred interests itemized here. -/
  cashNoncorporateInterestPurchases : Option (List CashNoncorporateInterestPurchase) := none
  /-- Existing assets valued immediately after transfer (only ordinary §351(e)(1) asset types). -/
  existingAssets : List Position := []
  /-- Post-exchange holdings under the §1.351-1(c)(4) subsidiary look-through. -/
  postLookThrough : Option (List Position) := none
  investment : InvestmentFacts := {}
  integration : Integration := .independent
  /-- For a fully traced successive exchange, holdings is the first issuer's
  legal register before tender and successiveIssue holds the second register. -/
  separateContractClosings : Option SeparateContractClosings := none
  successiveIssue : Option SuccessiveIssue := none
  agreementDate : Option Nat := none
  bindingOldShareSale : Option BindingOldShareSale := none
  bindingNewShareSale : Option BindingNewShareSale := none
  bankruptcyStockForDebt : Bool := false
  /-- Total FMV of shares applied to debtor indebtedness pursuant to the court plan. -/
  bankruptcyStockUsed : Option Nat := none
  courtPayments : Option (List CourtPayment) := none
  courtG : Option CourtGConditions := none
  courtTaxYears : Option (List CourtTaxYear) := none
  /-- Debtors for whom the plan assigns all nonstock consideration and assumed
  liabilities to the property exchanged for retained shares. -/
  courtRetainedConsideration : Option (List Nat) := none
  /-- Actual stock distributed by corporate transferors to their shareholders under §351(c)(1). -/
  distributions : List ShareDistribution := []
  /-- §351(c)(2), only where §355/pertinent §356 qualifications have been established.
  Provide the control table before the qualifying distribution, disposition or issuance. -/
  qualified355ControlTable : Option (List Holding) := none
  /-- For a multi-transferor §351(c)(2) exchange, identify the distributing corporation
  and the control table after §351(c)(1) alone for everyone else's determination. -/
  distributor355 : Option Nat := none
  ordinary355ControlTable : Option (List Holding) := none
  reorganizationPlan : Bool := false
  assetPlan : Option DirectAssetPlan := none
  forwardTriangularMerger : Option ForwardTriangularMerger := none
  reverseTriangularMerger : Option ReverseTriangularMerger := none
  typeBReorganization : Option TypeBReorganization := none
  typeERecapitalization : Option TypeERecapitalization := none
  typeFReorganization : Option TypeFReorganization := none
  triangularTypeCMerger : Option TriangularTypeCMerger := none
  foreignParty : Bool := false
  international : Option InternationalExchange := none
  foreignAssetTransfer : Option SeparateForeignAssetTransfer := none
  /-- The transaction requires special findings, e.g. §351(c)(2), recapture, §267 or §362(e)(1). -/
  unresolved : List String := []

structure BasisLot where
  lot : Nat
  recognized : Nat
  corporateBasis : Nat
  /-- Contribution to shareholder basis. For a multiasset §362(e)(2)(C) election, this
  amount precedes the shareholder-level reduction reported in aggregateStockBasis. -/
  stockBasis : Int
  /-- §1223 dates for the stock portion attributable to this lot and for the corporation. -/
  stockAcquired : Nat
  assetAcquired : Nat
  /-- Ordinary recapture when a financed-lot schedule establishes its amount. -/
  ordinaryRecapture : Option Nat := none
  deriving Repr, BEq, Inhabited

structure QualifiedExchangeGain where
  section351b : Nat
  section357bApplies : Bool
  /-- The assumption treated as money in §351(b)'s gain calculation. -/
  section357bDeemedMoney : Nat
  section357c : Nat
  total : Nat
  deriving Repr, BEq

inductive Section351Route where
  | qualified | controlFailed | noProperty | noQualifyingStock | nominalProperty
  | nonqualifiedPreferredOnly | investmentCompany
  deriving Repr, BEq

structure Section351Control where
  countedOwners : List Nat
  holdings : List Holding
  section351c2 : Bool
  deriving Repr, BEq

def Section351Control.passes (view : Section351Control) : Bool :=
  controls view.countedOwners view.holdings

theorem Section351Control.passes_agrees (owners : List Nat) (holdings : List Holding) (special : Bool) :
    (Section351Control.mk owners holdings special).passes = controls owners holdings := rfl

structure Section351Trace where
  control : Section351Control
  route : Section351Route
  propertyLots : List Nat
  propertyStockValue : Nat
  issuedPropertyClasses : List IssuedClass
  cash : Nat
  otherBoot : Nat
  nonqualifiedPreferred : Nat
  bootPropertyLots : List Nat
  noteFinancedLots : List Nat
  contingentRightLots : List Nat
  debt : Nat
  deductibleDebt : Nat
  liabilityByLot : List (Nat × Nat)
  serviceStockValue : Nat
  excludedIssuerClaimStockValue : Nat
  excludedInterestStockValue : Nat
  issuerSecurity : Option Nat
  issuerSecurityPropertyStockValue : Nat
  deriving Repr, BEq

structure DomesticExcessLot where
  lot : Nat
  section351b : Nat
  stockAcquired : Nat
  assetAcquired : Nat
  deriving Repr, BEq

structure DomesticExcessDetails where
  lots : List DomesticExcessLot
  stockClasses : List (Nat × Nat × Nat)
  bootPropertyBasis : Nat
  corporateBootGain : Option Nat
  corporateBootGainReview : Option FormationReview
  distributedAssetPostings : List DistributedAssetPosting
  installment : List InstallmentPosting := []
  deriving Repr, BEq

/-- Separate actual and former-basis computations on one inbound patent.
The patent and basis bounds assume nonnegative parcel attributions summing
to each corresponding transferor-level §357(c) amount. -/
structure ReturningIPLiabilityAmounts where
  patentLot : Nat
  assumedDebt : Nat
  actualAggregateBasis : Nat
  formerBasisAggregate : Nat
  hypotheticalAggregateGain : Nat
  actualPatentGainUpperBound : Nat
  hypotheticalPatentGainUpperBound : Nat
  domesticPatentBasisLowerBeforeLimits : Nat
  domesticPatentBasisUpperBeforeLimits : Nat
  deriving Repr, BEq

structure PendingQualifiedGain where
  owner : Nat
  /-- None when the established qualification does not fix the gain. -/
  gain : Option QualifiedExchangeGain
  settlementReview : FormationReview
  section351Trace : Option Section351Trace := none
  /-- Present only when the aggregate basis is fixed independently of the open settlement. -/
  aggregateStockBasis : Option Nat := none
  corporateBasisRanges : List LiabilityBasisRange := []
  /-- Known parcel attributions for transferor character, exclusive of corporate basis. -/
  section357cByLot : List (Nat × Nat) := []
  domesticExcess : Option DomesticExcessDetails := none
  /-- Lot ID, FMV and basis verified for ordinary-liability property with zero recognition and no net built-in loss. -/
  ordinaryLiabilityParcels : Option (List (Nat × Nat × Nat)) := none
  corporateBasisConstraints : Option LiabilityBasisConstraints := none
  returningIPLiability : Option ReturningIPLiabilityAmounts := none
  noteCollections : List KnownNoteCollections := []
  deriving Repr, BEq

structure PartialFounderPayment where
  transferIndex : Nat
  payer : Nat
  recipient : Nat
  unallocated : Nat
  payerGainBasis : Option Nat
  payerLossBasis : Option Nat
  knownNotes : List FounderNotePosting
  deriving Repr, BEq

structure FounderTransferPosting extends FounderShareTransfer where
  value : Nat
  payerBasis : Nat
  payerLossBasis : Nat
  payerRealizedGain : Int
  recipientGainBasis : Nat
  recipientLossBasis : Nat
  /-- Realization on the retired claim, independently of the payer's stock disposition. -/
  creditorRealizedGain : Option Int := none
  notePostings : Option (List FounderNotePosting) := none
  grossGift : Nat := 0
  annualGiftExclusion : Option FounderGiftExclusion := none
  recipientServiceIncome : Nat := 0
  recipientInterestIncome : Nat := 0
  repurchasePremium : Nat := 0
  currentlyDeductiblePremium : Option Nat := some 0
  grossDebtCancellation : Nat := 0
  /-- Exclusion under §108 may depend on facts outside the formation. -/
  taxableDebtCancellation : Option Nat := some 0
  deriving Repr, BEq

/-- Economic share portions attributable to a component transfer. Shares are
dimensionless, whereas value and basis use the assessment's monetary units. -/
structure ContractStockBlock where
  stockClass : Nat
  shareNumerator : Nat
  shareDenominator : Nat
  value : Nat
  basis : Nat
  deriving Repr, BEq

private def Transferor.servicePostings (p : Transferor) (date : Nat) : List AwardPosting83 :=
  (p.restrictedServiceAwards.getD []).map (·.post date)

private def Transferor.closingServiceIncome (p : Transferor) : Nat :=
  p.services - (((p.restrictedServiceAwards.getD []).filter (fun a => !a.validElection)).map (·.grantValue)).sum

private def allZeroProperty (p : Transferor) :=
  !p.lots.isEmpty && p.lots.all (fun l => l.value == 0)

private def Transferor.zeroStockExchanges (p : Transferor) : List ZeroStockExchange :=
  (p.zeroValueFacts.getD []).filterMap ZeroValueFact.stockExchange

/-- Shares of the same class are fungible and accounted for in the aggregate.
A single jointly exchanged package may cover several lots with one allotment. -/
private def Transferor.zeroShareAllotments (p : Transferor) : List (Nat × Nat) :=
  p.zeroStockExchanges.flatMap (·.allotments)

private def Transferor.completeZeroShareTrace (p : Transferor) : Bool :=
  let exchanges := p.zeroStockExchanges
  !exchanges.isEmpty && p.lots.all (fun l => l.value != 0 || exchanges.any (·.lots.contains l.id))

private def Transferor.establishedZeroExchange (p : Transferor) : Bool :=
  allZeroProperty p && p.completeZeroShareTrace

private def Transferor.zeroShareClasses (p : Transferor) : List (Nat × Nat) :=
  let rows := p.zeroShareAllotments
  ((rows.map Prod.fst).eraseDups.mergeSort (· ≤ ·)).map fun c =>
    (c, (rows.filterMap fun (k,n) => if k == c then some n else none).sum)

private def Transferor.propertyIssueClasses (p : Transferor) : List IssuedClass :=
  p.issuedClasses ++ (if p.completeZeroShareTrace then
    p.zeroShareClasses.map (fun (c,n) => ⟨c,n,0⟩) else [])

/-- A pooled price can include bona fide common stock with zero value.
The priced preferred stock or unexercised rights remain other property. -/
private def Transferor.pooledZeroCommon (p : Transferor) : Bool :=
  p.stockValue == 0 && (p.nonqualifiedPreferred > 0 || p.issuerPurchaseRights.any (·.value > 0)) &&
  p.pooledZeroValuePrice.isSome && p.completeZeroShareTrace &&
    p.zeroShareClasses.any (fun (_, shares) => shares > 0)

private def zeroExchangeEvidence := review .missing "zeroExchangeEvidence" "§351(a)"
  "establish what consideration was exchanged for each untraced zero-FMV parcel"

private def validateLotDebt (t : Transferor) : Except FormationReview Unit := do
  if !t.debtAllocation.isEmpty then
    let ids := t.debtAllocation.map Prod.fst
    if !ids.Nodup || ids.length != t.lots.length || !t.lots.all (fun l => ids.contains l.id) ||
      (t.debtAllocation.map Prod.snd).sum != t.debt then throw (review .invalid "liabilityAllocation" "§351(h)(1), §357" "liability allocations must reconcile by asset")

private def worthlessLotIssue :=
  review .gap "worthlessLot" "§351(a), §§358,362"
    "coordinate zero-value exchanges and basis across outstanding price obligations or connected qualifying exchanges"

private def zeroContractStockAllocation :=
  review .missing "zeroContractStockAllocation" "§351(a), §§358, 362"
    "identify the whole common shares issued for each separately priced historical or current contract, including each zero-FMV package"

private def validateZeroShareTrace (p : Transferor) (table : List Holding)
    (domesticStockExchange := false) (ordinaryPooledExchange := false)
    (separateContractPrice := false) :
    Except FormationReview Unit := do
  let exchanges := p.zeroStockExchanges
  let positiveLots := (p.lots.filter (fun l => l.value > 0)).map (·.id)
  if let some price := p.pooledZeroValuePrice then
    if exchanges.isEmpty || price.closingReference.trimAscii.isEmpty || positiveLots.isEmpty ||
        !price.positiveLots.Nodup || price.positiveLots.length != positiveLots.length ||
        !positiveLots.all price.positiveLots.contains then
      throw (review .invalid "pooledZeroValuePrice" "§351(b), Rev. Rul. 68-55"
        "identify the closing agreement and each valued parcel covered by its undivided price")
  if exchanges.isEmpty then return ()
  let invalid := review .invalid "zeroValueStockTrace" "§351(a), §368(c)"
    "reconcile disjoint stock allotments, parcel consideration and the holder's class register"
  let lots := exchanges.flatMap (·.lots)
  let conveyed := (p.zeroValueFacts.getD []).filterMap fun f =>
    if f.title == .conveyed || f.stockExchange.isSome then some f.lot else none
  let held := fun c => ((table.filter fun h => h.owner == p.id && h.stockClass == c).map (·.shares)).sum
  let classes := p.zeroShareClasses
  let issuedIds := p.issuedClasses.map (·.stockClass)
  if !lots.Nodup || !lots.all conveyed.contains ||
      !lots.all (fun id => p.lots.any (fun l => l.id == id && l.value == 0)) ||
      exchanges.any (fun e => !e.lots.contains e.anchor || e.allotments.isEmpty ||
        !(e.allotments.map Prod.fst).Nodup || e.allotments.any (fun (_,n) => n == 0)) ||
      classes.any (fun (c,n) => n > held c || issuedIds.contains c) ||
      !issuedIds.Nodup || (p.issuedClasses.map (·.value)).sum != p.stockValue ||
      p.issuedClasses.any (fun c => c.value == 0 || c.shares == 0 || c.shares > held c.stockClass) ||
      p.nominalForQualification || p.services+p.nonsecurityClaim+p.accruedInterest > 0 ||
      !p.preferredIssues.isEmpty || p.issuerDebtFacts.isSome || p.purchaseNote.isSome ||
      !(p.earnouts.getD []).isEmpty then throw invalid
  let consideration := p.stockValue+p.cash+p.otherBoot+p.nonqualifiedPreferred+p.debt+p.deductibleDebt
  if consideration != (p.lots.map (·.value)).sum then throw invalid
  if !allZeroProperty p then
    if !p.completeZeroShareTrace then throw zeroExchangeEvidence
    -- Rev. Rul. 68-55 allocates each pooled category by relative FMV.
    -- A single valued parcel already identifies the entire noncash price.
    let deductibleTerms := p.deductibleDebt > 0 &&
      p.expenseSchedule.all (fun e => e.obligations.all (fun o =>
        o.sellerPrice == .closing && o.expresslyAssumed && o.previouslyDeducted == 0 && o.price == o.expense))
    let singleInvestmentRegime := p.investmentContractLots.all fun ids =>
      ids.length == p.lots.length && p.lots.all (fun lot => ids.contains lot.id)
    let ordinaryContext := ordinaryPooledExchange && (p.expenseSchedule.isNone || deductibleTerms) &&
      singleInvestmentRegime && p.investmentContractPrice.isNone &&
      p.operatingPurchaseDebt.isNone && p.propertyBarters.isNone
    let ordinaryTerms := ordinaryContext && (p.stockValue > 0 || p.pooledZeroCommon)
    let unpricedZeroCommon := ordinaryContext && p.stockValue == 0 && p.pooledZeroValuePrice.isNone &&
      (p.nonqualifiedPreferred > 0 || p.issuerPurchaseRights.any (·.value > 0))
    let pooled := ordinaryTerms && p.pooledZeroValuePrice.isSome
    let singleNoncash := ordinaryTerms && positiveLots.length == 1 && p.cash == 0 &&
      p.debtAllocation.isEmpty
    if (p.deductibleDebt == 0 || deductibleTerms) && (unpricedZeroCommon ||
        (ordinaryTerms && !pooled && (p.debt > 0 || p.deductibleDebt > 0 ||
          (p.otherBoot+p.nonqualifiedPreferred > 0 && !singleNoncash)))) then
      throw (review .missing "missingPooledZeroValuePrice" "§351(b), Rev. Rul. 68-55"
        "establish whether the valued parcels share one undivided closing price or were separately priced")
    -- The documented rights are boot on the valued property. A rights-only
    -- price paired with worthless common still requires its own status test.
    if !separateContractPrice && (!domesticStockExchange ||
        (p.issuerPurchaseRights.any (·.value > 0) && p.stockValue == 0 && !pooled) ||
        (p.nonqualifiedPreferred > 0 && !(pooled || (singleNoncash && p.debt+p.deductibleDebt == 0))) ||
        (p.deductibleDebt > 0 && !(pooled && deductibleTerms)) ||
        (p.debt > 0 && !pooled) ||
        (p.otherBoot > 0 && !(pooled || singleNoncash))) then
      throw worthlessLotIssue
    if pooled then validateLotDebt p
    if p.debt > 0 then
      let total := (p.lots.map (·.value)).sum
      if p.lots.any (fun l =>
          (p.debtAllocation.lookup l.id).getD 0 * total > l.value * (total-p.cash-p.otherBoot-p.nonqualifiedPreferred)) then
        throw (review .invalid "pooledZeroValueDebt" "§351(b), §357"
          "reconcile allocated debt to each valued parcel after its ratable boot")
    if p.cash > 0 && !pooled && !separateContractPrice then
      throw (review .missing "zeroIssueCashTerms" "§351(a)–(b), §1001"
        "identify the independently purchased positive-FMV parcels or establish the combined boot treatment")

/-- Mathematical bounds when basis is known in aggregate and all class FMVs
are zero. A specific tax allocation still requires an independent legal basis. -/
structure ZeroValueClassBasisBounds where
  requiredSum : Nat
  minimumBasisPerClass : Nat
  maximumBasisPerClass : Nat
  zeroValueClasses : List IssuedClass
  deriving Repr, BEq

def zeroValueClassBasisBounds (aggregate : Nat) (classes : List (Nat × Nat)) :
    ZeroValueClassBasisBounds :=
  ⟨aggregate,0,aggregate,classes.map fun (cls,shares) => ⟨cls,shares,0⟩⟩

structure Settlement where
  owner : Nat
  lots : List BasisLot
  serviceIncome : Nat
  claimConsideration : Nat
  interestConsideration : Nat
  /-- §358(a)(2): fair-value basis of noncash boot, including nonqualified preferred. -/
  bootPropertyBasis : Nat
  corporateBootGain : Option Nat
  aggregateStockBasis : Nat
  /-- (class, shares, aggregate gain basis), after any separately posted founder transfers. -/
  stockClasses : List (Nat × Nat × Nat)
  reduction358h : Nat := 0
  /-- §61 income for services to another founder. The shares' basis is already included in
  aggregateStockBasis. serviceIncome above covers compensation shares paid by the issuer. -/
  founderCompensationIncome : Nat := 0
  outgoingFounderTransfers : List FounderTransferPosting := []
  hasDualBasisShares : Bool := false
  originalPropertyClasses : List (Nat × Nat × Nat) := []
  issuerDebt : Option IssuerDebtPosting := none
  installment : List InstallmentPosting := []
  internationalLots : List InternationalPosting := []
  distributedAssetPostings : List DistributedAssetPosting := []
  lossDuplicationLots : List Nat := []
  contractStockBlocks : List ContractStockBlock := []
  serviceAwards : List AwardPosting83 := []
  founderServices : List FounderServicePosting := []
  exchangeGain : Option QualifiedExchangeGain := none
  section351Trace : Option Section351Trace := none
  /-- The aggregate basis is known even when zero FMVs leave its allocation by class open. -/
  zeroValueClassBasisReview : Option FormationReview := none
  zeroValueClassBasisBounds : Option ZeroValueClassBasisBounds := none
  corporateBootGainReview : Option FormationReview := none
  deriving Repr, BEq

structure CashSaleLoss where
  lot : Nat
  realized : Int
  corporateBasis : Option Nat
  deductibleLoss : Option Nat
  lossReview : Option FormationReview
  deriving Repr, BEq

structure TaxableAssetLossReview where
  lot : Nat
  realized : Int
  corporateBasis : Nat
  lossReview : FormationReview
  deriving Repr, BEq

structure TaxableSettlement where
  owner : Nat
  /-- Lot id, gain/loss, transferee's §1012 cost basis in that lot. -/
  assetResults : List (Nat × Int × Nat)
  stockCost : Nat
  serviceIncome : Nat
  bootPropertyBasis : Option Nat
  /-- §1001 corporate realization on distributed boot; loss deductibility is separate. -/
  corporateBootRealized : Option Int := some 0
  finalPropertyStockClasses : List (Nat × Nat × Nat) := []
  founderCompensationIncome : Nat := 0
  outgoingFounderTransfers : List FounderTransferPosting := []
  originalPropertyClasses : List (Nat × Nat × Nat) := []
  issuerDebt : Option IssuerDebtPosting := none
  expensePostings : Option (List AssumedExpensePosting) := none
  expenseAssets : Option (List ExpenseAssetPosting) := none
  expenseReview : Option FormationReview := none
  installment : List InstallmentPosting := []
  internationalSales : List InternationalSalePosting := []
  contingentSales : List EarnoutPosting := []
  conditionalNoteReviews : List (Nat × FormationReview) := []
  distributedAssetPostings : List DistributedAssetPosting := []
  cashSaleLosses : List CashSaleLoss := []
  contractStockBlocks : List ContractStockBlock := []
  serviceAwards : List AwardPosting83 := []
  founderServices : List FounderServicePosting := []
  /-- Closing realized gain or loss for financed domestic lots with fixed basis
  and no open expense treatment. Collection-year recognition is separate. -/
  preInstallmentRealized : List (Nat × Int) := []
  contingentSaleReviews : List (Nat × FormationReview) := []
  section351Trace : Option Section351Trace := none
  targetPurchaseAmounts : Option (List TargetPurchaseAmount304) := none
  relatedContingentClosings : List RelatedContingentClosing := []
  relatedContingentCashComponents : List RelatedContingentCashComponent := []
  assetLossReviews : List TaxableAssetLossReview := []
  corporateBootRealizedReview : Option FormationReview := none
  relatedSaleYearCash : List RelatedSaleYearCash := []
  relatedContingentCollectionYears : List RelatedContingentCollectionYear := []
  closedContingentLosses : List ClosedContingentLossPosting := []
  deriving Repr, BEq

inductive StockSellerResult where
  | redemption (posting : RelatedPosting)
  | ordinarySale (posting : TaxableSettlement)
  | pending (issue : FormationReview)
  deriving Repr, BEq

inductive PurchasedCouponRecordNeed where
  | obligationAndSettlement
  | federalClaimCharacter
  | couponShareRegister
  | nonNominality
  | earlierInterestInclusions
  | claimBasisAndPaymentTreatment
  | retirementMarketDiscountEvidence
  | marketDiscountStockTreatment
  | claimLossAllowance
  deriving Repr, BEq

/-- Group control under the ordinary closing view.  These endpoints make
no federal characterization of a purchased right or determination of holder basis. -/
structure PurchasedCouponControlBounds where
  fixedOwners : List Nat
  possibleOwners : List Nat
  passesWithoutPossible : Bool
  passesWithPossible : Bool
  deriving Repr, BEq

structure TaxablePurchasedClaimPosting where
  obligation : Nat
  asOf : Nat
  stockFMV : Nat
  claimAdjustedBasis : Nat
  remainingBondAdjustedBasis : Nat
  realizedGain : Int
  recognizedGain : Option Int
  characterReview : Option FormationReview
  deriving Repr, BEq

structure PurchasedClaimSettlementPosting where
  obligation : Nat
  qualifies351 : Bool
  stockFMV : Nat
  newStockBasis : Nat
  stockAcquired : Nat
  remainingBondAdjustedBasis : Nat
  realizedGain : Int
  recognizedGain : Int
  marketDiscountOrdinary : Nat
  unrecognizedMarketDiscount : Nat
  deferredMarketDiscountToStock : Option Nat
  residualGain : Int
  residualCapitalAsset : Bool
  issuerGrossCancellation : Nat
  issuerTaxableCancellation : Nat
  deriving Repr, BEq

structure PendingPurchasedClaim where
  owner : Nat
  instrument : Nat
  purchasedArrears : Nat
  excludedInterestStock : Nat
  currentInterest : Option Nat
  finding : Option AcquiredClaimFinding := none
  recordsNeeded : List PurchasedCouponRecordNeed := []
  taxableDisposition : Option TaxablePurchasedClaimPosting := none
  purchasedArrearsRetirement : Option PurchasedArrearsRetirementPosting := none
  claimSettlement : Option PurchasedClaimSettlementPosting := none
  deriving Repr, BEq

/-- Established bounds on a stock-only surrender, excluding separately paid interest. -/
structure BondSurrenderBounds where
  treatment : BondTreatment
  recognizedLower : Nat
  recognizedUpper : Nat
  stockBasisLower : Nat
  stockBasisUpper : Nat
  deriving Repr, BEq

private def surrenderBounds (s : DatedIssuerSecurity) (qualifies : Bool) : Option BondSurrenderBounds := do
  let .surrendered price _ recap := s.principal | none
  if s.purchasedArrears > 0 || price < s.openingBasis then none else
    let gain := price - s.openingBasis
    if recap then some ⟨.section354,0,0,s.openingBasis,s.openingBasis⟩
    else if qualifies then some ⟨.section351,0,gain,s.openingBasis,price⟩
    else some ⟨.taxable,gain,gain,price,price⟩

structure PendingMarketDiscount where
  owner : Nat
  instrument : Nat
  principalStock : Nat
  realizedOnProperty : Option Int
  issuerGrossCancellation : Nat
  excludedInterestStock : Nat
  currentInterest : Option Nat
  surrender : Option BondSurrenderBounds := none
  /-- Combined realization stays fixed when the earlier basis recovery
  changes the later principal basis by the same amount. -/
  combinedCreditorRealized : Option Int := none
  deriving Repr, BEq

structure StocklessOperatingTransfer where
  owner : Nat
  lots : List Nat
  debt : Nat
  deriving Repr, BEq

structure StocklessReferralOwner where
  owner : Nat
  lots : List Nat
  deriving Repr, BEq

structure CashDebtPurchasePosting where
  buyer : Nat
  obligor : Nat
  closing : Nat
  recognizedGain : Nat
  buyerBasis : Nat
  marketDiscountOrdinary : Option Nat
  marketDiscountReview : Option FormationReview
  deriving Repr, BEq

structure FounderGiftBasisTrace where
  payer : Nat
  recipient : Nat
  stockClass : Nat
  shares : Nat
  grossGift : Nat
  gainBasis : Option MoneyBounds
  lossBasis : Option MoneyBounds
  deriving Repr, BEq

/-- A gift draw consumes actual whole shares from the two original blocks.
The quantities drawn from the named original blocks and any earlier
unpriced shares must sum to this documented draw. -/
structure FounderGiftDraw where
  transferIndex : Nat
  recipient : Nat
  shares : Nat
  value : Nat
  /-- Null when another unpriced acquisition of unknown relative date
  could have consumed part of the documented earlier inventory first. -/
  earlierUnpricedDraw : Option Nat := none
  giftTaxBasisIncrease : Nat := 0
  historicalShareBounds : Option MoneyBounds := none
  recipientGainBasis : Option Nat := none
  recipientLossBasis : Option Nat := none
  deriving Repr, BEq

/-- A later gift from a documented prior receipt. These shares consume
the immediate receipt's balance once and do not consume original shares
again. Their gain and loss bases depend on that receipt's lot identities. -/
structure FounderOnwardGift where
  transferIndex : Nat
  sourceTransfer : Nat
  payer : Nat
  recipient : Nat
  shares : Nat
  grossGift : Nat
  deriving Repr, BEq

structure FounderGiftPool where
  payer : Nat
  stockClass : Nat
  historicalShares : Nat
  historicalBasis : Nat
  currentShares : Nat
  currentBasis : Nat
  consolidatedShares : Nat
  consolidatedBasis : Nat
  /-- Earlier same-class shares in the opening register with unproved costs.
  The current draw is the remainder after subtracting the historical,
  consolidated, and earlier draws. -/
  earlierUnpricedShares : Nat
  otherUnpricedShares : Nat
  /-- Sum of historical draws. Keeping these bounds as one shared
  constraint prevents each donee's most favorable basis from being combined
  into an impossible result. -/
  historicalDraw : MoneyBounds
  draws : List FounderGiftDraw
  onwardGifts : List FounderOnwardGift := []
  deriving Repr, BEq

/-- Solve the per-gift §1015(d) cost ceiling for two homogeneous source
lots. The property quantity is integral, so the lower bound rounds up. -/
private def historicalGiftBounds (historicalShares historicalBasis currentShares currentBasis
    shares gross adjustment : Nat) : Option MoneyBounds := do
  if adjustment > gross then none else
    let limit := (gross-adjustment)*historicalShares*currentShares
    let historicalCost := historicalBasis*currentShares
    let currentCost := currentBasis*historicalShares
    let allCurrent := shares*currentCost
    if historicalCost < currentCost then do
      let rate := currentCost-historicalCost
      let least := (allCurrent-limit+rate-1)/rate
      if least > shares then none else some ⟨least,shares⟩
    else if allCurrent > limit then none
    else if historicalCost == currentCost then some ⟨0,shares⟩
    else some ⟨0,min shares ((limit-allCurrent)/(historicalCost-currentCost))⟩

/-- Having enough shares in both original lots is equivalent to the common
bounds on the historical draw. The callers separately enforce each gift's
actual share count; its current shares are exactly the complement. -/
theorem founderGiftPoolConservation (historical current total draw : Nat)
    (h : draw ≤ total) :
    (draw ≤ historical ∧ total-draw ≤ current) ↔
      total-current ≤ draw ∧ draw ≤ min total historical := by omega

inductive FormationResult where
  | separateContractClosings (first second : FormationResult)
  | successiveIssue (carried : List SuccessiveCarryForward) (qualificationReview : Option FormationReview)
      (firstIssue secondIssue : FormationResult)
  | awardAndPropertyIssue (awardIndex owner : Nat) (subscription : AwardPropertySubscription)
      (originalFormation propertyExchange : FormationResult)
  | pendingFounderGift (gift : FounderGiftBasisTrace) (issue : FormationReview)
      (issuance : FormationResult)
  | pendingFounderGiftPools (pools : List FounderGiftPool) (issue : FormationReview)
      (issuance : FormationResult)
  | pendingIndependentAward (awardIndex payer employee asset : Nat) (issue : FormationReview)
      (knownCompensation : Option KnownAwardPriceCompensation)
      (originalFormation : FormationResult)
  | shareSurrender (issuer issue : Nat) (rows : List SurrenderPosting) (companion : FormationResult)
  | abandonedProperty (losses : List AbandonmentPosting) (companion : FormationResult)
  | operatingAssetPurchase (sales : List TaxableSettlement) (companion : FormationResult)
  | stocklessOperatingTransfer (transfers : List StocklessOperatingTransfer) (issue : FormationReview)
      (companion : FormationResult)
  | stocklessReferral (owners : List StocklessReferralOwner) (finding : FormationReview)
      (determined ifCashSaleOutside ifCashSaleHeld : Option FormationResult)
  | propertyBarters (sales : List BarterPosting) (untraced : List (Nat × FormationReview)) (companion : Option FormationResult)
  | pendingPurchasedArrears (owner instrument purchased excluded : Nat) (currentInterest : Option Nat)
      (issue : FormationReview) (companion ifHolderCounts : Option FormationResult)
      (recordsNeeded : List PurchasedCouponRecordNeed)
      (companionReview : Option FormationReview) (controlBounds : Option PurchasedCouponControlBounds)
  | stockConduitRedemption (facts : StockConduitRedemption)
      (separateFormation directCompanion : Option FormationResult)
      (distribution : Option (ConduitDistributionPosting ⊕ FormationReview)) (directTaxReview : Option FormationReview)
  | inKindRedemption (character : RedemptionCharacter) (shareholderExchange separateSteps : Option RedemptionOutcome)
      (formalIssuance directCompanion : Option FormationResult) (directReview separateReview : Option FormationReview)
      (directObligation : Option DirectPurchaseObligationPosting)
  | foreignBranchTransfer (formationBeforeBranchAdjustments : FormationResult) (branches : List BranchPosting)
  | pendingOutboundBasis (owners : List PendingOutboundBasis) (qualified : List Settlement)
      (taxable : List TaxableSettlement)
  | stockSaleSeries (sellers : List (Nat × StockSellerResult))
  /-- Other transferors' results with none and all of the disputed owners admitted.
  The second result is omitted when both control scenarios give the same assessment. -/
  | pendingZeroControlViews (owners eligible fixed : List Nat) (distributor : Nat) (issue : FormationReview)
      (cases : List (Bool × Bool × List Nat × FormationResult))
  | pendingZeroOwners (owners : List Nat) (issue : FormationReview)
      (without : FormationResult) (withAll : Option FormationResult)
  | directReorganization (posting : MergerPosting) (companion : Option FormationResult)
  | taxableAcquisitiveLiquidation (posting : FailedAcquisitivePosting)
  | pendingCourtGControlGroup (target : Nat) (issue : FormationReview)
      (cashSales : List TaxableSettlement) (withoutTarget withTarget : FormationResult)
  | forwardTriangular (target survivor parent : Nat) (lots : List Nat)
      (mergerIssue : Option FormationReview) (companion : FormationResult)
      (parentBasisAfter : Option Nat := none)
  | reverseTriangular (target mergedSubsidiary parent : Nat) (lots : List Nat)
      (mergerIssue : Option FormationReview) (companion : FormationResult)
      (parentBasisAfter : Option Nat := none)
  | typeBReorganization (target acquirer : Nat) (posting : Option TypeBPosting)
      (reorgIssue : Option FormationReview) (companion : Option FormationResult)
  | typeERecapitalization (issuer : Nat) (posting : Option TypeEPosting)
      (reorgIssue : Option FormationReview) (companion : Option FormationResult)
  | typeFReorganization (target acquirer : Nat) (posting : Option TypeFPosting)
      (reorgIssue : Option FormationReview) (companion : Option FormationResult)
  | triangularTypeC (target acquiringSubsidiary parent : Nat)
      (posting : Option TriangularTypeCPosting)
      (reorgIssue : Option FormationReview) (companion : Option FormationResult)
  | separateForeignAsset (owner recipient lot : Nat)
      (withoutCandidate : FormationResult) (withCandidate : Option FormationResult)
  | pendingOrdinary355Control (distributor : Nat) (ordinaryOwners : List Nat) (issue : FormationReview)
      (distributorPosting : FormationResult) (ifOrdinaryFails ifOrdinaryPasses : Option FormationResult)
  | pendingNoteSources (formation : FormationResult) (payments : List PartialFounderPayment)
  | pendingDebtAllocation (formation : FormationResult) (unassigned : List PartialFounderPayment) (issue : FormationReview)
  | courtAttributeReductions (plan : FormationResult) (years : List CourtAttributePosting) (pending : List (Nat × FormationReview))
  | courtPlan (typeG : Option Bool) (payments : List CourtPaymentPosting) (remainder : FormationResult)
  | fixedSeniorAddition (exchange : Settlement) (classes : FixedSeniorPosting)
  | soleOwnerAddition (exchange : Settlement) (blocks : Option (List ContinuingStockBlock))
  | qualified (postings : List Settlement)
  | qualifiedGainPending (pending : List PendingQualifiedGain) (companion : FormationResult)
  | noncorporatePoolAlternatives (values : NoncorporatePoolAlternatives)
      (withoutPartial interimPartial : FormationResult)
  | contingentRightValueRange (owner lot lower upper : Nat)
      (atLower atUpper : FormationResult)
  | relatedRedemption (posting : RelatedPosting)
  | bindingOldShareDisposition (sale : BindingOldShareDisposition) (saleReview : Option FormationReview)
  | stockPurchaseWithFormation (purchase formation : FormationResult)
  | cashDebtInstrumentPurchase (seller lot obligor : Nat) (sale : Option CashDebtPurchasePosting)
      (purchaseReview portfolioReview : Option FormationReview) (companion : FormationResult)
      (ifDebtExcluded : Option FormationResult)
  | cashNoncorporateInterestPurchase (evidence : CashNoncorporateInterestPurchase)
      (sellerReview : FormationReview) (portfolioReview : Option FormationReview)
      (companion : FormationResult) (ifInterestExcluded : Option FormationResult)
  | cashSalesPendingFormation (sales : List TaxableSettlement) (issue : FormationReview)
  | undeterminedLeg (issue : FormationReview)
  | pendingRedemptionBasis (before : List Settlement) (owner remainingLower remainingUpper : Nat) (issue : FormationReview)
      (taxableCompanions : List TaxableSettlement := [])
  | pendingPurchaseDateControl (owner lot cash date : Nat) (recorded connected : AcquisitionRoute)
      (exchangeTreatment : Option Bool) (sellerRealizedGain : Option Int)
      (commonDividend : Option DividendProjection304) (issue : FormationReview)
  | pendingJointNotePrice (bounds : JointNotePriceBounds) (issue : FormationReview)
  | pendingJointNoteCompanionCost (owner fee : Nat) (beforeCost : FormationResult)
      (invariantGain : Option QualifiedExchangeGain) (assetBasis : List LiabilityBasisRange)
      (issue : FormationReview)
  | pendingJointRedemption (owner : Nat) (operatingResults : List (Nat × Int × Nat))
      (issue : FormationReview)
  | principalUnderwriting (issuance : FormationResult) (resales : List PrincipalResalePosting)
  | mixed (qualifiedPostings : List Settlement) (taxablePostings : List TaxableSettlement)
  | pendingFounderFormation (qualified : List Settlement) (taxable : List TaxableSettlement) (knownTransfers : List FounderTransferPosting)
  | qualifiedPending (issuance : List Settlement) (knownTransfers : List FounderTransferPosting)
  | taxable (authority : String) (postings : List TaxableSettlement)
  | otherTreatment (authority : String) -- send to taxable exchange or specified special regime
  | pendingPurchasedClaims (claims : List PendingPurchasedClaim) (issue : Option FormationReview)
      (baseControl : Option Section351Control) (minimum maximum : Option FormationResult)
      (companionReview : Option FormationReview) (controlBounds : Option PurchasedCouponControlBounds)
  | pendingMarketDiscount (bonds : List PendingMarketDiscount) (issue : FormationReview)
      (companion : Option FormationResult)
  deriving Repr, BEq

theorem bootGain_le (v b k : Nat) : bootGain v b k ≤ k := Nat.min_le_right _ _

private abbrev allocate := allocateAmount

private def Transferor.datedSecurity (p : Transferor) := p.issuerDebtFacts.bind (·.datedSecurity)

private def Transferor.continuingCouponPayments (p : Transferor) :=
  p.issuerDebtFacts.bind (·.continuingCouponPayments)

private def Transferor.couponSecurities (p : Transferor) : List DatedIssuerSecurity :=
  p.datedSecurity.toList ++ (p.continuingCouponPayments.getD []).map (·.security)

/-- The purchased-coupon assignment and proof that the principal remains
outstanding identify the obligation being satisfied. They do not decide
whether that obligation was separately evidenced by a security under §351(d)(2). -/
private def purchasedArrearsIssue := review .gap "purchasedArrearsBasis" "§351(d)(2)–(3), Reg. §1.61-7(c)"
  "determine whether the standalone purchased claim paid in shares while bond principal survives is indebtedness evidenced by a qualifying security under §351(d)(2), and how the holder recovers its basis and takes basis in the shares"

private def issuerInterestInclusion := review .invalid "issuerInterestInclusion" "§351(d)(3), §61"
  "previously included interest exceeds the interest paid"

private def marketDiscountIssue := review .gap "marketDiscountBond" "§§1276, 1278, 358"
  "determine market-discount recognition and basis for a combination of purchased arrears, continuing principal payments or other consideration"

private def marketDiscountEvidence := review .missing "marketDiscountEvidence" "§§1276, 1278, 358"
  "supply the documented market-discount status and accrual and prior inclusions through the surrender date"

private def DatedIssuerSecurity.marketDiscountInteraction (s : DatedIssuerSecurity) : Bool :=
  match s.principal, s.marketDiscount with
  | _, some (.excluded _) | _, none => false
  | .outstanding, some _ => false
  | .surrendered .., some (.marketDiscount ..) =>
    s.purchasedArrears > s.openingBasis && !s.integratedArrearsSurrender &&
      s.purchasedArrearsRetirement.isNone

private def DatedIssuerSecurity.needsMarketDiscountReview (s : DatedIssuerSecurity) : Bool :=
  match s.principal, s.marketDiscount with
  | _, some (.excluded _) => false
  | .outstanding, _ => false
  | .surrendered .., none => s.hasEarlierArrearsRetirement || s.propertyStock > s.openingBasis
  | .surrendered .., some _ => s.marketDiscountInteraction || s.unincludedMarketDiscount.isNone

/-- A single known parcel bears the ordinary counted liability independently
of the outstanding coupon claim. The debt cannot change qualification or
give rise to section 357(c) gain in this branch. -/
private def ordinaryCouponParcelDebt (p : Transferor) : Bool :=
  if p.debt == 0 then true
  else match p.lots with
    | [l] => !p.avoidance && p.deductibleDebt == 0 && p.expenseSchedule.isNone &&
        p.debt ≤ l.basis && l.basis ≤ l.value &&
        (p.debtAllocation.isEmpty || p.debtAllocation == [(l.id,p.debt)])
    | _ => false

/-- Ordinary property consideration stated independently from the principal
and coupon amounts given in the security schedule. -/
private def statedOrdinaryIssuerPropertyPrice (p : Transferor) : Bool :=
  !p.lots.isEmpty && p.lots.all (fun l => match l.exposure with
    | .operating _ => l.value > 0
    | _ => false) &&
  p.stockValue > 0 && p.stockValue + p.cash + p.debt == (p.lots.map (·.value)).sum &&
  p.otherBoot+p.services+p.deductibleDebt+p.nonqualifiedPreferred == 0 && ordinaryCouponParcelDebt p &&
  p.preferredIssues.isEmpty && p.issuerPurchaseRights.isNone && p.purchaseNote.isNone &&
  p.earnouts.isNone && (p.cash == 0 || p.expenseSchedule.isNone)

private def separatelyPricedIssuerProperty (p : Transferor) : Bool :=
  statedOrdinaryIssuerPropertyPrice p &&
    !p.issuedClasses.isEmpty && p.stockValue == (p.issuedClasses.map (·.value)).sum

private def validateSecurity (x : Exchange) (p : Transferor) (s : DatedIssuerSecurity) : Except FormationReview Unit := do
  let f := p.issuerDebtFacts.getD {}
  validateLotDebt p
  if !calendarDate s.purchasedOn || !calendarDate s.holdingPeriodStart ||
      s.holdingPeriodStart != firstBondHoldingDay s.purchasedOn || x.date < s.purchasedOn ||
      s.accruals.any (fun a => !calendarDate a.accruedOn || a.accruedOn > x.date || a.amount == 0) ||
      (s.accruals.map (·.amount)).sum != p.accruedInterest ||
      x.parties.any (fun t => t.couponSecurities.any (·.issuer != s.issuer) || t.lots.any (fun l =>
        l.exposure.identity == .instrument .debt s.issuer s.instrument .investment)) ||
      p.nonsecurityClaim > 0 || f.adjustedIssuePrice.isSome || f.creditorBasis.isSome ||
      (s.principalStock + p.accruedInterest == 0) then
    throw (review .invalid "securityCouponTrace" "§351(d)(2)–(3), Reg. §1.61-7(c)"
      "reconcile the purchased bond, dated interest earned or acquired in arrears, separately paid shares and principal")
  if let some evidence := s.arrearsEvidence then
    let matchesPrincipal := match evidence.treatment, s.principal with
      | .integratedSurrender, .surrendered .. |
        .taxableRetirementBeforeSurrender _, .surrendered .. |
        .taxableContinuingRetirement _, .outstanding => true
      | _, _ => false
    if evidence.instrument != s.instrument || evidence.asOf != x.date || s.purchasedArrears == 0 ||
        evidence.settlementReference.trimAscii.isEmpty || evidence.federalTreatmentReference.trimAscii.isEmpty ||
        !matchesPrincipal || (f.acquiredClaimFindings.getD []).any (·.bond == s.instrument) ||
        (f.purchasedClaimTaxableAllocations.getD []).any (·.bond == s.instrument) then
      throw (review .invalid "bondArrearsEvidence" "§§1271, 1276, Reg. §1.61-7(c)"
        "match the documented flat-bond settlement and federal treatment to the instrument, affected principal and closing")
  if s.marketDiscount.any (fun discount => match discount with
      | .excluded ref => ref.trimAscii.isEmpty
      | .marketDiscount ref asOf accrued included =>
        ref.trimAscii.isEmpty || asOf != x.date || accrued.any (fun a => included.any (· > a))) then
    throw (review .invalid "marketDiscountSchedule" "§§1276, 1278"
      "identify the market-discount scope or reconcile accrued and already included discount to the disposition date")
  -- The coupon and principal share payments are recorded on the bond
  -- itself. A separate, fully priced ordinary stock issue cannot absorb
  -- either payment or any of the bond's opening basis.
  let separateOrdinaryStock := x.relatedAcquisition.isNone && separatelyPricedIssuerProperty p
  if s.marketDiscount.any (fun discount => match discount with | .excluded _ => false | _ => true) &&
      !separateOrdinaryStock &&
      (!p.lots.isEmpty || p.stockValue+p.cash+p.otherBoot+p.services+p.debt+p.deductibleDebt+p.nonqualifiedPreferred > 0 ||
       !p.issuedClasses.isEmpty || !p.preferredIssues.isEmpty || p.issuerPurchaseRights.isSome ||
       p.purchaseNote.isSome || p.earnouts.isSome) then throw marketDiscountIssue
  -- assessDirect separates a traced cash purchase before classifying the
  -- companion exchange, including independent bond payments to the seller.
  let separateSale := x.relatedAcquisition.bind fun a => do
    let seller ← x.parties.find? (·.id == a.owner)
    let stock ← seller.lots.find? (·.id == a.lot)
    if a.acquirer == s.issuer && a.debts.isEmpty && !(a.ratableCashExchange.getD false) &&
        (a.separateCashPrice == some stock.value || (seller.lots.length == 1 && seller.cash == stock.value &&
          seller.stockValue + seller.otherBoot + seller.nonqualifiedPreferred + seller.debt + seller.deductibleDebt == 0)) then
      some (a.owner,a.lot,stock.value) else none
  let sameSale := separateSale.filter (·.1 == p.id)
  let remaining := p.lots.filter (fun l => !sameSale.any (·.2.1 == l.id))
  let otherCash := p.cash - sameSale.elim 0 (·.2.2)
  -- Even without the share register required for the companion control
  -- test, the dated cash-equivalent coupon and prior inclusion amounts
  -- can be returned by assessPurchasedArrears. No property shares are
  -- counted from this carve-out.
  let datedArrearsOnly := x.relatedAcquisition.isNone && s.unresolvedPurchasedClaim &&
    !x.foreignParty && x.international.isNone && x.integration == .independent &&
    statedOrdinaryIssuerPropertyPrice p
  -- Post-purchase accrued interest on a continuing bond is statutorily
  -- excluded non-property under §351(d)(3), so it never shares Rev. Rul. 68-55
  -- boot allocation or §357(c) aggregate basis with the holder's separate
  -- domestic property exchange.
  let pureContinuingCoupon := x.relatedAcquisition.isNone &&
    s.principal == .outstanding && s.purchasedArrears == 0 &&
    !s.unresolvedPurchasedClaim && !p.nominalForQualification &&
    p.preferredIssues.isEmpty && p.issuerPurchaseRights.isNone
  let purePostPurchaseCoupon := pureContinuingCoupon && p.stockValue > 0 && !p.lots.isEmpty
  let settledSurrenderedSecurity := x.relatedAcquisition.isNone &&
    (match s.principal with | .surrendered .. => true | .outstanding => false) &&
    s.purchasedArrears == 0 && !s.unresolvedPurchasedClaim && !s.needsMarketDiscountReview &&
    !p.nominalForQualification && p.preferredIssues.isEmpty && p.issuerPurchaseRights.isNone
  let pendingMarketDiscountSecurity := x.relatedAcquisition.isNone &&
    s.needsMarketDiscountReview && !s.unresolvedPurchasedClaim &&
    p.preferredIssues.isEmpty && p.issuerPurchaseRights.isNone
  let pendingPurchasedClaimSecurity := x.relatedAcquisition.isNone &&
    s.unresolvedPurchasedClaim &&
    p.preferredIssues.isEmpty && p.issuerPurchaseRights.isNone
  if x.international.isSome || x.foreignParty || !x.founderTransfers.isEmpty ||
      (!x.cashUnderwritings.isEmpty &&
        !((purePostPurchaseCoupon || (pureContinuingCoupon && p.lots.isEmpty && p.stockValue == 0) ||
            settledSurrenderedSecurity || pendingMarketDiscountSecurity || pendingPurchasedClaimSecurity) &&
          x.cashUnderwritings.all (fun u => u.principalResale.isNone && (u.agent || u.transitory) &&
            u.underwriter != p.id && u.purchaser != p.id))) ||
      (x.relatedAcquisition.isSome && separateSale.isNone) ||
      x.stockSaleSeries.isSome || x.assetPlan.isSome || x.courtPayments.isSome || x.reorganizationPlan ||
      x.bankruptcyStockForDebt || p.investmentContract.isSome ||
      (p.nominalForQualification && (s.principalStock == 0 || s.purchasedArrears > 0 ||
        !p.lots.isEmpty || p.stockValue + p.cash + p.otherBoot + p.services + p.nonqualifiedPreferred +
          p.debt + p.deductibleDebt > 0)) ||
      (!remaining.isEmpty && !separateOrdinaryStock && !datedArrearsOnly && !purePostPurchaseCoupon &&
        (p.stockValue == 0 || otherCash + p.otherBoot + p.debt + p.deductibleDebt + p.nonqualifiedPreferred > 0)) then
    throw (review .gap "issuerSecurityInteraction" "§351(d)(3), §§354, 358"
      "trace the security and coupon across the connected transfers, basis allocations and competing exchange rules")

private def validateContinuingCoupons (x : Exchange) (p : Transferor)
    (rows : List ContinuingCouponPayment) : Except FormationReview Unit := do
  let f := p.issuerDebtFacts.getD {}
  if rows.length < 2 || !(rows.map (·.security.instrument)).Nodup ||
      (rows.map (·.accruedInterest)).sum != p.accruedInterest ||
      f.datedSecurity.isSome || f.interestPreviouslyIncluded.isSome ||
      rows.any (fun row => row.security.principal != .outstanding) then
    throw (review .invalid "continuingCouponPayments" "§351(d)(2)–(3)"
      "identify each continuing bond once, reconcile total stock paid for coupons and supply per-instrument income facts without a scalar bond schedule")
  for row in rows do
    validateSecurity x {p with accruedInterest := row.accruedInterest} row.security

private def issuerDebtExclusion := review .invalid "issuerDebtExclusion" "§108(e)(8)"
  "excluded issuer cancellation exceeds the gross discharge"

private def issuerDebtPosting (p : Transferor) (qualifies351 : Bool) : Except FormationReview (Option IssuerDebtPosting) := do
  if p.nonsecurityClaim + p.accruedInterest == 0 && p.issuerDebtFacts.isNone then return none
  let f := p.issuerDebtFacts.getD {}
  if p.couponSecurities.any DatedIssuerSecurity.unresolvedPurchasedClaim then throw purchasedArrearsIssue
  if let some rows := f.continuingCouponPayments then
    let postings ← rows.mergeSort (fun a b => a.security.instrument ≤ b.security.instrument) |>.mapM fun row => do
      if row.interestPreviouslyIncluded.any (· > row.security.excludedInterest) then throw issuerInterestInclusion
      return row.security.post qualifies351 row.interestPreviouslyIncluded
    if f.excludedCancellation.any (· > 0) then throw issuerDebtExclusion
    let amounts := postings.map (·.currentInterest)
    let current := if amounts.any Option.isNone then none else some (amounts.filterMap id).sum
    return some ⟨0,p.accruedInterest,some 0,current,some 0,some 0,none,some postings,none⟩
  let interest := f.datedSecurity.elim p.accruedInterest (·.excludedInterest)
  if f.interestPreviouslyIncluded.any (· > interest) then
    throw issuerInterestInclusion
  let current := if interest == 0 then some 0 else f.interestPreviouslyIncluded.map (interest - ·)
  if f.datedSecurity.any DatedIssuerSecurity.needsMarketDiscountReview then
    throw (if f.datedSecurity.any DatedIssuerSecurity.marketDiscountInteraction then marketDiscountIssue else marketDiscountEvidence)
  let initialBond := f.datedSecurity.map (fun s => s.post qualifies351 f.interestPreviouslyIncluded)
  let market := f.datedSecurity.bind fun s => do
    let .marketDiscount .. ← s.marketDiscount | none
    let accrued ← s.unincludedMarketDiscount
    let posted ← initialBond
    -- A documented whole-bond surrender applies §1276(a)(1) to the
    -- aggregate property gain. A separate taxable retirement of purchased
    -- accruals uses its own disposition or partial-principal calculation.
    let earlyOrdinary := posted.purchasedArrearsRetirement.elim 0
      (fun retirement => retirement.marketDiscountOrdinary.getD 0)
    let principalOrdinary := if posted.treatment == .section354 || posted.treatment == .principalOutstanding
      then 0 else min (accrued - earlyOrdinary) posted.realizedOnProperty.toNat
    let current := earlyOrdinary + principalOrdinary
    let recap := posted.treatment == .section354
    -- A complete issuer surrender extinguishes the market-discount bond,
    -- so §1276(c)(1)'s transferred-basis bond rule has no transferee.
    -- The residual accrual follows the exchanged-basis §358 stock under
    -- §1276(c)(2)(B) and does not increase the stock's opening basis.
    let qualifies := posted.treatment == .section351
    let deferred := if recap || qualifies then accrued - current else 0
    let authority := if recap then
      some ("conditional on independent authority for whether §1276(d)(1)(B)'s §1245(b)(3) " ++
        "recapitalization analogy applies to unrecognized discount on substituted §354 stock under §1276(c)(2)(B)")
      else if qualifies && deferred > 0 then
        some "§1276(c)(2)(B), §7701(a)(45): ordinary income on later disposition of the exchanged-basis stock"
      else none
    some (⟨accrued,current,some deferred,authority⟩ : MarketDiscountPosting)
  let bond := initialBond.map fun posted => match market with
    | some m => if posted.treatment == .section351 then
        let early := posted.purchasedArrearsRetirement.elim 0 (fun r => r.marketDiscountOrdinary.getD 0)
        let principalOrdinary := m.ordinaryInterestRecognized - early
        {posted with recognizedOnProperty := some (Int.ofNat principalOrdinary)
                     propertyStockBasis := posted.propertyStockBasis + principalOrdinary}
      else posted
    | none => posted
  let hasClaim := p.nonsecurityClaim > 0 || f.adjustedIssuePrice.isSome || f.creditorBasis.isSome
  let gross := if let some b := bond then some b.issuerGrossCancellation else if hasClaim then f.adjustedIssuePrice.map (· - p.nonsecurityClaim) else some 0
  if f.excludedCancellation.any (fun ex => gross.any (· < ex)) then
    throw issuerDebtExclusion
  let taxable := gross.bind fun g => if g == 0 then some 0 else f.excludedCancellation.map (g - ·)
  let gain := if hasClaim then f.creditorBasis.map (fun b => (p.nonsecurityClaim : Int) - b) else some 0
  let creditorRealized := bond.elim gain fun b =>
    let earlyGain := if b.treatment == .principalOutstanding then 0 else
      b.purchasedArrearsRetirement.elim 0 (·.totalRecognized)
    some (b.realizedOnProperty + earlyGain)
  return some ⟨p.nonsecurityClaim,interest,creditorRealized,current,gross,taxable,bond,none,market⟩

private def rightsValue (t : Transferor) := t.issuerPurchaseRights.elim 0 IssuerPurchaseRights.value

private def tangibleBoot (t : Transferor) := t.otherBoot - rightsValue t - t.purchaseNote.elim 0 PurchaseNote.principal - ((t.earnouts.getD []).map (·.valuedRightAmount)).sum

/-- The 1984 proposed method supplies one timing treatment. The actual note,
expenses and liabilities do not resolve whether §362 basis tracks §453
gain as payments are collected or how both parties must adjust their
amounts if that proposed method does not govern. -/
private def qualifiedNoteIssue := review .gap "qualifiedInstallment" "§351(b), §453, §362"
  "determine when corporate §362 basis follows deferred §453 gain and how both parties schedule later basis and recognition if the 1984 proposed method does not control this stock, boot, expense and liability combination"

private def foreignInteraction := review .gap "foreignExchange" "§367, §362(e)" "resolve the additional international regime, asset classification or interacting transaction legs"

/-- For an ordinary debt assumed on other property, §357(c) tests the owner's
aggregate basis. Section 1.367(d)-1(f)(4)(ii)(A) repeats the test with only
this patent's former basis substituted. -/
def ipReturnDebtLimit (otherBasis foreignBasis formerBasis : Nat) : Nat :=
  otherBasis + min foreignBasis formerBasis

theorem ipReturnDebtLimit_iff (otherBasis foreignBasis formerBasis debt : Nat) :
    debt ≤ ipReturnDebtLimit otherBasis foreignBasis formerBasis ↔
      debt ≤ otherBasis + foreignBasis ∧ debt ≤ otherBasis + formerBasis := by
  unfold ipReturnDebtLimit
  omega

def QualifiedExchangeGain.fromBootAndDebt (recognizedBoot counted deductible basis : Nat)
    (avoidance : Bool) : QualifiedExchangeGain :=
  let excess := if avoidance then 0 else counted-basis
  let deemedMoney := if avoidance then counted+deductible else 0
  ⟨recognizedBoot, avoidance, deemedMoney, excess, recognizedBoot+excess⟩

theorem QualifiedExchangeGain.fromBootAndDebt_components (boot counted deductible basis : Nat)
    (avoidance : Bool) :
    let r := QualifiedExchangeGain.fromBootAndDebt boot counted deductible basis avoidance
    r.section351b = boot ∧ r.section357bApplies = avoidance ∧
      r.total = r.section351b + r.section357c ∧
      (avoidance = true → r.section357bDeemedMoney = counted+deductible ∧ r.section357c = 0) ∧
      (avoidance = false → r.section357bDeemedMoney = 0 ∧ r.section357c = counted-basis) := by
  cases avoidance <;> simp [QualifiedExchangeGain.fromBootAndDebt]

/-- Deductible liabilities change neither pre-installment boot gain nor the
section 357(c) excess test when section 357(b) does not apply. -/
theorem qualifiedGain_deductibleExcluded (boot counted deductible basis : Nat) :
    QualifiedExchangeGain.fromBootAndDebt boot counted deductible basis false =
      QualifiedExchangeGain.fromBootAndDebt boot counted 0 basis false := rfl

private def preInstallmentGain (recognizedBoot : Nat) (t : Transferor) : QualifiedExchangeGain :=
  QualifiedExchangeGain.fromBootAndDebt recognizedBoot t.debt t.deductibleDebt
    (t.lots.map (·.basis)).sum t.avoidance

/-- With unchanged FMV and basis, the boot gains at both consideration endpoints
bound the gain for every intermediate value of the contingent right. -/
theorem bootGain_between (value basis lower actual upper : Nat) (low : lower ≤ actual)
    (high : actual ≤ upper) :
    bootGain value basis lower ≤ bootGain value basis actual ∧
      bootGain value basis actual ≤ bootGain value basis upper := by
  simp only [bootGain]
  exact ⟨Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) low⟩,
    Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) high⟩⟩

private def allocatedBoot (t : Transferor) (l : Lot) (totalValue : Nat)
    (redeemedLot : Option Nat) (cashByParcel : List (Nat × Nat) := []) : Except FormationReview Nat := do
  let note := t.purchaseNote.bind (fun n => n.lots.find? (·.lot == l.id))
  let earnout := t.earnouts.bind (fun es => es.find? (·.lot == l.id))
  let financing := t.purchaseNote.elim 0 PurchaseNote.principal +
    ((t.earnouts.getD []).map (·.valuedRightAmount)).sum
  let cash := if redeemedLot == some l.id then 0 else t.cash
  let traced := note.elim 0 FinancedLot.principal + earnout.elim 0 Earnout.valuedRightAmount
  if let some amount := cashByParcel.lookup l.id then
    -- The explicit schedule covers cash and nonfinanced property together.
    return (if redeemedLot == some l.id then 0 else amount) + traced
  let common ← allocate (cash + t.otherBoot + t.nonqualifiedPreferred - financing) l.value totalValue
  return common + traced

private def validateFormationAmounts (t : Transferor) : Except FormationReview (Nat × Nat) := do
  let value := (t.lots.map (·.value)).sum
  let basis := (t.lots.map (·.basis)).sum
  if (t.earnouts.getD []).any (fun e => e.barred453g &&
      !(e.controlledContingentFacts.any fun f => f.whollyContingent && f.closingFMVAscertainable)) then throw contingentIssue
  let boot := t.cash + t.otherBoot + t.nonqualifiedPreferred
  if t.stockValue + boot + t.debt + t.deductibleDebt != value then
    throw (review .invalid "considerationMismatch" "§351(b)" "consideration and assumed liabilities must reconcile to the contributed FMV")
  if t.nonqualifiedPreferred > 0 && t.stockValue == 0 && !t.pooledZeroCommon then throw (review .invariant "noQualifyingStock" "§351(g)(1)" "§351(g): no qualifying stock")
  validateLotDebt t
  if !t.issuedClasses.isEmpty && ((t.issuedClasses.map (·.value)).sum != t.stockValue ||
     !(t.issuedClasses.map (·.stockClass)).Nodup || t.issuedClasses.any (fun c => c.shares == 0 || c.value == 0)) then
    throw (review .invalid "issuedClassValue" "§351(h)(2), §§358,362" "issued classes must reconcile to stock FMV with positive shares and unique classes")
  if t.nonexcepted358hAmount.any (fun n => n > t.deductibleDebt ||
      t.transferredBusinessException.any (fun ex => n != (if ex then 0 else t.deductibleDebt))) then
    throw (review .invalid "inconsistent358hAmount" "§358(h)" "nonexcepted obligations must reconcile with the total and exception finding")
  return (value,basis)

private def formationLots (date : Nat) (t : Transferor) (redeemedLot : Option Nat)
    (rules : List InternationalLot) (cashByParcel : List (Nat × Nat) := []) :
    Except FormationReview (List BasisLot × List InternationalPosting × QualifiedExchangeGain) := do
  let (value,basis) ← validateFormationAmounts t
  if t.lots.length > 1 && t.debt > 0 && t.debtAllocation.isEmpty &&
      t.lots.any (fun l => l.basis * value != basis * l.value) then
    throw (review .missing "liabilityWeights" "§351(h)(2), §§358,362" "establish the liability allocation for assets with different basis/FMV ratios")
  let stockDebt := t.debt
  let excess := if t.avoidance then 0 else stockDebt - basis
  let mut entries := []
  let mut cross := []
  let mut recognizedBoot := 0
  for lot in t.lots do
    -- In a brother-sister acquisition with a fully dividend-equivalent redemption,
    -- the stock lot's cash is a separate §301 distribution after its deemed issuance.
    let lotBoot ← allocatedBoot t lot value redeemedLot cashByParcel
    let ordinaryDebt ← match t.debtAllocation.find? (fun item => item.1 == lot.id) with
      | some (_,allocated) => pure allocated
      | none => allocate stockDebt lot.value value
    -- §357(b)(1) counts the entire assumption. §357(c)(2)(A) switches off
    -- the excess-basis test, so the same liability cannot generate a second gain.
    let taintedDeductible ← allocate (if t.avoidance then t.deductibleDebt else 0) lot.value value
    let lotDebt := ordinaryDebt + taintedDeductible
    let lotExcess ← allocate excess lot.value value
    let recognized := bootGain lot.value lot.basis (lotBoot + (if t.avoidance then lotDebt else 0))
    recognizedBoot := recognizedBoot + recognized
    let domesticGain := recognized + lotExcess
    let profile := rules.find? (·.lot == lot.id)
    let beforeRecapture := if profile.any (·.rule.currentGain) then outboundRecognition domesticGain lot.value lot.basis else domesticGain
    let financed := t.purchaseNote.bind fun n => n.lots.find? (·.lot == lot.id)
    let ordinary ← financed.mapM fun f => do
      let some amount := qualifiedRecapture f.recapture beforeRecapture (t.purchaseNote.bind (·.carryoverRecaptureLimit))
        | throw (review .missing "recaptureLimit" "§1245(b)(3), §1250(d)(3)"
          "determine whether the carryover-transfer recapture limit applies to the transferee and its use of this property")
      return amount
    let gain := max beforeRecapture (ordinary.getD 0)
    let rawBasis := lot.basis + gain
    -- This is a signed contribution to a single transferor's stock basis. It need
    -- not be nonnegative for each underlying asset when one debt spans lots.
    let stock := (rawBasis : Int) - lotBoot - lotDebt
    let assetBasis := if gain > bootGain lot.value lot.basis lotBoot && rawBasis > lot.value then
                        max lot.basis lot.value else rawBasis
    let ipDisposition : Option IPReturnPosting ← match profile.map InternationalLot.rule with
      | some (.returningIntangible prior facts) => do
        let otherBasis := basis - lot.basis
        -- With a single parcel the entire §357(c) gain belongs to that parcel.
        -- With several, the two aggregate tests can require an attribution
        -- of positive excess to the particular returning intangible.
        if stockDebt > ipReturnDebtLimit otherBasis lot.basis prior.formerBasis && t.lots.length != 1 then
          throw foreignInteraction
        let hypotheticalExcess := stockDebt - (otherBasis + prior.formerBasis)
        let hypotheticalGain := bootGain lot.value prior.formerBasis lotBoot + hypotheticalExcess
        some <$> facts.post prior date lot.value lot.basis (.stockAndBoot lotBoot) gain hypotheticalGain
      | some (.intangibleHistory _ e) =>
        some <$> e.post ⟨t.id,date,lot.basis⟩
      | _ => pure none
    -- §1.367(d)-1(f)(4)(iv) adjusts the domestic recipient's parcel basis.
    -- The foreign transferor's stock basis continues to use its own §358 amounts.
    let assetBasis := match profile.map InternationalLot.rule with
      | some (.returningIntangible ..) => (ipDisposition.bind (·.domesticBasisBeforeLimits)).getD assetBasis
      | _ => assetBasis
    if let some f := profile then
      let royalty ← match f.rule with
        | .intangible ys | .intangibleHistory ys _ => if ys.isEmpty then pure none else some <$> royaltyPostings ys
        | _ => pure none
      let gra := match f.rule with
        | .stock terms => if terms.reliesOnAgreement then some (lot.value-lot.basis-domesticGain) else none
        | _ => none
      let disputedSequence := (f.completeGRASale.any fun sale =>
        sale.date == date && sale.afterInitialTransferOnSameDay.isNone) ||
        f.partialGRASale.any (fun sale => sale.date == date && sale.afterInitialTransferOnSameDay.isNone)
      let zeroWholeValue := f.partialGRASale.filter fun sale =>
        sale.transferredBlockMarketValue == 0 && sale.date / 10000 ≤ date / 10000 + 5 &&
          gra.any (· > 0) && !disputedSequence
      let completedZeroValue := zeroWholeValue.filter fun sale =>
        sale.saleReference.any (fun ref => !ref.trimAscii.toString.isEmpty)
      let graPartialSaleBounds := completedZeroValue.bind fun sale => gra.map fun opening =>
        (⟨sale.date,if sale.electEventYear then sale.date / 10000 else date / 10000,date,
          opening,0,opening,0,opening⟩ : GRAPartialSaleBounds)
      let graSale ← if disputedSequence || zeroWholeValue.isSome then pure none else
        match f.partialGRASale, gra, f.rule with
        | some sale, some deferred, .stock terms => some <$> sale.post date deferred terms.domesticTarget.isSome
        | _, _, _ => pure (f.completeGRASale.bind fun sale => gra.map (sale.post date))
      let graSaleReview := if disputedSequence then
        some (review .missing "graCompleteSaleSequence" "Reg. §1.367(a)-8(c)(1)(i), (d)(2)(ii), (j)(1)"
          "establish that the same-day sale occurred after the initial transfer")
        else if completedZeroValue.isSome then
          -- Reg. §1.367(a)-8(c)(1)(i) compares the two fair values.
          -- When both are zero, physical shares establish the partial
          -- disposition but do not establish the gain fraction. Independent
          -- authority must determine whether any particular fraction applies.
          some {foreignInteraction with message :=
            "determine the gain recognition fraction under Reg. §1.367(a)-8(c)(1)(i) for the documented taxable partial disposition when disposed and total transferred stock both have zero event-date value. The bounds preserve total agreement gain and both basis increases without selecting a fraction"}
        else if zeroWholeValue.isSome then
          some (review .missing "graPartialSaleEvidence" "Reg. §1.367(a)-8(c)(1)(i), (j)(1)"
            "identify evidence of the completed taxable partial disposition, distinct from continued holding of worthless stock or an abandonment")
        else none
      let (weight,total) := f.importWeight
      let portion ← allocateImportationAmounts lot.basis assetBasis lot.value weight total
      cross := ⟨lot.id,beforeRecapture-domesticGain,if f.rule == .inventory then some gain else none,
                 weight > 0,portion,false,gra,(match f.rule with | .intangible _ | .intangibleHistory .. => true | _ => false),royalty,ipDisposition,graSale,graSaleReview,graPartialSaleBounds⟩ :: cross
    entries := (⟨lot.id, gain, assetBasis, stock, if lot.tackable && lot.exposure != .money then lot.acquired else date,
                 lot.acquired,ordinary⟩ : BasisLot) :: entries
  return (entries.reverse,cross.reverse,preInstallmentGain recognizedBoot t)

private def qualifiedCorporateBoot (t : Transferor) (issued : List DistributedAssetPosting) :
    Except FormationReview Nat := do
  if t.distributedAssets.isSome then pure (issued.filterMap (·.recognized311)).sum
  else if tangibleBoot t == 0 then pure 0 else do
    let some basis := t.bootBasisToCorporation | throw (review .missing "corporateBootBasis" "§351(f)" "§351(f), §311(b): basis of distributed property required")
    pure (tangibleBoot t - basis)

private def finishSettlement (date : Nat) (t : Transferor) (redeemedLot : Option Nat)
    (initial : List BasisLot × List InternationalPosting × QualifiedExchangeGain)
    (resetImports outsideException : Bool) (cashByParcel : List (Nat × Nat) := []) :
    Except FormationReview Settlement := do
  let value := (t.lots.map (·.value)).sum
  let basis := (t.lots.map (·.basis)).sum
  let cross := initial.2.1.map fun r => {r with resetToMarket := resetImports && r.importationProperty}
  let mut entries := initial.1.map fun r =>
    match cross.find? (fun c => c.lot == r.lot && c.resetToMarket) with
    | some c => {r with corporateBasis := c.importationAmounts.resetBasis r.corporateBasis}
    | none => r
  let netLoss := (entries.map (·.corporateBasis)).sum - value
  let duplication := if netLoss == 0 then [] else (entries.zip t.lots).filterMap fun (r,l) =>
    if r.corporateBasis > l.value then some l.id else none
  let excessBasis := if outsideException then 0 else netLoss
  if excessBasis > 0 then
    let pairs := entries.zip t.lots
    let losses := (pairs.map fun (r, l) => r.corporateBasis - l.value).sum
    entries ← pairs.mapM fun (r, l) => do
      let cut ← allocate excessBasis (r.corporateBasis - l.value) losses
      if t.reduceStock then
        return r
      return {r with corporateBasis := r.corporateBasis - cut}
  let issued := (t.distributedAssets.getD []).map (·.post true)
  let companyGain ← qualifiedCorporateBoot t issued
  let components := (entries.map BasisLot.stockBasis).sum.toNat
  let before358h := if t.reduceStock then components-excessBasis else components
  let reduction ← if !t.avoidance && t.deductibleDebt > 0 && before358h > t.stockValue then do
    let some amount := t.nonexcepted358hAmount.orElse (fun _ =>
      t.transferredBusinessException.map (fun ex => if ex then 0 else t.deductibleDebt))
      | throw (review .missing "businessException" "§351(h)(2), §§358,362" "establish §358(h)(2) exceptions for deductible obligations")
    pure (min amount (before358h - t.stockValue))
    else pure 0
  let aggregate := before358h - reduction
  if let [r] := entries then entries := [{r with stockBasis := aggregate}]
  let zeroClasses := if t.completeZeroShareTrace then t.zeroShareClasses else []
  -- The relative-FMV formula has zero denominator when every class is
  -- worthless. Keep the shared basis constraint while federal authority
  -- for a particular positive class allocation remains open.
  let pendingClassBasis := if t.stockValue == 0 && zeroClasses.length > 1 && aggregate > 0 then
    some (review .gap "zeroValueClassBasis" "Reg. §1.358-2(b)(2)"
      "determine whether federal law supplies a particular positive class allocation when every class has zero FMV; the established aggregate and shared class bounds remain available")
    else none
  let classes ← if t.stockValue > 0 || zeroClasses.isEmpty then do
      let valued ← t.issuedClasses.mapM fun c => do
        return (c.stockClass, c.shares, ← allocate aggregate c.value t.stockValue)
      pure (valued ++ zeroClasses.map fun (c,n) => (c,n,0))
    else pure (if pendingClassBasis.isSome then [] else zeroClasses.map fun (c,n) => (c,n,aggregate))
  if !(t.earnouts.getD []).isEmpty || (t.purchaseNote.isSome && t.expenseSchedule.any (fun s => s.obligations.any (·.conditional))) then throw qualifiedNoteIssue
  let mut installments := []
  let mut bootBasis := t.otherBoot + t.nonqualifiedPreferred
  if let some n := t.purchaseNote then
    if n.lots.any (fun l => l.sellingCosts != 0) then throw qualifiedNoteIssue
    let mut current := []
    for (r,asset) in entries.zip t.lots do
      let some l := n.lots.find? (fun f => f.lot == r.lot) | throw qualifiedNoteIssue
      if l.principal == 0 then
        current := current ++ [r]
        continue
      let lotBoot ← allocatedBoot t asset value redeemedLot cashByParcel
      let l := {l with recapture := r.ordinaryRecapture.getD 0}
      let allRecaptured := l.recapture > 0 && l.recapture == r.recognized
      if r.recognized == 0 || !l.hasDeferredPrincipal date || l.method != .eligible || l.barred453g || allRecaptured then
        let label := if l.barred453g then "qualifiedRelatedDepreciable453g" else if l.method == .electedOut then "qualifiedElectedOut" else if allRecaptured then "qualifiedRecaptureCurrent" else "qualifiedCurrent"
        let post ← installmentTimeline l date lotBoot 0 0 (lotBoot-l.principal) r.recognized label
        installments := installments ++ [post]
        current := current ++ [r]
        continue
      -- The proposed installment method applies to §351(b) boot. In this
      -- single domestic parcel case the §357(c) excess is wholly current
      -- and the full boot gain fits inside the reconciled property FMV.
      let excess := t.debt - basis
      let coveredDeductible := t.deductibleDebt > 0 && t.lots.length == 1 &&
        asset.basis ≤ t.stockValue + t.debt && reduction == 0 && cross.isEmpty
      let deductibleQualifying := coveredDeductible && l.recapture == 0 &&
        l.qualifyingDebt == t.debt + t.deductibleDebt && l.otherDebt == 0
      let coveredExcess := excess > 0 && t.lots.length == 1 && cross.isEmpty &&
        l.recapture == 0 && (l.qualifyingDebt == t.debt || deductibleQualifying) && l.otherDebt == 0
      let recognizedBoot := r.recognized - (if coveredExcess then excess else 0)
      if !n.useProposed351 || (t.deductibleDebt > 0 && !coveredDeductible) || t.avoidance || redeemedLot.isSome ||
          recognizedBoot > lotBoot || asset.basis > asset.value ||
          (!coveredExcess && (excess > 0 || (if deductibleQualifying then t.debt else l.qualifyingDebt + l.otherDebt) > asset.basis)) then
        throw qualifiedNoteIssue
      let post ← proposedInstallment l date lotBoot recognizedBoot asset.basis (if coveredExcess then excess else 0)
      current := current ++ [{r with
        recognized := post.closingGain.toNat, corporateBasis := asset.basis+post.closingGain.toNat}]
      bootBasis := bootBasis-l.principal+post.issueNoteBasis
      installments := installments ++ [post]
    entries := current
  let issuer ← issuerDebtPosting t true
  let bond := issuer.bind (·.security)
  return ⟨t.id, entries, t.closingServiceIncome, t.nonsecurityClaim, bond.elim t.accruedInterest (·.excludedInterestStock),
          bootBasis, some companyGain, aggregate + bond.elim 0 (·.propertyStockBasis), classes, reduction, 0, [], false, classes, issuer,installments,cross,issued,duplication,[],t.servicePostings date,[],some initial.2.2,none,pendingClassBasis,
          pendingClassBasis.map (fun _ => zeroValueClassBasisBounds aggregate zeroClasses),none⟩

private def settleWithDividend (date : Nat) (t : Transferor) (redeemedLot : Option Nat) : Except FormationReview Settlement := do
  finishSettlement date t redeemedLot (← formationLots date t redeemedLot []) false false

private def settle (date : Nat) (t : Transferor) := settleWithDividend date t none

/-- In the reconciled pool with no counted liabilities, the provisional
asset basis includes the recognized boot gain. The pre-adjustment stock
basis is that asset basis less boot. After the elected loss reduction,
the subtotal still covers stock FMV and the deductible obligation, so
applying the section 358(h) floor in either order gives the same basis. -/
theorem pooledDeductibleLossBasis_commutes
    (assetBasis boot stock deductible obligation : Nat)
    (covered : obligation ≤ deductible)
    (lossDuplication : stock + deductible + boot ≤ assetBasis) :
    let before := assetBasis - boot
    let loss := assetBasis - (stock + deductible + boot)
    before - loss - min obligation (before - loss - stock) =
      before - min obligation (before - stock) - loss := by
  dsimp only
  have after : obligation ≤ assetBasis - boot -
      (assetBasis - (stock + deductible + boot)) - stock := by omega
  have before : obligation ≤ assetBasis - boot - stock := by omega
  rw [Nat.min_eq_left after, Nat.min_eq_left before]
  omega

/-- Even before the §362(d) cap, total corporate basis for the pooled
excess-debt issue fits within FMV. The §362(e)(2) basis reduction is zero. -/
theorem pooledExcessBasis_beforeLossLimit (basis debt bootGain boot value : Nat)
    (excess : basis ≤ debt) (recognized : bootGain ≤ boot) (price : debt + boot ≤ value) :
    basis + bootGain + (debt-basis) ≤ value := by omega

/-- Signed §358 components sum to the aggregate debt reduction regardless
of the liability's split among parcels. Rows may use any common exact monetary
unit, including a subdivision of the original input unit. -/
theorem ordinaryLiabilityStockBasis_sum (rows : List (Nat × Nat)) :
    ((rows.map (fun row => (row.1 : Int) - row.2)).sum).toNat =
      (rows.map Prod.fst).sum - (rows.map Prod.snd).sum := by
  have signed : (rows.map (fun row => (row.1 : Int) - row.2)).sum =
      ((rows.map Prod.fst).sum : Int) - ((rows.map Prod.snd).sum : Int) := by
    induction rows with
    | nil => rfl
    | cons row tail step =>
      simp only [List.map_cons, List.sum_cons, Int.natCast_add, step]
      omega
  rw [signed]
  omega

/-- Dividing all reported amounts by a common positive unit denominator
recovers the same basis reduction after refinement to fractional allocations. -/
theorem ordinaryLiabilityStockBasis_scale (units basis debt : Nat) :
    units * (basis - debt) = units * basis - units * debt :=
  Nat.mul_sub_left_distrib units basis debt

/-- Ordinary liabilities with no boot or excess do not trigger §357 gain.
The corporation's §362(a) tentative basis is the transferred basis. With
aggregate basis at most FMV there is also no §362(e)(2) reduction. -/
theorem ordinaryLiabilityCarryover (basis debt parcelBasis : Nat) (covered : debt ≤ basis) :
    (QualifiedExchangeGain.fromBootAndDebt 0 debt 0 basis false).total = 0 ∧
    parcelBasis + (QualifiedExchangeGain.fromBootAndDebt 0 debt 0 basis false).total = parcelBasis := by
  simp [QualifiedExchangeGain.fromBootAndDebt, Nat.sub_eq_zero_of_le covered]

private def ordinaryLiabilityKnownBases (t : Transferor) (cashByParcel : List (Nat × Nat)) :
    Option (Nat × List LiabilityBasisRange) := do
  let basis := (t.lots.map (·.basis)).sum
  let value := (t.lots.map (·.value)).sum
  if t.debt > basis || basis > value || t.deductibleDebt != 0 || t.stockValue == 0 ||
      t.purchaseNote.isSome || !(t.earnouts.getD []).isEmpty || t.issuerDebtFacts.isSome ||
      t.distributedAssets.isSome || !cashByParcel.isEmpty then none
  else some (basis-t.debt,t.lots.map fun l => ⟨l.id,l.basis,l.basis⟩)


/-- The reported singleton corporate basis intervals and the aggregate
shareholder basis agree for every conserving liability split. -/
theorem ordinaryLiabilityKnownBases_agree
    (t : Transferor) (cash : List (Nat × Nat)) (stock : Nat) (inside : List LiabilityBasisRange)
    (reported : ordinaryLiabilityKnownBases t cash = some (stock,inside))
    (rows : List (Nat × Nat))
    (parcels : rows.map Prod.fst = t.lots.map (·.basis))
    (liabilities : (rows.map Prod.snd).sum = t.debt) :
    stock = ((rows.map (fun row => (row.1 : Int) - row.2)).sum).toNat ∧
    inside = t.lots.map (fun l => ⟨l.id,l.basis,l.basis⟩) := by
  simp only [ordinaryLiabilityKnownBases] at reported
  split at reported
  · contradiction
  · cases reported
    rw [ordinaryLiabilityStockBasis_sum, parcels, liabilities]
    exact ⟨rfl,rfl⟩

/-- Raich and Rosen exclude face-value U.S. currency for character. An
otherwise ordinary exchange with one appreciated noncash parcel attributes the
positive excess to that parcel. Corporate basis requires a separate rule. -/
private def domesticCurrencyExcess (t : Transferor) (cashByParcel : List (Nat × Nat)) :
    Option (List Lot) :=
  let currency := t.lots.filter (·.exposure == .money)
  let assets := t.lots.filter (·.exposure != .money)
  let unsupportedNote := t.purchaseNote.any fun n =>
    assets.length != 1 || n.lots.any (fun l => l.recapture + l.sellingCosts != 0 ||
      (l.principal > 0 && l.method != .electedOut))
  if currency.isEmpty || assets.isEmpty || !currency.all (fun l => l.value == l.basis) ||
      t.debt ≤ (t.lots.map (·.basis)).sum || t.avoidance || t.stockValue == 0 ||
      t.deductibleDebt != 0 || unsupportedNote || t.expenseSchedule.isSome ||
      t.issuerDebtFacts.isSome || t.issuerPurchaseRights.isSome || t.investmentContract.isSome ||
      t.pooledZeroValuePrice.isSome || !(t.earnouts.getD []).isEmpty || !cashByParcel.isEmpty then none
  else some assets

-- Reg. §1.357-2(b), Raich and Rosen address transferor character.
-- Section 362(a) and Reg. §1.362-1(a) govern the corporation's increment.
-- Section 362(d)(1) caps a parcel's increase without saying whether an
-- unusable increment is lost or must be attributed to another parcel.
-- The debt ledger identifies the liability; it does not supply that tax rule.
private def settleDomesticGain (date : Nat) (t : Transferor) (reviewPooledDebt := false)
    (cashByParcel : List (Nat × Nat) := []) :
    Except FormationReview (Settlement ⊕ PendingQualifiedGain) := do
  if let some assets := domesticCurrencyExcess t cashByParcel then
    let (value,basis) ← validateFormationAmounts t
    let lots ← t.lots.mapM fun l => do
      let boot ← allocatedBoot t l value none
      return (⟨l.id,bootGain l.value l.basis boot,
        if l.tackable && l.exposure != .money then l.acquired else date,l.acquired⟩ : DomesticExcessLot)
    let gain := preInstallmentGain (lots.map (·.section351b)).sum t
    let attributed := t.lots.filterMap fun l =>
      if l.exposure == .money then some (l.id,0)
      else if assets.length == 1 then some (l.id,gain.section357c)
      else none
    let ranges := (t.lots.zip lots).map fun (l,r) =>
      LiabilityBasisRange.ofGain l.id (l.basis+r.section351b) l.value gain.section357c
    let constraints := LiabilityBasisConstraints.ofCaps gain.section357c
      ((t.lots.zip lots).map fun (l,r) => LiabilityBasisCapacity.ofParcel l.id (l.basis+r.section351b) l.value)
    let aggregate := basis+gain.total-t.debt-t.cash-t.otherBoot-t.nonqualifiedPreferred
    let stock ← t.issuedClasses.mapM fun c =>
      return (c.stockClass,c.shares,← allocate aggregate c.value t.stockValue)
    let issued := (t.distributedAssets.getD []).map (·.post true)
    let (issuerGain, issuerReview) := match qualifiedCorporateBoot t issued with
      | .ok n => (some n,none)
      | .error r => (none,some r)
    let installments ← (t.lots.zip lots).filterMapM fun (l,r) => do
      let financing := t.purchaseNote.bind (·.lots.find? (fun f => f.lot == l.id && f.principal > 0))
      let some note := financing | return none
      -- On the elected-out route the sole noncash parcel carries the
      -- excess. The at-par note itself is received at full basis.
      let current := r.section351b + (if l.exposure == .money then 0 else gain.section357c)
      let boot ← allocatedBoot t l value none
      let label := if note.barred453g then "qualifiedRelatedDepreciable453g" else "qualifiedElectedOut"
      return some (← installmentTimeline note date boot 0 0 (boot-note.principal) current label)
    let currencyBasisReview := review .gap "domesticExcessLiabilityBasis" "§357(c), §362(a),(d)"
      "determine the corporate allocation of recognized liability gain and the effect of each §362(d) ceiling independently of transferor character or loan tracing"
    return .inr {
      owner := t.id, gain := some gain, settlementReview := currencyBasisReview,
      aggregateStockBasis := some aggregate, corporateBasisRanges := ranges, section357cByLot := attributed,
      domesticExcess := some ⟨lots,stock,t.otherBoot+t.nonqualifiedPreferred,issuerGain,issuerReview,issued,installments⟩,
      corporateBasisConstraints := some constraints }
  if reviewPooledDebt && t.pooledZeroValuePrice.isSome && t.debt > 0 && !t.avoidance then
    let issue := if t.debt > (t.lots.map (·.basis)).sum then
        some (review .gap "pooledZeroValueExcessAllocation" "§357(c), §§358,362"
          "determine whether the recognized excess produces a corporate basis increment on each valued parcel and what happens to gain assigned to a parcel already at its §362(d) ceiling")
      else if t.debtAllocation.isEmpty then
        some (review .missing "pooledZeroValueDebtWeights" "§357, §§358,362"
          "identify the allocation of assumed debt among the valued parcels")
      else none
    if let some issue := issue then
      let (total,basis) ← validateFormationAmounts t
      let perLot ← t.lots.mapM fun l => do
        return (l,bootGain l.value l.basis (← allocatedBoot t l total none cashByParcel))
      let gain := preInstallmentGain (perLot.map Prod.snd).sum t
      -- Equality establishes §358 basis zero without truncated subtraction.
      -- Provisional asset basis then totals debt plus boot, below the
      -- reconciled asset FMV, so no §362(e)(2) reduction can change it.
      let stockBasis := if t.deductibleDebt+t.nonqualifiedPreferred == 0 && !t.avoidance &&
          basis+gain.total == t.debt+t.cash+t.otherBoot then some 0 else none
      let basisRanges := if gain.section357c > 0 then
        perLot.map fun (l,g) => LiabilityBasisRange.ofGain l.id (l.basis+g) l.value gain.section357c
        else []
      let constraints := if gain.section357c == 0 then none else some
        (LiabilityBasisConstraints.ofCaps gain.section357c
          (perLot.map fun (l,g) => LiabilityBasisCapacity.ofParcel l.id (l.basis+g) l.value))
      return .inr {
        owner := t.id, gain := some gain, settlementReview := issue,
        aggregateStockBasis := stockBasis, corporateBasisRanges := basisRanges, corporateBasisConstraints := constraints}
  match formationLots date t none [] cashByParcel with
  | .error issue =>
    if issue.code == "liabilityWeights" then
      if t.avoidance && reviewPooledDebt && t.pooledZeroValuePrice.isSome then
        -- Under §357(b), allocating the deemed money can change each
        -- parcel's capped gain. The group and other owners are already fixed.
        return .inr {owner := t.id, gain := none, settlementReview := issue}
      if !t.avoidance && t.cash + t.otherBoot + t.nonqualifiedPreferred == 0 then
        let known := ordinaryLiabilityKnownBases t cashByParcel
        return .inr {
          owner := t.id, gain := some (preInstallmentGain 0 t), settlementReview := issue
          aggregateStockBasis := known.map Prod.fst, corporateBasisRanges := known.elim [] Prod.snd
          ordinaryLiabilityParcels := known.map fun _ => t.lots.map (fun l => (l.id,l.value,l.basis)) }
    if issue.code == "recaptureLimit" then
      -- The cap changes recapture and downstream bases. The statutory gain
      -- from boot and liability relief is computed before either recapture result.
      let capped := {t with purchaseNote := t.purchaseNote.map fun n => {n with carryoverRecaptureLimit := some true}}
      let (_,_,gain) ← formationLots date capped none []
      return .inr {owner := t.id, gain := some gain, settlementReview := issue}
    throw issue
  | .ok raw =>
    match finishSettlement date t none raw false false cashByParcel with
    | .ok posting => return .inl posting
    | .error issue =>
      if issue.scaleFactor == 1 &&
          (["qualifiedInstallment","corporateBootBasis","businessException"].contains issue.code) then
        let collections := if issue.code != "qualifiedInstallment" then [] else
          (t.purchaseNote.elim [] (·.lots)).filterMap fun l =>
            if l.principal > 0 then some (l.knownCollections date) else none
        return .inr {
          owner := t.id, gain := some raw.2.2, settlementReview := issue, noteCollections := collections}
      throw issue

private def taxableExpenses (date : Nat) (p : Transferor) :
    Except FormationReview (Option (List AssumedExpensePosting × List ExpenseAssetPosting)) := do
  let some s := p.expenseSchedule | do
    if p.deductibleDebt != 0 then
      throw (review .missing "assumedExpenseRecords" "§1001, §461" "identify the assumed expenses and the seller's and purchaser's timing facts")
    return none
  let rows ← s.obligations.mapM fun o => do
    let fixed := p.purchaseNote.any (fun n => n.principal > 0) && o.sellerPrice == .installment
    postAssumedExpense s date (if fixed then {o with sellerPrice := .closing} else o)
  let assets ← allocateExpenseAssets s rows (p.lots.map fun l =>
    let costs := (p.purchaseNote.filter (fun n => n.principal == 0)).elim 0 fun n =>
      (n.lots.find? (·.lot == l.id)).elim 0 (·.sellingCosts)
    (l.id,l.value,l.basis+costs))
  return some (rows,assets)

/-- Cash and any ordinary purchase-price liabilities pay the full value of domestic operating assets in an
arm's-length exchange. Existing shares do not constitute new consideration. -/
private def cashAssetSeller (x : Exchange) (p : Transferor) : Bool :=
  let fullyTaxable := match x.international with
    | none => !x.foreignParty
    | some f => !f.additionalRegime && f.owners.any (fun o => o.owner == p.id && o.usPerson &&
        o.lots.all (fun l => l.debtFinancedBefore.isNone && l.actualSaleSubject != some false &&
          (match l.rule with | .tangible | .inventory | .noOutboundTransfer => true | _ => false)))
  fullyTaxable && x.relatedAcquisition.isNone && x.integration == .independent &&
  !x.reorganizationPlan && !x.bankruptcyStockForDebt && x.founderTransfers.isEmpty &&
  (p.cash > 0 || p.operatingPurchaseDebt.isSome) &&
  p.cash + p.debt + p.deductibleDebt == (p.lots.map (·.value)).sum &&
  p.lots.all (fun l => match l.exposure with | .operating _ => l.value > 0 | _ => false) &&
  p.stockValue+p.otherBoot+p.nonqualifiedPreferred == 0 &&
  rightsValue p == 0 && !x.cashUnderwritings.any (fun u => u.purchaser == p.id || u.underwriter == p.id) &&
  p.issuedClasses.isEmpty && p.preferredIssues.isEmpty && p.purchaseNote.isNone &&
  !p.datedSecurity.any (·.propertyStock > 0) &&
  p.zeroStockExchanges.isEmpty &&
  (p.earnouts.getD []).isEmpty

/-- A direct purchase paid with separately identified unexercised issuer
rights shares the same portfolio treatment as an ordinary cash purchase.
The purchased property stays with the issuer and its seller receives no stock
for the contributor group. -/
private def stocklessRightsPrice (x : Exchange) (p : Transferor) (priceIncluded := true) : Bool :=
  let price := rightsValue p
  price > 0 && x.integration == .independent && !x.foreignParty && x.international.isNone &&
  x.relatedAcquisition.isNone && x.stockSaleSeries.isNone && !x.reorganizationPlan &&
  !x.bankruptcyStockForDebt && x.founderTransfers.isEmpty && x.cashUnderwritings.isEmpty &&
  x.soleOwnerContribution.isNone && p.stockValue+p.nonqualifiedPreferred+p.services+
    p.accruedInterest+p.nonsecurityClaim+p.debt+p.deductibleDebt == 0 &&
  p.otherBoot == (if priceIncluded then price else 0) && p.cash + price == (p.lots.map (·.value)).sum &&
  p.lots.all (·.value > 0) && p.distributedAssets.isNone && p.expenseSchedule.isNone &&
  p.issuedClasses.isEmpty && p.preferredIssues.isEmpty && p.purchaseNote.isNone &&
  p.issuerDebtFacts.isNone && p.zeroStockExchanges.isEmpty && (p.earnouts.getD []).isEmpty

private def stocklessRightsPurchase (x : Exchange) (p : Transferor)
    (priceIncluded := true) : Bool :=
  stocklessRightsPrice x p priceIncluded && p.lots.all (fun l => match l.exposure with
    | .operating _ => true
    | _ => false)

private def cashLossFacts := review .invalid "cashSaleLossFacts" "§267(a)(1), §1001"
  "identify each disallowed loss on the purchase once and reconcile it to the asset proceeds and allowance finding"

private def controlledCashRightTerms (p : Transferor) (e : Earnout) (l : Lot) : Bool :=
  p.lots.length == 1 && p.stockValue + p.nonqualifiedPreferred + p.debt + p.deductibleDebt == 0 &&
    (match l.exposure with | .operating _ => true | _ => false) &&
    (match e.rightValue with
      | some right => p.otherBoot == right && p.cash + right == l.value && right > 0
      | none => p.otherBoot == 0 && e.fixedCashAtClosing == some p.cash)

/-- Stock paid by the purchaser is immediate noncash consideration. In
an otherwise fully identified single-lot contract its lot is already fixed. -/
private def earnoutClosingStock (p : Transferor) (e : Earnout) : Nat :=
  if p.lots.length == 1 && e.rightValue.isSome && p.purchaseNote.isNone &&
      p.otherBoot == e.valuedRightAmount && rightsValue p == 0 &&
      p.services+p.nonsecurityClaim+p.accruedInterest+p.deductibleDebt == 0 &&
      p.expenseSchedule.isNone && p.distributedAssets.isNone && p.propertyBarters.isNone &&
      p.issuerDebtFacts.isNone then
    p.stockValue+p.nonqualifiedPreferred
  else 0

private def standaloneMissingEarnoutPrice (p : Transferor) (e : Earnout) : Bool :=
  p.lots.length == 1 && e.rightValue.isNone && e.fixedCashAtClosing.isNone && e.closedLoss.isNone &&
    p.stockValue+p.otherBoot+p.debt+p.deductibleDebt+p.nonqualifiedPreferred+p.services+
      p.nonsecurityClaim+p.accruedInterest == 0 &&
    p.purchaseNote.isNone && p.operatingPurchaseDebt.isNone && p.issuerDebtFacts.isNone &&
    p.distributedAssets.isNone && p.propertyBarters.isNone

/-- Reconcile the two reported debt classes even when their tax allocation
requires a substantive review. The earnout supplies only qualifying debt. -/
private def earnoutAssumedDebt (note : Option PurchaseNote) (e : Earnout) : Nat :=
  e.qualifyingDebt + (if e.tracedUnvaluedRight then
    (note.bind fun n => n.lots.find? (·.lot == e.lot)).elim 0 FinancedLot.otherDebt else 0)

private def tracedControlledPackage (p : Transferor) : Bool :=
  let rights := p.earnouts.getD []
  !rights.isEmpty && rights.length == p.lots.length &&
    rights.all (fun e => e.rightValue.isNone && e.tracedUnvaluedRight &&
      p.lots.any (fun l => l.id == e.lot && (match l.exposure with | .operating _ => true | _ => false))) &&
    (rights.map (fun e => e.fixedCashAtClosing.getD 0)).sum == p.cash &&
    (rights.map (earnoutAssumedDebt p.purchaseNote)).sum == p.debt &&
    p.stockValue + p.nonqualifiedPreferred + p.deductibleDebt == 0 &&
    p.otherBoot == p.purchaseNote.elim 0 PurchaseNote.principal &&
    p.purchaseNote.all (fun n => n.lots.all (fun f =>
      rights.any (fun e => e.lot == f.lot && e.qualifyingDebt == f.qualifyingDebt &&
        f.relatedBuyer.all (fun r => some r == e.relatedBuyer))))

private def controlledContingentClosing (p : Transferor) (e : Earnout) (l : Lot) :
    Except FormationReview (Option RelatedContingentClosing) := do
  let some facts := e.controlledContingentFacts |
    throw (review .missing "controlledContingentFMV" "§453(b)(1), (f)(8), (g)(1)(B)"
      "establish the wholly contingent right, post-sale-year payment terms, and whether closing fair market value is ascertainable")
  if !facts.whollyContingent || !facts.paymentAfterSaleYear then throw contingentIssue
  if !facts.closingFMVAscertainable then return none
  -- This branch has only cash and a wholly contingent right. Financing,
  -- losses, or a right bundled with fixed deferred consideration need
  -- their own closing valuation and timing analysis.
  if !controlledCashRightTerms p e l || l.value < l.basis + e.sellingCosts then throw contingentIssue
  let some right := e.rightValue | throw contingentIssue
  let buyerBasis := e.buyerRightCost.filter (· ≤ right) |>.map (p.cash+·)
  return some ⟨l.id,l.basis,p.cash,right,e.sellingCosts,
    l.value-l.basis-e.sellingCosts,right,buyerBasis⟩

private def missingCollections := review .missing "earnoutCollectionRecords" "§453, Reg. §15a.453-1(c)"
          "supply collection-year records to determine recognized gain and the buyer's basis posting"

private def taxablePostings (x : Exchange) (reviewPooledLosses := false) (reviewCourtLosses := false)
    (unsettledForeignOwner : Option Nat := none) (reviewPreferredLosses := false) :
    Except FormationReview (List TaxableSettlement) :=
  x.parties.mapM fun p => do
    let owner := x.international.bind fun f => f.owners.find? (·.owner == p.id)
    let (expenses,issue) ← match taxableExpenses x.date p with
      | .ok result => pure (result,none)
      | .error r => if r.scaleFactor == 1 && (r.kind == .missing || r.kind == .gap)
        then pure (none,some r) else throw r
    let mut installments := []
    let mut contingentSales := []
    let mut closedContingentLosses : List ClosedContingentLossPosting := []
    let mut controlledSales := []
    let mut controlledCash := []
    let mut saleYearCash := []
    let mut collectionYears := []
    let mut earnoutReviews := []
    for e in p.earnouts.getD [] do
      let some l := p.lots.find? (·.id == e.lot) | throw contingentIssue
      if standaloneMissingEarnoutPrice p e then
        earnoutReviews := (l.id,contingentClosingPriceMissing) :: earnoutReviews
        continue
      if let some evidence := e.closedLoss then
        closedContingentLosses := closedContingentLosses ++ [← postClosedContingentLoss e evidence x.date l.value l.basis]
        continue
      if e.barred453g then
        let note := p.purchaseNote.bind fun n => n.lots.find? (·.lot == l.id)
        let face := note.elim 0 FinancedLot.principal
        let nonqualifyingDebt := note.elim 0 FinancedLot.otherDebt
        let closingCash := e.fixedCashAtClosing
        -- The at-par note is fixed consideration under clause (i). Its later
        -- principal repayments are excluded from the contingent ledger.
        -- Assumed nonqualifying debt counts as fixed payment at closing.
        let e := {e with
          fixedCashAtClosing := e.fixedCashAtClosing.map (fun cash => cash + face + nonqualifyingDebt),
          sellingCosts := e.sellingCosts + note.elim 0 FinancedLot.sellingCosts,
          recapture := e.recapture + note.elim 0 FinancedLot.recapture}
        validateEarnout e (x.date/10000) l.value l.basis (requireCollectionRecords := false)
          (otherClosingConsideration := earnoutClosingStock p e)
        match controlledContingentClosing p e l with
        | .ok (some closing) => controlledSales := controlledSales ++ [closing]
        | .ok none =>
          if controlledCashRightTerms p e l && e.recapture == 0 &&
              p.expenseSchedule.isNone && p.deductibleDebt == 0 then
            controlledCash := controlledCash ++ [relatedClosingCash l.id l.basis e.sellingCosts p.cash]
            if owner.isNone && e.qualifyingDebt == 0 && p.purchaseNote.isNone &&
                rightsValue p == 0 && (p.earnouts.getD []).length == 1 then
              if let some y := e.years.head? then
                saleYearCash := saleYearCash ++
                  [relatedSaleYearCash l.id y.year p.cash y.principal l.basis e.sellingCosts]
              if e.tracedUnvaluedRight then
                collectionYears := collectionYears ++
                  relatedContingentCollectionYears l.id (x.date/10000) p.cash l.basis e.sellingCosts e.years
          let fixed := closingCash.orElse fun _ =>
            if controlledCashRightTerms p e l then some p.cash else none
          if controlledAllocationUnsupported e (x.date/10000) l.basis (fixed.getD 0 + face + nonqualifyingDebt) then
            earnoutReviews := (l.id,controlledAllocationIssue) :: earnoutReviews
          else if let some fixedPrice := fixed then
            if e.years.isEmpty then
              earnoutReviews := (l.id,missingCollections) :: earnoutReviews
            else
              let sale ← postControlledFinancedFlows e (x.date/10000) l.basis (fixedPrice + nonqualifyingDebt) face
              let sale := {sale with years := controlledInterestYears e sale (note.elim [] FinancedLot.receipts)}
              contingentSales := contingentSales ++ [sale]
              if e.buyerRightCost.any (· > 0) then
                earnoutReviews := (l.id,{controlledAllocationIssue with
                  -- Only the seller's corresponding inclusion permits
                  -- buyer basis. A book estimate for the unvalued right
                  -- does not identify an included amount.
                  message := "under §453(g)(1)(B)–(C) and §1012, reconcile the asserted positive buyer closing cost with the amount included by the seller: allocate established consideration already included, or defer basis for wholly contingent payments until the corresponding inclusion"}) :: earnoutReviews
              else if sale.buyerCostAtClosing.isNone then
                earnoutReviews := (l.id,review .missing "controlledContingentBuyerCost" "§1012, §453(g)(1)(B)(ii)"
                  "establish buyer closing cost excluding unreceived contingent principal") :: earnoutReviews
          else
            earnoutReviews := (l.id,review .missing "controlledFixedConsideration" "§453(g)(1)(B)"
              "identify the fixed consideration attributable to this parcel independently of the contingent right's value") :: earnoutReviews
        | .error why => earnoutReviews := (l.id,why) :: earnoutReviews
        continue
      if e.years.isEmpty then
        validateEarnout e (x.date/10000) l.value l.basis (requireCollectionRecords := false)
          (otherClosingConsideration := earnoutClosingStock p e)
        earnoutReviews := (e.lot,missingCollections) :: earnoutReviews
      else
        contingentSales := contingentSales ++
          [← postEarnout e (x.date/10000) l.value l.basis (earnoutClosingStock p e)]
    let mut conditionalNoteReviews := []
    if let some n := p.purchaseNote then
      if let some s := p.expenseSchedule then
        validateConditionalAllocations s (p.lots.map fun a => (a.id,a.value))
      for l in n.lots do
        if (p.earnouts.getD []).any (fun e => e.lot == l.lot && e.barred453g) then continue
        let some asset := p.lots.find? (·.id == l.lot) | throw qualifiedNoteIssue
        if n.principal == 0 && p.expenseSchedule.isSome then
          let proceeds := expenses.bind fun (_,rows) => do
            let row ← rows.find? (·.lot == l.lot)
            if row.closing.proceeds.lower == row.closing.proceeds.upper then
              some row.closing.proceeds.lower
            else none
          if let some price := proceeds then
            let recapture := min l.recapture (price - (asset.basis+l.sellingCosts))
            let closing ← taxableInstallment {l with recapture} x.date price asset.basis
            installments := installments ++ [{closing with method := "current"}]
          else if l.recapture > 0 then
            conditionalNoteReviews := (l.lot,review .missing "closingExpenseRecapturePrice" "§§1001, 1245, 1250"
              "establish the price included at closing to complete the taxable disposition with its recapture record") :: conditionalNoteReviews
          continue
        if let some s := p.expenseSchedule.filter (fun s => s.obligations.any (·.conditional)) then
          let conditionalSale : Except FormationReview (Option EarnoutPosting) := do
            let (ceiling,tranches) ← conditionalTranches s (p.lots.map fun a => (a.id,a.value)) l.lot asset.value
            if tranches.isEmpty then return none
            if owner.isSome then throw contingentIssue
            let buyerCost := do
              let (_,rs) ← expenses
              let r ← rs.find? (·.lot == l.lot)
              let bounds := r.closing.corporateBasis
              if bounds.lower == bounds.upper then some bounds.lower else none
            return some (← postConditionalNote s ceiling tranches l x.date asset.value asset.basis buyerCost)
          match conditionalSale with
          | .ok (some sale) => contingentSales := contingentSales ++ [sale]
          | .ok none => installments := installments ++ [← taxableInstallment l x.date asset.value asset.basis]
          | .error r =>
            if r.scaleFactor == 1 && (r.kind == .missing || r.kind == .gap) then
              conditionalNoteReviews := (l.lot,r) :: conditionalNoteReviews
            else throw r
        else
          let posting ← taxableInstallment l x.date asset.value asset.basis
          installments := installments ++ [if n.principal == 0 then {posting with method := "current"} else posting]
    let issued := (p.distributedAssets.getD []).map (·.post false)
    let corporateBootRealized := if p.distributedAssets.isSome then some (issued.map (·.corporateRealized)).sum
      else if tangibleBoot p == 0 then some 0
      else p.bootBasisToCorporation.map fun basis => (tangibleBoot p : Int) - basis
    let corporateBootRealizedReview := if corporateBootRealized.isSome then none else
      some (review .missing "taxableBootBasis" "§1001" "supply the adjusted basis of corporate property exchanged as boot")
    let mut assets := []
    let mut internationalSales := []
    let mut cashLosses := []
    let mut assetLossReviews := []
    for lot in p.lots do
      if conditionalNoteReviews.any (·.1 == lot.id) || earnoutReviews.any (·.1 == lot.id) then continue
      if let some sale := controlledSales.find? (·.lot == lot.id) then
        if let some basis := sale.buyerPropertyBasis then
          assets := assets ++ [(lot.id,Int.ofNat sale.ordinaryGain1239,basis)]
        continue
      if let some sale := closedContingentLosses.find? (·.lot == lot.id) then
        if let some cost := sale.buyerInitialBasis then
          assets := assets ++ [(lot.id,sale.closingRecognized,cost)]
        continue
      if let some sale := contingentSales.find? (·.lot == lot.id) then
        if let some cost := sale.buyerCostAtClosing then
          assets := assets ++ [(lot.id,Int.ofNat sale.closingGain,cost)]
        continue
      let financed := installments.find? (fun i => i.lot == lot.id)
      let costRow := expenses.bind fun (_,rs) => rs.find? (fun r => r.lot == lot.id)
      let gain := if issue.isSome then none else financed.map (·.closingGain) |>.orElse fun _ =>
        match costRow with
        | none => some ((lot.value : Int)-lot.basis)
        | some r => if r.closing.realizedLower == r.closing.realizedUpper then some r.closing.realizedLower else none
      let basis := if issue.isSome then none else match costRow with
        | none => some lot.value
        | some r => if r.closing.corporateBasis.lower == r.closing.corporateBasis.upper then some r.closing.corporateBasis.lower else none
      let profile := owner.bind fun o => o.lots.find? (·.lot == lot.id)
      let financing := profile.bind (·.debtFinancedBefore)
      let actualRatio := financing.filter (·.appliesToActualSale == some true)
      let subject := match actualRatio with
        | some d => if d.taxableWeight == 0 then some false else if d.taxableWeight == d.totalWeight then some true else none
        | none => (profile.bind (·.actualSaleSubject)).orElse fun _ =>
            if financing.isNone && owner.all (·.usPerson) then some true else none
      let usGain ← match actualRatio, gain with
        | some d, some g => do
          let amount ← allocate g.natAbs d.taxableWeight d.totalWeight
          pure (some (if g < 0 then -(amount : Int) else (amount : Int)))
        | _, _ => pure (if subject == some false || gain == some 0 then some 0 else if subject == some true then gain else none)
      let loss := usGain.any (· < 0)
      let allowed := p.allowableLossLots.contains lot.id
      let denied := (p.section267CashLossLots.getD []).contains lot.id
      if denied && (usGain.any (· ≥ 0) || costRow.any (fun r => r.closing.realizedLower ≥ 0)) then throw cashLossFacts
      let unresolvedLoss := loss && !allowed && !denied
      let missingLoss := review .missing "allowableLoss" "§351(a)" "taxable loss: establish related-party and other loss disallowances"
      if loss && (cashAssetSeller x p || stocklessRightsPurchase x p) then
        let amount := (usGain.getD 0).natAbs
        cashLosses := cashLosses ++ [⟨lot.id,-(amount : Int),basis,
          if allowed then some amount else if denied then some 0 else none,
          if unresolvedLoss then some missingLoss else none⟩]
      else if unresolvedLoss && owner.isNone then
        if ((reviewCourtLosses || unsettledForeignOwner == some p.id) && expenses.isNone) ||
            (reviewPreferredLosses && p.stockValue == 0 && p.nonqualifiedPreferred > 0 && expenses.isNone) ||
            (reviewPooledLosses && p.completeZeroShareTrace &&
            (p.pooledZeroValuePrice.isSome || (expenses.isNone && p.otherBoot > 0))) then
          if let (some realized, some corporateBasis) := (usGain,basis) then
            assetLossReviews := assetLossReviews ++ [⟨lot.id,realized,corporateBasis,missingLoss⟩]
        else if expenses.isNone then throw missingLoss
      let recognized := if loss && denied then some 0 else if unresolvedLoss then none else usGain
      if owner.isSome then
        let disposition : Option IPReturnPosting ← match profile.map InternationalLot.rule with
          | some (.returningIntangible prior facts) =>
            some <$> facts.post prior x.date lot.value lot.basis .taxableExchange (lot.value-lot.basis) (lot.value-prior.formerBasis)
          | _ => pure none
        internationalSales := internationalSales ++ [⟨lot.id,subject,gain,recognized,basis,disposition⟩]
      if let (some amount,some b) := (recognized,basis) then assets := assets ++ [(lot.id,amount,b)]
    let bootBasis := do
      if !conditionalNoteReviews.isEmpty || !earnoutReviews.isEmpty then none else
        let amounts ← contingentSales.mapM (·.fixedNoteBasisAtIssue)
        some (rightsValue p + tangibleBoot p + (installments.map (·.issueNoteBasis)).sum +
          (controlledSales.map (·.sellerRightBasis)).sum + (closedContingentLosses.map (·.rightBasis)).sum + amounts.sum)
    let issuer ← issuerDebtPosting p false
    let bond := issuer.bind (·.security)
    let couponStockBasis := bond.elim p.accruedInterest fun b =>
      let earlyBasis := if b.treatment == .principalOutstanding then 0 else
        b.purchasedArrearsRetirement.elim 0 (·.stockBasis)
      b.propertyStockBasis + b.excludedInterestStock + earlyBasis
    let realized := if owner.isNone && p.expenseSchedule.isNone && p.deductibleDebt == 0 &&
        p.stockValue+p.cash+p.otherBoot+p.nonqualifiedPreferred+p.debt == (p.lots.map (·.value)).sum then
      p.lots.filterMap fun l => do
        if (p.earnouts.getD []).any (fun e => e.lot == l.id && e.barred453g) &&
            !controlledSales.any (·.lot == l.id) then none else
        let costs ← (p.purchaseNote.bind fun n => (n.lots.find? (fun f =>
          f.lot == l.id)).map (·.sellingCosts)).orElse (fun _ =>
            p.earnouts.bind fun es => (es.find? (·.lot == l.id)).map (·.sellingCosts))
        return (l.id,(l.value : Int) - l.basis - costs)
      else []
    return (⟨p.id,assets,p.stockValue + p.nonqualifiedPreferred + p.closingServiceIncome + p.nonsecurityClaim + couponStockBasis,p.closingServiceIncome,bootBasis,corporateBootRealized,[],0,[],p.propertyIssueClasses.map (fun c => (c.stockClass,c.shares,c.value)), issuer,expenses.map Prod.fst,expenses.map Prod.snd,issue,installments,internationalSales,contingentSales,conditionalNoteReviews.reverse,issued,cashLosses,[],p.servicePostings x.date,[],realized,earnoutReviews.reverse,none,none,controlledSales,controlledCash,assetLossReviews,corporateBootRealizedReview,saleYearCash,collectionYears,closedContingentLosses⟩ : TaxableSettlement)

private def taxableExchange (x : Exchange) (reason : String) : Except FormationReview FormationResult :=
  FormationResult.taxable reason <$> taxablePostings x

private def undoShareholderDelivery (held : Holding) (distributed : Nat) : Holding :=
  {held with shares := held.shares - distributed}

/-- Reversing the target distribution leaves the separately acquired old block
and its voting rights with the buyer. -/
theorem undoShareholderDelivery_overlap (held : Holding) (old issued : Nat)
    (total : held.shares = old + issued) :
    (undoShareholderDelivery held issued).shares = old ∧
    (undoShareholderDelivery held issued).votesPerShare = held.votesPerShare := by
  simp [undoShareholderDelivery, total]

private def distributedIssueSharesIssue := review .invalid "distributedIssueShares" "§351(c)(1)"
  "the total deliveries of identified new stock exceed the shares of that class received in this exchange"

private def controlTable (x : Exchange) : Except FormationReview (List Holding) := do
  if let some table := x.qualified355ControlTable then
    if !x.distributions.isEmpty then throw (review .invalid "conflictingControlTables" "§351(c)" "choose one §351(c) adjustment")
    return table
  let mut table := x.holdings
  if !(table.map (fun h => (h.owner,h.stockClass))).Nodup then throw (review .invalid "duplicateHolding" "§351(a)" "combine each owner's class holdings")
  for d in x.distributions do
    let owner := x.parties.find? (fun p => p.id == d.corporateTransferor && !p.lots.isEmpty)
    if owner.isNone || d.corporateTransferor == d.shareholder || d.shares == 0 then
      throw (review .invalid "badDistribution" "§351(c)(1)" "invalid corporate distribution")
    -- Only shares received in this exchange qualify for the adjustment. A
    -- corporate transferor may also own older shares of the same class.
    if let some p := owner then
      let issued := p.propertyIssueClasses.filter (·.stockClass == d.stockClass)
      let completeIssue := p.completeZeroShareTrace && (p.issuedClasses.map (·.value)).sum == p.stockValue
      if (!issued.isEmpty || completeIssue) && p.issuerDebtFacts.isNone && p.services + p.nonqualifiedPreferred +
          p.nonsecurityClaim + p.accruedInterest == 0 && p.preferredIssues.isEmpty &&
          x.founderTransfers.isEmpty && x.cashUnderwritings.isEmpty then
        let delivered := x.distributions.filter fun row => row.corporateTransferor == p.id &&
          row.stockClass == d.stockClass
        if (delivered.map (·.shares)).sum > (issued.map (·.shares)).sum then
          throw distributedIssueSharesIssue
    let some held := table.find? (fun h => h.owner == d.shareholder && h.stockClass == d.stockClass)
      | throw (review .invalid "missingDistributedClass" "§351(c)(1)" "distributed class absent from shareholder's holdings")
    if held.shares < d.shares then throw (review .invalid "excessDistribution" "§351(c)(1)" "distribution exceeds shareholder holdings")
    let alreadyHeld := table.any (fun h => h.owner == d.corporateTransferor && h.stockClass == d.stockClass)
    table := table.map fun h =>
      if h.stockClass != d.stockClass then h
      else if h.owner == d.shareholder then undoShareholderDelivery h d.shares
      else if h.owner == d.corporateTransferor then {h with shares := h.shares+d.shares}
      else h
    if !alreadyHeld then table := {held with owner := d.corporateTransferor, shares := d.shares} :: table
  return table.filter (fun h => h.shares > 0)

/-- At the companion issue the target holds the new merger shares.
Reconstruct that view using only the plan's identified distributions. -/
def directMergerIssueHoldings (x : Exchange) (target stockClass : Nat)
    (holders : List MergerHolderPosting) : Except FormationReview (List Holding) := do
  let dists := (holders.filter (·.sharesReceived > 0)).map fun h =>
    (⟨target,h.owner,stockClass,h.sharesReceived,none⟩ : ShareDistribution)
  controlTable {x with distributions := dists, qualified355ControlTable := none}

private def checkTransferorIds (x : Exchange) : Except FormationReview Unit := do
  if x.parties.isEmpty || !(x.parties.map (·.id)).Nodup then throw (review .invalid "transferorIdentity" "§351(a)" "invalid or duplicate transferor")
  if !(x.parties.flatMap (fun p => p.lots.map (·.id))).Nodup then throw (review .invalid "lotIdentity" "§351(a)" "repeated asset lot")

private def validateZeroHistory (date lastDate : Nat) (l : Lot) (priorLoss : Option PriorLotLoss) :
    Except FormationReview Unit := do
  if !calendarDate l.acquired || !calendarDate lastDate || l.acquired > lastDate || lastDate > date then
    throw (review .invalid "zeroValueDates" "§351(a)" "acquisition, title event and exchange dates must be valid and ordered")
  if let some loss := priorLoss then
    if !calendarDate loss.date || loss.date < l.acquired || loss.date > lastDate ||
        loss.amount == 0 || loss.amount > loss.basisBefore ||
        ((loss.basisBefore : Int) - loss.amount + loss.laterAdjustment.getD 0) != l.basis then
      throw (review .invalid "priorLossBasis" "§165, §1016" "the date, amount and adjustments of a prior loss must reconcile to the entered adjusted basis")

private def prepareZeroValueLots (date : Nat) (p : Transferor) : Except FormationReview Transferor := do
  let facts := p.zeroValueFacts.getD []
  if !(facts.map (·.lot)).Nodup || !facts.all (fun f => p.lots.any (fun l => l.id == f.lot && l.value == 0)) then
    throw (review .invalid "zeroValueReference" "§351(a)" "identify each zero-value lot once, under its owner")
  let mut removed := []
  for l in p.lots.filter (fun l => l.value == 0) do
    let some f := facts.find? (fun f => f.lot == l.id)
      | throw (review .missing "zeroValueTitle" "§351(a)" "identify whether the right was conveyed or previously extinguished")
    let lastDate := match f.title with
      | .conveyed | .exchangedForStock .. | .exchangedForStockAsPackage .. => date
      | .extinguished d | .abandoned d _ _ => d
    validateZeroHistory date lastDate l f.priorLoss
    if let .extinguished _ := f.title then
      if l.basis != 0 || p.debtAllocation.any (fun (id,n) => id == l.id && n > 0) then
        throw (review .invalid "extinguishedLot" "§351(a)" "an extinguished right carries no remaining basis or assumed debt into the exchange")
      removed := l.id :: removed
  let lots := p.lots.filter (fun l => !removed.contains l.id)
  return {p with
    lots, expenseSchedule := p.expenseSchedule.map (·.keepLots (lots.map (·.id))),
    purchaseNote := p.purchaseNote.bind (·.keepLots (lots.map (·.id))),
    debtAllocation := p.debtAllocation.filter (fun (id,_) => !removed.contains id),
    allowableLossLots := p.allowableLossLots.filter (fun id => !removed.contains id)}

private def courtPlanGap := review .gap "partialBankruptcy" "§351(e)(2)" "determine the treatment of unallocated shares or interacting court-plan legs"

private def validateExchangeContext (x : Exchange) (priorCashSale : Bool := false) : Except FormationReview Unit := do
  if !calendarDate x.date then throw (review .invalid "invalidDate" "§351(a)" "invalid formation date")
  if x.date / 10000 != 2025 && !(priorCashSale && x.date / 10000 == 2024) then throw (review .scope "formationDate" "§351(a)" "formation version covers tax year 2025")
  if let reason :: _ := x.unresolved then throw (review .missing "callerFinding" "§351(a)" reason)
  if x.integration == .unresolved then throw (review .missing "integratedOwnership" "§351(a)" "identify each binding agreement, the sequence of closings, and ownership immediately after each relevant issue or disposition")
  if x.agreementDate.any (fun d => !calendarDate d || d > x.date) then throw (review .invalid "badAgreementDate" "§351(a)" "invalid agreement date")
  if x.integration != .independent && x.agreementDate.isNone then throw (review .missing "agreementDate" "§351(a)" "establish the date of the binding agreement")

/-- A separately priced cash purchase and ordinary operating-property issues
can share a transferee without sharing consideration or deemed shares. -/
private def separateForeign304OperatingIssue (x : Exchange) (a : RelatedAcquisition) : Bool :=
  x.integration == .independent && x.stockSaleSeries.isNone && x.foreignAssetTransfer.isNone &&
    x.priorShareSurrender.isNone && x.inKindRedemption.isNone && x.stockConduitRedemption.isNone &&
    x.soleOwnerContribution.isNone && x.awardPropertySubscription.isNone &&
    x.distributions.isEmpty && x.qualified355ControlTable.isNone &&
    x.ordinary355ControlTable.isNone && x.distributor355.isNone &&
    x.international.any (fun f => f.foreignAcquirer && f.branchTransfers.isNone) &&
    a.separateCashPrice.isSome && a.separateNotePrice.isNone && a.additionalTargetLots.isNone &&
    !a.ratableCashExchange.getD false && a.bankFormation.isNone && a.proprietaryGroup.isNone &&
    x.parties.any (fun p => p.lots.any (·.id != a.lot)) &&
    x.parties.all (fun p =>
      let operating := p.lots.filter (·.id != a.lot)
      (if p.id == a.owner then a.separateCashPrice == some p.cash else p.cash == 0) &&
      p.stockValue == (operating.map (·.value)).sum &&
      (!operating.isEmpty || p.id == a.owner) &&
      operating.all (fun l => l.value > 0 && (match l.exposure with | .operating _ => true | _ => false)) &&
      p.otherBoot+p.nonqualifiedPreferred+p.debt+p.deductibleDebt+p.services+
        p.nonsecurityClaim+p.accruedInterest == 0 &&
      p.issuerDebtFacts.isNone && p.issuerPurchaseRights.isNone &&
      p.purchaseNote.isNone && (p.earnouts.getD []).isEmpty && p.expenseSchedule.isNone &&
      p.issuedClasses.all (·.value > 0) && p.preferredIssues.isEmpty &&
      p.zeroValueFacts.isNone && p.operatingPurchaseDebt.isNone && p.propertyBarters.isNone &&
      p.restrictedServiceAwards.isNone && p.investmentContract.isNone && p.investmentContractLots.isNone &&
      p.debtAllocation.isEmpty && !p.nominalForQualification && !p.avoidance)

private def missingRelatedSeller := review .invalid "relatedSeller" "§304(a)" "seller absent from the exchange"
private def missingRelatedLot := review .invalid "relatedStockLot" "§304(a)" "stock lot absent from the seller's contributions"
private def invalidInternationalOwners := review .invalid "internationalOwners" "§367, §362(e)" "identify each transferor and its jurisdiction exactly once"
private def invalidInternationalProperty := review .invalid "internationalProperty" "Reg. §§1.362-3, 1.362-4" "reconcile each asset and the wholly foreign exception with the identified taxpayers"

private def missingInternationalFacts := review .missing "internationalFacts" "§367, §362(e)"
  "identify acquirer jurisdiction, transferors and hypothetical sale taxability by asset"

private def validateInternational (x : Exchange) : Except FormationReview Unit := do
  let some f := x.international | do
    if x.foreignParty then throw missingInternationalFacts
    return
  if f.additionalRegime || x.reorganizationPlan || x.bankruptcyStockForDebt ||
      !x.founderTransfers.isEmpty || !x.cashUnderwritings.isEmpty then throw foreignInteraction
  match x.relatedAcquisition, f.notice304 with
  | some a,notice =>
    -- A notice or choice of consideration cannot cure a missing party or
    -- parcel. Reconcile these references before applying any §367 analysis.
    let some p := x.parties.find? (·.id == a.owner) | throw missingRelatedSeller
    let some l := p.lots.find? (·.id == a.lot) | throw missingRelatedLot
    let some o := f.owners.find? (·.owner == a.owner) | throw invalidInternationalOwners
    let some row := o.lots.find? (·.lot == a.lot) | throw invalidInternationalProperty
    let split := separateForeign304OperatingIssue x a
    if !split && (notice.isNone || x.parties.length != 1 || f.owners.length != 1) then
      throw foreignInteraction
    -- Keep the entire possible §362(e)(1) importation pool in the
    -- operating leg. Section 362(e)(2) is tested separately by transferor;
    -- where the same transferor appears twice, neither issue may carry a
    -- loss that could net against gain in the other issue.
    if split && (row.importWeight.1 != 0 ||
        (p.lots.length > 1 && p.lots.any (fun l => l.basis > l.value))) then
      throw foreignInteraction
    if !f.foreignAcquirer || !o.usPerson || a.route != .brotherSister ||
        (!split && (p.lots.length != 1 || o.lots.length != 1 || p.stockValue > 0)) ||
        p.cash != l.value || p.otherBoot+p.nonqualifiedPreferred+p.debt+p.deductibleDebt+
        p.services+p.nonsecurityClaim+p.accruedInterest != 0 || !a.debts.isEmpty || p.issuerDebtFacts.isSome ||
        a.redemption.bind RedemptionFacts304.exchangeTreatment != some false ||
        !(match row.rule with | .stock _ => true | _ => false) then throw foreignInteraction
  | none,some _ => throw (review .invalid "orphanForeignRedemption" "§304(a)(1), §367" "identify the related stock acquisition for this foreign redemption record")
  | none,none => pure ()
  let recipients := f.owners.flatMap fun o => o.lots.filterMap fun r => match r.rule with
    | .returningIntangible _ facts => some (facts.recipient.id, facts.recipient.kind)
    | _ => none
  if recipients.eraseDups.length > 1 then
    throw (review .invalid "ipReturnAcquirer" "§351(a)" "identify a single domestic transferee corporation for all returning assets")
  let ids := f.owners.map (·.owner)
  let ⟨ownersCovered⟩ ← (if valid : ids.Nodup ∧ ids.length = x.parties.length ∧
      (x.parties.all (fun p => ids.contains p.id)) = true ∧
      (f.owners.all (fun o => x.parties.any (·.id == o.owner))) = true then
      pure ⟨valid.2.2.2⟩
    else throw invalidInternationalOwners
    : Except FormationReview (PLift (f.owners.all (fun o => x.parties.any (·.id == o.owner)) = true)))
  for h : o in f.owners do
    let p := (x.parties.find? (·.id == o.owner)).get (by
      simpa only [List.isSome_find?] using List.all_eq_true.mp ownersCovered o h)
    let lots := o.lots.map (·.lot)
    let ⟨coverage⟩ ← (if valid : lots.Nodup ∧ lots.length = p.lots.length ∧
        (p.lots.all (fun l => lots.contains l.id)) = true ∧
        !(o.outsideLossException && (o.usPerson || !f.foreignAcquirer)) then
        pure ⟨valid.2.2.1⟩
      else throw invalidInternationalProperty
      : Except FormationReview (PLift (p.lots.all (fun l => lots.contains l.id) = true)))
    for h : l in p.lots do
      let row := (o.lots.find? (fun a => l.id == a.lot)).get (by
        simpa only [List.isSome_find?, lots, List.contains_map] using List.all_eq_true.mp coverage l h)
      if let some d := row.debtFinancedBefore then
        if d.totalWeight == 0 then throw (review .scope "zeroAverageBasis514" "§514(a), (c)(7)" "the debt-financed disposition ratio requires a positive average adjusted basis")
        if row.subjectBefore != (d.taxableWeight == d.totalWeight) || (d.appliesToActualSale == some true && row.actualSaleSubject.any
            (fun b => if b then d.taxableWeight != d.totalWeight else d.taxableWeight != 0)) then
          throw (review .invalid "debtFinancedTaxability" "Reg. §§1.514(a)-1, 1.362-3(d)(4)" "reconcile whole-sale taxability findings with the debt-financed percentage")
      let outbound := match row.rule with | .noOutboundTransfer | .returningIntangible .. => false | _ => true
      if outbound != (o.usPerson && f.foreignAcquirer) then
        throw (review .invalid "outboundDirection" "§367(a)" "classify property under an outbound rule only when transferred by a US person to a foreign corporation")
      if let some part := row.partialGRASale then
        let earnings := part.section1248Earnings.getD []
        let domesticTarget := match row.rule with | .stock t => t.domesticTarget.isSome | _ => false
        if row.completeGRASale.isSome || part.disposedShares == 0 ||
            part.transferredShares ≤ part.disposedShares ||
            part.transferredBlockMarketValue < part.disposedMarketValue ||
            !(earnings.map (·.year)).Nodup ||
            earnings.any (fun e => e.year < x.date / 10000 || e.year > part.date / 10000 ||
              (domesticTarget && e.attributableEarnings > 0)) then
          throw (review .invalid "graPartialSaleValues" "Reg. §1.367(a)-8(c)(1)(i), (j)(1)"
            "reconcile the single partial sale to both contemporaneous block values and any applicable section 1248 amount")
      let event := row.completeGRASale.orElse fun _ => row.partialGRASale.map fun sale =>
        ⟨sale.date,sale.electEventYear,sale.afterInitialTransferOnSameDay⟩
      if let some event := event then
        let relies := match row.rule with | .stock t => t.reliesOnAgreement | _ => false
        if !relies || !calendarDate event.date || event.date < x.date ||
            (event.date == x.date && event.afterInitialTransferOnSameDay == some false) ||
            x.relatedAcquisition.isSome || x.integration != .independent then
          throw (review .invalid "graCompleteSaleFacts" "Reg. §1.367(a)-8(c), (j)(1)"
            "reconcile the direct sale of the transferred stock with the original gain recognition agreement")
      match row.rule with
      | .special => throw foreignInteraction
      | .stock t =>
        if l.exposure.stockIssuer?.isNone || !t.investorAfter.valid ||
            t.domesticTarget.any (fun a => !a.usReceived.valid || !a.controlGroup.valid) then
          throw (review .invalid "outboundStockFacts" "Reg. §1.367(a)-3" "identify the stock issue and valid vote and value measurements under the applicable attribution rules")
      | .returningIntangible prior facts =>
        if o.usPerson || f.foreignAcquirer || facts.foreignOwner != o.owner ||
            facts.recipient.kind == .foreignPerson || x.parties.any (·.id == facts.recipient.id) then
          throw (review .invalid "ipReturnParties" "Reg. §1.367(d)-1(f)(3),(4)"
            "identify the foreign transferor of the returning lot and its distinct domestic corporate recipient")
        if facts.recipient.kind == .domesticIndividual || facts.recipient.kind == .otherDomestic then
          throw (review .invalid "ipReturnCorporation" "§351(a)" "a §351 transferee must be a corporation")
        if p.debt > 0 then
          if p.debtAllocation.isEmpty && p.lots.length > 1 then
            throw (review .missing "ipCompanionDebtTrace" "§357, Reg. §1.367(d)-1(f)(4)"
              "identify how the assumed debt is allocated between the returning intangible and the other property")
          validateLotDebt p
        let ordinaryDebt := p.debt == 0 || (!p.avoidance && p.cash+p.otherBoot+p.nonqualifiedPreferred == 0 &&
          p.stockValue > 0 && p.stockValue+p.debt == (p.lots.map (·.value)).sum &&
          p.debtAllocation.all (fun (id,n) => p.lots.any (fun a => a.id == id && n ≤ a.value)))
        if !ordinaryDebt || p.deductibleDebt != 0 || p.purchaseNote.isSome || !(p.earnouts.getD []).isEmpty ||
            l.exposure.stockIssuer?.isSome then throw foreignInteraction
        facts.validate prior x.date
      | .intangible ys | .intangibleHistory ys _ =>
        if let .intangibleHistory _ e := row.rule then
          e.facts.validate ⟨o.owner,x.date,l.basis⟩ e.date
          if ys.any (fun y => y.year ≥ e.date/10000) ||
              (match e.terms with | .stockAndBoot n => n ≥ e.value | _ => false) then
            throw (review .invalid "ipDispositionTerms" "Reg. §1.367(d)-1(f)(4), §351(b)"
              "separate pre-disposition royalties from the disposition year and reconcile boot to a positive stock price")
        if !(ys.map (·.year)).Nodup || ys.any (fun y => y.year < x.date/10000) then
          throw (review .invalid "royaltyYears" "§367(d), §482" "report one arm’s-length charge per year of transferred use, beginning with the transfer year")
        if p.cash+p.otherBoot+p.nonqualifiedPreferred+p.debt+p.deductibleDebt != 0 ||
            l.exposure.stockIssuer?.isSome then throw foreignInteraction
      | .tangible | .inventory =>
        if !(match l.exposure with | .operating _ | .money | .preciousMetal .. => true | _ => false) then throw (review .invalid "outboundAssetClass" "§367(a)(2)" "reconcile the tangible asset classification with its recorded exposure")
      | _ => pure ()

/-- Reg. §1.367(d)-1(f)(4)(ii)(A) substitutes the former basis only for
the patent. Section 357(c) supplies both aggregate gains. Paragraph
(f)(4)(iv)(A) needs the gains attributable to the patent in the two
computations; documenting collateral does not supply those attributions. -/
private def pendingReturningIPDebt (x : Exchange) (p : Transferor) : Option PendingQualifiedGain := do
  let f ← x.international
  guard (!f.foreignAcquirer && p.lots.length > 1 && p.debt > 0 && !p.avoidance && !p.reduceStock &&
    p.cash+p.otherBoot+p.nonqualifiedPreferred+p.deductibleDebt+p.services+
      p.nonsecurityClaim+p.accruedInterest == 0 &&
    p.expenseSchedule.isNone && p.purchaseNote.isNone && p.issuerDebtFacts.isNone &&
    p.issuerPurchaseRights.isNone && p.distributedAssets.all List.isEmpty &&
    p.lots.all (fun l => l.basis ≤ l.value))
  let o ← f.owners.find? (·.owner == p.id)
  -- Removing a pending owner must not change the importation comparison
  -- for anyone else. Section 514 supplies the importation fraction
  -- when a property is only partially taxable before the transfer.
  guard (!o.usPerson && o.lots.all (fun r => r.subjectBefore && r.subjectAfter &&
    r.actualSaleSubject == some true && r.importWeight.1 == 0))
  let [r] := o.lots.filter (fun r => r.rule != .noOutboundTransfer) | none
  let .returningIntangible prior facts := r.rule | none
  guard (facts.route prior.originalUSOwner == .qualifiedDomestic)
  let patent ← p.lots.find? (·.id == r.lot)
  let actualBasis := (p.lots.map (·.basis)).sum
  let hypotheticalBasis := actualBasis-patent.basis+prior.formerBasis
  let actualGain := p.debt-actualBasis
  let hypotheticalGain := p.debt-hypotheticalBasis
  guard (actualGain > 0 || hypotheticalGain > 0)
  let lower := min patent.basis prior.formerBasis
  return {
    owner := p.id
    gain := some ⟨0,false,0,actualGain,actualGain⟩
    settlementReview := {foreignInteraction with message :=
      "attribute the actual and former-basis section 357(c) gains to the patent separately under Reg. §1.367(d)-1(f)(4)(ii)(A),(iv)(A). The patent gain and basis bounds assume nonnegative allocations that conserve each aggregate gain"}
    aggregateStockBasis := some (actualBasis+actualGain-p.debt)
    ordinaryLiabilityParcels := if actualGain == 0 then
      some (p.lots.map fun l => (l.id,l.value,l.basis)) else none
    returningIPLiability := some ⟨patent.id,p.debt,actualBasis,hypotheticalBasis,hypotheticalGain,
      actualGain,hypotheticalGain,lower,lower+max actualGain hypotheticalGain⟩}

private def settleQualifying (x : Exchange) (qualifying : List Transferor) : Except FormationReview (List Settlement) := do
  let some f := x.international | return ← qualifying.mapM (settle x.date)
  let prepared ← qualifying.mapM fun p => do
    let some o := f.owners.find? (·.owner == p.id) | throw foreignInteraction
    -- The other owners' imported losses cannot reset basis in a U.S.
    -- founder's fully taxable domestic assets. Section 362(e)(2) then
    -- uses this owner's own lots under the ordinary settlement rules.
    let domesticNote := !f.foreignAcquirer && o.usPerson &&
      o.lots.all (fun a => a.rule == .noOutboundTransfer && a.subjectBefore && a.subjectAfter)
    -- A foreign transferor's one operating parcel can receive an at-par
    -- purchaser note. With no appreciated property or liabilities, §351(b)
    -- produces no gain to source or defer. Reg. §1.362-3(c)(3) still includes
    -- the provisional inside basis in the transaction-wide importation test.
    let inboundNote := !f.foreignAcquirer && !o.usPerson &&
      (match p.lots,o.lots,p.purchaseNote with
      | [l],[profile],some n => match l.exposure,n.lots with
        | .operating _,[financing] =>
          profile.lot == l.id && financing.lot == l.id &&
          profile.rule == .noOutboundTransfer && !profile.subjectBefore && profile.subjectAfter &&
          profile.debtFinancedBefore.isNone && l.value ≤ l.basis &&
          p.cash+p.debt+p.deductibleDebt+p.nonqualifiedPreferred == 0 && !p.avoidance &&
          p.distributedAssets.isNone && p.expenseSchedule.isNone && p.issuerDebtFacts.isNone &&
          financing.principal > 0 && p.otherBoot == financing.principal &&
          financing.qualifyingDebt+financing.otherDebt+financing.sellingCosts+financing.recapture == 0
        | _,_ => false
      | _,_,_ => false)
    if (p.purchaseNote.isSome && !(domesticNote || inboundNote)) ||
        (p.lots.length > 1 && p.debt > (p.lots.map (·.basis)).sum &&
        o.lots.any (·.rule.currentGain)) then throw foreignInteraction
    let raw ← formationLots x.date p none o.lots
    let imported := (raw.2.1.filter (·.importationProperty)).map fun r =>
      (r.importationAmounts.corporateBasis, r.importationAmounts.marketValue)
    return (p, raw, o.outsideLossException, imported)
  let reset := importationLoss (prepared.flatMap fun (_,_,_,imported) => imported)
  prepared.mapM fun (p,raw,ex,_) => finishSettlement x.date p none raw reset ex

private theorem mappedRows_length (f : α → Except ε β) (rows : List α) {postings : List β}
    (success : rows.mapM f = .ok postings) : postings.length = rows.length := by
  induction rows generalizing postings with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at success
    subst postings
    rfl
  | cons x xs smaller =>
    simp only [List.mapM_cons] at success
    cases first : f x with
    | error e => simp [first, bind, Except.bind] at success
    | ok y =>
      cases tail : xs.mapM f with
      | error e => simp [first, tail, bind, Except.bind] at success
      | ok ys =>
        simp [first, tail, bind, Except.bind, pure, Except.pure] at success
        subst postings
        simp [smaller tail]

private theorem mappedBatches_length (prepare : α → Except ε β)
    (post : List β → β → Except ε γ) (owners : List α) {postings : List γ}
    (success : (owners.mapM prepare >>= fun rows => rows.mapM (post rows)) = .ok postings) :
    postings.length = owners.length := by
  cases initial : owners.mapM prepare with
  | error issue => simp [initial, bind, Except.bind] at success
  | ok rows =>
    simp only [initial, bind, Except.bind] at success
    exact (mappedRows_length _ rows success).trans (mappedRows_length _ owners initial)

private theorem mapM_eq_map_of_successful_rows
    (post : α → Except ε β) (result : α → β) (owners : List α)
    (established : ∀ p ∈ owners, post p = .ok (result p)) :
    owners.mapM post = .ok (owners.map result) := by
  induction owners with
  | nil => rfl
  | cons p tail step =>
    have first := established p (List.mem_cons_self)
    have rest := step (fun q h => established q (List.mem_cons_of_mem p h))
    simp [first, rest, bind, Except.bind, pure, Except.pure]


private def postDomesticQualifyingGain (date : Nat) (pooled : Bool)
    (cash : List (Nat × List (Nat × Nat))) (audit : Transferor → Option Section351Trace)
    (p : Transferor) : Except FormationReview (Settlement ⊕ PendingQualifiedGain) := do
  let t := audit p
  return match (← settleDomesticGain date p pooled ((cash.lookup p.id).getD [])) with
  | .inl q => Sum.inl {q with section351Trace := t}
  | .inr q => Sum.inr {q with section351Trace := t}

private def completeDomesticGain : Settlement ⊕ PendingQualifiedGain → Option Settlement
  | .inl q => some q
  | .inr _ => none

private def pendingDomesticGain : Settlement ⊕ PendingQualifiedGain → Option PendingQualifiedGain
  | .inl _ => none
  | .inr q => some q

private def settleDomesticQualifyingGains (date : Nat) (pooled : Bool)
    (cash : List (Nat × List (Nat × Nat))) (audit : Transferor → Option Section351Trace)
    (owners : List Transferor) : Except FormationReview (List Settlement × List PendingQualifiedGain) := do
  let outcomes ← owners.mapM (postDomesticQualifyingGain date pooled cash audit)
  return (outcomes.filterMap completeDomesticGain, outcomes.filterMap pendingDomesticGain)

/-- Once group qualification and the per-owner facts have been established,
permuting the transferors preserves the domestic branch's actual completed
and pending postings when projected onto an identified owner. -/
theorem domesticQualifyingPostings_permute
    (date : Nat) (pooled : Bool) (cash : List (Nat × List (Nat × Nat)))
    (audit : Transferor → Option Section351Trace)
    {a b : List Transferor} (order : a.Perm b)
    (result : Transferor → Settlement ⊕ PendingQualifiedGain)
    (established : ∀ p ∈ a, postDomesticQualifyingGain date pooled cash audit p = .ok (result p))
    (owner : Nat) :
    ∃ left right : List Settlement × List PendingQualifiedGain,
      settleDomesticQualifyingGains date pooled cash audit a = .ok left ∧
      settleDomesticQualifyingGains date pooled cash audit b = .ok right ∧
      (left.1.filter (·.owner == owner)).Perm (right.1.filter (·.owner == owner)) ∧
      (left.2.filter (·.owner == owner)).Perm (right.2.filter (·.owner == owner)) := by
  have first := mapM_eq_map_of_successful_rows _ _ _ established
  have second := mapM_eq_map_of_successful_rows (postDomesticQualifyingGain date pooled cash audit) result b
    (fun p h => established p (order.mem_iff.mpr h))
  have postings := order.map result
  refine ⟨((a.map result).filterMap completeDomesticGain, (a.map result).filterMap pendingDomesticGain),
    ((b.map result).filterMap completeDomesticGain, (b.map result).filterMap pendingDomesticGain), ?_, ?_, ?_, ?_⟩
  · simp [settleDomesticQualifyingGains, first, bind, Except.bind, pure, Except.pure]
  · simp [settleDomesticQualifyingGains, second, bind, Except.bind, pure, Except.pure]
  · exact (postings.filterMap completeDomesticGain).filter _
  · exact (postings.filterMap pendingDomesticGain).filter _

/-- Every successful qualifying assessment, including an international
loss-importation assessment computed across the group, produces as many postings as transferors. -/
private theorem settleQualifying_length (x : Exchange) (owners : List Transferor)
    {postings : List Settlement} (ok : settleQualifying x owners = .ok postings) :
    postings.length = owners.length := by
  cases foreign : x.international with
  | none =>
    exact mappedRows_length (settle x.date) owners (by simpa [settleQualifying, foreign] using ok)
  | some f =>
    simp only [settleQualifying, foreign] at ok
    exact mappedBatches_length _ _ owners ok

private def contractPriceInvalid := review .invalid "contractPrice" "§351(b),(e), §§358, 362"
  "reconcile the covered cash, property, assumed debt and issued shares to both transfers"
private def contractPriceMissing := review .missing "contractPriceTrace" "§351(b),(e), §§358, 362"
  "identify the covered cash, distributed property, assumed debts or stock classes"

private def validateContractPrice (p : Transferor) : Except FormationReview Unit := do
  let some c := p.investmentContractPrice | return ()
  let some ids := p.investmentContractLots | throw contractPriceInvalid
  if p.investmentContract.isNone || ids.length ≥ p.lots.length || (c.ratableCash == some true && c.cash.isSome) ||
      c.cash.any (· > p.cash) || c.firstAcquiredStock.any (fun order =>
        c.oneCoordinatedClosing == some true || order.closingReference.trimAscii.isEmpty ||
          order.first == .consolidated) ||
      !((c.priorUnpricedStock.getD []).map (·.stockClass)).Nodup ||
      (c.priorUnpricedStock.getD []).any (fun prior =>
        prior.shares == 0 || prior.closingReference.trimAscii.isEmpty ||
          !p.issuedClasses.any (·.stockClass == prior.stockClass)) ||
      !((c.shareCertificates.getD []).map (·.stockClass)).Nodup ||
      (c.shareCertificates.getD []).any (fun cert => cert.consolidationReference.trimAscii.isEmpty ||
        !p.issuedClasses.any (·.stockClass == cert.stockClass)) ||
      c.coveredNonqualifiedPreferred.any (fun n => n > p.nonqualifiedPreferred ||
        (n > 0 && c.independentPreferred == some true)) then throw contractPriceInvalid
  if let some obligations := c.coveredExpenseIds then
    if !obligations.Nodup || p.expenseSchedule.isNone ||
        obligations.any (fun id => !p.expenseSchedule.any (fun s => s.obligations.any (·.id == id))) then
      throw contractPriceInvalid
  if let some rights := c.coveredRights then
    let issued := p.issuerPurchaseRights.getD ⟨0,0⟩
    if rights.stockRights > issued.stockRights || rights.warrants > issued.warrants then throw contractPriceInvalid
  if c.distributedLots.any (fun ls => !ls.Nodup ||
      ls.any (fun id => !(p.distributedAssets.getD []).any (·.lot == id))) then throw contractPriceInvalid
  if c.classValues.any (fun cs => c.classShares.isSome || !(cs.map Prod.fst).Nodup || cs.any (fun (id,n) =>
      n == 0 || !p.issuedClasses.any (fun i => i.stockClass == id && n ≤ i.value))) then throw contractPriceInvalid
  if c.classShares.any (fun cs => !(cs.map Prod.fst).Nodup || cs.any (fun (id,n) =>
      n == 0 || !p.issuedClasses.any (fun i => i.stockClass == id && n ≤ i.shares))) then throw contractPriceInvalid

  -- Even a taxable exchange cannot have paid a component more consideration
  -- than its reconciled gross value. Check both sides using established facts.
  let value := ((p.lots.filter (fun l => ids.contains l.id)).map (·.value)).sum
  let otherValue := ((p.lots.filter (fun l => !ids.contains l.id)).map (·.value)).sum
  let cash ← if c.ratableCash == some true then (if p.cash == 0 then pure (some 0) else some <$> allocate p.cash value (value+otherValue))
    else pure (c.cash.orElse fun _ => if p.cash == 0 then some 0 else none)
  let earnouts := p.earnouts.getD []
  let financed := p.purchaseNote.elim 0 PurchaseNote.principal + (earnouts.map (·.valuedRightAmount)).sum
  let coveredFinanced := p.purchaseNote.elim 0 (fun n => ((n.lots.filter (fun l => ids.contains l.lot)).map (·.principal)).sum) +
    ((earnouts.filter (fun e => ids.contains e.lot)).map (·.valuedRightAmount)).sum
  let boot := match c.distributedLots with
    | some items => some (coveredFinanced + (((p.distributedAssets.getD []).filter
        (fun b => items.contains b.lot)).map (·.value)).sum)
    | none => if p.otherBoot == financed then some coveredFinanced else none
  let debt := if p.debtAllocation.isEmpty then none else
    some ((p.debtAllocation.filter (fun d => ids.contains d.1)).map Prod.snd).sum
  let explicitStock ← match c.classValues,c.classShares with
    | some values,_ => pure (some ((values.map Prod.snd).sum))
    | _,some shares => do
      let values ← p.issuedClasses.mapM fun cl => do
        if cl.shares == 0 then throw contractPriceInvalid
        allocate cl.value ((shares.lookup cl.stockClass).getD 0) cl.shares
      pure (some values.sum)
    | _,_ => pure none
  let known := [(p.cash,cash),(p.otherBoot,boot),(rightsValue p,c.coveredRights.map (·.value)),
                (p.debt,debt),(p.stockValue,explicitStock),
                (p.nonqualifiedPreferred,c.preferredAllocation p.nonqualifiedPreferred)]
  if (known.filterMap Prod.snd).sum > value ||
      (known.filterMap fun (full,part) => part.map (full-·)).sum > otherValue then throw contractPriceInvalid

private def contractBlock (c : IssuedClass) (v : Nat) : ContractStockBlock :=
  let n := c.shares*v
  let g := Nat.gcd n c.value
  ⟨c.stockClass,n/g,c.value/g,v,v⟩

/-- Each class has one price per share. Its two economic portions can divide
a single actual share without altering the corporation's physical cap table. -/
private def contractClasses (p : Transferor) (stock : Nat) (price : ContractPrice) :
    Except FormationReview (List ContractStockBlock × List ContractStockBlock) := do
  if p.issuedClasses.isEmpty then return ([],[])
  if (p.issuedClasses.map (·.value)).sum != p.stockValue || !(p.issuedClasses.map (·.stockClass)).Nodup ||
      p.issuedClasses.any (fun c => c.shares == 0 || c.value == 0) then throw contractPriceInvalid
  let mut covered := []
  let mut rest := []
  for c in p.issuedClasses do
    let v ← match price.classValues,price.classShares with
      | some values,_ => pure ((values.lookup c.stockClass).getD 0)
      | _,some shares => allocate c.value ((shares.lookup c.stockClass).getD 0) c.shares
      | _,_ => if p.issuedClasses.length == 1 then pure stock else throw contractPriceMissing
    if v > c.value then throw contractPriceInvalid
    if v > 0 then covered := covered ++ [contractBlock c v]
    if v < c.value then rest := rest ++ [contractBlock c (c.value-v)]
  if (covered.map (·.value)).sum != stock then throw contractPriceInvalid
  return (covered,rest)

private def wholeClasses (blocks : List ContractStockBlock) : List IssuedClass :=
  if blocks.all (·.shareDenominator == 1) then
    blocks.map (fun b => ⟨b.stockClass,b.shareNumerator,b.value⟩)
  else []

/-- FMV of stock on each of two transfers after charging the identified
nonstock consideration and assumed debt to the covered assets. -/
def contractStockValues (allStock coveredValue coveredNonstock : Nat) : Nat × Nat :=
  let covered := coveredValue-coveredNonstock
  (covered,allStock-covered)

theorem contractStockValues_reconcile (allStock coveredValue otherValue coveredNonstock otherNonstock : Nat)
    (whole : coveredValue+otherValue = allStock+coveredNonstock+otherNonstock)
    (covered : coveredNonstock ≤ coveredValue) (other : otherNonstock ≤ otherValue) :
    let prices := contractStockValues allStock coveredValue coveredNonstock
    prices.1+coveredNonstock = coveredValue ∧ prices.2+otherNonstock = otherValue ∧
      prices.1+prices.2 = allStock := by
  simp only [contractStockValues]
  omega

private def splitContractParty (p : Transferor) (date : Nat) :
    Except FormationReview ((Transferor × List ContractStockBlock) × (Transferor × List ContractStockBlock)) := do
  let price := p.investmentContractPrice.getD {}
  let (coveredExpenses,otherExpenses) ← match p.expenseSchedule with
    | none => if p.deductibleDebt == 0 then pure ([],[]) else throw contractPriceMissing
    | some schedule => do
      let some ids := price.coveredExpenseIds | throw contractPriceMissing
      pure (schedule.obligations.partition fun o => ids.contains o.id)
  let deductible := fun expenses =>
    (expenses.map AssumedExpense.price).sum - expensePreviouslyDeductedPrice expenses
  let some coveredPreferred := price.preferredAllocation p.nonqualifiedPreferred | throw contractPriceMissing
  let ids := p.investmentContractLots.getD []
  let (covered,other) := p.lots.partition (fun l => ids.contains l.id)
  let value := (covered.map (·.value)).sum
  let total := value + (other.map (·.value)).sum
  let cash ← if price.ratableCash == some true then allocate p.cash value total else
    match price.cash with
    | some c => pure c
    | none => if p.cash == 0 then pure 0 else throw contractPriceMissing
  let assets := p.distributedAssets.getD []
  if tangibleBoot p > 0 && (p.distributedAssets.isNone || price.distributedLots.isNone) then throw contractPriceMissing
  let allRights := p.issuerPurchaseRights.getD ⟨0,0⟩
  let coveredRights ← match price.coveredRights with
    | some rights => pure rights
    | none => if allRights.value == 0 then pure ⟨0,0⟩ else throw contractPriceMissing
  let otherRights : IssuerPurchaseRights :=
    ⟨allRights.stockRights-coveredRights.stockRights,allRights.warrants-coveredRights.warrants⟩
  let (coveredBoot,restBoot) := assets.partition (fun a => (price.distributedLots.getD []).contains a.lot)
  -- A note on the other property delivery does not finance these parcels.
  -- The closing cost and recapture records nevertheless follow their lots.
  let retainPriceRecords := fun lots => p.purchaseNote.bind fun n =>
    (n.keepLots lots).orElse fun _ =>
      let rows := n.lots.filter (fun l => lots.contains l.lot)
      if rows.any (fun l => l.sellingCosts + l.recapture > 0) then some {n with lots := rows} else none
  let coveredNote := retainPriceRecords ids
  let restNote := retainPriceRecords (other.map (·.id))
  let (coveredEarnouts,restEarnouts) := splitEarnoutsByLot ids (p.earnouts.getD [])
  let boot := (coveredBoot.map (·.value)).sum + coveredRights.value +
    coveredNote.elim 0 PurchaseNote.principal + (coveredEarnouts.map (·.valuedRightAmount)).sum
  -- At this point all assumed debt is counted. A validated installment
  -- schedule already assigns it to the parcels on which it was assumed.
  let debts ← if !p.debtAllocation.isEmpty || p.debt == 0 then pure p.debtAllocation
    else if let some n := p.purchaseNote then pure (n.lots.map fun l => (l.lot,l.qualifyingDebt+l.otherDebt))
    else if let some es := p.earnouts then pure (p.lots.map fun l =>
      (l.id,((es.find? (·.lot == l.id)).map (·.qualifyingDebt)).getD 0))
    else throw contractPriceMissing
  if !debts.isEmpty && (!(debts.map Prod.fst).Nodup ||
      (debts.map Prod.snd).sum != p.debt || debts.length != p.lots.length ||
      debts.any (fun (id,_) => !p.lots.any (·.id == id))) then throw contractPriceInvalid
  let (coveredDebt,restDebt) := debts.partition (fun d => ids.contains d.1)
  let debt := (coveredDebt.map Prod.snd).sum
  let coveredNonstock := cash + boot + debt + coveredPreferred + deductible coveredExpenses
  if coveredNonstock > value || value-coveredNonstock > p.stockValue then throw contractPriceInvalid
  let (stock,otherStock) := contractStockValues p.stockValue value coveredNonstock
  let (cs,rs) ← contractClasses p stock price
  let liability358h := fun expenses =>
    let amount := deductible expenses
    p.nonexcepted358hAmount.bind fun total =>
      if amount == 0 || total == 0 then some 0
      else if amount == p.deductibleDebt || total == p.deductibleDebt then some (min amount total)
      else none
  let part := fun (lots : List Lot) (stockValue cash nonqualifiedPreferred : Nat) (classes : List IssuedClass)
      (debts : List (Nat × Nat)) (bootAssets : List DistributedAsset) (rights : IssuerPurchaseRights)
      (note : Option PurchaseNote) (earnouts : List Earnout) (expenses : List AssumedExpense) =>
    {p with
      lots, stockValue, cash, nonqualifiedPreferred, issuedClasses := classes, debtAllocation := debts,
      allowableLossLots := p.allowableLossLots.filter (fun id => lots.any (·.id == id)),
      section267CashLossLots := p.section267CashLossLots.map (·.filter fun id => lots.any (·.id == id)),
      debt := (debts.map Prod.snd).sum, deductibleDebt := deductible expenses,
      nonexcepted358hAmount := liability358h expenses, transferredBusinessException := none,
      expenseSchedule := if expenses.isEmpty then none else p.expenseSchedule.map (fun s =>
        {(s.keepLots (lots.map (·.id))) with obligations := expenses}),
      otherBoot := (bootAssets.map (·.value)).sum + rights.value + note.elim 0 PurchaseNote.principal +
        (earnouts.map (·.valuedRightAmount)).sum,
      earnouts := if earnouts.isEmpty then none else some earnouts,
      purchaseNote := note,
      issuerPurchaseRights := if rights.value == 0 then none else some rights,
      distributedAssets := p.distributedAssets.map (fun _ => bootAssets),
      bootBasisToCorporation := p.distributedAssets.map (fun _ => (bootAssets.map (·.basis)).sum)}
  let first := part covered stock cash coveredPreferred (wholeClasses cs) coveredDebt coveredBoot coveredRights
    coveredNote coveredEarnouts coveredExpenses
  let second := part other otherStock (p.cash-cash) (p.nonqualifiedPreferred-coveredPreferred)
    (wholeClasses rs) restDebt restBoot otherRights restNote restEarnouts otherExpenses
  for arm in [first,second] do
    if let some schedule := arm.expenseSchedule then
      validateExpenses schedule date arm.deductibleDebt arm.debt (arm.lots.map (·.id))
  return ((first,cs),(second,rs))

/-- Two identified, separately priced land or operating/investment parcels
with actual common stock in both tranches. Receipts and obligations needing
their own characterization remain in the general compound scope. -/
private def Transferor.zeroContractPriceScope (p : Transferor) : Bool :=
  let covered := (p.investmentContractLots.getD [])
  let (historical,current) := (p.lots.filter (·.value > 0)).partition (fun l => covered.contains l.id)
  p.investmentContract.any (·.protects) && historical.length == 1 && current.length == 1 &&
    p.completeZeroShareTrace && p.zeroStockExchanges.length > 0 && p.stockValue > 0 &&
    p.debt + p.deductibleDebt + p.services + p.nonsecurityClaim + p.accruedInterest == 0 &&
    p.expenseSchedule.isNone && p.issuerPurchaseRights.isNone && p.issuerDebtFacts.isNone &&
    p.restrictedServiceAwards.isNone && p.preferredIssues.isEmpty &&
    p.purchaseNote.isNone && p.earnouts.isNone &&
    p.operatingPurchaseDebt.isNone && p.propertyBarters.isNone &&
    p.pooledZeroValuePrice.isNone && !p.reduceStock

private def splitZeroContract (p : Transferor) (date : Nat) :
    Except FormationReview ((Transferor × List ContractStockBlock) × (Transferor × List ContractStockBlock)) := do
  if p.investmentContractPrice.isNone then throw contractPriceMissing
  let covered := p.investmentContractLots.getD []
  if p.zeroStockExchanges.any (fun exchange =>
      exchange.lots.any (fun lot => covered.contains lot != covered.contains exchange.anchor)) then
    throw zeroContractStockAllocation
  let ((first,coveredBlocks),(second,currentBlocks)) ← splitContractParty p date
  if [first,second].any (fun arm => arm.stockValue == 0 || arm.issuedClasses.isEmpty) then
    throw zeroContractStockAllocation
  let keepTrace (arm : Transferor) :=
    {arm with zeroValueFacts := p.zeroValueFacts.map (·.filter fun fact => arm.lots.any (·.id == fact.lot))}
  return ((keepTrace first,coveredBlocks),(keepTrace second,currentBlocks))

/-- When both tranches are qualifying, keep actual consideration on its
parcel but apply §362(e)(2) once to a documented common exchange. A
separately priced sale alone does not establish whether those deliveries
were conditioned on the same issuance. -/
private def settleQualifyingZeroContract (date : Nat) (original covered current : Transferor) :
    Except FormationReview (Settlement ⊕ PendingQualifiedGain) := do
  let price := fun (arm : Transferor) => arm.lots.map fun l =>
    (l.id, if l.value == 0 then 0 else arm.cash + arm.otherBoot + arm.nonqualifiedPreferred)
  let result ← settleDomesticGain date original false (price covered ++ price current)
  if original.investmentContractPrice.any (·.oneCoordinatedClosing == some true) then
    return result
  let .inl common := result | return result
  let first ← settle date covered
  let second ← settle date current
  let separate := first.lots ++ second.lots
  let ranges := common.lots.map fun lot =>
    let other := ((separate.find? (·.lot == lot.lot)).map (·.corporateBasis)).getD lot.corporateBasis
    (⟨lot.lot,min lot.corporateBasis other,max lot.corporateBasis other⟩ : LiabilityBasisRange)
  let sameShareBasis := (first.stockClasses ++ second.stockClasses).all fun (stockClass,shares,basis) =>
    common.stockClasses.any fun (id,n,totalBasis) =>
      stockClass == id && basis * n == totalBasis * shares
  -- When different holding periods could attach to different shares, equal
  -- money amounts alone do not establish the same issue-level stock result.
  let commonHoldingPeriod := (common.lots.map (·.stockAcquired)).eraseDups.length == 1
  let sameBases := ranges.all (fun r => r.lower == r.upper) && sameShareBasis && commonHoldingPeriod &&
    common.aggregateStockBasis == first.aggregateStockBasis + second.aggregateStockBasis
  if sameBases then return result
  let issue := review .missing "zeroContractClosing" "§351(b), §§358,362; Reg. §1.362-4(g)(2)"
    "document whether both priced property deliveries and issuances were conditioned on one closing or establish the separate closing registers"
  return .inr {
    owner := original.id, gain := common.exchangeGain, settlementReview := issue,
    aggregateStockBasis := if common.aggregateStockBasis == first.aggregateStockBasis + second.aggregateStockBasis
      then some common.aggregateStockBasis else none,
    corporateBasisRanges := ranges }

private def unmatchedDistributor := review .invalid "unmatchedDistributor" "§351(c)(2)" "distributor facts require a qualifying distribution"

private def unknownDistributor := review .invalid "unknownDistributor" "§351(c)(2)" "the distributing corporation must be a transferor"

private def distributorIdentity := review .missing "distributorIdentity" "§351(c)(2)" "identify the distributing corporation"

private def ordinaryControlView := review .missing "ordinaryControlView" "§351(c)(2)" "supply ownership after applying §351(c)(1) alone"

private def invalidOrdinaryTable := review .invalid "invalidOrdinaryTable" "§351(c)(1)" "invalid ordinary control view"

private def checkedFormationHoldings (x : Exchange) : Except FormationReview (List Holding) := do
  if !x.bankruptcyStockForDebt && x.bankruptcyStockUsed.isSome then throw (review .invalid "absentPlan" "§351(e)(2)" "stock for debt requires a qualifying court plan")
  if x.qualified355ControlTable.isNone && (x.distributor355.isSome || x.ordinary355ControlTable.isSome) then
    throw unmatchedDistributor
  let table ← controlTable x
  if !(table.map (fun h => (h.owner,h.stockClass))).Nodup then
    throw (review .invalid "duplicateAdjustedHolding" "§351(c)" "duplicate holding in adjusted table")
  checkTransferorIds x
  if table.isEmpty || table.any (fun h =>
      h.shares == 0 || table.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)) then
    throw (review .invalid "invalidClass" "§351(a)" "invalid outstanding share class or voting rights")
  return table

/-- The §351(c)(2) view is personal to the distributor. Validate against
all exchange participants before considering a subset's tax consequences. -/
private def distributionViews (x : Exchange) : Except FormationReview (Option (Nat × List Holding)) := do
  if x.qualified355ControlTable.isSome then
    if x.distributor355.any (fun id => !x.parties.any (fun p => p.id == id)) then
      throw unknownDistributor
    if x.parties.length > 1 then
      let some distributor := x.distributor355 | throw distributorIdentity
      let some ordinary := x.ordinary355ControlTable | throw ordinaryControlView
      if ordinary.isEmpty || !(ordinary.map (fun h => (h.owner,h.stockClass))).Nodup || ordinary.any (fun h =>
          h.shares == 0 || ordinary.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)) then
        throw invalidOrdinaryTable
      return some (distributor,ordinary)
  return none

private def missingIssuedHolding := review .invalid "missingHolding" "§351(a)"
  "missing transferor in the post-exchange cap table"


/-- Property contributors receiving issuer shares, including nonqualified preferred. -/
private def contributingOwners (ps : List Transferor) : List Nat :=
  (ps.filter (fun p => ((!p.lots.isEmpty && (p.stockValue > 0 || p.nonqualifiedPreferred > 0)) ||
    p.establishedZeroExchange || p.pooledZeroCommon || p.datedSecurity.any (·.propertyStock > 0)) &&
    !p.nominalForQualification)).map (·.id)

private def section351Trace (control : Section351Control) (route : Section351Route)
    (p : Transferor) : Section351Trace :=
  { control, route, propertyLots := p.lots.map (·.id), propertyStockValue := p.stockValue,
    issuedPropertyClasses := p.propertyIssueClasses,
    cash := p.cash, otherBoot := p.otherBoot,
    nonqualifiedPreferred := p.nonqualifiedPreferred,
    bootPropertyLots := (p.distributedAssets.getD []).map (·.lot),
    noteFinancedLots := (p.purchaseNote.elim [] (·.lots)).filterMap
      (fun l => if l.principal == 0 then none else some l.lot),
    contingentRightLots := (p.earnouts.getD []).map (·.lot), debt := p.debt,
    deductibleDebt := p.deductibleDebt, liabilityByLot := p.debtAllocation,
    serviceStockValue := p.closingServiceIncome, excludedIssuerClaimStockValue := p.nonsecurityClaim,
    excludedInterestStockValue := p.datedSecurity.elim p.accruedInterest (·.excludedInterest),
    issuerSecurity := p.datedSecurity.map (·.instrument),
    issuerSecurityPropertyStockValue := p.datedSecurity.elim 0 (·.propertyStock) }

private def bindingHoldingKey (h : Holding) : Nat × Nat := (h.owner,h.stockClass)

private def bindingRegisterMatches (entries register : List Holding) : Bool :=
  (register.map bindingHoldingKey).Nodup &&
  register.all (fun h => h.shares > 0 &&
    register.all (fun r => r.stockClass != h.stockClass || r.votesPerShare == h.votesPerShare) &&
    ((entries.filter (fun e => bindingHoldingKey e == bindingHoldingKey h)).map (·.shares)).sum == h.shares) &&
  entries.all (fun e => e.shares == 0 ||
    register.any (fun h => bindingHoldingKey h == bindingHoldingKey e &&
      h.votesPerShare == e.votesPerShare))

-- The initial seller-presence guard excludes new-ledger site 6.
private theorem bindingSellerLookupAfterPresence
    (owners : List Transferor) (seller : Nat) (present : owners.any (·.id == seller) = true) :
    (owners.find? (·.id == seller)).isSome = true :=
  List.isSome_find?.trans present

private theorem memberLEsum (n : Nat) (xs : List Nat) (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst a
      simp
    · have bound := ih h
      simp only [List.sum_cons]
      omega

-- A reconciled original register includes and covers each positive issue
-- entry. Validation adds an entry with the same key and size as every
-- property block, before the check that the sale fits within that block.
private theorem bindingOriginalRegisterCoversIssue
    (entries original : List Holding) (issue : Holding)
    (matched : bindingRegisterMatches entries original = true)
    (inIssue : issue ∈ entries) (positive : 0 < issue.shares) :
    ∃ source, original.find? (fun h => bindingHoldingKey h == bindingHoldingKey issue) = some source ∧
      issue.shares ≤ source.shares := by
  simp only [bindingRegisterMatches, Bool.and_eq_true] at matched
  have cover := List.all_eq_true.mp matched.2 issue inIssue
  simp only [Bool.or_eq_true, beq_iff_eq] at cover
  rcases cover with zero | cover
  · omega
  have keyExists : original.any (fun h => bindingHoldingKey h == bindingHoldingKey issue) = true := by
    rcases List.any_eq_true.mp cover with ⟨h, member, eqn⟩
    simp only [Bool.and_eq_true] at eqn
    exact List.any_eq_true.mpr ⟨h, member, eqn.1⟩
  have found : (original.find? (fun h => bindingHoldingKey h == bindingHoldingKey issue)).isSome = true :=
    List.isSome_find?.trans keyExists
  cases eqn : original.find? (fun h => bindingHoldingKey h == bindingHoldingKey issue) with
  | none => simp [eqn] at found
  | some source =>
    refine ⟨source, rfl, ?_⟩
    have member := List.mem_of_find?_eq_some eqn
    have keyBool : (bindingHoldingKey source == bindingHoldingKey issue) = true :=
      List.find?_some (p := fun h => bindingHoldingKey h == bindingHoldingKey issue) eqn
    have key := beq_iff_eq.mp keyBool
    have backed := List.all_eq_true.mp matched.1.2 source member
    simp only [Bool.and_eq_true, beq_iff_eq] at backed
    have mapped : issue.shares ∈ ((entries.filter
        (fun e => bindingHoldingKey e == bindingHoldingKey source)).map (·.shares)) :=
      List.mem_map.mpr ⟨issue, List.mem_filter.mpr ⟨inIssue, by simp [key]⟩, rfl⟩
    rw [← backed.2]
    exact memberLEsum _ _ mapped


-- The validator checks each lookup before using these entries. Assign the key
-- directly so a validated issue retains its owner and class by construction.
private def bindingIssueEntry (register : List Holding) (owner : Nat)
    (block : IssuedClass) : Holding :=
  ⟨owner,block.stockClass,block.shares,
    (register.find? (fun h => bindingHoldingKey h == (owner,block.stockClass))).elim 0 (·.votesPerShare)⟩

private def bindingIssueEntries (register : List Holding) (parties : List Transferor) :
    List Holding :=
  (parties.flatMap fun p =>
    (p.propertyIssueClasses ++ p.preferredIssues.map (·.toIssuedClass)).map
      (bindingIssueEntry register p.id)).reverse

private theorem bindingNewSaleSource (parties : List Transferor) (prior original : List Holding)
    (sale : BindingOldShareSale) (seller : Transferor) (block : IssuedClass)
    (ownerFound : parties.find? (·.id == sale.seller) = some seller)
    (blockFound : seller.propertyIssueClasses.find? (·.stockClass == sale.stockClass) = some block)
    (positive : 0 < sale.shares) (withinBlock : sale.shares ≤ block.shares)
    (matched : bindingRegisterMatches (prior ++ bindingIssueEntries original parties) original = true) :
    ∃ source, original.find? (fun h => bindingHoldingKey h == (sale.seller,sale.stockClass)) = some source ∧
      sale.shares ≤ source.shares := by
  have owner := beq_iff_eq.mp (List.find?_some (p := fun p : Transferor => p.id == sale.seller) ownerFound)
  have cls := beq_iff_eq.mp (List.find?_some (p := fun b : IssuedClass => b.stockClass == sale.stockClass) blockFound)
  have member : bindingIssueEntry original seller.id block ∈ prior ++ bindingIssueEntries original parties := by
    apply List.mem_append_right
    simp only [bindingIssueEntries, List.mem_reverse, List.mem_flatMap]
    exact ⟨seller, List.mem_of_find?_eq_some ownerFound,
      List.mem_map.mpr ⟨block, List.mem_append_left _ (List.mem_of_find?_eq_some blockFound), rfl⟩⟩
  obtain ⟨source,found,enough⟩ := bindingOriginalRegisterCoversIssue _ original _ matched member
    (show 0 < block.shares from Nat.lt_of_lt_of_le positive withinBlock)
  exact ⟨source, by simpa [bindingHoldingKey,bindingIssueEntry,owner,cls] using found,
    Nat.le_trans withinBlock enough⟩

private def bindingStockDelivery (source : Holding) (buyer shares : Nat) : Holding × Holding :=
  ({source with shares := source.shares-shares}, {source with owner := buyer, shares := shares})

/-- A binding delivery moves the documented shares and voting rights to the
buyer and preserves the outstanding share count of the affected class. -/
theorem bindingStockDelivery_preservesClass (source : Holding) (buyer shares : Nat)
    (available : shares ≤ source.shares) :
    let delivered := bindingStockDelivery source buyer shares
    delivered.1.shares + delivered.2.shares = source.shares ∧
    delivered.1.stockClass = delivered.2.stockClass ∧
    delivered.1.votesPerShare = delivered.2.votesPerShare := by
  exact ⟨Nat.sub_add_cancel available, rfl, rfl⟩

private def ordinaryBarter (p : Transferor) : Bool :=
  let operating := p.lots.filter (fun l => match l.exposure with | .operating _ => true | _ => false)
  let cashPurchase := p.propertyBarters.any (fun rows => rows.any (·.surrenderedKind == .usMoney))
  let tracedBarterDebt := !p.avoidance && !p.debtAllocation.isEmpty &&
    p.propertyBarters.any (fun rows =>
      rows.length == operating.length && rows.all (·.surrenderedKind != .usMoney) &&
      (rows.length == 1 || rows.all (fun f =>
        f.eligible f.transferor == some false && f.eligible f.corporation == some false)))
  (!operating.isEmpty || cashPurchase) && p.otherBoot > 0 &&
    p.lots.all (fun l => l.value > 0 && (l.exposure == .money || operating.any (·.id == l.id))) &&
    (p.debt == 0 || tracedBarterDebt) &&
    p.stockValue+p.deductibleDebt+p.nonqualifiedPreferred+p.services+p.nonsecurityClaim+p.accruedInterest == 0 &&
    p.issuedClasses.isEmpty && p.preferredIssues.isEmpty && p.purchaseNote.isNone && p.issuerPurchaseRights.isNone &&
    p.issuerDebtFacts.isNone && p.expenseSchedule.isNone && (p.earnouts.getD []).isEmpty

/-- A separate barter confers no issuer stock and its owner cannot be either
party to the identified purchase of old or newly issued stock. -/
private def independentBindingBarter (s : BindingOldShareSale) (p : Transferor) : Bool :=
  p.id != s.seller && p.id != s.buyer && (p.propertyBarters.getD []).length > 0 && ordinaryBarter p

private def bindingOldShareIssueTraceIssue := review .missing "bindingOldShareIssueTrace" "§351(a), §368(c)"
  "document each transferor's new stock separately from prior shares and reconcile its issue value"

/-- Reconcile the integrated ownership register from the prior holdings, actual
new issue, and separately settled owner-to-owner transfer. -/
private def validateBindingShareSale (x : Exchange) (s : BindingOldShareSale)
    (newIssue : Option BindingNewShareSale := none) (afterPreferred : Bool := false) :
    Except FormationReview Unit := do
  validateExchangeContext x
  let invalidNew := review .invalid "bindingNewShareSaleLedger" "§351(a), §368(c)"
      "reconcile the newly issued block, direct buyer payment, and opening, original-issue, and final registers"
  let invalidOld := review .invalid "bindingOldShareSaleLedger" "§351(a), §368(c)"
      "reconcile the documented old-share sale, direct buyer payment, and pre-issue and final registers"
  let presence ← if h : x.integration != .bindingSale || s.seller == s.buyer || s.shares == 0 ||
      s.cashPaidToSeller == 0 || s.settledOn != x.date ||
      !x.parties.any (fun p => p.id == s.seller) || x.parties.any (fun p => p.id == s.buyer) then
    throw (if newIssue.isSome then invalidNew else invalidOld)
  else pure (⟨h⟩ : PLift _)
  -- Section 351(c)(1) disregards each separately traced delivery of
  -- stock received in the exchange. The settled purchase of old stock still
  -- belongs in the buyer's register. A distributor that also gets shares
  -- of the same class must trace its delivery to its own issuer allotment.
  let overlappingDistribution := fun (d : ShareDistribution) =>
    x.distributions.any fun other =>
      other.shareholder == d.corporateTransferor && other.corporateTransferor != d.corporateTransferor &&
        other.stockClass == d.stockClass
  if x.distributions.any (fun d => overlappingDistribution d && !d.ownIssueSource.any (fun ref => !ref.trimAscii.isEmpty)) then
    throw (review .missing "bindingDistributionSource" "§351(c)(1), Reg. §1.1012-1(c)"
      "identify the independent current-issue source of each overlapping §351(c) share distribution")
  if !x.distributions.isEmpty then
    -- Reversal can remove an entire shareholder row. Check its actual
    -- voting rights before it disappears from the adjusted register.
    let _ ← checkedFormationHoldings {x with distributions := []}
  let final ← checkedFormationHoldings x
  let issue := newIssue.elim final (·.originalIssueHoldings)
  let key := bindingHoldingKey
  let old := s.preIssueHoldings
  if !(old.map key).Nodup || old.any (·.shares == 0) then throw (if newIssue.isSome then invalidNew else invalidOld)
  for p in x.parties do
    let untracedNonProperty :=
      p.services + p.nonsecurityClaim + p.accruedInterest + p.datedSecurity.elim 0 (·.principalStock) > 0 ||
      (!afterPreferred && p.nonqualifiedPreferred > 0 && p.preferredIssues.isEmpty) ||
      !(p.restrictedServiceAwards.getD []).isEmpty ||
      p.continuingCouponPayments.isSome
    if (p.issuedClasses.isEmpty && p.stockValue > 0) || untracedNonProperty then
      throw bindingOldShareIssueTraceIssue
    if (p.issuedClasses.map (·.value)).sum != p.stockValue ||
        !(p.issuedClasses.map (·.stockClass)).Nodup ||
        p.issuedClasses.any (fun r => r.shares == 0 || r.value == 0) ||
        !(p.preferredIssues.map (·.stockClass)).Nodup ||
        p.preferredIssues.any (fun r => r.shares == 0 || r.value == 0 ||
          p.issuedClasses.any (·.stockClass == r.stockClass)) then
      throw (if newIssue.isSome then invalidNew else invalidOld)
    validateZeroShareTrace p issue true true
    for r in p.propertyIssueClasses do
      if (issue.find? (fun h => key h == (p.id,r.stockClass))).isNone then
        throw (if newIssue.isSome then invalidNew else invalidOld)
    for r in p.preferredIssues do
      if (issue.find? (fun h => key h == (p.id,r.stockClass))).isNone then
        throw (if newIssue.isSome then invalidNew else invalidOld)
  let issues := bindingIssueEntries issue x.parties
  let entries ← match route : newIssue with
    | none => do
      let some source := old.find? (fun h => key h == (s.seller,s.stockClass)) | throw invalidOld
      if s.shares > source.shares then throw invalidOld
      let (left,bought) := bindingStockDelivery source s.buyer s.shares
      pure (bought :: left :: (old.filter (fun h => key h != key source)) ++ issues)
    | some n => do
      let original := n.originalIssueHoldings
      let matching ← if h : !bindingRegisterMatches (old ++ issues) original then
        throw invalidNew
      else pure (⟨h⟩ : PLift _)
      have hp : x.parties.any (·.id == s.seller) = true := by
        have h := presence.down
        simp only [Bool.or_eq_true, Bool.not_eq_true, not_or] at h
        simpa using h.1.2
      let sellers := x.parties.find? (·.id == s.seller)
      have known := bindingSellerLookupAfterPresence x.parties s.seller hp
      let seller := sellers.get known
      let validated ← match h : seller.propertyIssueClasses.find? (·.stockClass == s.stockClass) with
        | none => throw invalidNew
        | some r => pure (⟨r,h⟩ : {r // seller.propertyIssueClasses.find? (·.stockClass == s.stockClass) = some r})
      let block := validated.val
      let within ← if h : s.shares > block.shares then throw invalidNew
        else pure (⟨h⟩ : PLift _)
      if !x.distributions.isEmpty then
        let distributed := (x.distributions.filter (fun d =>
          d.corporateTransferor == s.seller && d.stockClass == s.stockClass) |>.map (·.shares)).sum
        if distributed + s.shares > block.shares then throw distributedIssueSharesIssue
      let invalidPrice := review .invalid "bindingNewSharePrice" "§351(a)–(b), §1001"
        "reconcile the stipulated issue-value price or the separately documented issue value and direct cash purchase"
      match n.priceEvidence with
      | .issueFairValue =>
        if s.cashPaidToSeller * block.shares != block.value * s.shares then throw invalidPrice
      | .separatePrices value propertyPrice salePrice =>
        if value != block.value || propertyPrice.trimAscii.isEmpty ||
            salePrice.trimAscii.isEmpty || propertyPrice.trimAscii == salePrice.trimAscii then throw invalidPrice
      have positive : 0 < s.shares := by
        have h := presence.down
        simp only [Bool.or_eq_true, Bool.not_eq_true, not_or] at h
        exact Nat.pos_of_ne_zero (by simpa using h.1.1.1.1.2)
      have actualMatch : bindingRegisterMatches (old ++ bindingIssueEntries original x.parties) original = true := by
        simpa [issues,issue,original,route] using matching.down
      have ownerFound : x.parties.find? (·.id == s.seller) = some seller :=
        (Option.some_get known).symm
      have witness := bindingNewSaleSource x.parties old original s seller block ownerFound validated.property
        positive (Nat.le_of_not_gt within.down) actualMatch
      let sources := original.find? (fun h => key h == (s.seller,s.stockClass))
      have found : sources.isSome = true := by
        obtain ⟨source,eqn,_⟩ := witness
        simp [sources,key,eqn]
      let source := sources.get found
      let (left,bought) := bindingStockDelivery source s.buyer s.shares
      pure (bought :: left :: original.filter (fun h => key h != key source))
  if !bindingRegisterMatches entries final then throw (if newIssue.isSome then invalidNew else invalidOld)

/-- Identify direct lots with one unambiguous record of ratable economic rights. -/
private def documentedRatablePositions (x : Exchange) : List Position :=
  x.parties.flatMap fun p => p.lots.filterMap fun l => do
    let .interest entity _ (.otherEntity _) := l.exposure | none
    let [term] := (x.investment.noncorporatePoolInterestTerms.getD []).filter
      (fun t => t.owner == p.id && t.lot == l.id) | none
    if term.entity == entity && term.ratable && !term.reference.trimAscii.isEmpty then
      some ⟨p.id,l.exposure,l.value⟩ else none


/-- Restore only the shares distributed by the corporate target. The separate
binding cash sale of an old survivor block stays settled in this register.
A shareholder buying an old block retains it when the target distribution is reversed. -/
private def mergerBindingRegister (x : Exchange) (s : BindingOldShareSale)
    (m : DirectAssetPlan) : Option (List ShareDistribution) := do
  guard (x.reorganizationPlan && x.distributions.isEmpty && x.qualified355ControlTable.isNone &&
    x.ordinary355ControlTable.isNone && x.distributor355.isNone && !x.bankruptcyStockForDebt &&
    x.courtG.isNone && x.courtPayments.isNone && x.cashNoncorporateInterestPurchase.isNone && x.cashNoncorporateInterestPurchases.isNone &&
    x.cashDebtPurchase.isNone && m.target != s.seller && m.target != s.buyer &&
    m.acquirer != s.seller && m.acquirer != s.buyer &&
    m.shareholders.all (fun h => h.owner != s.seller) &&
    x.parties.all (fun p => !p.lots.isEmpty && p.stockValue > 0 && p.nonqualifiedPreferred == 0 && p.issuerPurchaseRights.isNone))
  return (m.shareholders.filter (·.sharesReceived > 0)).map fun h =>
    ⟨m.target,h.owner,m.stockClass,h.sharesReceived,none⟩

private def stocklessExchangeDisposition :=
  review .gap "stocklessDisposition" "§351(a),(g); §1001"
    "trace any actual or constructive stock to these owners; otherwise identify the buyer, nonstock payment and applicable disposition"

/-- Assess one documented exchange. The caller supplies the integrated cap table.
The supplied consideration and share blocks describe the property exchange before any
separate founder transfers. Services are valued at vested stock FMV. -/
private def formProportionate (x : Exchange) (otherContributions : List Position := [])
    (otherPropertyOwners : List Nat := []) (directContractSplit := false) (priorCashSale : Bool := false)
    (issuerBootReviews : List (Nat × FormationReview) := [])
    (poolScenario : Option (Nat × Option NoncorporatePoolTreatment) := none)
    (ordinary355Decision : Option (Nat × Bool) := none) (reviewCourtLosses := false)
    (unsettledForeignOwner : Option Nat := none) (separateMergerCompanions := false)
    (linkedAwardControl : Option (List Holding) := none)
    (cashAllocations : List (Nat × List (Nat × Nat)) := []) :
    Except FormationReview FormationResult := do
  validateExchangeContext x priorCashSale
  if x.bankruptcyStockForDebt then
    let some used := x.bankruptcyStockUsed | throw (review .missing "courtPlanValue" "§351(e)(2)" "§351(e)(2): quantify stock used to satisfy debtor indebtedness")
    let total := (x.parties.map (·.stockValue)).sum
    if used > total then throw (review .invalid "excessCourtPlanValue" "§351(e)(2)" "bankruptcy stock used exceeds issued value")
    if used > 0 then throw (review .missing "courtPaymentTrace" "§351(e)(2)" "identify the debtor, stock, creditors and contributed property used for payment")
  if x.reorganizationPlan then throw mergerGap
  let table ← checkedFormationHoldings x
  let mut stocklessOwners : List StocklessReferralOwner := []
  let issueTable := x.bindingNewShareSale.elim table (·.originalIssueHoldings)
  let isolatedDomesticStock := (x.integration == .independent || x.bindingOldShareSale.isSome || x.bindingNewShareSale.isSome) && !x.foreignParty && x.international.isNone &&
    x.relatedAcquisition.isNone && x.stockSaleSeries.isNone && x.founderTransfers.isEmpty &&
    x.cashUnderwritings.isEmpty && !x.bankruptcyStockForDebt
  -- A traced distribution of this issue adjusts the register while the
  -- property price remains fixed. Where some paid shares cannot
  -- be identified as the distributor's own issue, retain the compound scope.
  let tracedDistributions := x.distributions.all fun d =>
    x.parties.any (fun p => p.id == d.corporateTransferor &&
      p.propertyIssueClasses.any (·.stockClass == d.stockClass) &&
      p.services+p.nonsecurityClaim+p.accruedInterest+p.nonqualifiedPreferred == 0 &&
      p.preferredIssues.isEmpty && p.issuerDebtFacts.isNone) &&
    !x.distributions.any (fun prior => prior.shareholder == d.corporateTransferor &&
      prior.stockClass == d.stockClass)
  -- A validated domestic direct merger can contribute positions to the
  -- company without changing an independently priced companion's pool.
  let ordinaryPooled := isolatedDomesticStock &&
    ((otherContributions.isEmpty && otherPropertyOwners.isEmpty) || separateMergerCompanions) &&
    tracedDistributions && x.qualified355ControlTable.isNone &&
    x.ordinary355ControlTable.isNone && x.distributor355.isNone &&
    x.foreignAssetTransfer.isNone && x.assetPlan.isNone && x.forwardTriangularMerger.isNone && x.reverseTriangularMerger.isNone && x.typeBReorganization.isNone && x.typeERecapitalization.isNone && x.typeFReorganization.isNone && x.triangularTypeCMerger.isNone &&
    x.inKindRedemption.isNone && x.stockConduitRedemption.isNone
  let mut zeroContractSplits := []
  for p in x.parties do
    let separatePrice := directContractSplit && ordinaryPooled && x.integration == .independent && p.zeroContractPriceScope
    validateZeroShareTrace p issueTable isolatedDomesticStock ordinaryPooled separatePrice
    if separatePrice then
      let pair ← splitZeroContract p x.date
      zeroContractSplits := (p.id,pair) :: zeroContractSplits
    if let some s := p.expenseSchedule then validateExpenses s x.date p.deductibleDebt p.debt (p.lots.map (·.id))
    -- An independently priced cash sale can transfer one asset for a
    -- documented amount and a right with no ascertainable FMV.
    let independentUnvalued := tracedControlledPackage p
    if !independentUnvalued &&
        (p.lots.map (·.value)).sum != p.stockValue + p.cash + p.otherBoot + p.nonqualifiedPreferred + p.debt + p.deductibleDebt then
      if x.parties.length > 1 then
        throw (review .invalid "founderReconciliation" "Reg. §1.351-1(b)" "unreconciled consideration: for disproportionate shares specify the founder transfers and their purpose")
      throw (review .invalid "propertyValue" "§351(a)" "property FMV must equal consideration plus liabilities")
    if p.lots.any (fun l => l.exposure == .money && l.basis != l.value) then throw (review .invalid "moneyBasis" "§351(h)(2), §§358,362" "US money must have face-value basis")
    if p.lots.any (fun l => !calendarDate l.acquired || l.acquired > x.date) then
      throw (review .invalid "lotValueOrDate" "§351(a)" "invalid acquisition date")
    if allZeroProperty p && !p.establishedZeroExchange then throw zeroExchangeEvidence
    if p.stockValue + p.closingServiceIncome + p.nonsecurityClaim + p.accruedInterest + p.datedSecurity.elim 0 (·.principalStock) > 0 && !issueTable.any (fun h => h.owner == p.id) &&
        x.integration != .bindingSale then throw missingIssuedHolding
    if x.integration == .independent && p.issuedClasses.any (fun c =>
        c.shares > ((table.filter (fun h => h.owner == p.id && h.stockClass == c.stockClass)).map (·.shares)).sum) then
      throw (review .invalid "excessIssuedShares" "§351(a)" "issued stock exceeds the transferor's holdings")
    if stocklessRightsPrice x p && !stocklessRightsPurchase x p then
      stocklessOwners := stocklessOwners ++ [⟨p.id,p.lots.map (·.id)⟩]
    else if !p.lots.isEmpty && p.stockValue == 0 && !p.establishedZeroExchange && p.purchaseNote.isNone && (p.earnouts.getD []).isEmpty && rightsValue p == 0 then
      if p.nonqualifiedPreferred == 0 && !cashAssetSeller x p then
        stocklessOwners := stocklessOwners ++ [⟨p.id,p.lots.map (·.id)⟩]
  -- Validate every transferor before a local referral can end this assessment.
  if !stocklessOwners.isEmpty then
    let identified := stocklessOwners.mergeSort (fun a b => a.owner ≤ b.owner)
    return .stocklessReferral identified stocklessExchangeDisposition none none none
  if x.parties.all (fun p => p.lots.isEmpty && p.issuerDebtFacts.isNone && p.stockValue + p.services + p.nonsecurityClaim + p.accruedInterest == 0) then
    return .otherTreatment "§351(a): no property or consideration exchanged"
  -- NQPS remains stock for the transferors' group control under §§351(a),368(c).
  -- The recipient-only exclusion in §351(g)(1)(A) is applied below.
  let owners := otherPropertyOwners ++ contributingOwners x.parties
  let views ← if ordinary355Decision.isSome then pure none else distributionViews x
  let control := fun id => match views with
    | some (distributor,ordinary) =>
      (⟨owners,if id == distributor then table else ordinary,id == distributor⟩ : Section351Control)
    | none => ⟨owners,linkedAwardControl.getD table,x.qualified355ControlTable.isSome⟩
  let audit := fun route (p : Transferor) => if x.auditSection351 == some true &&
      ordinary355Decision.all (fun (distributor,_) => p.id == distributor) then
    some (section351Trace (control p.id) route p) else none
  -- The relatively small property leg, contributed primarily to qualify others,
  -- cannot bootstrap group control. The stock issued for it also fails the
  -- property-for-stock requirement for that particular contributor.
  let groupControls := fun id => match ordinary355Decision with
    | some (distributor,decision) => if id == distributor then (control id).passes else decision
    | none => (control id).passes
  let (cashSellers, contributors) := x.parties.partition fun p =>
    cashAssetSeller x p || stocklessRightsPurchase x p
  let cashOwners := cashSellers.map (·.id)
  let qualifiesForControl := fun id => groupControls id && !cashOwners.contains id && !x.parties.any (fun p => p.id == id && (p.nominalForQualification || ((p.purchaseNote.isSome || !(p.earnouts.getD []).isEmpty ||
          ((rightsValue p > 0 || p.nonqualifiedPreferred > 0) && !p.pooledZeroCommon)) && p.stockValue == 0)))
  let propertyRoute := fun otherwise (p : Transferor) =>
    if p.lots.isEmpty && !p.datedSecurity.any (·.propertyStock > 0) then Section351Route.noProperty
    else if p.nominalForQualification then .nominalProperty
    else if p.stockValue == 0 && p.nonqualifiedPreferred > 0 && !p.pooledZeroCommon then .nonqualifiedPreferredOnly
    else if p.stockValue == 0 && !p.establishedZeroExchange && !p.pooledZeroCommon &&
        !p.datedSecurity.any (·.propertyStock > 0) then .noQualifyingStock
    else otherwise
  let failedRoute := fun (p : Transferor) =>
    propertyRoute (if qualifiesForControl p.id then .investmentCompany else .controlFailed) p
  let auditedTaxable := fun (ps : List Transferor) (reviewPreferredLosses : Bool) => do
    let rows ← taxablePostings {x with parties := ps} ordinaryPooled reviewCourtLosses unsettledForeignOwner reviewPreferredLosses
    return List.zipWith (fun p r => {r with section351Trace := audit (failedRoute p) p}) ps rows
  let allTaxable := fun reason => do
    let taxableParties := x.parties.flatMap fun p =>
      (zeroContractSplits.lookup p.id).elim [p] (fun (first,second) => [first.1,second.1])
    return FormationResult.taxable reason (← auditedTaxable taxableParties false)
  if !x.parties.any (fun p => qualifiesForControl p.id) then
    if x.parties.all (fun p => p.nonqualifiedPreferred > 0 && p.stockValue == 0) then
      return ← allTaxable "§351(g)(1)(A): only nonqualified preferred stock received"
    if x.parties.all (fun p => cashOwners.contains p.id || (rightsValue p > 0 && p.stockValue == 0)) then
      return ← allTaxable "§1001: no qualifying stock was exchanged for property"
    return ← allTaxable "§1001: §351(a), §368(c) control failed"
  let positions := fun (ps : List Transferor) => ps.flatMap fun p => p.lots.map fun l => (⟨p.id,l.exposure,l.value⟩ : Position)
  -- A documented split can include a separately priced purchase with
  -- no qualifying stock. Retain its assets in the issuer's portfolio but
  -- use only the stock-bearing property to test contributor diversification.
  let tracedDisposition := x.bindingOldShareSale.isSome || x.bindingNewShareSale.isSome
  let provedControlRegister := x.integration == .independent ||
    (x.integration == .bindingSale && tracedDisposition)
  let directSplit := provedControlRegister
  let mut splits := []
  if directSplit then
    for p in contributors do
      if p.investmentContract.any (·.protects) && p.investmentContractLots.any (fun ids => ids.length < p.lots.length) then
        if let .ok pair := splitContractParty p x.date then
          splits := (p.id,pair) :: splits
  let inPurchase := fun (p : Transferor) (l : Lot) =>
    (splits.lookup p.id).any fun (covered,current) =>
      [covered.1,current.1].any fun arm =>
        arm.stockValue + arm.nonqualifiedPreferred == 0 && arm.lots.any (·.id == l.id)
  let parcels := fun keep => positions (contributors.map fun p =>
    {p with lots := p.lots.filter fun l => keep (inPurchase p l)})
  let retained := otherContributions ++ parcels not
  let retired := contributors.filterMap fun p => do
    let s ← p.datedSecurity
    if s.propertyStock == 0 then none else some (⟨p.id,.instrument .debt s.issuer s.instrument .investment,s.propertyStock⟩ : Position)
  let incoming := retained ++ retired
  let pool := x.existingAssets ++ positions cashSellers ++ parcels id
  let baseline := retained ++ pool
  if x.postLookThrough.isSome && x.investment.subsidiaryStructure.isSome then
    throw (review .invalid "duplicateSubsidiaryView" "Reg. §1.351-1(c)(4)" "use either a complete adjusted asset view or direct subsidiary ownership data")
  let holdings := x.postLookThrough.getD baseline
  if x.postLookThrough.isSome && (holdings.map (·.value)).sum != (baseline.map (·.value)).sum then
    throw (review .invalid "lookThroughValue" "§351(e)(1)" "look-through assets must reconcile to the post-exchange valuation")
  if pool.isEmpty && x.investment.existingPoolDiversifies.isSome then
    throw (review .invalid "absentExistingPool" "§351(e)(1)" "the existing-pool finding needs pre-existing holdings")
  let ratable := if x.postLookThrough.isSome then [] else documentedRatablePositions x
  let companyTest := fun historical => if pool.isEmpty then
      assessInvestmentCompany incoming holdings x.investment historical poolScenario ratable
    else assessExistingPool incoming holdings x.investment historical ratable
  let potential := x.parties.filter (fun p => qualifiesForControl p.id)
  let protectedLot := fun (p : Transferor) (l : Lot) =>
    p.investmentContract.any (·.protects) && p.investmentContractLots.all (·.contains l.id)
  let mut excluded := []
  let mut exempt := []
  let mut historicalTaxable := false
  for historical in [false,true] do
    let subgroup := potential.filter (fun p => (p.lots.isEmpty && !historical) ||
      p.lots.any (fun l => protectedLot p l == historical && !inPurchase p l))
    let purchases := potential.filter fun p =>
      p.lots.any (fun l => protectedLot p l == historical && inPurchase p l)
    excluded := excluded ++ purchases.map (·.id)
    if !subgroup.isEmpty then
      let investmentTest := companyTest historical
      if let .error issue := investmentTest then
        if !cashSellers.isEmpty && (issue.kind == .missing || issue.kind == .gap) && issue.scaleFactor == 1 then
          return .cashSalesPendingFormation (← auditedTaxable cashSellers false) issue
      if ← investmentTest then
        excluded := excluded ++ subgroup.map (·.id)
        if historical then historicalTaxable := true
      else exempt := exempt ++ subgroup.map (·.id)
  let propertyOnly := fun (p : Transferor) =>
    {p with services := 0, restrictedServiceAwards := none, nonsecurityClaim := 0, accruedInterest := 0, issuerDebtFacts := none}
  let mut qualifying := []
  let mut failed := []
  let mut qualifiedBlocks := []
  let mut taxableBlocks := []
  let mut dualContractCompleted := []
  let mut dualContractPending := []
  for p in x.parties do
    if let some (covered,current) := zeroContractSplits.lookup p.id then
      if excluded.contains p.id && exempt.contains p.id then
        let (q,t) := if historicalTaxable then (current,covered) else (covered,current)
        qualifying := qualifying ++ [q.1]
        failed := failed ++ [t.1]
        qualifiedBlocks := (p.id,q.2) :: qualifiedBlocks
        taxableBlocks := (p.id,t.2) :: taxableBlocks
      else if excluded.contains p.id || !qualifiesForControl p.id then
        failed := failed ++ [covered.1,current.1]
      else
        let trace := audit (propertyRoute .qualified p) p
        match ← settleQualifyingZeroContract x.date p covered.1 current.1 with
        | .inl row =>
          dualContractCompleted := dualContractCompleted ++ [{row with section351Trace := trace}]
        | .inr row =>
          dualContractPending := dualContractPending ++ [{row with section351Trace := trace}]
    else if excluded.contains p.id && exempt.contains p.id then
      if !directSplit then
        if x.integration == .qualifiedSuccessive then
          throw (review .missing "successiveContractControl" "§351(a), §368(c), Rev. Rul. 2003-51"
            "identify the successive closing and both control registers, including the original shares tendered at the next issue")
        throw (review .missing "bindingContractDisposition" "§351(a), §368(c), TRA 1997 §1002(b)(2)"
          "identify the binding disposition, the matching pre-issue or original-issue share block, and payment separately from the two contract prices")
      let (covered,rest) ← match splits.lookup p.id with
        | some pair => pure pair
        | none => splitContractParty p x.date
      let coveredPurchase := covered.1.stockValue + covered.1.nonqualifiedPreferred == 0
      let currentPurchase := rest.1.stockValue + rest.1.nonqualifiedPreferred == 0
      let (q,t) := if coveredPurchase || (!currentPurchase && historicalTaxable) then (rest,covered) else (covered,rest)
      if q.1.stockValue == 0 then
        failed := failed ++ [p]
        continue
      -- Vested service and creditor shares settle once on the taxable side and
      -- never consume the consideration or basis of either property block.
      qualifying := qualifying ++ [propertyOnly q.1]
      failed := failed ++ [t.1]
      qualifiedBlocks := (p.id,q.2) :: qualifiedBlocks
      taxableBlocks := (p.id,t.2) :: taxableBlocks
    else if qualifiesForControl p.id && !excluded.contains p.id then qualifying := qualifying ++ [p]
    else if let some (covered,current) := splits.lookup p.id then
      if covered.1.stockValue + covered.1.nonqualifiedPreferred == 0 then
        failed := failed ++ [propertyOnly covered.1,current.1]
      else if current.1.stockValue + current.1.nonqualifiedPreferred == 0 then
        failed := failed ++ [covered.1,propertyOnly current.1]
      else failed := failed ++ [p]
    else failed := failed ++ [p]
  if qualifying.isEmpty && dualContractCompleted.isEmpty && dualContractPending.isEmpty then
    return .taxable "§1001: §351(e)(1) investment-company exchange" (← auditedTaxable failed false)
  -- The general basis treatment of a nonzero-basis outbound IP lot is
  -- distinct from the later repatriation rule. Such a lot cannot influence
  -- a different owner's §362(e)(1) test unless it is itself importation property.
  let isIP := fun (r : InternationalLot) => match r.rule with
    | .intangible .. | .intangibleHistory .. => true | _ => false
  let mut uncertain := []
  for p in qualifying do
    let rules := x.international.bind fun i => i.owners.find? (·.owner == p.id)
    let disputed := (rules.elim [] InternationalOwner.lots).filter fun r =>
      isIP r && p.lots.any (fun l => l.id == r.lot && l.basis > 0)
    if !disputed.isEmpty then
      if disputed.any (fun r => r.importWeight.1 > 0) ||
          p.services+p.nonsecurityClaim+p.accruedInterest != 0 || p.issuerDebtFacts.isSome then throw foreignInteraction
      uncertain := p.id :: uncertain
  let domestic := x.international.isNone && !x.foreignParty &&
    x.founderTransfers.isEmpty && !x.bankruptcyStockForDebt && !x.reorganizationPlan &&
    x.relatedAcquisition.isNone
  let (full, pending) ← if domestic then
      settleDomesticQualifyingGains x.date ordinaryPooled cashAllocations
        (fun p => audit (propertyRoute .qualified p) p) qualifying
    else do
      let pending ← (if uncertain.isEmpty then qualifying else []).filterMapM fun p => do
        let some row := pendingReturningIPDebt x p | return none
        let _ ← validateFormationAmounts p
        return some {row with section351Trace := audit (propertyRoute .qualified p) p}
      let remaining := qualifying.filter fun p => !pending.any (·.owner == p.id)
      let rows ← settleQualifying x remaining
      pure (List.zipWith (fun p q => {q with section351Trace := audit (propertyRoute .qualified p) p}) remaining rows,pending)
  let settled ← (full ++ dualContractCompleted).mapM fun q => do
    let blocks := (qualifiedBlocks.lookup q.owner).getD []
    let value := (blocks.map (·.value)).sum
    let based ← blocks.mapM fun b => do
      return {b with basis := ← allocate q.aggregateStockBasis b.value value}
    let q := {q with contractStockBlocks := based}
    let some issue := issuerBootReviews.lookup q.owner | return q
    return {q with
      corporateBootGain := none
      corporateBootGainReview := some issue
      distributedAssetPostings := q.distributedAssetPostings.map fun b => {b with recognized311 := none}}
  if !uncertain.isEmpty then
    let known := settled.filter (fun q => !uncertain.contains q.owner)
    let mut pending := []
    for (p,q) in qualifying.zip settled do
      if uncertain.contains q.owner then
        let rows := (p.lots.zip q.lots).map fun (l,b) =>
          let ip := q.internationalLots.find? (·.lot == l.id)
          (⟨l.id,l.basis,l.value,b.recognized,ip.any (·.subjectTo367d),
            ip.bind (·.deemedRoyalties),ip.bind (·.ipDisposition)⟩ : OutboundIPLotPosting)
        pending := pending ++ [⟨p.id,rows,foreignInteraction⟩]
    return .pendingOutboundBasis pending known (← auditedTaxable failed true)
  let completed ← if failed.isEmpty then pure (.qualified settled) else do
    let taxable ← auditedTaxable failed true
    pure (.mixed settled (taxable.map fun t => {t with contractStockBlocks := (taxableBlocks.lookup t.owner).getD []}))
  let pending := pending ++ dualContractPending
  return if pending.isEmpty then completed else .qualifiedGainPending pending completed

private def validatePriorBlocks (bs : List PriorCommonBlock) (total date : Nat) : Bool :=
  (bs.map (·.block)).Nodup && (bs.map (·.shares)).sum == total &&
    bs.all (fun b => b.shares > 0 && calendarDate b.acquired && b.acquired ≤ date &&
      bs.all (fun c => b.value*c.shares == c.value*b.shares))

private def fixedSeniorTrace := review .invalid "fixedSeniorTrace" "§351(a), §§358, 1223"
  "reconcile the common and preferred stock registers, fixed liquidation rights, values and identified parcel components"

private def commonCapitalBlocks (commonShares : Nat) (prior : Option (List PriorCommonBlock))
    (components : Option (List (Nat × Nat))) (q : Settlement) :
    Except FormationReview (Option (List CommonCapitalBlock)) :=
  prior.mapM fun bs => bs.mapM fun old => do
    let basis ← allocate q.aggregateStockBasis old.shares commonShares
    let periods ← components.mapM fun es => es.mapM fun (id,value) => do
      let weight ← allocate value old.shares commonShares
      let some src := q.lots.find? (·.lot == id) | throw fixedSeniorTrace
      return (⟨id,weight,src.stockAcquired⟩ : AddedHoldingPeriod)
    return (⟨old,basis,old.basis+basis,periods⟩ : CommonCapitalBlock)

private def postFixedSenior (commonClass commonShares : Nat) (prior : Option (List PriorCommonBlock))
    (senior : FixedSeniorFacts) (q : Settlement) : Except FormationReview FixedSeniorPosting := do
  let blocks ← commonCapitalBlocks commonShares prior senior.commonComponentByLot q
  let priority := senior.priorityPerShare*(senior.priorBlocks.map (·.shares)).sum
  let pending := if senior.commonComponentByLot.isNone then
      some (review .missing "classHoldingValues" "§1223(1), AM 2020-005"
        "identify the going-concern value of the newly acquired common-stock component attributable to each parcel")
    else none
  return ⟨commonClass,senior.stockClass,priority,fixedLiquidation priority senior.netLiquidationBefore,
    fixedLiquidation priority senior.netLiquidationAfter,blocks,pending,senior.priorBlocks,q.lots.map (fun l => (l.lot,l.stockAcquired))⟩

/-- On the stated class rights and the same going-concern evidence, changing
liquidation values alone leaves the tax basis and period components of every
common block unchanged, including when the asset register is incomplete. -/
theorem fixedSenior_common_independent_of_liquidation (classId shares : Nat) (before afterValue : Int)
    (prior : Option (List PriorCommonBlock)) (senior : FixedSeniorFacts) (q : Settlement) :
    ((postFixedSenior classId shares prior
      {senior with netLiquidationBefore := before, netLiquidationAfter := afterValue} q).toOption.map (·.common)) =
      ((postFixedSenior classId shares prior senior q).toOption.map (·.common)) := by
  unfold postFixedSenior
  cases commonCapitalBlocks shares prior senior.commonComponentByLot q <;>
    simp [Bind.bind, Except.bind, pure, Except.pure, Except.toOption]

private def equalRightsBlocks (x : Exchange) (f : SoleOwnerFacts)
    (rows : List (Nat × List PriorCommonBlock)) :
    Except FormationReview (List (Option Nat × PriorCommonBlock)) := do
  let invalid := review .invalid "soleOwnerClassRegister" "§§358, 1223; AM 2020-005"
    "reconcile identically participating classes, equal unit values and every continuing share block"
  if x.holdings.length ≤ 1 || x.soleOwnerFixedSenior.isSome || f.priorBlocks.isSome ||
      f.commonIssueEconomicallyUnchanged == some false || !(rows.map Prod.fst).Nodup ||
      rows.length != x.holdings.length then throw invalid
  for holding in x.holdings do
    let some blocks := rows.lookup holding.stockClass | throw invalid
    if !validatePriorBlocks blocks holding.shares x.date then throw invalid
  let total := (x.holdings.map (·.shares)).sum
  if !validatePriorBlocks (rows.flatMap Prod.snd) total x.date then throw invalid
  return rows.flatMap fun (cls, bs) => bs.map fun b => (some cls,b)

/-- Lessinger, 872 F.2d at 522. Apply the existing formation rules to the
equity increment. Every actual share remains in its original block. -/
private def assessSoleOwner (x : Exchange) (f : SoleOwnerFacts) : Except FormationReview FormationResult := do
  let ownership := review .invalid "soleOwnerHoldings" "§351(a), Lessinger"
    "identify the sole owner, the common class and any scheduled fixed preferred class, and reconcile a transfer without a new issue or separate purchase price"
  let regime := review .gap "soleOwnerRegime" "§351(a), §§357, 358, 362, 1223"
    (if !f.solventBefore then
      "establish post-contribution solvency, creditor claims and the continuing rights and value of the old shares"
    else "determine additional regimes or allocation among classes or obligations")
  let h ← match x.soleOwnerFixedSenior with
    | none => do
      if x.holdings.length > 1 && x.holdings.all (·.owner == f.owner) &&
          (x.holdings.map (·.stockClass)).Nodup then
        if x.holdings.any (·.shares == 0) then throw ownership
        if f.commonIssueEconomicallyUnchanged.isNone && f.equalRightsClassBlocks.isNone then
          throw (review .missing "soleOwnerClassRights" "§351(a), Lessinger; FSA 200028004"
            "establish whether additional common stock changes the class economics, or provide the actual identical-class or fixed-senior schedule")
        if f.commonIssueEconomicallyUnchanged == some false && f.equalRightsClassBlocks.isNone then throw regime
        let some common := x.holdings.find? (·.stockClass == f.stockClass) | throw ownership
        pure common
      else
        let [h] := x.holdings | throw ownership
        pure h
    | some senior => do
      if !senior.onlyFixedLiquidationPreference || !senior.commonIssueLeavesClassRightsUnchanged then throw regime
      let ([common],[preferred]) := x.holdings.partition (·.stockClass == f.stockClass) | throw fixedSeniorTrace
      if preferred.owner != f.owner || preferred.stockClass != senior.stockClass || senior.priorityPerShare == 0 ||
          preferred.shares == 0 || !validatePriorBlocks senior.priorBlocks preferred.shares x.date ||
          (f.priorBlocks.getD []).any (fun c => senior.priorBlocks.any (·.block == c.block)) then throw fixedSeniorTrace
      pure common
  let [p] := x.parties | throw ownership
  if h.owner != f.owner || p.id != h.owner || f.stockClass != h.stockClass || h.shares == 0 ||
      p.lots.isEmpty || !p.issuedClasses.isEmpty || !p.preferredIssues.isEmpty ||
      p.stockValue+p.cash+p.otherBoot+p.nonqualifiedPreferred+p.services+p.accruedInterest+p.nonsecurityClaim != 0 ||
      p.purchaseNote.isSome || !(p.earnouts.getD []).isEmpty || p.issuerDebtFacts.isSome then throw ownership
  if !f.solventBefore || x.integration != .independent || x.foreignParty || x.international.isSome || x.relatedAcquisition.isSome ||
      x.reorganizationPlan || x.assetPlan.isSome || x.bankruptcyStockForDebt || x.courtPayments.isSome ||
      x.bankruptcyStockUsed.isSome || x.courtRetainedConsideration.isSome || x.courtG.isSome ||
      !x.distributions.isEmpty || x.qualified355ControlTable.isSome || !x.founderTransfers.isEmpty ||
      !x.cashUnderwritings.isEmpty || p.nominalForQualification then throw regime
  let value := (p.lots.map (·.value)).sum
  let obligations := p.debt+p.deductibleDebt
  -- A solvent sole owner's old equity can survive unchanged when proved
  -- debt equals contributed value. Lessinger excuses a meaningless issue,
  -- but whether this fully encumbered contribution is an exchange for the
  -- continuing stock and how its basis follows is a separate question.
  -- The §351 net-value proposal was withdrawn. CCA 201552026 considers a
  -- deemed QSub formation and supplies no general operative net-value rule.
  if value ≤ obligations then throw {regime with message :=
    if value == obligations && value > 0 && x.holdings.length == 1 then
      "determine whether Lessinger treats a debt-equal contribution as an exchange for the solvent sole owner's continuing shares and how sections 357, 358 and 362 apply without an equity increment"
    else "determine the exchange and basis treatment for contributions with no positive equity or unresolved class rights"}
  let equity := value-obligations
  if let some amounts := f.equityByLot then
    let ids := amounts.map Prod.fst
    if !ids.Nodup || ids.length != p.lots.length || (amounts.map Prod.snd).sum != equity ||
        p.lots.any (fun l => !(amounts.lookup l.id).any (fun n => n ≤ l.value &&
          (p.debtAllocation.lookup l.id).all (fun debt => if p.deductibleDebt == 0 then n+debt == l.value else n+debt ≤ l.value))) then
      throw (review .invalid "soleOwnerEquityTrace" "§358(a), §1223(1)"
        "reconcile each contributed parcel’s documented equity increment to the contribution and its identified obligations")
  if let some bs := f.priorBlocks then
    if !validatePriorBlocks bs h.shares x.date then
      throw (review .invalid "soleOwnerBlocks" "§358(a), §1223(1)"
        "reconcile prior common-stock lots, acquisition dates, equal unit values and outstanding share count")
  let classBlocks ← f.equalRightsClassBlocks.mapM (equalRightsBlocks x f)
  let debt := if p.debtAllocation.isEmpty && p.debt > 0 && p.deductibleDebt == 0 then
    f.equityByLot.elim [] fun amounts => p.lots.map fun l => (l.id,l.value-(amounts.lookup l.id).getD 0)
    else p.debtAllocation
  let effective := {p with stockValue := equity, debtAllocation := debt}
  let result ← formProportionate {x with parties := [effective], soleOwnerContribution := none}
  if let .qualifiedGainPending [_] _ := result then return result
  let .qualified [exchange] := result | throw regime
  if let some senior := x.soleOwnerFixedSenior then
    if p.lots.all (·.exposure == .money) && obligations == 0 &&
        senior.netLiquidationAfter != senior.netLiquidationBefore + value then throw fixedSeniorTrace
    if let some cs := senior.commonComponentByLot then
      if !(cs.map Prod.fst).Nodup || cs.length != p.lots.length || (cs.map Prod.snd).sum > equity ||
          p.lots.any (fun l => !(cs.lookup l.id).any (fun n =>
            n ≤ (f.equityByLot.bind (·.lookup l.id)).getD (l.value - (debt.lookup l.id).getD 0))) then throw fixedSeniorTrace
    return .fixedSeniorAddition exchange (← postFixedSenior f.stockClass h.shares f.priorBlocks senior exchange)
  let ratable := (p.debt == 0 && p.deductibleDebt == 0) || p.lots.length == 1 ||
    (p.deductibleDebt == 0 && p.lots.all (fun l =>
      (p.debtAllocation.lookup l.id).any (fun d => d*value == p.debt*l.value)))
  let priorBlocks := classBlocks.orElse fun _ =>
    if x.holdings.length > 1 then none else f.priorBlocks.map (·.map fun b => (none,b))
  let shares := if classBlocks.isSome then (x.holdings.map (·.shares)).sum else h.shares
  let blocks ← priorBlocks.mapM fun bs => bs.mapM fun (cls,b) => do
    let increase ← allocate exchange.aggregateStockBasis b.shares shares
    let blockEquity ← allocate equity b.shares shares
    let periodKnown := ratable || f.equityByLot.isSome
    let periods ← if !periodKnown then pure [] else (p.lots.zip exchange.lots).mapM fun (l,r) => do
      let amount ← match f.equityByLot.bind (·.lookup l.id) with
        | some v => pure v
        | none => allocate equity l.value value
      return (⟨l.id, ← allocate amount b.shares shares, r.stockAcquired⟩ : AddedHoldingPeriod)
    let dates := if periodKnown then (periods.filter (·.value > 0)).map (·.acquired)
      else (p.lots.zip exchange.lots).filterMap fun (l,r) => if l.value > 0 then some r.stockAcquired else none
    let commonStart := match dates.eraseDups with | [d] => some d | _ => none
    let pending := if periodKnown then none else
      some (review .missing "soleOwnerPeriodWeights" "§1223(1), AM 2020-005"
        "supply the documented equity attributable to each parcel to identify the per-lot holding-period increments")
    return (⟨b,increase,b.basis+increase,periods,blockEquity,commonStart,pending,cls⟩ : ContinuingStockBlock)
  return .soleOwnerAddition exchange blocks

private structure FounderClass where
  stockClass : Nat
  votes : Nat
  shares : Nat
  value : Nat

private def awardPriceRelatedLoss := review .invalid "awardPriceRelatedLoss" "§267(a)(1),(b)(2)"
  "the employee directly owns more than half of the outstanding stock value"

def awardPriceBasisElection := review .missing "awardPriceBasisElection" "§362(e)(2)(C)"
  "establish whether the employee and issuer elected to reduce the property-share basis"

/-- Apply each documented class's unit FMV to all outstanding shares, including
outside holdings. An unpriced class can dilute the known majority only if
the employee owns less than half of that class. -/
private def directValueMajority (owner : Nat) (tax : List Holding) (classes : List FounderClass) : Bool := Id.run do
  let mut margin : Rat := 0
  for id in (tax.map (·.stockClass)).eraseDups do
    let rows := tax.filter (·.stockClass == id)
    let owned := ((rows.filter (·.owner == owner)).map (·.shares)).sum
    let excess := (2 * owned : Int) - (rows.map (·.shares)).sum
    if let some c := classes.find? (·.stockClass == id) then
      margin := margin + (excess : Rat) * c.value / c.shares
    else if excess < 0 then return false
  return margin > 0

private structure FounderBlock where
  owner : Nat
  stockClass : Nat
  sourceTransfer : Option Nat
  shares : Nat
  basis : Option (Nat × Nat)
  contract : Option FounderOriginalContract := none
  deriving Inhabited

/-- Receipt basis is determined if the actual draw exhausts the known pool
or every available block has the same gain and loss basis per share. -/
private def giftPoolKnownBasis (blocks : List FounderBlock) (stock : FounderClass) (count : Nat) :
    Except FormationReview (Option (Nat × Nat)) := do
  let sourceRates := blocks.mapM fun block =>
    block.basis.map fun (gain,loss) => (block.shares,gain,loss)
  let some rates := sourceRates | return none
  let some (firstShares,firstGain,firstLoss) := rates.head? | return none
  if count == (blocks.map (·.shares)).sum then
    let amounts ← rates.mapM fun (shares,gain,loss) => do
      let fairValue ← allocate stock.value shares stock.shares
      return (gain,min fairValue loss)
    return some ((amounts.map Prod.fst).sum,(amounts.map Prod.snd).sum)
  if rates.all (fun (shares,gain,loss) =>
      gain*firstShares == firstGain*shares && loss*firstShares == firstLoss*shares) then
    let gain ← allocate firstGain count firstShares
    let loss ← allocate firstLoss count firstShares
    let value ← allocate stock.value count stock.shares
    return some (gain,min value loss)
  return none

example :
    giftPoolKnownBasis [
      {owner := 0, stockClass := 0, sourceTransfer := none, shares := 50, basis := some (20,20)},
      {owner := 0, stockClass := 0, sourceTransfer := none, shares := 50, basis := some (90,90)}]
      {stockClass := 0, shares := 100, value := 100, votes := 1} 100 = .ok (some (110,70)) := by
  rfl

private def FounderBlock.serviceKey (b : FounderBlock) : FounderBasisBlock :=
  b.sourceTransfer.elim (.original b.stockClass) (.fromTransfer ·)

private def transferredClass (classes : List Nat) (t : FounderShareTransfer) : Except FormationReview Nat := do
  if let some c := t.stockClass then return c
  if let [c] := classes then return c
  throw (review .missing "founderTransferClass" "Reg. §1.351-1(b)" "identify the class of the transferred shares")

private def originalCount (actual : Nat) (owner cls : Nat) (transfers : List (FounderShareTransfer × Nat)) :
    Except FormationReview Nat := do
  let sent := (transfers.filterMap fun (t,c) => if t.payer == owner && c == cls then some t.shares else none).sum
  let received := (transfers.filterMap fun (t,c) => if t.recipient == owner && c == cls then some t.shares else none).sum
  if actual + sent < received then
    throw (review .invalid "excessIncomingShares" "Reg. §1.351-1(b)" "receipts exceed shares retained and shares subsequently transferred")
  return actual + sent - received

/-- Reverse subsequent founder dispositions against total holdings. This keeps
pre-existing shares and any shares unrelated to the property issuance. -/
private def undoFounderTransfers (x : Exchange) (transfers : List (FounderShareTransfer × Nat)) :
    Except FormationReview (List Holding) := do
  let mut table := x.holdings
  for p in x.parties do
    for c in (transfers.map Prod.snd).eraseDups do
      let some rights := x.holdings.find? (·.stockClass == c) | continue
      let actual := (x.holdings.find? (fun h => h.owner == p.id && h.stockClass == c)).elim 0 Holding.shares
      let shares ← originalCount actual p.id c transfers
      table := table.filter (fun h => h.owner != p.id || h.stockClass != c)
      if shares > 0 then table := table ++ [⟨p.id,c,shares,rights.votesPerShare⟩]
  return table

/-- The reporting threshold uses ownership immediately after the proportionate issuance. -/
def founderIssueHoldings (x : Exchange) : Except FormationReview (List Holding) := do
  let issues := (x.parties.flatMap (·.issuedClasses)).map IssuedClass.stockClass
  let classes := (if issues.isEmpty then x.holdings.map Holding.stockClass else issues).eraseDups
  let transfers ← x.founderTransfers.mapM fun t => do return (t, ← transferredClass classes t)
  undoFounderTransfers x transfers

/-- Realization on a stock block with separate gain and loss bases. -/
def founderStockRealization (proceeds gainBasis lossBasis : Nat) : Int :=
  if proceeds > gainBasis then (proceeds : Int) - gainBasis
  else if proceeds < lossBasis then (proceeds : Int) - lossBasis else 0

private def founderDebtAmounts (t : FounderShareTransfer) (value : Nat) :
    Except FormationReview (Nat × Nat × Option Nat) := do
  let a := t.debtAllocation.getD {}
  if a.additionalValue > value || a.interestPreviouslyIncluded > a.interest then
    throw (review .invalid "debtAllocationValue" "Reg. §1.351-1(b)" "additional consideration exceeds the shares or previously included interest exceeds interest paid")
  let proceeds := value - a.gift
  let claimPayment := value - a.additionalValue
  let some principal := t.principalDischarged | return (proceeds,0,some 0)
  if let some r := t.repurchase then
    let premium := claimPayment - r.adjustedIssuePrice
    let exclusion := match t.debtTerms with | some (.recourse ex) => ex.getD 0 | _ => 0
    if claimPayment < principal || claimPayment < r.adjustedIssuePrice || exclusion > 0 ||
        r.deductiblePremium.any (· > premium) then
      throw (review .invalid "repurchaseTerms" "Reg. §1.163-7(c)" "the documented repurchase price must cover retired principal and adjusted issue price, and any current deduction must fit the premium")
    return (proceeds,0,some 0)
  let discount := principal - claimPayment
  match t.debtTerms with
  | none =>
    if discount > 0 then throw (review .missing "debtReleaseTerms" "Reg. §1.1001-2" "establish recourse or surrender of all nonrecourse collateral")
    return (proceeds,0,some 0)
  | some .nonrecourseCollateral =>
    if a.gift > 0 && discount > 0 then
      throw (review .missing "nonrecourseGiftValue" "Reg. §1.1001-2" "reconcile the asserted gift with the full nonrecourse liability relieved")
    return (proceeds + discount,0,some 0)
  | some (.recourse excluded) =>
    if excluded.any (· > discount) then throw (review .invalid "excessDebtExclusion" "§108" "excluded cancellation exceeds gross debt discharge")
    return (proceeds,discount,if discount == 0 then some 0 else excluded.map (discount - ·))

private structure FounderPayment where
  proceeds : Nat
  grossCancellation : Nat := 0
  taxableCancellation : Option Nat := some 0
  creditorGain : Option Int := none
  premium : Nat := 0
  deductible : Option Nat := some 0
  interestIncome : Nat := 0
  unallocated : Nat := 0
  notes : Option (List FounderNotePosting) := none

private def founderPayment (t : FounderShareTransfer) (value : Nat) : Except FormationReview FounderPayment := do
  let additional := t.debtAllocation.getD {}
  if let some ns := t.notePayments then
    if ns.isEmpty || t.principalDischarged.isSome || t.creditorBasis.isSome || t.debtTerms.isSome ||
        t.repurchase.isSome || additional.interest + additional.interestPreviouslyIncluded > 0 then
      throw (review .invalid "founderNoteTerms" "§1271(a), Reg. §1.351-1(b)" "use one or more identified claims and state interest and retirement terms on each claim")
    let assigned := (ns.map (·.shareValue)).sum + additional.additionalValue
    if assigned > value then
      throw (review .invalid "founderNoteValue" "Reg. §1.351-1(b)" "the individual claim payments and other transfers exceed the value of the block")
    let rows ← ns.mapM assessFounderNote
    return {
      proceeds := (rows.map (·.propertyProceeds)).sum + additional.cashFromCreditor + additional.vestedServices,
      grossCancellation := (rows.map (·.grossCancellation)).sum,
      taxableCancellation := (rows.mapM FounderNotePosting.taxableCancellation).map List.sum,
      creditorGain := (rows.mapM FounderNotePosting.holderRealized).map List.sum, premium := (rows.map (·.premium)).sum,
      deductible := (rows.mapM FounderNotePosting.deductiblePremium).map List.sum,
      interestIncome := (rows.map (·.interestIncome)).sum, unallocated := value-assigned, notes := some rows}
  let claimPayment := value - additional.additionalValue
  let unallocated := if t.repurchase.isSome then 0 else t.principalDischarged.elim 0 (claimPayment-·)
  let (proceeds,gross,taxable) ← founderDebtAmounts t value
  let premium := t.repurchase.elim 0 fun r => claimPayment-r.adjustedIssuePrice
  return {
    proceeds, grossCancellation := gross, taxableCancellation := taxable,
    creditorGain := t.creditorBasis.map fun b => (claimPayment : Int)-b,
    premium, deductible := if premium == 0 then some 0 else t.repurchase.bind (·.deductiblePremium),
    interestIncome := additional.interest-additional.interestPreviouslyIncluded, unallocated}

private def finalClasses (blocks : List FounderBlock) (classes : List FounderClass) (owner : Nat) :=
  classes.filterMap fun c =>
    let held := blocks.filter fun b => b.owner == owner && b.stockClass == c.stockClass
    let n := (held.map (·.shares)).sum
    if n == 0 then none else some (c.stockClass,n,(held.filterMap (fun b => b.basis.map Prod.fst)).sum)

private def founderIssuanceRows : FormationResult → List Settlement × List TaxableSettlement
  | .qualified ps => (ps,[])
  | .taxable _ ps => ([],ps)
  | .mixed qs ts => (qs,ts)
  | _ => ([],[])

/-- Prepare final stock-related postings independently of the earlier corporate
asset and gain entries. Pending wrappers retain the issuance before the founder
transfers, including its original stock classes. -/
private def finalizeFounderActivity (first : FormationResult) (blocks : List FounderBlock)
    (classes : List FounderClass) (services : List FounderServicePosting) (events : List FounderTransferPosting)
    (pending : Bool) (pendingSources unassigned : List PartialFounderPayment) : FormationResult :=
  let (qualified,taxable) := founderIssuanceRows first
  if qualified.isEmpty && taxable.isEmpty then first else
  let paidServices := fun owner => services.filter (·.payer == owner)
  let qualified := qualified.map fun q => {q with founderServices := paidServices q.owner}
  let taxable := taxable.map fun q => {q with founderServices := paidServices q.owner}
  if pending then
    let first := if taxable.isEmpty then FormationResult.qualifiedPending qualified events
      else .pendingFounderFormation qualified taxable events
    let first := if pendingSources.isEmpty then first else .pendingNoteSources first pendingSources
    if unassigned.isEmpty then first else
      .pendingDebtAllocation first unassigned
        (review .missing "nonParSettlement" "Reg. §1.351-1(b), §108"
          "identify the obligation or other consideration to which the remaining share value was applied")
  else
    let outgoing := fun owner => events.filter (fun e => e.payer == owner)
    let income := fun owner => ((events.filter (fun e => e.recipient == owner)).map (·.recipientServiceIncome)).sum
    let qs := qualified.map fun s =>
      let final := finalClasses blocks classes s.owner
      let dual := blocks.any fun b => b.owner == s.owner && b.shares > 0 && b.basis.any (fun (g,l) => g != l)
      {s with hasDualBasisShares := dual, stockClasses := final, aggregateStockBasis := (final.map (fun (_,_,b) => b)).sum
              founderCompensationIncome := income s.owner, outgoingFounderTransfers := outgoing s.owner}
    let ts := taxable.map fun s =>
      let combined := !s.contractStockBlocks.isEmpty && qualified.any (·.owner == s.owner)
      {s with
        finalPropertyStockClasses := if combined then s.finalPropertyStockClasses else finalClasses blocks classes s.owner
        founderCompensationIncome := if combined then s.founderCompensationIncome else income s.owner
        outgoingFounderTransfers := if combined then s.outgoingFounderTransfers else outgoing s.owner}
    match first with
    | .taxable why _ => .taxable why ts
    | .mixed .. => .mixed qs ts
    | _ => .qualified qs

/-- Issuance amounts and their ownership evidence, before any separate
founder-to-founder transfer or shareholder basis adjustment. -/
structure FounderIssuanceMeasures where
  qualified : List (Nat × List BasisLot × Option QualifiedExchangeGain ×
    Option Section351Trace × List (Nat × Nat × Nat))
  taxable : List (Nat × List (Nat × Int × Nat) × List (Nat × Int) ×
    List TaxableAssetLossReview × Option Section351Trace × List (Nat × Nat × Nat))
  deriving BEq

private def founderIssuanceMeasures (qs : List Settlement) (ts : List TaxableSettlement) :
    FounderIssuanceMeasures :=
  ⟨qs.map (fun q => (q.owner,q.lots,q.exchangeGain,q.section351Trace,q.originalPropertyClasses)),
   ts.map (fun t => (t.owner,t.assetResults,t.preInstallmentRealized,t.assetLossReviews,
     t.section351Trace,t.originalPropertyClasses))⟩

def FormationResult.founderIssuance : FormationResult → FounderIssuanceMeasures
  | .qualified qs | .qualifiedPending qs _ => founderIssuanceMeasures qs []
  | .taxable _ ts => founderIssuanceMeasures [] ts
  | .mixed qs ts | .pendingFounderFormation qs ts _ => founderIssuanceMeasures qs ts
  | .pendingDebtAllocation issuance .. | .pendingNoteSources issuance _
  | .pendingIndependentAward _ _ _ _ _ _ issuance | .pendingFounderGift _ _ issuance | .pendingFounderGiftPools _ _ issuance
  | .stockPurchaseWithFormation _ issuance => founderIssuance issuance
  | _ => founderIssuanceMeasures [] []

/-- All completed and pending founder settlements leave the already assessed
corporate issuance unchanged. This includes records used by subsequent
purchasers that must allocate an original issue block and the V1 control
trace. It does not decide the payer's later stock disposition. -/
theorem finalizeFounderActivity_preservesIssuance (first : FormationResult) (blocks : List FounderBlock)
    (classes : List FounderClass) (services : List FounderServicePosting) (events : List FounderTransferPosting)
    (pending : Bool) (pendingSources unassigned : List PartialFounderPayment) :
    (finalizeFounderActivity first blocks classes services events pending pendingSources unassigned).founderIssuance =
      first.founderIssuance := by
  cases first <;> cases pending <;> cases pendingSources <;> cases unassigned <;>
    simp only [finalizeFounderActivity, founderIssuanceRows, FormationResult.founderIssuance,
      founderIssuanceMeasures, List.isEmpty_nil, List.isEmpty_cons, Bool.and_true,
      Bool.true_and, Bool.false_and, List.isEmpty_map, Bool.false_eq_true,
      ↓reduceIte, List.map_nil, List.map_map, Function.comp_def] <;>
    repeat' split <;> simp_all [FormationResult.founderIssuance, founderIssuanceMeasures, List.map_map, Function.comp_def]

/-- A separate stock purchase and the formation's V1 amounts are independent
of the subsequent founder-to-founder settlement. -/
def FormationResult.founderPurchaseAndIssuance : FormationResult → Option FormationResult × FounderIssuanceMeasures
  | .stockPurchaseWithFormation purchase issuance => (some purchase,issuance.founderIssuance)
  | result => (none,result.founderIssuance)

theorem finalizeFounderActivity_preservesPurchase (purchase first : FormationResult)
    (blocks : List FounderBlock) (classes : List FounderClass) (services : List FounderServicePosting)
    (events : List FounderTransferPosting) (pending : Bool) (pendingSources unassigned : List PartialFounderPayment) :
    (FormationResult.stockPurchaseWithFormation purchase
      (finalizeFounderActivity first blocks classes services events pending pendingSources unassigned)).founderPurchaseAndIssuance =
    (FormationResult.stockPurchaseWithFormation purchase first).founderPurchaseAndIssuance := by
  simp [FormationResult.founderPurchaseAndIssuance, finalizeFounderActivity_preservesIssuance]

/-- Reconstruct the consideration issued for property by owner and class, separately
from the control table. Post each subsequent disposition against its identified block. -/
private def formDisproportionate (x : Exchange) (otherContributions : List Position := [])
    (additionalOwners : List Nat := []) (separateMergerCompanions : Bool := false)
    (issuerBootReviews : List (Nat × FormationReview) := []) :
    Except FormationReview FormationResult := do
  if x.holdings.isEmpty then throw (review .missing "actualOwnership" "Reg. §1.351-1(b)" "missing actual share ownership")
  if !(x.holdings.map (fun h => (h.owner,h.stockClass))).Nodup ||
      x.holdings.any (fun h => h.shares == 0 || x.holdings.any (fun k =>
        k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)) then
    throw (review .invalid "founderHoldingRows" "Reg. §1.351-1(b)" "invalid share counts, duplicate holdings or conflicting class voting rights")
  let outstandingClasses := (x.holdings.map (·.stockClass)).eraseDups
  let simple := outstandingClasses.length == 1 && x.existingAssets.isEmpty && x.distributions.isEmpty &&
    x.integration == .independent && x.qualified355ControlTable.isNone &&
    x.holdings.all (fun h => x.parties.any (fun p => p.id == h.owner)) &&
    x.parties.all (fun p => p.services + p.accruedInterest + p.nonsecurityClaim == 0 && p.issuedClasses.isEmpty)
  let mut actualBlocks : List (Nat × IssuedClass) := []
  for p in x.parties do
    let held := x.holdings.filter (fun h => h.owner == p.id)
    let actual := if simple then held.map (fun h => (⟨h.stockClass,h.shares,p.stockValue⟩ : IssuedClass)) else p.issuedClasses
    if actual.isEmpty && p.stockValue > 0 then
      throw (review .missing "founderIssueBlocks" "Reg. §1.351-1(b)" "identify the final property-issue blocks by class, separately from other holdings")
    if (actual.map (·.value)).sum != p.stockValue || !(actual.map (·.stockClass)).Nodup || actual.any (fun b => b.shares == 0 || b.value == 0 ||
        !held.any (fun h => h.stockClass == b.stockClass && h.shares >= b.shares)) then
      throw (review .invalid "actualClassBlock" "Reg. §1.351-1(b)" "issued blocks contradict actual ownership")
    actualBlocks := actualBlocks ++ actual.map (fun b => (p.id,b))
  let classIds := (actualBlocks.map fun (_,b) => b.stockClass).eraseDups
  let classes ← classIds.mapM fun c => do
    let rows := actualBlocks.filterMap fun (_,b) => if b.stockClass == c then some b else none
    let shares := (rows.map (·.shares)).sum
    let value := (rows.map (·.value)).sum
    if rows.any (fun b => b.value * shares != b.shares * value) then
      throw (review .invalid "actualStockValue" "Reg. §1.351-1(b)" "unit fair values within the same issued class disagree")
    let some held := x.holdings.find? (fun h => h.stockClass == c) | throw (review .invariant "missingIssuedClass" "Reg. §1.351-1(b)" "missing class voting rights")
    return (⟨c,held.votesPerShare,shares,value⟩ : FounderClass)
  let retiredNotes := x.founderTransfers.flatMap fun t => (t.notePayments.getD []).map fun n => (t.payer,n.claimId)
  if !retiredNotes.Nodup then
    throw (review .invalid "duplicateFounderNote" "§1271(a)" "a debtor cannot fully retire the same identified obligation twice")
  let awardParcels := x.founderTransfers.flatMap fun t =>
    (t.serviceFacts.bind (·.restrictedIssuerAward)).elim [] (fun a =>
      (a.priceProperties.map (·.asset)).eraseDups)
  if !awardParcels.Nodup then
    throw (review .invalid "duplicateAwardPriceParcel" "Reg. §1.83-6(d)"
      "identify a distinct price parcel for each award at this closing")
  let employerTables := x.founderTransfers.filterMap fun t => do
    let facts ← t.serviceFacts
    let .controlledSubsidiary parent employer hs := facts.serviceRecipient | none
    return (parent,employer,hs,facts.subsidiaryLots.isSome)
  if let (issuer,_,_,_) :: _ := employerTables then
    if employerTables.any (fun (parent,y,hs,fromFormation) => issuer != parent ||
        (fromFormation && x.existingAssets.any (fun a => a.exposure.stockIssuer? == some y)) || employerTables.any
        (fun (_,z,ks,_) => y == z && (hs.length != ks.length || !hs.all ks.contains))) ||
        x.parties.any (·.id == issuer) then
      throw (review .invalid "subsidiaryServiceRegister" "Reg. §1.1032-3(e) Example 9"
        "reconcile the single issuing corporation and the ownership of each corporate employer across founder transfers")
  let transfers ← x.founderTransfers.mapM fun t => do
    let c ← transferredClass classIds t
    if t.payer == t.recipient || t.shares == 0 || !classIds.contains c ||
        !x.parties.any (fun p => p.id == t.payer) || !x.parties.any (fun p => p.id == t.recipient) then
      throw (review .invalid "founderTransfer" "Reg. §1.351-1(b)" "invalid founder transfer, owner, class or share count")
    if t.serviceFacts.isSome && t.purpose != .compensation then
      throw (review .invalid "founderServicePurpose" "Reg. §§1.351-1(b), 1.83-6(d)"
        "link the service facts to a compensatory transfer")
    if t.purpose != .gift && !(t.debtAllocation.any fun a => a.gift > 0) && t.giftTaxBasisIncrease != 0 then
      throw (review .invalid "giftAdjustmentPurpose" "§351(h)(3), §1015" "gift-tax basis increase requires an established gift")
    if t.purpose != .debtPayment && (t.principalDischarged.isSome || t.creditorBasis.isSome || t.debtTerms.isSome || t.debtAllocation.isSome || t.repurchase.isSome || t.notePayments.isSome) then
      throw (review .invalid "unexpectedDebtFacts" "Reg. §1.351-1(b)" "debt facts require a debt payment")
    return (t,c)
  let before ← undoFounderTransfers x transfers
  let mut original := []
  for p in x.parties do
    let mut issue := []
    for c in classes do
      let held := actualBlocks.find? (fun (owner,b) => owner == p.id && b.stockClass == c.stockClass)
      let finalShares := (held.map (fun (_,b) => b.shares)).getD 0
      let n ← originalCount finalShares p.id c.stockClass transfers
      if n > 0 then issue := issue ++ [⟨c.stockClass,n,← allocate c.value n c.shares⟩]
    original := original ++ [{p with stockValue := (issue.map IssuedClass.value).sum, issuedClasses := issue}]
  if let some s := x.bindingOldShareSale then
    validateBindingShareSale {x with parties := original, holdings := before, founderTransfers := []} s none true
  if let some s := x.bindingNewShareSale then
    validateBindingShareSale {x with parties := original, holdings := before, founderTransfers := []} s.sale (some s) true
  let invalid := review .invalid "awardPriceShareEvidence" "§351(a),(d), Reg. §§1.351-1(a), 1.83-6(d)"
    "reconcile the identified common shares and distinct property and service prices with the contemporaneous tax register"
  let linkedIssue := review .gap "awardPriceLinkedClosing" "§351(a),(d), Reg. §§1.351-1(a), 1.83-6(d)"
    "determine the original issues and each stock award under the documented common closing"
  let independentAwardContext := x.integration == .independent && x.distributions.isEmpty &&
    x.relatedAcquisition.isNone && x.stockSaleSeries.isNone &&
    !x.bankruptcyStockForDebt && !x.reorganizationPlan && x.qualified355ControlTable.isNone
  let singleAwardClosing := x.founderTransfers.length == 1 && independentAwardContext
  let independentElectedAward := fun (t : FounderShareTransfer) =>
    (t.serviceFacts.bind (·.restrictedIssuerAward)).any fun a =>
      a.validElection && a.priceExchange.any (·.independentClosingAfterFounderIssuance)
  let tracedGiftThenAward := x.founderTransfers.any (·.purpose == .gift) &&
    x.founderTransfers.any independentElectedAward &&
    x.founderTransfers.zipIdx.all (fun (t,i) =>
      t.purpose == .gift || (independentElectedAward t && t.sourceTransfer.any (fun source =>
        source < i && x.founderTransfers[source]?.any (fun earlier =>
          earlier.purpose == .gift && earlier.recipient == t.payer))))
  let terminalUnelectedPattern := x.founderTransfers.dropLast.all independentElectedAward &&
    x.founderTransfers.getLast?.any (fun t => t.sourceTransfer.isNone &&
      (t.serviceFacts.bind (·.restrictedIssuerAward)).any (fun a => !a.validElection &&
        a.priceExchange.any (·.independentClosingAfterFounderIssuance)))
  let sequentialAwards := x.founderTransfers.length > 1 && independentAwardContext &&
    (x.founderTransfers.all independentElectedAward || tracedGiftThenAward || terminalUnelectedPattern)
  let awardClosing := fun (t : FounderShareTransfer) =>
    (t.serviceFacts.bind (·.restrictedIssuerAward)).bind (·.priceExchange)
  let closingDate := fun t => ((awardClosing t).bind (·.closing)).getD x.date
  let dates := x.founderTransfers.map closingDate
  if !dates.Pairwise (· ≤ ·) || x.founderTransfers.any (fun t =>
      (awardClosing t).any (fun e =>
        (!e.independentClosingAfterFounderIssuance &&
          (e.portfolioBeforePayment.any (·.closing != closingDate t) ||
            e.retainedInvestmentAssetsValue.any (fun value =>
              e.portfolioBeforePayment.all (·.otherAssetsValue < value)))) ||
        e.closing.any (fun date =>
          !calendarDate date || date < x.date || (!e.independentClosingAfterFounderIssuance && date != x.date)))) then
    throw invalid
  let mut linked : Option (List Holding × List Nat × Bool) := none
  for (t,cls) in transfers do
    if let some a := t.serviceFacts.bind (·.restrictedIssuerAward) then
      if let some e := a.priceExchange then
        if !e.independentClosingAfterFounderIssuance then
          let some tax := e.postAwardTaxHoldings |
            throw (review .missing "linkedAwardTaxRegister" "§351(a), Reg. §1.351-1(a)(1)"
              "identify the common closing's ownership register including the priced and service award shares")
          let originals := contributingOwners original
          let plain := fun (p : Transferor) =>
            p.nonqualifiedPreferred +
              p.services + p.nonsecurityClaim + p.accruedInterest == 0 &&
            (p.debt == 0 || p.lots.length == 1 || p.debt ≤ (p.lots.map (·.basis)).sum || p.avoidance) &&
            p.preferredIssues.isEmpty && p.purchaseNote.isNone && (p.earnouts.getD []).isEmpty &&
            p.datedSecurity.isNone && rightsValue p == 0 && !p.nominalForQualification &&
            p.lots.all (fun l => (l.basis ≤ l.value || !originals.contains t.recipient) && match l.exposure with
              | .operating _ | .money => l.value > 0
              | _ => false)
          -- The original domestic operating transfers remain with the issuer
          -- in this closing when there is no companion disposition or planned
          -- change. The entire disputed price and all other prepayment assets
          -- are potential investment assets for the conservative bound.
          let originalRemains := x.assetPlan.isNone && x.forwardTriangularMerger.isNone && x.reverseTriangularMerger.isNone && x.typeBReorganization.isNone && x.typeERecapitalization.isNone && x.typeFReorganization.isNone && x.triangularTypeCMerger.isNone &&
            x.foreignAssetTransfer.isNone && x.inKindRedemption.isNone && x.stockConduitRedemption.isNone &&
            x.successiveIssue.isNone && x.investment.subsidiaryStructure.isNone &&
            x.investment.underlyingEntities.isNone && original.all (fun p => p.propertyBarters.isNone &&
              p.operatingPurchaseDebt.isNone)
          let operating := ((original.flatMap (·.lots)).filter (fun l => match l.exposure with | .operating _ => true | _ => false) |>.map (·.value)).sum
          let moneyLots := ((original.flatMap (·.lots)).filter (fun l => l.exposure == .money) |>.map (·.value)).sum
          let existingOperating := (x.existingAssets.filter (fun pos => match pos.exposure with | .operating _ => true | _ => false) |>.map (·.value)).sum
          let existingOther := (x.existingAssets.filter (fun pos => match pos.exposure with | .operating _ => false | _ => true) |>.map (·.value)).sum
          let validExisting := x.existingAssets.all fun pos => pos.value > 0 && match pos.exposure with
            | .operating _ | .money => true
            | _ => false
          let belowInvestmentThreshold := originalRemains && e.portfolioBeforePayment.any (fun portfolio =>
            a.totalPrice + moneyLots + existingOther + portfolio.otherAssetsValue ≤ 4 * (operating + existingOperating))
          if !singleAwardClosing || classes.length != 1 || x.holdings.any (·.stockClass != cls) ||
              !a.validElection ||
              a.firstEvent.any (fun | .forfeiture .. => true | _ => false) ||
              !e.domesticOperatingIssuer || !e.noBindingStockDisposition ||
              (e.diversifiesInterests != some false && !belowInvestmentThreshold) ||
              x.foreignParty || x.international.isSome ||
              x.bindingOldShareSale.isSome || x.bindingNewShareSale.isSome ||
              x.investment.ricOrReit || x.investment.plannedCompany.isSome ||
              x.investment.laterDiversification || x.postLookThrough.isSome ||
              !x.cashUnderwritings.isEmpty || !validExisting ||
              !otherContributions.isEmpty || !original.all plain ||
              a.priceProperties.isEmpty || (originals.contains t.recipient && a.priceProperties.any (fun p => p.employeeBasis > p.marketValue)) then
            throw linkedIssue
          let alreadyHeld := ((before.filter fun h =>
            h.owner == t.recipient && h.stockClass == cls).map (·.shares)).sum
          let comparableOrGreater := e.propertyShares ≥ alreadyHeld + t.shares - e.propertyShares
          if tax.length != x.holdings.length || !x.holdings.all tax.contains ||
              !tax.all x.holdings.contains || e.propertyShares == 0 || e.propertyShares ≥ t.shares ||
              (comparableOrGreater && e.linkedRelativelySmallProperty == some true) then
            throw invalid
          let nominal ← if originals.contains t.recipient ||
              e.linkedPrimaryPurposeQualifiesOthers == some false ||
              e.linkedRelativelySmallProperty == some false || comparableOrGreater then pure false
            else if e.linkedRelativelySmallProperty == some true &&
                e.linkedPrimaryPurposeQualifiesOthers == some true then pure true
            else throw (review .missing "linkedAwardNominalPurpose" "Reg. §1.351-1(a)(1)(ii)"
              "establish the relative value and whether the principal purpose of the small property transfer was to qualify other owners")
          let otherOwners := if nominal || originals.contains t.recipient then [] else [t.recipient]
          linked := some (tax,otherOwners,!nominal && controls (otherOwners ++ originals) tax)
  let invalidContractSource := review .invalid "founderContractSource" "§§1012, 1015; Reg. §1.351-1(b)"
    "identify an original historical or current-law stock block of the transferred class"
  let invalidGiftAdjustment := review .invalid "giftAdjustmentValue" "§351(h)(3), §1015" "invalid gift-tax basis increase"
  if transfers.any (fun (t,_) => (t.sourceContract.isSome && t.sourceTransfer.isSome) ||
      t.sourceContract.isSome != t.sourceIdentification.isSome ||
      t.sourceIdentification.any (!·.valid)) then throw invalidContractSource
  let independentGifts := x.ordinaryGiftHistories.isNone && x.international.isNone &&
    !x.foreignParty && otherContributions.isEmpty &&
    transfers.all (fun (t,_) => t.purpose == .gift)
  let rootGifts := transfers.filter (fun (t,_) => t.sourceTransfer.isNone)
  let indexedGifts := transfers.zipIdx
  let wholeRegisteredRoots := rootGifts.all fun (t,cls) =>
    original.any (fun p => p.id == t.payer &&
      p.issuedClasses.any (fun c => c.stockClass == cls && c.shares == t.shares)) &&
    before.any (fun h => h.owner == t.payer && h.stockClass == cls && h.shares == t.shares)
  let wholeGiftChain := wholeRegisteredRoots && indexedGifts.all fun ((t,cls),i) =>
    t.sourceTransfer.all fun source =>
      source < i && (transfers[source]?).any fun (parent,parentClass) =>
        parentClass == cls && parent.recipient == t.payer && parent.shares == t.shares
  let untracedSequence := independentGifts && transfers.length > 1 && !rootGifts.isEmpty &&
    indexedGifts.all (fun ((t,_),i) => t.sourceContract.isNone &&
      (if t.sourceTransfer.isSome then true
       else !indexedGifts.any (fun ((other,_),j) => j < i && other.recipient == t.payer) &&
        original.any (fun p => p.id == t.payer && p.investmentContractLots.isSome &&
          !p.investmentContractPrice.any (·.firstAcquiredStock.isSome))))
  let isolatedOriginalGift := independentGifts && (match transfers with
    | [(t,_)] => t.sourceTransfer.isNone && (t.giftTaxBasisIncrease == 0 || t.sourceContract.isSome)
    | _ => transfers.all (fun (t,_) => t.sourceTransfer.isSome || t.sourceContract.isSome ||
      original.any (fun p => p.id == t.payer && p.investmentContractPrice.any (·.firstAcquiredStock.isSome))))
  let first ← formProportionate {x with parties := original, holdings := before, founderTransfers := []}
    otherContributions (additionalOwners ++ linked.elim [] fun (_,owners,_) => owners)
    (directContractSplit := isolatedOriginalGift || untracedSequence)
    (linkedAwardControl := linked.map Prod.fst)
    (issuerBootReviews := issuerBootReviews)
    (separateMergerCompanions := separateMergerCompanions)
  let (qualified,taxable) := founderIssuanceRows first
  if qualified.isEmpty && taxable.isEmpty then return first
  let mut blocks : List FounderBlock := []
  for p in original do
    let q := qualified.find? (·.owner == p.id)
    let separate := taxable.find? (·.owner == p.id)
    let qBlocks := q.elim [] (·.contractStockBlocks)
    let tBlocks := separate.elim [] (·.contractStockBlocks)
    for c in p.issuedClasses do
      if qBlocks.isEmpty && tBlocks.isEmpty then
        let basis ← if let some s := q then do
          let some (_,_,b) := s.stockClasses.find? (fun (id,_,_) => id == c.stockClass)
            | throw (review .invariant "missingPayerBlock" "Reg. §1.351-1(b)" "missing basis of original qualifying issue")
          pure b
          else pure c.value
        blocks := blocks ++ [⟨p.id,c.stockClass,none,c.shares,some (basis,basis),none⟩]
      else
        let historicalQualified := q.any (fun row =>
          row.lots.any (fun l => p.investmentContractLots.any (·.contains l.lot)))
        let priced := [(qBlocks,historicalQualified),(tBlocks,!historicalQualified)].filterMap
          fun (pieces,historical) => (pieces.find? (·.stockClass == c.stockClass)).map
            fun piece => (piece,if historical then FounderOriginalContract.historical else .current)
        let certificate := p.investmentContractPrice.any (fun price =>
          (price.shareCertificates.getD []).any (·.stockClass == c.stockClass))
        let mut residual := 0
        let mut fractional := 0
        for (piece,source) in priced do
          let shares := piece.shareNumerator/piece.shareDenominator
          fractional := fractional + piece.shareNumerator % piece.shareDenominator
          let wholeBasis ← allocate piece.basis (shares*piece.shareDenominator) piece.shareNumerator
          residual := residual + (piece.basis-wholeBasis)
          if shares > 0 then
            blocks := blocks ++ [⟨p.id,c.stockClass,none,shares,some (wholeBasis,wholeBasis),some source⟩]
        if fractional > 0 then
          if !certificate then
            let fractionalRegister := review .missing "founderContractFractionalRegister" "§§1012, 1015; Reg. §§1.358-2, 1.1012-1(c)"
              "trace the economic entitlements to delivered certificates or identify and price the actual cash-in-lieu arrangement"
            if let some (t,_) := transfers.find? (fun (t,cls) => t.payer == p.id && cls == c.stockClass) then
              let some issued := classes.find? (·.stockClass == c.stockClass) | throw invalidContractSource
              let value ← allocate issued.value t.shares issued.shares
              return .pendingFounderGift ⟨t.payer,t.recipient,c.stockClass,t.shares,value,none,none⟩ fractionalRegister first
            throw fractionalRegister
          blocks := blocks ++ [⟨p.id,c.stockClass,none,1,some (residual,residual),some .consolidated⟩]
        else if certificate then throw invalidContractSource
  let opening := blocks
  let originalPool := fun payer cls =>
    opening.filter (fun b => b.owner == payer && b.stockClass == cls && b.contract.isSome)
  let allUntraced := transfers.all (fun (t,_) => t.sourceTransfer.isNone && t.sourceContract.isNone &&
    t.giftTaxBasisIncrease == 0 && !transfers.any (fun (other,_) => other.recipient == t.payer))
  let consolidatedPool := transfers.any (fun (t,cls) =>
    (originalPool t.payer cls).any (·.contract == some .consolidated))
  if (untracedSequence || (independentGifts && allUntraced && consolidatedPool)) &&
      !wholeGiftChain && rootGifts.all (fun (t,cls) => !(originalPool t.payer cls).isEmpty) then
    let keys := (rootGifts.map (fun (t,c) => (t.payer,c))).eraseDups
    let mut origins : List (Nat × (Nat × Nat)) := []
    let mut balances : List (Nat × Nat) := []
    let mut onward : List ((Nat × Nat) × FounderOnwardGift) := []
    for ((t,cls),i) in indexedGifts do
      let mut root := (t.payer,cls)
      if let some source := t.sourceTransfer then
        let available := do
          let (parent,parentClass) ← transfers[source]?
          let origin ← origins.lookup source
          let remaining ← balances.lookup source
          let c ← classes.find? (fun (c : FounderClass) => c.stockClass == cls)
          if parent.recipient != t.payer || parentClass != cls || remaining < t.shares then none
          else some (origin,remaining,c)
        let some (origin,remaining,c) := available | throw invalidContractSource
        let gross ← allocate c.value t.shares c.shares
        if t.giftTaxBasisIncrease > gross then throw invalidGiftAdjustment
        root := origin
        balances := (source,remaining-t.shares) :: balances
        onward := onward ++ [(root,(⟨i,source,t.payer,t.recipient,t.shares,gross⟩ : FounderOnwardGift))]
      origins := (i,root) :: origins
      balances := (i,t.shares) :: balances
    let pools ← keys.mapM fun (payer,stockClass) => do
      let some c := classes.find? (·.stockClass == stockClass) | throw invalidContractSource
      let eligible := originalPool payer stockClass
      let lot := fun source =>
        (eligible.find? (·.contract == some source)).elim (0,0) fun b =>
          (b.shares,(b.basis.map Prod.fst).getD 0)
      let (historicalShares,historicalBasis) := lot .historical
      let (currentShares,currentBasis) := lot .current
      let (consolidatedShares,consolidatedBasis) := lot .consolidated
      let total := historicalShares+currentShares+consolidatedShares
      let held := (before.find? (fun h => h.owner == payer && h.stockClass == stockClass)).elim 0 (·.shares)
      let earlier := ((original.find? (·.id == payer)).bind (·.investmentContractPrice)).elim 0 fun price =>
        ((price.priorUnpricedStock.getD []).find? (·.stockClass == stockClass)).elim 0 (·.shares)
      if earlier > held-total then throw invalidContractSource
      let unknownTiming := held-total-earlier
      let draws ← transfers.zipIdx.filterMapM fun ((t,cls),i) => do
        if t.payer != payer || cls != stockClass || t.sourceTransfer.isSome then return none
        let value ← allocate c.value t.shares c.shares
        let historicalShareBounds ← if t.giftTaxBasisIncrease == 0 || earlier+unknownTiming+consolidatedShares != 0 ||
            historicalShares == 0 || currentShares == 0 then pure none else do
          let historicalValue ← allocate c.value historicalShares c.shares
          let currentValue ← allocate c.value currentShares c.shares
          let some bounds := historicalGiftBounds historicalShares (min historicalBasis historicalValue)
                currentShares (min currentBasis currentValue) t.shares value t.giftTaxBasisIncrease
            | throw invalidContractSource
          pure (some bounds)
        let settled ← if earlier+unknownTiming != 0 || t.shares > total then pure none
          else giftPoolKnownBasis eligible c t.shares
        -- The capped basis subtracts each block's loss independently.
        -- Its difference from the gift's value is the sum of item appreciation.
        if t.giftTaxBasisIncrease > value-(settled.map Prod.snd).getD 0 then throw invalidContractSource
        return some ({
          transferIndex := i, recipient := t.recipient, shares := t.shares, value
          giftTaxBasisIncrease := t.giftTaxBasisIncrease, historicalShareBounds
          recipientGainBasis := settled.map (fun (gain,_) => gain+t.giftTaxBasisIncrease)
          recipientLossBasis := settled.map (fun (_,loss) => loss+t.giftTaxBasisIncrease)
        } : FounderGiftDraw)
      let consumed := (draws.map (·.shares)).sum
      if consumed > total+earlier+unknownTiming then throw invalidContractSource
      let mut availableEarlier := earlier
      let mut chronological := []
      for draw in draws do
        let earliestDraw := min availableEarlier draw.shares
        let earlierUnpricedDraw := if earlier > 0 && unknownTiming > 0 then none else some earliestDraw
        chronological := chronological ++ [{draw with earlierUnpricedDraw}]
        availableEarlier := availableEarlier-earliestDraw
      let fromContracts := consumed-earlier
      let individual := draws.map (fun d => d.historicalShareBounds.getD ⟨0,d.shares⟩)
      let lower := max (fromContracts-currentShares-consolidatedShares-unknownTiming) (individual.map (·.lower)).sum
      let upper := min (min fromContracts historicalShares) (individual.map (·.upper)).sum
      if lower > upper then throw invalidContractSource
      return (⟨payer,stockClass,historicalShares,historicalBasis,currentShares,currentBasis,
        consolidatedShares,consolidatedBasis,earlier,unknownTiming,⟨lower,upper⟩,chronological,
        onward.filterMap (fun (key,gift) => if key == (payer,stockClass) then some gift else none)⟩ : FounderGiftPool)
    let unresolvedGiftPool := review .missing "founderGiftPoolIdentification" "§§1012, 1015; Reg. §1.1012-1(c)"
      "establish each gift's identified shares or actual acquisition order in the shared stock pool"
    return .pendingFounderGiftPools pools unresolvedGiftPool first
  let mut services : List FounderServicePosting := []
  let mut events : List FounderTransferPosting := []
  let mut unassigned : List PartialFounderPayment := []
  let mut pendingSources : List PartialFounderPayment := []
  let histories := x.ordinaryGiftHistories.getD []
  let mut available := histories.map fun h =>
    let left := (Legal.USTax.Estate.annualExclusion (x.date/10000)).toNat * h.unitsPerDollar - h.earlierPresentGifts
    ((h.donor,h.donee),(⟨left,left⟩ : MoneyBounds))
  let mut pending := false
  let mut pendingAwards : List (FormationResult → FormationResult) := []
  for ((t,cls),index) in transfers.zipIdx do
    let terminalUnelected := sequentialAwards && terminalUnelectedPattern && index+1 == transfers.length
    let some c := classes.find? (fun c => c.stockClass == cls) | throw (review .invariant "missingFounderClass" "Reg. §1.351-1(b)" "missing transfer class")
    let awardExchange := awardClosing t
    let awardValue := awardExchange.bind (·.closingShareValue)
    let originalValue := fun perShare => perShare*c.shares == c.value
    let valuationOpen := awardExchange.any (fun e =>
      closingDate t != x.date && e.closingShareValue.isNone && e.sameShareValueAsOriginal != some true)
    if awardExchange.any (fun e =>
        e.closingShareValue.any (fun v => v == 0 ||
          (!e.independentClosingAfterFounderIssuance && !originalValue v) ||
          e.sameShareValueAsOriginal.any (fun same => same != originalValue v)) ||
        (closingDate t == x.date && e.closingShareValue.isNone && e.sameShareValueAsOriginal == some false)) then
      throw invalid
    let value ← match awardValue with
      | some perShare => pure (perShare*t.shares)
      | none => if valuationOpen then pure 0 else allocate c.value t.shares c.shares
    let payment ← founderPayment t value
    let unresolved := t.purpose == .unresolved || payment.unallocated > 0
    let proceeds := payment.proceeds
    let candidate := fun (b : FounderBlock) => b.owner == t.payer && b.stockClass == cls &&
      b.sourceTransfer == t.sourceTransfer && t.sourceContract.all (fun k => b.contract == some k)
    let pool := blocks.filter (fun b => candidate b && b.shares > 0)
    if t.sourceContract.isSome && !blocks.any candidate then throw invalidContractSource
    let firstAcquired := (original.find? (·.id == t.payer)).bind fun p =>
      p.investmentContractPrice.bind (·.firstAcquiredStock)
    let basisIdentification := review .missing "founderContractGiftIdentification" "§§1012, 1015; Reg. §1.1012-1(c)"
      "establish adequate lot identification or the actual order and basis of previously acquired shares"
    let earlier := before.any fun h =>
      h.owner == t.payer && h.stockClass == cls &&
      h.shares > ((opening.filter (fun b => b.owner == t.payer && b.stockClass == cls)).map (·.shares)).sum
    let wholeIssuedPool := !earlier && !pool.isEmpty && t.shares == (pool.map (·.shares)).sum
    if t.sourceContract.isNone && t.sourceTransfer.isNone && !wholeIssuedPool &&
        (pool.any (·.contract == some .consolidated) || (earlier && pool.any (·.contract.isSome))) then
      if t.purpose == .gift then
        return .pendingFounderGift ⟨t.payer,t.recipient,cls,t.shares,value,none,none⟩ basisIdentification first
      throw basisIdentification
    let mut selection : List (FounderBlock × Nat) := []
    if wholeIssuedPool then
      selection := pool.map fun b => (b,b.shares)
    else if let [a,b] := pool then
      let some (aBasis,_) := a.basis | throw invalidContractSource
      let some (bBasis,_) := b.basis | throw invalidContractSource
      let totalShares := a.shares + b.shares
      if t.shares > totalShares then throw invalidContractSource
      let take := fun (front back : FounderBlock) =>
        let n := min t.shares front.shares
        ([(front,n),(back,t.shares-n)]).filter (fun row => row.2 > 0)
      if let some order := firstAcquired then
        selection := if a.contract == some order.first then take a b else take b a
      else if t.shares == totalShares || aBasis*b.shares == bBasis*a.shares then
        selection := take a b
      else
        let cheaper := if aBasis*b.shares ≤ bBasis*a.shares then (a,aBasis) else (b,bBasis)
        let dearer := if aBasis*b.shares ≤ bBasis*a.shares then (b,bBasis) else (a,aBasis)
        let atEnds := fun (front back : FounderBlock × Nat) => do
          let n := min t.shares front.1.shares
          return (← allocate front.2 n front.1.shares) + (← allocate back.2 (t.shares-n) back.1.shares)
        let lower ← atEnds cheaper dearer
        let upper ← atEnds dearer cheaper
        let bounds : FounderGiftBasisTrace := ⟨t.payer,t.recipient,cls,t.shares,value,some ⟨lower,upper⟩,
          some ⟨min value lower,min value upper⟩⟩
        if t.purpose == .gift then
          return .pendingFounderGift bounds basisIdentification first
        throw basisIdentification
    else
      let some source := pool.head?.orElse (fun _ => blocks.find? candidate)
        | throw (review .invalid "founderSourceBlock" "§1012; Reg. §1.351-1(b)" "identified source block was not issued or previously received by the payer")
      if t.shares > source.shares then
        throw (review .invalid "founderSourceShares" "§1012; Reg. §1.351-1(b)" "disposition exceeds remaining shares of the identified block")
      selection := [(source,t.shares)]
    let allocated ← selection.mapM fun (b,n) => do
      let basis ← b.basis.mapM fun (gain,loss) => do
        return (← allocate gain n b.shares, ← allocate loss n b.shares)
      pure (b.contract,n,basis)
    let portions := allocated.mapM (fun (_,_,b) => b)
    let part := portions.map fun bs => ((bs.map Prod.fst).sum,(bs.map Prod.snd).sum)
    if payment.unallocated > 0 || (part.isNone && payment.notes.isSome) then
      let detail := (⟨index,t.payer,t.recipient,payment.unallocated,part.map Prod.fst,part.map Prod.snd,
        payment.notes.getD []⟩ : PartialFounderPayment)
      if payment.unallocated > 0 then unassigned := unassigned ++ [detail]
      else pendingSources := pendingSources ++ [detail]
    let additional := t.debtAllocation.getD {}
    let gift := if t.purpose == .gift then value else additional.gift
    let key := (t.payer,t.recipient)
    let mut annualGiftExclusion := none
    if let some h := histories.find? (fun h => (h.donor,h.donee) == key) then
      if let some left := available.lookup key then
        let present := h.presentInterestTransfers.contains index
        if gift > 0 then annualGiftExclusion := some (founderGiftExclusion present left gift)
        if present then
          let most := if t.purpose == .unresolved then value
            else if t.purpose == .debtPayment && t.principalDischarged.isNone && t.notePayments.isNone &&
                t.repurchase.isNone then value - (additional.cashFromCreditor+additional.vestedServices+additional.interest)
            else gift + payment.unallocated
          available := (key,⟨left.lower-most,left.upper-gift⟩) :: available
    let paid := if t.purpose == .gift then 0 else proceeds
    -- Section 1015(a) caps loss basis at each identified block's value.
    -- In a same-price chain of whole receipts, the next recipient can use the
    -- existing aggregate loss basis because each component already obeys that cap.
    let wholeGiftLoss ← if independentGifts && wholeGiftChain && allocated.length > 1 then
      let losses ← allocated.mapM fun (_,shares,b) => do
        let fairValue ← allocate c.value shares c.shares
        return b.map (fun (_,loss) => min fairValue loss)
      pure ((losses.mapM id).map List.sum)
      else pure none
    let itemizedWholeReceipt := independentGifts && wholeGiftChain &&
      (wholeGiftLoss.isSome || t.sourceTransfer.isSome)
    -- Reg. §1.1015-5(c)(3) incorporates the per-item gift-tax allocation in
    -- (b)(1)(iii). The applicable amount for one item cannot use appreciation
    -- from a different item. The aggregate supplied increase is supported up
    -- to the sum of those separate caps.
    if part.any (fun (gain,loss) => gift > 0 &&
        t.giftTaxBasisIncrease > value - max paid
          (if itemizedWholeReceipt then wholeGiftLoss.getD loss else gain)) then
      throw invalidGiftAdjustment
    let mut posting : Option AwardPosting83 := none
    let mut uncharacterizedAwardBasis := false
    blocks := blocks.map fun b => Id.run do
      if !candidate b then return b
      let some (_,n,basis) := allocated.find? (fun (k,_,_) => b.contract == k) | return b
      let residual := do
        let (gain,loss) ← b.basis
        let (sentGain,sentLoss) ← basis
        return (gain-sentGain,loss-sentLoss)
      return {b with shares := b.shares-n, basis := residual}
    let awardLedgerMatches := fun tax =>
      if sequentialAwards then
        let outside := before.filterMap fun h =>
          let issued := ((opening.filter (fun b => b.owner == h.owner &&
            b.stockClass == h.stockClass)).map (·.shares)).sum
          if h.shares > issued then some {h with shares := h.shares-issued} else none
        let issued := blocks.map fun b =>
          (⟨b.owner,b.stockClass,b.shares,
            (before.find? (·.stockClass == b.stockClass)).elim 0 (·.votesPerShare)⟩ : Holding)
        let entries := ⟨t.recipient,cls,t.shares,c.votes⟩ :: (outside ++ issued)
        bindingRegisterMatches entries tax
      else tax.length == x.holdings.length && x.holdings.all tax.contains && tax.all x.holdings.contains
    if valuationOpen then
      if !singleAwardClosing && !sequentialAwards then throw linkedIssue
      let price := do
        let a ← t.serviceFacts.bind (·.restrictedIssuerAward)
        let e ← a.priceExchange
        let parcel ← a.priceProperties.head?
        return (a,e,parcel)
      let some (a,e,parcel) := price | throw invalid
      if e.propertyShares == 0 || e.propertyShares ≥ t.shares || a.amountPaidToPayingFounder != 0 ||
          a.priceProperties.any (fun p => p.marketValue == 0 || (x.parties.flatMap (·.lots)).any (·.id == p.asset)) ||
          e.portfolioBeforePayment.any (·.closing != closingDate t) ||
          (!terminalUnelected && e.postAwardTaxHoldings.any (fun tax => a.validElection != awardLedgerMatches tax)) ||
          a.firstEvent.any (fun event => !calendarDate event.date || event.date ≤ closingDate t) then
        throw invalid
      let closingValueReview := review .missing "awardPriceClosingValue" "§83(a),(b), Reg. §1.83-2(a)"
        "establish the share fair market value at the dated award transfer or that the original class value still applies"
      pendingAwards := pendingAwards ++ [.pendingIndependentAward index t.payer t.recipient parcel.asset closingValueReview none]
      -- Ownership and source shares are known even when the compensation and
      -- basis allocations still depend on the closing value.
      blocks := blocks.map fun b => if b.owner == t.payer then {b with basis := none} else b
      blocks := blocks ++ [⟨t.recipient,cls,some index,if a.validElection then t.shares else 0,none,none⟩]
      continue
    let mut unresolvedExit := false
    let corporateService := t.serviceFacts.any (·.serviceRecipient != .payingFounder)
    if t.purpose == .compensation then
      let mut facts := t.serviceFacts.getD {serviceRecipient := .payingFounder}
      let retained := (blocks.filter (fun b => b.owner == t.payer && b.shares > 0)).map FounderBlock.serviceKey
      let outside := before.filterMap fun h => Id.run do
        if h.owner != t.payer then return none
        let issued := (opening.find? (fun b => b.owner == h.owner && b.stockClass == h.stockClass)).elim 0 (·.shares)
        return if h.shares > issued then some ((.preexistingClass h.stockClass : FounderBasisBlock),
          (h.shares-issued)*h.votesPerShare) else none
      -- Attribution can increase the payer's interest. The shares the payer
      -- still owns set a floor, even if the issuer holds some nonvested stock.
      let directVoteFloor := facts.restrictedIssuerAward.bind fun a => Id.run do
        if a.totalPrice == 0 && a.priceProperties.isEmpty then return none
        let total := (before.map fun h => h.shares*h.votesPerShare).sum
        if total == 0 then return none
        let issuedVotes := (blocks.filter (·.owner == t.payer)).map fun b =>
          b.shares * (before.find? (·.stockClass == b.stockClass)).elim 0 (·.votesPerShare)
        return some (⟨issuedVotes.sum + (outside.map Prod.snd).sum,total⟩ : Fraction304)
      let postService := fun fs qualifies omitPrice => FounderServiceFacts.post fs index t.payer t.recipient value part
        (retained ++ outside.map Prod.fst) (x.parties.flatMap fun p => p.lots.map fun l => (l.id,l.exposure))
        (closingDate t) cls t.shares directVoteFloor qualifies omitPrice
      -- Even an unresolved exchange must have a valid route-independent award
      -- and payer basis allocation. Only the parcel characterization may wait.
      let mut serviceResult := postService facts none false
      if let .error issue := serviceResult then
        if issue.code != awardPriceExchangeEvidence.code then throw issue
      if let some a := facts.restrictedIssuerAward then
        if let some e := a.priceExchange then
          let some parcel := a.priceProperties.head? | throw invalid
          if facts.serviceRecipient != .issuer || !calendarDate (closingDate t) ||
              e.propertyShares == 0 || e.propertyShares ≥ t.shares || a.amountPaidToPayingFounder != 0 ||
              (if awardValue.isSome then a.totalPrice*t.shares != e.propertyShares*value
                else a.totalPrice*c.shares != e.propertyShares*c.value) ||
              a.priceProperties.any (fun p => p.marketValue == 0 ||
                (x.parties.flatMap (·.lots)).any (·.id == p.asset)) then throw invalid
          if !singleAwardClosing && !sequentialAwards then throw linkedIssue
          let scope := awardPriceCompanionScope
          if e.postAwardTaxHoldings.any (fun tax =>
              !(tax.map (fun h => (h.owner,h.stockClass))).Nodup ||
              tax.any (fun h => h.shares == 0 || !x.holdings.any (fun existing =>
                existing.stockClass == h.stockClass && existing.votesPerShare == h.votesPerShare))) ||
              e.portfolioBeforePayment.any (·.closing != closingDate t) ||
              e.investmentValueInPaidProperty.any (· > a.totalPrice) ||
              e.retainedInvestmentAssetsTotal.any (fun v =>
                e.portfolioBeforePayment.all (·.otherAssetsValue < v) ||
                  e.retainedInvestmentAssetsValue.any (· > v)) ||
              e.actualShareholderDelivery.any (fun delivery =>
                delivery.closingReference.trimAscii.isEmpty || !delivery.parcels.Nodup ||
                delivery.parcels.length != a.priceProperties.length ||
                !delivery.parcels.all (fun id => a.priceProperties.any (·.asset == id))) ||
              e.retainedInvestmentAssetsValue.any (fun v =>
                e.portfolioBeforePayment.all (·.otherAssetsValue < v)) then throw invalid
          let investmentInteraction := e.postAwardTaxHoldings.any (controls [t.recipient]) &&
            (x.investment.ricOrReit || x.investment.plannedCompany.isSome ||
              x.investment.laterDiversification || x.postLookThrough.isSome)
          let outsideScope := !e.domesticOperatingIssuer || !e.noBindingStockDisposition ||
              x.awardPropertySubscription.isSome || investmentInteraction ||
              x.parties.any (fun p => !p.preferredIssues.isEmpty || p.nonqualifiedPreferred > 0) ||
              x.foreignParty || x.international.isSome
          if !outsideScope && !terminalUnelected then
            if let some tax := e.postAwardTaxHoldings then
              if a.validElection != awardLedgerMatches tax then throw invalid
          let determination : Except FormationReview Bool := do
            if terminalUnelected && e.postAwardTaxHoldings.all awardLedgerMatches then
              throw (review .missing "awardPriceUnvestedRegister" "§83(a)–(b), Reg. §1.83-1(a)"
                "supply the actual tax register after the final unelected award, including who owns the nonvested shares and whether the separately priced shares have vested")
            if outsideScope then throw scope
            if !a.validElection && e.postAwardTaxHoldings.isSome then
              let physicalControl := controls [t.recipient] x.holdings
              let tax := e.postAwardTaxHoldings.getD []
              let taxControl := controls [t.recipient] tax
              if taxControl != physicalControl then
                -- Austin did not apply the §1361 outstanding-stock rule to
                -- establish §368(c) control or decide the original exchange.
                throw {scope with
                  authority := "§§83(a), 351(a), 368(c); Austin, T.C. Memo. 2017-69"
                  message := "determine whether the separately priced nonvested shares count toward §368(c) control when the physical and §83 registers cross the control threshold"}
              let withoutAward := x.holdings.filterMap fun h =>
                let shares := if h.owner == t.recipient && h.stockClass == cls
                  then h.shares-t.shares else h.shares
                if shares > 0 then some {h with shares} else none
              if !taxControl && bindingRegisterMatches withoutAward tax then
                -- Either ownership view fails §351. Section 83 delays the
                -- compensation, not the independently established disposition.
                let some price := e.paidRestrictedSharesFairValue | throw (
                  review .missing "awardPriceRestrictedFMV" "§§83(a), 1001; Rev. Rul. 2007-49"
                    "establish the fair market value of the separately paid shares as actually restricted for the employee's taxable property disposition")
                if e.issuerStockInPaidProperty == some true then
                  throw {scope with message :=
                    "determine whether tendered stock of this issuer falls under §1036 or another stock-disposition rule"}
                if e.issuerStockInPaidProperty.isNone &&
                    !a.priceProperties.all (·.collectible408m == some true) then
                  throw (review .missing "awardPricePropertyKind" "§§1001, 1036"
                    "identify whether the property delivered for the paid shares includes the issuer's own stock")
                if price == a.totalPrice then return false
                throw {scope with message :=
                  "settle the taxable price distribution when the value of the restricted shares differs from the payment property's fair market value"}
              throw scope
            let some tax := e.postAwardTaxHoldings |
              throw (review .missing "awardPriceTaxOwnership" "§83(b), §351(a), Reg. §1.83-1(a)"
                "supply the actual post-award tax register")
            let hasControl := linked.elim (controls [t.recipient] tax) fun (_,_,q) => q
            if hasControl && e.diversifiesInterests != some false && e.portfolioBeforePayment.isNone then
              throw (review .missing "awardPriceClosingPortfolio" "§351(e), Reg. §1.351-1(c)"
                "establish the operating and other assets present immediately before payment for these shares")
            let instants := e.portfolioBeforePayment.bind (e.portfolioInstants a.totalPrice)
            let actualDelivery := e.actualShareholderDelivery.isSome
            let determinedCompany := if actualDelivery then do
              let p ← e.portfolioBeforePayment
              let retained ← e.classifiedRetainedInvestments p
              return decide (5*retained > 4*(p.operatingAssetsValue + p.otherAssetsValue))
            else instants.bind fun (later,intermediate) =>
              if later == intermediate then some later else none
            let agreed := determinedCompany.bind fun company =>
              if !company then some true
              else if e.diversifiesInterests == some true then some false else none
            let classification := if linked.isSome || !hasControl then some hasControl
              else if e.diversifiesInterests == some false then some true
              else agreed.orElse fun _ =>
                e.portfolioBeforePayment.elim (some hasControl) (e.controlAndPortfolio t.recipient
                  (if actualDelivery then 0 else a.totalPrice))
            let some qualifies := classification | do
              -- The deemed intermediate ownership and redistribution can
              -- change the asset result in either direction. Determine only
              -- the outcomes common to both instants unless actual records
              -- establish a later event under the existing closing terms.
              if !actualDelivery && e.diversifiesInterests == some true &&
                  instants.any (fun (later,intermediate) => later != intermediate) then
                throw {scope with
                  authority := "§351(e), Reg. §§1.351-1(c)(2), 1.83-6(d)(1)"
                  message := "determine whether the investment-company asset test includes the known payment during deemed intermediate ownership or uses the portfolio after deemed redistribution"}
              throw (review .missing "awardPricePortfolioComposition" "§351(e), Reg. §1.351-1(c)"
                "identify investment assets and diversification at the independent award closing, including actual planned delivery to the shareholder where applicable")
            if a.priceProperties.any (fun p => p.separateTaxableDisposition.any (· == qualifies)) then throw invalid
            if qualifies && awardPriceNetLoss a.priceProperties > 0 && e.reduceStock.isNone then
              throw awardPriceBasisElection
            return qualifies
          match determination with
          | .error issue =>
            if issue.kind == .invalid then throw issue
            let compensation := if a.validElection || e.postAwardTaxHoldings.isSome then
              some (⟨closingDate t,if a.validElection then value-a.totalPrice else 0⟩ : KnownAwardPriceCompensation)
              else none
            if !sequentialAwards then
              return .pendingIndependentAward index t.payer t.recipient parcel.asset issue compensation first
            pendingAwards := pendingAwards ++ [.pendingIndependentAward index t.payer t.recipient parcel.asset issue compensation]
            uncharacterizedAwardBasis := true
            serviceResult := postService facts none true
          | .ok qualifies =>
            if !qualifies && a.priceProperties.any (fun p => p.employeeBasis > p.marketValue) &&
                (closingDate t == x.date || outstandingClasses.length == 1 ||
                  e.sameShareValueAsOriginal == some true) &&
                e.postAwardTaxHoldings.any (fun tax => directValueMajority t.recipient tax classes) then
              if a.priceLossDisallowed267 == some false then
                throw awardPriceRelatedLoss
              facts := {facts with restrictedIssuerAward := some {a with priceLossDisallowed267 := some true}}
            serviceResult := postService facts (some qualifies) false
        else
          -- Reconstruct tax ownership at this transfer, not at the end of
          -- a potentially multi-transfer settlement. Only vested/elected
          -- awards enter the employee's tax-owned stock blocks.
          let outsideHoldings := before.filterMap fun h =>
            let issued := (opening.find? (fun b => b.owner == h.owner && b.stockClass == h.stockClass)).elim 0 (·.shares)
            if h.shares > issued then some {h with shares := h.shares-issued} else none
          let tax := outsideHoldings ++ (blocks.filterMap fun b =>
            if b.shares == 0 then none else some (⟨b.owner,b.stockClass,b.shares,
              (before.find? (·.stockClass == b.stockClass)).elim 0 (·.votesPerShare)⟩ : Holding)) ++
            (if a.validElection then [⟨t.recipient,cls,t.shares,c.votes⟩] else [])
          if a.priceProperties.any (fun p => p.separateTaxableDisposition == some true &&
              p.employeeBasis > p.marketValue) && directValueMajority t.recipient tax classes then
            if a.priceLossDisallowed267 == some false then
              throw awardPriceRelatedLoss
            facts := {facts with restrictedIssuerAward := some {a with priceLossDisallowed267 := some true}}
            serviceResult := postService facts none false
          if let .error issue := serviceResult then
            if let some parcel := a.priceProperties.find? (fun p =>
                p.marketValue != p.employeeBasis && p.separateTaxableDisposition != some true) then
              pendingAwards := pendingAwards ++ [.pendingIndependentAward index t.payer t.recipient parcel.asset issue none]
              -- Continue with only route-independent ownership and payer
              -- allocation; the employee basis is not safe to propagate.
              uncharacterizedAwardBasis := true
              serviceResult := postService facts none true
      let service ← serviceResult
      posting := service.restrictedAward.map (·.employee)
      -- The fallback service validates the award and propagates payer
      -- allocations, but its employee stock basis is not determined.
      if !uncharacterizedAwardBasis then
        services := services ++ [service]
      if service.basisReview.isSome then
        if !uncharacterizedAwardBasis then pending := true
        unresolvedExit := corporateService && retained.isEmpty && outside.isEmpty
      if corporateService then
        blocks := blocks.map fun b => Id.run do
          if b.owner != t.payer || b.shares == 0 then return b
          let adjusted := do
            let (g,l) ← b.basis
            let n ← (service.retainedBasisAdditions.lookup b.serviceKey).join
            return (g+n,l+n)
          return {b with basis := adjusted}
    let received := if unresolved || uncharacterizedAwardBasis then none
      else if let some r := posting then some (r.closingBasis,r.closingBasis)
      else if gift == 0 then some (value,value)
      else part.map fun (gain,loss) =>
        (max paid gain + t.giftTaxBasisIncrease, min value (max paid (wholeGiftLoss.getD loss) + t.giftTaxBasisIncrease))
    let owned := if posting.any (!·.employeeOwnsAtClosing) then 0 else t.shares
    blocks := blocks ++ [⟨t.recipient,cls,some index,owned,received,none⟩]
    if unresolved || (t.purpose == .debtPayment && t.notePayments.isNone && (t.principalDischarged.isNone || t.creditorBasis.isNone)) then pending := true
    if let some (gainBasis,lossBasis) := part then
      if let some (nextGain,nextLoss) := received then
        if !unresolvedExit && (t.purpose != .debtPayment || t.principalDischarged.isSome || t.notePayments.isSome) then
          let event : FounderTransferPosting := {
            toFounderShareTransfer := t, value, payerBasis := gainBasis, payerLossBasis := lossBasis
            payerRealizedGain := if corporateService then 0 else if gift > 0 then (paid - gainBasis : Nat) else founderStockRealization proceeds gainBasis lossBasis
            grossGift := gift, annualGiftExclusion, recipientServiceIncome := if t.purpose == .compensation then (posting.map (·.closingIncome)).getD value else additional.vestedServices
            recipientInterestIncome := payment.interestIncome, notePostings := payment.notes
            recipientGainBasis := nextGain, recipientLossBasis := nextLoss
            repurchasePremium := payment.premium, currentlyDeductiblePremium := payment.deductible
            grossDebtCancellation := payment.grossCancellation, taxableDebtCancellation := payment.taxableCancellation
            creditorRealizedGain := payment.creditorGain}
          events := events ++ [event]
  if !pendingAwards.isEmpty then
    -- Keep the original issuance bases, not final classes with unknown
    -- award basis, while retaining independently determined settlements.
    let settled := if pending || !services.isEmpty || !events.isEmpty || !pendingSources.isEmpty || !unassigned.isEmpty then
      finalizeFounderActivity first blocks classes services events true pendingSources unassigned
      else first
    return pendingAwards.foldr (fun wrap original => wrap original) settled
  return finalizeFounderActivity first blocks classes services events pending pendingSources unassigned

private def classifyPreferredIssues (x : Exchange) (p : Transferor) : Except FormationReview Transferor := do
  let transitionApplies := x.preferredTransition.any (·.applies)
  let mut party := p
  if transitionApplies && p.nonqualifiedPreferred > 0 then
    if !p.issuedClasses.isEmpty || !p.preferredIssues.isEmpty then
      throw (review .missing "transitionIssueClasses" "Reg. §§1.351-2(e), 1.356-7(a)"
        "identify the old-law preferred issue by class when other share blocks are itemized")
    party := {p with stockValue := p.stockValue+p.nonqualifiedPreferred, nonqualifiedPreferred := 0}
  let classes := p.preferredIssues.map (·.stockClass)
  if !classes.Nodup || p.issuedClasses.any (fun c => classes.contains c.stockClass) then
    throw (review .invalid "repeatedPreferredClass" "§351(g)" "preferred shares already appear as an issued class")
  for issue in p.preferredIssues do
    if issue.shares == 0 || issue.value == 0 || !x.holdings.any (fun h =>
        h.owner == p.id && h.stockClass == issue.stockClass && h.shares >= issue.shares) then
      throw (review .invalid "preferredIssueHoldings" "§351(g)" "preferred issue must have positive value and reconcile to its holdings")
    let dated := issue.datedRights.getD []
    if dated.any (fun r => !calendarDate r.earliestExercise || r.earliestExercise < x.date) then
      throw (review .invalid "preferredExerciseDate" "§351(g)(2)(B)" "identify a valid earliest exercise date on or after the issue date")
    if dated.any (fun r => r.replacement.any (fun h =>
        !p.lots.any (fun l => l.id == h.surrenderedLot && l.exposure.stockIssuer?.isSome))) then
      throw (review .invalid "replacementServiceStock" "Reg. §§1.351-2(e), 1.356-7(c)" "trace each replacement right to stock exchanged by this holder")
    for r in dated do
      if let some h := r.replacement then
        let dates := h.interveningIssues.map (·.issuedOn)
        if !dates.Pairwise (· ≤ ·) || dates.any (fun d => !calendarDate d || d > x.date) then
          throw (review .invalid "serviceStockDates" "Reg. §1.356-7(c),(f)" "enter actual intervening issue dates in transaction order through this exchange")
        if h.statusAtEffectiveDate.isSome && !dates.any (· < 20001002) then
          throw (review .invalid "orphanEarlierServiceStatus" "Reg. §1.356-7(f)" "an opening service-status finding requires an intervening issue before October 2, 2000")
    let price := p.investmentContractPrice.getD {}
    let covered := issue.bindingContractShares.getD 0
    if issue.bindingContractShares.isSome &&
        (!p.investmentContract.any (·.protects) || !p.investmentContractLots.any
          (fun ids => !ids.isEmpty && ids.length < p.lots.length) || covered > issue.shares) then
      throw contractPriceInvalid
    let oldValue ← allocate issue.value covered issue.shares
    let transition := transitionApplies || covered == issue.shares
    let nonqualified := fun earlierStatus => issue.nonqualifiedAt x.date transition (fun _ => earlierStatus)
    if nonqualified false != nonqualified true then
      throw (review .missing "earlierServiceStatus" "Reg. §1.356-7(c),(f)" "establish service-stock status at the start of the covered chain under the law then applicable")
    let n := if nonqualified false then covered else issue.shares
    let v := if nonqualified false then oldValue else issue.value
    if issue.bindingContractShares.isSome && n > 0 then
      -- Any qualifying preference must appear on the same contract as its price.
      match price.classShares,price.classValues with
      | some rows,_ => if (rows.lookup issue.stockClass).getD 0 != covered then throw contractPriceInvalid
      | _,some rows => if (rows.lookup issue.stockClass).getD 0 != oldValue then throw contractPriceInvalid
      | _,_ => throw contractPriceMissing
    if n > 0 then
      if party.stockValue > 0 && party.issuedClasses.isEmpty then
        throw (review .missing "ordinaryIssueClasses" "§351(h)(2), §358" "identify existing ordinary issue classes to allocate basis to qualifying preferred")
      let classes := party.issuedClasses ++ [⟨issue.stockClass,n,v⟩]
      party := {party with stockValue := party.stockValue + v, issuedClasses := classes}
    party := {party with nonqualifiedPreferred := party.nonqualifiedPreferred + (issue.value-v)}
  if !p.preferredIssues.isEmpty && p.nonqualifiedPreferred == 0 && p.preferredIssues.all (·.bindingContractShares.isSome) then
    party := {party with investmentContractPrice := some {(p.investmentContractPrice.getD {}) with independentPreferred := some true}}
  return {party with preferredIssues := []}

/-- Resolve applicable preferred-stock law before evaluating qualification,
basis by class or either leg of a compound filing. -/
def preparePreferred (x : Exchange) : Except FormationReview Exchange := do
  if x.preferredTransition.any (fun r => !calendarDate r.date || r.date > x.date) then
    throw (review .invalid "preferredTransitionDate" "TRA 1997 §1014(f)(2)" "identify a valid dated record of this transaction on or before the transfer")
  if x.preferredTransition.isNone && x.parties.all (·.preferredIssues.isEmpty) then return x
  return {x with parties := ← x.parties.mapM (classifyPreferredIssues x)}

/-- These are the other owners' postings from the assessment of the entire group.
Removing the seller before assessing control would change both sides of the transaction. -/
private def companionPostings (seller : Nat) (result : FormationResult) : FormationResult :=
  match result with
  | .qualified ps => .qualified (ps.filter (fun p => p.owner != seller))
  | .taxable reason ps => .taxable reason (ps.filter (fun p => p.owner != seller))
  | .mixed qs ts =>
    let others := qs.filter (fun p => p.owner != seller)
    let failed := ts.filter (fun p => p.owner != seller)
    if failed.isEmpty then .qualified others
    else if others.isEmpty then .taxable "§351: companion transferors fail the applicable qualification test" failed
    else .mixed others failed
  | outcome => outcome

/-- Reconcile a redeemed acquirer-share schedule or a sold issuer-stock schedule against its own lot totals. -/
private def checkedBlocks (schedule : RedemptionSchedule304) (totalValue basis cash : Nat) :
    Except FormationReview (List RedemptionBlock304) := do
  let blocks : List RedemptionBlock304 := match schedule with
    | .uniformIssue => [⟨0,totalValue,basis,cash⟩]
    | .identified bs => bs
  if !(blocks.map (·.id)).Nodup || blocks.any (fun b => b.value == 0 || b.redeemedValue > b.value) ||
      (blocks.map (·.value)).sum != totalValue || (blocks.map (·.basis)).sum != basis ||
      (blocks.map (·.redeemedValue)).sum != cash then
    throw (review .invalid "redemptionBlocks" "§301(c), §304(a)" "reconcile distinct stock blocks, their pre-redemption values and bases, and the value redeemed")
  return blocks.filter (fun b => b.redeemedValue > 0)

/-- Apply nondividend proceeds to the shares receiving the distribution under §301(c). -/
private def recoveryByBlock (schedule : RedemptionSchedule304) (totalValue basis cash excess : Nat) :
    Except FormationReview (List BlockRecovery304) := do
  let blocks ← checkedBlocks schedule totalValue basis cash
  blocks.mapM fun b => do
    let nondividend ← allocate excess b.redeemedValue cash
    let redeemedBasis ← allocate b.basis b.redeemedValue b.value
    let (recovered,gain) := recover301 nondividend redeemedBasis
    return (⟨b.id,b.redeemedValue,b.redeemedValue - nondividend,redeemedBasis,recovered,gain⟩ : BlockRecovery304)

/-- Adjust ordinary-sale profit for seller-paid expenses while preserving
gross purchaser consideration. Section 304 note settlement in this route
requires zero selling costs. -/
private def FinancedLot.permittedStockPurchaseNote (f : FinancedLot) (route : AcquisitionRoute) : Bool :=
  f.qualifyingDebt + f.otherDebt + f.recapture == 0 && f.relatedBuyer.isNone &&
    (route == .ordinary || f.sellingCosts == 0)

/-- In the ordinary sale, changing selling costs cannot change whether a
note can be traced to the independently priced gross stock acquisition. -/
theorem ordinaryStockPurchaseNote_sellingCosts (f : FinancedLot) (costs : Nat) :
    ({f with sellingCosts := costs} : FinancedLot).permittedStockPurchaseNote .ordinary =
      f.permittedStockPurchaseNote .ordinary := rfl

/-- Entire related-stock lot sold for an at-par purchaser note plus any cash.
There is no separately contributed property or stock consideration in this sale. -/
private def pureRedemptionNote (x : Exchange) (seller : Transferor) (a : RelatedAcquisition) : Option FinancedLot := do
  let n ← seller.purchaseNote
  let [f] := n.lots | none
  let [l] := seller.lots | none
  if !x.founderTransfers.isEmpty || x.bankruptcyStockForDebt || x.reorganizationPlan ||
      x.international.isSome ||
      x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory) ||
        u.purchaser == seller.id || u.underwriter == seller.id ||
        u.purchaser == a.acquirer || u.purchaser == a.issuer) ||
      seller.expenseSchedule.isSome ||
      x.courtPayments.any (!·.isEmpty) || a.bankFormation.isSome || a.separateCashPrice.isSome ||
      a.ratableCashExchange.getD false || !a.debts.isEmpty || !seller.preferredIssues.isEmpty ||
      seller.stockValue + seller.nonqualifiedPreferred + seller.services + seller.accruedInterest +
      seller.nonsecurityClaim + seller.debt + seller.deductibleDebt != 0 || seller.issuerDebtFacts.isSome ||
      f.lot != a.lot || l.id != a.lot || f.principal == 0 || f.principal != seller.otherBoot ||
      seller.cash + f.principal != l.value || !f.permittedStockPurchaseNote a.route then none
  else some f

/-- At-par purchaser principal on the identified stock lot can supply
the full separate price without a redundant total. Additional cash or
jointly priced stock requires its own settlement allocation. -/
def inferredWholeStockNotePrice (x : Exchange) (a : RelatedAcquisition) : Option Nat := do
  if a.separateNotePrice.isSome || a.separateCashPrice.isSome ||
      a.additionalTargetLots.isSome || a.bankFormation.isSome || !a.debts.isEmpty ||
      x.international.isSome || x.foreignParty || x.bankruptcyStockForDebt || x.reorganizationPlan then none
  else do
    let seller ← x.parties.find? (·.id == a.owner)
    let lot ← seller.lots.find? (·.id == a.lot)
    let n ← seller.purchaseNote
    let f ← n.lots.find? (·.lot == a.lot)
    let total := (seller.lots.map (·.value)).sum
    let joint := a.ratableCashExchange.getD false
    -- When the documented ratable cash slice and the traced note consume
    -- all of the target's price, no issuer shares can pay for that target.
    let fullyPaid := if joint then
        a.route != .ordinary && seller.stockValue > 0 && seller.cash > 0 && f.principal < lot.value &&
        a.issuerSaleSchedule.isNone && a.redemptionSchedule.isNone &&
        a.jointNoteRedemptionSellingCosts.isNone && a.jointNoteShareholderOrganizationCost.isNone &&
        a.jointNoteShareholderFacilitativeCost.isNone &&
        seller.cash * lot.value == (lot.value - f.principal) * total
      else f.principal == lot.value
    if seller.lots.length > 1 && f.principal > 0 && fullyPaid &&
        f.permittedStockPurchaseNote a.route then some lot.value else none

private def FinancedLot.hasEconomicNoteTerms (f : FinancedLot) : Bool :=
  f.principal + f.qualifyingDebt + f.otherDebt + f.sellingCosts + f.recapture > 0 || !f.receipts.isEmpty

/-- Keep a determined companion leg when a separate one needs a finding.
Malformed evidence and requests for finer monetary units apply to the entire input. -/
private def captureLeg (assessment : Except FormationReview FormationResult) : Except FormationReview FormationResult :=
  match assessment with
  | .error r => if r.scaleFactor == 1 && (r.kind == .missing || r.kind == .gap) then
      .ok (.undeterminedLeg r) else .error r
  | .ok result => .ok result

private def combinedIssue := review .gap "combinedRelatedAcquisition" "§304(b)(2)–(3)"
  "allocate consideration, earnings and basis to each corporation in the stock acquisition and companion exchanges"

private def relatedPriceIssue := review .invalid "relatedPrice" "§304(a)" "consideration must reconcile to the transferred stock"

private def validatePurchaseIdentity (a : RelatedAcquisition) (lot : Lot) : Except FormationReview Unit := do
  if !a.issuerInAcquirer.valid || !a.sellersInIssuer.valid || !a.sellersInAcquirer.valid || a.issuer == a.acquirer then
    throw (review .invalid "relatedOwnership" "§304(a),(c)" "provide distinct corporations and valid vote and value fractions")
  if lot.exposure.stockIssuer? != some a.issuer then
    throw (review .invalid "relatedIssuer" "§304(a)" "transferred stock must identify the issuing corporation")

private def corporateDividendReturnIssue := review .missing "corporateDividendReturn" "§1059(b), §301(c)"
  "supply the redeemed block basis, gross inclusions, allowable dividend deductions and available earnings and profits"

private def targetBlockPriceIssue := review .invalid "standaloneTargetBlockPrice" "§§1001(b), 1012, 304(a)"
  "identify one positive contract price for each separately priced target stock block and reconcile the sum to total cash"

private def splitNoteIssue := review .gap "splitInstallmentNote" "§351, §453"
  "complete the joint redemption and companion basis trace or the purchaser note's distribution under the court plan"

/-- This domestic joint schedule exhausts the property consideration with
cash and face-value purchaser debt. Target principal is identified independently
of the cash split. The seller's residual asset ledger has its own note rows. -/
private def jointTargetNote (x : Exchange) (seller : Transferor) (a : RelatedAcquisition) :
    Option FinancedLot := do
  let notes ← seller.purchaseNote
  let note ← notes.lots.find? (·.lot == a.lot)
  if a.ratableCashExchange.getD false && a.route != .ordinary && a.separateNotePrice.isNone &&
      a.separateCashPrice.isNone && a.bankFormation.isNone && a.debts.isEmpty &&
      a.additionalTargetLots.isNone && (a.redemptionSchedule.isNone || a.corporateDividend.isSome) &&
      a.retainedParentBasis.isNone && a.subsidiaryStockAcquisitionCosts.isNone &&
      x.international.isNone && !x.foreignParty && !x.reorganizationPlan &&
      !x.bankruptcyStockForDebt && x.founderTransfers.isEmpty &&
      x.cashUnderwritings.all (fun u => u.principalResale.isNone && (u.agent || u.transitory) &&
        u.purchaser != seller.id && u.underwriter != seller.id &&
        u.purchaser != a.acquirer && u.purchaser != a.issuer) &&
      (seller.distributedAssets.all List.isEmpty || a.jointNoteDistributedAssetLots.isSome) &&
      seller.earnouts.isNone && seller.expenseSchedule.isNone && seller.preferredIssues.isEmpty &&
      seller.issuerPurchaseRights.isNone && seller.issuerDebtFacts.isNone &&
      seller.debt + seller.deductibleDebt + seller.nonqualifiedPreferred + seller.services +
        seller.accruedInterest + seller.nonsecurityClaim == 0 &&
      notes.principal + ((seller.distributedAssets.getD []).map (·.value)).sum == seller.otherBoot &&
      note.principal > 0 &&
      note.qualifyingDebt + note.otherDebt + note.recapture == 0 && note.relatedBuyer.isNone &&
      seller.lots.all (fun l => l.id == a.lot || (match l.exposure with | .operating _ => true | _ => false)) then
    some note else none

/-- Match tangible consideration records to transferred parcels exactly
once. Cash and fixed note retain their preexisting independent allocations. -/
private def tracedJointNoteAssets (seller : Transferor) (a : RelatedAcquisition) :
    List (Nat × DistributedAsset) :=
  (seller.distributedAssets.getD []).filterMap fun asset =>
    ((a.jointNoteDistributedAssetLots.getD []).lookup asset.lot).map fun id => (id,asset)

private def jointNoteTraceIssue := review .invalid "jointNoteDistributedAssetTrace" "§§301(b), 302(a), 304(a), 351(b)"
  "identify each distributed asset once and trace its FMV to a transferred lot whose joint price can absorb it"

/-- The target's known note and ratable cash price leave part of its FMV
payable in stock or in separately identified noncash boot. Its possible
boot share is bounded by its own unpaid value and by what the other parcels
can absorb. These are constraints on evidence, not alternative elections. -/
private def mixedJointNotePrice (x : Exchange) (seller : Transferor) (a : RelatedAcquisition) (ledger : PurchaseNote) :
    Except FormationReview (Option JointNotePriceBounds) := do
  if x.parties.length != 1 || x.integration != .independent || seller.otherBoot ≤ ledger.principal then return none
  let some note := jointTargetNote x {seller with otherBoot := ledger.principal, distributedAssets := none} a
    | return none
  let some target := seller.lots.find? (·.id == a.lot) | return none
  validatePurchaseIdentity a target
  checkTransferorIds x
  let (total,_) ← validateFormationAmounts seller
  let pieces ← seller.lots.mapM fun l => do
    let cash ← allocate seller.cash l.value total
    let face := (ledger.lots.find? (·.lot == l.id)).elim 0 FinancedLot.principal
    return (l.id,cash,decide (cash+face ≤ l.value),l.value-(cash+face))
  if !pieces.all (fun (_,_,fits,_) => fits) then return none
  let some (_,cash,_,residual) := pieces.find? (fun (id,_,_,_) => id == a.lot) | return none
  let otherCapacity := ((pieces.filter (fun (id,_,_,_) => id != a.lot)).map (fun (_,_,_,room) => room)).sum
  let property := seller.otherBoot-ledger.principal
  let lower := property-otherCapacity
  let upper := min property residual
  return some ⟨a.owner,a.lot,cash,note.principal,lower,upper,residual-upper,residual-lower⟩

private def assessSingleAcquisition (x : Exchange) (priorCashSale : Bool := false) : Except FormationReview FormationResult := do
  let ordinary := fun () => if x.founderTransfers.isEmpty then formProportionate x (priorCashSale := priorCashSale) else formDisproportionate x
  let some a := x.relatedAcquisition | return ← ordinary ()
  if a.standaloneTargetBlockPrices.isSome then throw targetBlockPriceIssue
  let some seller := x.parties.find? (fun p => p.id == a.owner) | throw missingRelatedSeller
  let some lot := seller.lots.find? (fun l => l.id == a.lot) | throw missingRelatedLot
  validatePurchaseIdentity a lot
  if let some fee := a.jointNoteShareholderFacilitativeCost then
    let badFee := review .invalid "jointNoteFacilitativeCostFacts" "Reg. §1.263(a)-5(a)(5),(b),(k)"
      "reconcile the shareholder-paid facilitation invoice to the independent exchange and the unsold portion of documented costs"
    let documented : Option Bool := do
      let note ← jointTargetNote x seller a
      let costs ← a.jointNoteRedemptionSellingCosts
      return costs+fee.amount == note.sellingCosts
    if fee.amount == 0 || fee.recordReference.trimAscii.isEmpty || documented != some true ||
        a.jointNoteShareholderOrganizationCost.isSome || a.issuerSaleSchedule.isNone ||
        fee.taxableDispositionLot.any (fun id => !seller.lots.any (·.id == id)) ||
        a.redemption.bind RedemptionFacts304.exchangeTreatment != some true then throw badFee
  -- Section 317(a) excludes the acquirer's own stock and stock rights.
  -- Preferred shares can nevertheless be other property for §351(b).
  let issuerBoot := rightsValue seller + seller.nonqualifiedPreferred
  let jointIssuerInstruments := seller.lots.length == 1 && issuerBoot > 0 && seller.otherBoot == rightsValue seller &&
    seller.stockValue + seller.nonqualifiedPreferred > 0 && seller.cash > 0 && seller.debt + seller.deductibleDebt == 0 &&
    a.bankFormation.isNone && a.separateCashPrice.isNone && a.separateNotePrice.isNone
  if a.issuerSaleSchedule.isSome && (!(a.ratableCashExchange.getD false || jointIssuerInstruments) || a.redemptionSchedule.isSome ||
      a.distributionStockBasis.isSome || a.redemption.bind RedemptionFacts304.exchangeTreatment == some false) then
    throw (review .invalid "issuerSaleScheduleTerms" "§302(a), §304(b)(3)" "the sold issuer-stock schedule belongs to a joint cash-price exchange sale")
  if a.redemptionSchedule.isSome && a.redemption.bind RedemptionFacts304.exchangeTreatment == some true then
    throw (review .invalid "redemptionScheduleCharacter" "§301(c), §302(a)" "the deemed-share distribution schedule conflicts with exchange treatment")
  let links := a.indirectOwnership.getD []
  if a.ratableCashExchange.getD false && (a.separateCashPrice.isSome || seller.lots.length < 2 ||
      seller.stockValue == 0 || seller.cash == 0) then
    throw (review .invalid "jointCashTerms" "§304(b)(3), §351(b)" "an undivided shares-and-cash price requires multiple property lots, qualifying stock, cash and no separate purchase price")
  let measured := [(a.owner,a.issuer),(a.owner,a.acquirer),(a.issuer,a.acquirer)] ++ links.map (fun e => (e.holder,e.corporation))
  if !measured.Nodup || links.any (fun e => e.holder == e.corporation || !e.stake.valid) then
    throw (review .invalid "indirect304Ownership" "§304(c)(1)" "indirect links must be unique ownership measurements between distinct entities")
  let tracedSources := a.potentialAcquiringSource.isSome || a.potentialIssuingSource.isSome
  let sources := a.potentialAcquiringSource.toList ++ a.potentialIssuingSource.toList
  let sourceIds := sources.map (·.corporation)
  let crossRole := a.potentialAcquiringSource.filter (·.corporation == a.issuer) |>.orElse fun _ =>
    a.potentialIssuingSource.filter (·.corporation == a.acquirer)
  let crossRoleDomestic := crossRole.isSome && sources.length == 1 &&
    crossRole.all (fun t => !t.foreignCorporation) && !x.foreignParty && x.international.isNone &&
    x.integration == .independent && x.parties.length == 1 && seller.lots.length == 1 &&
    !x.bankruptcyStockForDebt && !x.reorganizationPlan && x.founderTransfers.isEmpty &&
    seller.cash == lot.value && seller.stockValue+seller.otherBoot+seller.debt+seller.deductibleDebt+
      seller.nonqualifiedPreferred+seller.services+seller.nonsecurityClaim+seller.accruedInterest == 0 &&
    seller.purchaseNote.isNone && seller.issuerDebtFacts.isNone && a.debts.isEmpty &&
    a.bankFormation.isNone && a.redemptionSchedule.isNone && a.corporateDividend.isNone
  if !sourceIds.Nodup || (crossRole.isSome && !crossRoleDomestic) then throw combinedIssue
  let historicalControl := fun (t : DividendSource304) =>
    t.controlMeasuredOn.any (fun d => calendarDate d && d < x.date)
  let disputedSourceControl := crossRole.any (fun t =>
    !historicalControl t && !t.control.sameRatio a.issuerInAcquirer)
  if let some account := a.sharedDividendAccount then
    let reconciled := crossRole.any fun t =>
      let actualEP := if t.corporation == a.issuer then a.issuingAvailableEP else a.acquiringAvailableEP
      t.corporation == account.corporation && !disputedSourceControl &&
        t.availableEP.isSome && t.availableEP == actualEP
    if !crossRoleDomestic || !reconciled || account.recordReference.trimAscii.isEmpty then
      throw (review .invalid "sharedDividendAccountFacts" "§304(b)(2), Reg. §1.304-4(b)"
        "match the same domestic corporation, acquisition-date control and eligible earnings across both roles in its documented account")
  if sources.any (fun t => !t.control.valid || t.controlMeasuredOn.any (fun d => !calendarDate d || d > x.date)) ||
      a.potentialAcquiringSource.any (·.corporation == a.acquirer) ||
      a.potentialIssuingSource.any (·.corporation == a.issuer) ||
      a.potentialIssuingSource.any (·.neitherTaxedNorCfcEP.isSome) ||
      a.potentialAcquiringSource.any (fun t => !t.foreignCorporation && t.neitherTaxedNorCfcEP.isSome) ||
      a.potentialAcquiringSource.any (fun t => links.any (fun e => e.holder == t.corporation && e.corporation == a.acquirer && !e.stake.sameRatio t.control)) ||
      a.potentialIssuingSource.any (fun t => links.any (fun e => e.holder == a.issuer && e.corporation == t.corporation && !e.stake.sameRatio t.control)) then
    throw (review .invalid "dividendSourceTrace" "Reg. §1.304-4(b)" "reconcile the corporation, direction of control, separate earnings pool and any foreign acquiring-source facts")
  let route := a.route
  if let some r := a.redemption then
    if let some w := r.entityWaiver then
      if a.individualSeller == some true || r.familyWaiver.isSome || !w.valid a.owner ||
          (w.completeAttribution && w.relatedPeople.isEmpty &&
            r.ownsAnyIssuerStockAfter && w.entityConditions.onlyFamilyStockAfter) then
        throw (review .invalid "entityWaiverRecords" "§302(c)(2)(C), §304(b)(1)" "reconcile the entity, family-to-entity ownership chains and distinct related-person agreements")
  if a.redemption.any (·.familyWaiver.isSome) && a.individualSeller != some true then
    throw (review .invalid "waiverSeller" "§302(c)(2)" "identify the individual claiming this family attribution waiver")
  let parentPurchase := route == .subsidiary && lot.value > 0 && seller.lots.length == 1 &&
    ((seller.cash == lot.value && seller.stockValue + seller.otherBoot + seller.debt + seller.deductibleDebt +
      seller.nonqualifiedPreferred == 0) || (pureRedemptionNote x seller a).isSome)
  if a.subsidiaryStockAcquisitionCosts.isSome && (!parentPurchase || x.foreignParty || x.international.isSome ||
      x.reorganizationPlan || x.bankruptcyStockForDebt) then
    throw (review .invalid "subsidiaryStockCost" "§1012, §304(a)(2)" "identify a domestic separate-company purchase of the entire parent stock lot for cash or a traced at-par note")
  let jointCorporate := a.corporateDividend.isSome && route == .brotherSister &&
    (jointIssuerInstruments || a.ratableCashExchange.getD false)
  if let some f := a.corporateDividend then
    if route == .ordinary || a.individualSeller == some true ||
        a.redemption.any (fun r => r.familyWaiver.isSome || r.entityWaiver.any (·.kind != .corporation)) ||
        !calendarDate f.exDividendDate || f.exDividendDate > x.date || x.foreignParty || x.international.isSome ||
        x.reorganizationPlan || x.bankruptcyStockForDebt || a.bankFormation.isSome ||
        (!jointCorporate && a.redemptionSchedule.isSome) || a.distributionStockBasis.isSome || a.issuerSaleSchedule.isSome ||
        (!jointCorporate && (seller.lots.length != 1 || !((seller.cash == lot.value && lot.value > 0 &&
          seller.stockValue + seller.otherBoot + seller.nonqualifiedPreferred + seller.debt + seller.deductibleDebt == 0) ||
          (pureRedemptionNote x seller a).isSome))) then
      throw (review .invalid "corporateDividendTerms" "§1059(e)(1)(A)(iii), §304" "identify a domestic common-stock purchase and its ex-dividend date, corporate seller and redeemed share records")
  let parentSchedule := parentPurchase && a.individualSeller == some true
  if a.redemptionSchedule.isSome && (!(a.ratableCashExchange.getD false || jointIssuerInstruments || parentSchedule) ||
      a.distributionStockBasis.isSome) then
    throw (review .invalid "redemptionScheduleTerms" "§301(c), §304(a)" "supply one documented distribution basis schedule for the joint exchange or subsidiary purchase of an individual’s parent stock")
  if a.retainedParentBasis.isSome && (!(parentSchedule || (parentPurchase && a.corporateDividend.isSome)) ||
      !a.redemption.any (fun r => r.ownsAnyIssuerStockAfter && !r.familyWaiver.any (·.onlyFamilyStockAfter) &&
        !r.entityWaiver.any (·.entityConditions.onlyFamilyStockAfter))) then
    throw (review .invalid "retainedParentShares" "Reg. §1.304-3(a)" "identify a subsidiary purchase and the individual seller’s directly retained parent shares")
  if parentSchedule && a.distributionStockBasis.any (· > lot.basis) && a.retainedParentBasis.isSome then
    throw (review .invalid "parentBasisLimit" "§301(c), §304(a)(2)" "basis identified on the surrendered parent shares exceeds their total adjusted basis")
  if route != .ordinary || disputedSourceControl then
    if let some r := a.redemption then
      if !(r.votesBefore.valid && r.votesAfter.valid && r.commonBefore.valid && r.commonAfter.valid) ||
          (!r.ownsAnyIssuerStockAfter && r.votesAfter.owned + r.commonAfter.owned > 0) then
        throw (review .invalid "redemptionOwnership" "§304(b)(1), §302" "inconsistent issuing-corporation redemption ownership")
  -- The same issuer-to-acquirer edge controls §304(a)(2) priority in
  -- either account direction. Nexus and avoidance purpose select E&P
  -- substitution only. A live conflict in that edge can change the sale.
  if let some trace := crossRole.filter (fun _ => disputedSourceControl) then
    let alternate := ({a with issuerInAcquirer := trace.control}).route
    if alternate != route then
      let relatedExchange := a.redemption.bind RedemptionFacts304.exchangeTreatment
      let ordinaryPossible := alternate == .ordinary || route == .ordinary
      let sharedExchange := if !ordinaryPossible || relatedExchange == some true then relatedExchange else none
      let sharedGain := if sharedExchange == some true then some ((seller.cash : Int)-lot.basis) else none
      -- Both related routes use the same actual purchaser-first pools if
      -- the special substitution cannot apply. Purchase priority and
      -- corporate basis may differ even though these amounts agree.
      let commonDividend := if !ordinaryPossible && sharedExchange == some false &&
          (trace.connectedStep == some false || trace.principalAvoidancePurpose == some false) then
        some (dividendProjection304 seller.cash
          ⟨a.acquirer,a.acquiringAvailableEP,none,false⟩ ⟨a.issuer,a.issuingAvailableEP,none,false⟩ none)
        else none
      return .pendingPurchaseDateControl seller.id lot.id seller.cash x.date route alternate sharedExchange sharedGain commonDividend
        (review .missing "purchaseDateControlConflict" "§304(a)(1)–(2), (c), Reg. §1.304-4(b)"
          "reconcile the issuer’s control of the acquirer on the purchase date before assigning a sale or redemption route; connected-step and avoidance-purpose evidence alone addresses earnings substitution")
  if route == .ordinary then
    let result ← if a.ratableCashExchange.getD false && seller.purchaseNote.isSome &&
        x.founderTransfers.isEmpty && x.international.isNone && !x.foreignParty then
      formProportionate {x with relatedAcquisition := none} (priorCashSale := priorCashSale)
      else ordinary ()
    if x.parties.length == 1 && seller.lots.length == 1 && seller.cash == lot.value && seller.cash > 0 &&
        seller.stockValue + seller.otherBoot + seller.nonqualifiedPreferred + seller.debt + seller.deductibleDebt == 0 then
      if let .stocklessReferral .. := result then return ← taxableExchange x "§1001: cash sale outside §304"
    return result
  if let some b := a.bankFormation then
    if !calendarDate b.acquiredBankControlOn || !b.propertyRecipientsInHoldingCompany.valid ||
        !b.sellerInHoldingCompany.valid || b.securities > seller.otherBoot - rightsValue seller then
      throw (review .invalid "bankFormationFacts" "§304(b)(3)(C),(D)" "invalid bank control date, ownership or securities amount")
  let totalDebt := seller.debt + seller.deductibleDebt
  -- Acquirer shares alone do not supply redemption property under §317(a).
  if seller.stockValue + issuerBoot > 0 && seller.cash + (seller.otherBoot - rightsValue seller) + totalDebt == 0 &&
      a.debts.isEmpty then return ← ordinary ()
  let combined := (x.parties.length > 1 && seller.stockValue == 0) || seller.lots.length != 1 || !x.founderTransfers.isEmpty ||
    (seller.nonqualifiedPreferred > 0 && !jointIssuerInstruments) || seller.services + seller.accruedInterest + seller.nonsecurityClaim > 0 || seller.issuerDebtFacts.isSome
  let allocationIds := seller.debtAllocation.map Prod.fst
  let jointNote := jointTargetNote x seller a
  let tracedAssets := tracedJointNoteAssets seller a
  let distributedValue := fun id => ((tracedAssets.filterMap fun (lot, asset) =>
    if lot == id then some asset.value else none)).sum
  if a.jointNoteRedemptionSellingCosts.any (fun expense =>
      jointNote.all (expense > ·.sellingCosts) || jointNote.isNone ||
      a.issuerSaleSchedule.isNone || a.redemption.bind RedemptionFacts304.exchangeTreatment != some true) then
    throw (review .invalid "jointNoteRedemptionExpenses" "§§302(a), 453"
      "verify the portion of target-stock expenses charged to the documented shares actually sold")
  if let some documented := a.jointNoteShareholderOrganizationCost then
    let invalid := review .invalid "jointNoteOrganizationCostTrace" "§263(a), §§358, 1016"
      "identify the shareholder-paid organizational cost and reconcile it separately from the expenses of selling the target shares"
    let some note := jointNote | throw invalid
    let some expense := a.jointNoteRedemptionSellingCosts | throw invalid
    if documented.amount == 0 || documented.recordReference.trimAscii.isEmpty ||
        expense+documented.amount != note.sellingCosts || seller.issuedClasses.length != 1 then throw invalid
  let jointCash := a.ratableCashExchange.getD false && totalDebt + seller.otherBoot + seller.nonqualifiedPreferred +
    seller.services + seller.accruedInterest + seller.nonsecurityClaim == 0 && seller.issuerDebtFacts.isNone &&
    x.founderTransfers.isEmpty && seller.lots.all (fun l => l.id == lot.id || (match l.exposure with
      | .operating _ => true | _ => false))
  let tracedStockDebt := seller.lots.length > 1 && seller.stockValue > 0 && totalDebt > 0 && totalDebt ≤ lot.value &&
    seller.cash + seller.otherBoot + seller.nonqualifiedPreferred + seller.deductibleDebt == 0 &&
    x.founderTransfers.isEmpty && allocationIds.Nodup && allocationIds.length == seller.lots.length &&
    seller.lots.all (fun l => allocationIds.contains l.id) &&
    seller.debtAllocation.all (fun (id,n) => n == (if id == lot.id then totalDebt else 0))
  if combined && !tracedStockDebt && !jointCash && jointNote.isNone then throw combinedIssue
  if (a.debts.map (·.amount)).sum != totalDebt then
    throw (review .invalid "relatedDebtTotals" "§304(b)(3)(B)" "document each liability assumed or attached to the stock")
  let targetCash ← if jointCash || jointNote.isSome then
      allocate seller.cash lot.value (seller.lots.map (·.value)).sum
    else pure seller.cash
  let wrongPrice := !tracedStockDebt && !jointCash && jointNote.isNone &&
    seller.stockValue + seller.nonqualifiedPreferred + seller.cash + seller.otherBoot + totalDebt != lot.value
  let total := (seller.lots.map (·.value)).sum
  let overpaid := jointNote.isSome && seller.lots.any fun l =>
    let principal := (seller.purchaseNote.bind (fun n => n.lots.find? (·.lot == l.id))).elim 0 FinancedLot.principal
    seller.cash*l.value + (principal+distributedValue l.id)*total > l.value*total
  if overpaid && a.jointNoteDistributedAssetLots.isSome then throw jointNoteTraceIssue
  if wrongPrice || overpaid then throw relatedPriceIssue
  let purchaseDebt := pureRedemptionNote x seller a
  -- The no-stock test validates this exchange without treating the purchaser's
  -- own obligation as §453 proceeds before the §302 character has been decided.
  let result ← if jointNote.isSome then pure (.undeterminedLeg splitNoteIssue)
    else if purchaseDebt.isSome then
    formProportionate {x with parties := [{seller with purchaseNote := none}]}
    else if jointIssuerInstruments then captureLeg (ordinary ()) else ordinary ()
  let eligibleDebt := (a.debts.filter (·.excepted) |>.map (·.amount)).sum
  let protectedDebt ← match result with
    | .qualified _ => pure eligibleDebt
    | .taxable .. => pure 0
    | .mixed qs _ => pure (if qs.any (fun p => p.owner == seller.id) then eligibleDebt else 0)
    | .undeterminedLeg issue => if totalDebt == 0 then pure 0 else throw issue
    | .stocklessReferral .. | .otherTreatment _ =>
      if eligibleDebt > 0 && seller.stockValue > 0 then
        throw (review .missing "relatedUnderlyingExchange" "§304(b)(3)(B)" "establish the underlying exchange treatment for acquisition debt")
      pure 0
    | _ => throw (review .invariant "relatedOrdinaryResult" "§304(b)(3)" "unexpected underlying single-transferor result")
  let protectedSecurities := a.bankFormation.elim 0 fun b => if b.exceptionApplies x.date then b.securities else 0
  let targetDistributed := tracedAssets.filterMap fun (id,asset) => if id == lot.id then some asset else none
  let priceProperty ← if jointNote.isSome then pure (targetCash + jointNote.elim 0 FinancedLot.principal +
      distributedValue lot.id)
    else if jointCash then pure targetCash
    else pure (seller.cash + (seller.otherBoot - rightsValue seller))
  if jointNote.isSome then
    let _ ← validateFormationAmounts seller
  let priority := priority304 route priceProperty totalDebt protectedDebt protectedSecurities
  if priority.redemptionProperty == 0 then return result
  let treatment := a.redemption.bind RedemptionFacts304.exchangeTreatment
  let notice := x.international.bind (·.notice304)
  let currentSource := fun (t : DividendSource304) =>
    if crossRole.any (·.corporation == t.corporation) && historicalControl t then
      {t with control := a.issuerInAcquirer} else t
  let buyers := dividendSources304 ⟨a.acquirer,a.acquiringAvailableEP,notice.map (·.neitherTaxedNorCfcEP),notice.isSome⟩
    (a.potentialAcquiringSource.map currentSource)
  let issuers := dividendSources304 ⟨a.issuer,a.issuingAvailableEP,none,false⟩
    (a.potentialIssuingSource.map currentSource)
  let overlapLive := buyers.any fun buyer => issuers.any (·.corporation == buyer.corporation)
  let dividendSourceReview := if treatment == some true then none
    else if disputedSourceControl || (overlapLive && a.sharedDividendAccount.isNone) then some
      (review .missing "sharedDividendAccountRecords" "§304(b)(2), Reg. §1.304-4(b)"
        "reconcile the corporation identified in both roles, its control at the relevant step and the eligible same-period E&P account. The purchase amount and established redemption character remain available.")
    else if overlapLive &&
        crossRole.any (fun t => t.principalAvoidancePurpose.isNone || t.connectedStep.isNone) then some
      (review .missing "sharedDividendAccountPurpose" "Reg. §1.304-4(b)"
        "establish the connected step and principal avoidance purpose for the proposed substitution of the reconciled account")
    else none
  let mut projections := []
  let postedBuyers := if disputedSourceControl || (overlapLive && a.sharedDividendAccount.isNone)
    then [] else buyers
  for buyer in postedBuyers do
    let alternatives ← do
      if !buyer.foreignCorporation then pure [none] else do
        if buyer.availableEP.isNone && !tracedSources then
          throw (review .missing "foreignAcquirerEP" "§304(b)(5)(A)" "identify the eligible acquiring-corporation E&P after ownership and CFC-period limits")
        let ceiling := min (buyer.availableEP.getD priority.redemptionProperty) priority.redemptionProperty
        match buyer.untaxed with
        | some n =>
          if n > ceiling then throw (review .invalid "foreignDividendMeasure" "Reg. §1.304-7" "the untaxed non-CFC portion exceeds the preliminary acquiring-corporation dividend")
          if buyer.availableEP.isSome || n == 0 || 2*n > ceiling then pure [some (decide (2*n > ceiling))]
          else pure [some false,some true]
        | none => pure (if ceiling == 0 then [some false] else [some false,some true])
    for excluded in alternatives do
      projections := projections ++ issuers.map (fun issuer =>
        reconciledDividendProjection304 priority.redemptionProperty buyer issuer excluded)
  let excluded := commonProjection304 projections (·.acquirerPoolExcluded)
  let acquirerDividend := if treatment == some false then commonProjection304 projections (·.acquiringDividend) else none
  let issuerDividend := if treatment == some false then commonProjection304 projections (·.issuingDividend) else none
  let maximumExcess := (projections.map (·.maximumExcess)).max?.getD priority.redemptionProperty
  let excess := if treatment == some false then commonProjection304 projections (·.excess) else none
  let cashSale := seller.cash == lot.value && totalDebt + seller.otherBoot + seller.stockValue == 0
  let fullPurchase := cashSale || purchaseDebt.isSome
  -- Reg. §1.362-4(h), Example 7: settle the deemed §351 issuance before
  -- applying §301 to its redemption. The two bases can differ by the built-in loss.
  let deemed ← if fullPurchase && route == .brotherSister && treatment == some false &&
      !disputedSourceControl then do
    let contributor : Transferor := {
      id := seller.id, lots := [lot], stockValue := lot.value
      reduceStock := a.reduceDeemedStock.getD seller.reduceStock}
    let issuance ← match x.international,notice with
      | some f,some n => do
        if n.agreementCoversRedemption.isNone && lot.basis < lot.value &&
            f.owners.any (fun o => o.lots.any (fun row => match row.rule with
              | .stock st => st.exempt != ({st with effectiveFiveYearAgreement := false} : StockTransfer367).exempt
              | _ => false)) then
          throw (review .missing "foreign304AgreementCoverage" "Notice 2012-15 §4; Reg. §1.367(a)-8"
            "establish whether the gain recognition agreement covers the deemed redemption")
        let owners := f.owners.map fun o => {o with lots := o.lots.map fun l => match l.rule with
          | .stock st => {l with rule := .stock {st with effectiveFiveYearAgreement :=
              st.effectiveFiveYearAgreement && n.agreementCoversRedemption.getD false}}
          | _ => l}
        let deemedExchange := {x with international := some {f with owners}}
        match assessed : settleQualifying deemedExchange [contributor] with
        | .error issue => throw issue
        | .ok postings =>
          have one := settleQualifying_length deemedExchange [contributor] assessed
          pure <| postings[0]'(by simp [one])
      | _,_ => settle x.date contributor
    pure (some issuance)
    else pure none
  let corporateBasis := deemed.bind fun p => p.lots.head?.map (·.corporateBasis)
  let shareholderBasis := deemed.map (·.aggregateStockBasis)
  let noDirectShares := shareholderBasis.isSome && x.integration == .independent &&
    !x.holdings.any (fun h => h.owner == seller.id && h.shares != 0)
  if noDirectShares && a.distributionStockBasis.any (· != 0) then
    throw (review .invalid "absentAcquirerShares" "§304(a)(1), §301(c)(2)"
      "the seller has no directly held pre-existing acquirer stock to support an additional distribution basis")
  let guaranteedBasis := shareholderBasis.getD 0
  let parentRows ← if parentSchedule then a.redemptionSchedule.mapM (fun schedule =>
    recoveryByBlock schedule lot.value lot.basis priceProperty maximumExcess) else pure none
  let parentCap := parentRows.elim (min maximumExcess (a.distributionStockBasis.getD lot.basis))
    (fun rows => (rows.map (·.recovered)).sum)
  let recovered := if parentSchedule && treatment == some false &&
      (parentRows.isSome || parentCap == 0) then
    if parentCap == 0 then some 0 else excess.map (fun _ => parentCap)
    else excess.bind fun n => if n ≤ guaranteedBasis then some n
      else a.distributionStockBasis.map (fun prior => min n (prior + guaranteedBasis))
  let parentRange := a.retainedParentBasis.map fun prior =>
    parentBasisRange prior lot.basis parentCap treatment recovered
  let corpRows ← match a.corporateDividend with
    | none => pure none
    | some f =>
      let surrendered := if route == .subsidiary then some lot.basis else shareholderBasis
      f.post priceProperty surrendered (if jointCorporate then none else excess)
  let recovered := if a.corporateDividend.isSome && treatment == some false then
      if excess == some 0 then some 0 else do return (← (← corpRows).mapM (·.returnedBasis)).sum
    else recovered
  let remainingCorporate := do
    let basis ← shareholderBasis
    let range := afterCorporateDividend basis basis (← corpRows)
    if range.lower == range.upper then some range.lower else none
  let parentRange : Option ParentBasisRange := if a.corporateDividend.isSome then a.retainedParentBasis.map (fun prior =>
      if treatment == some true then ⟨prior,prior⟩ else if let some rs := corpRows then
        let range := afterCorporateDividend (prior+lot.basis) lot.basis rs
        ⟨range.lower,range.upper⟩
      else ⟨prior,prior+lot.basis⟩)
    else parentRange
  let knownIndividual := a.individualSeller == some true
  let ordinaryBasis := knownIndividual || excess == some priceProperty
  let actualRecovery := if !noDirectShares || corpRows.isSome then recovered
    else if ordinaryBasis then
      let lo := min guaranteedBasis (excess.getD 0)
      let hi := min guaranteedBasis (excess.getD maximumExcess)
      if lo == hi then some lo else none
    else if excess == some 0 || guaranteedBasis == 0 then some 0 else none
  let aboveBasis := if noDirectShares && ordinaryBasis && maximumExcess ≤ guaranteedBasis then some 0
    else do return (← excess) - (← actualRecovery)
  let constructive := if !noDirectShares then none else shareholderBasis.map fun basis =>
    let individualBounds := residualDeemedBasis basis maximumExcess excess
    let remaining := match corpRows with
      | some rows => afterCorporateDividend basis basis rows
      | none => if ordinaryBasis then individualBounds else ⟨0,individualBounds.upper⟩
    -- Reg. §1.302-2(c), Example 2 concerns one spouse's actual shares
    -- following a direct redemption. Coyle, 415 F.2d at 493, discussed
    -- both children's acquirer shares and the father's retained issuer
    -- shares without choosing between them. The 2019 withdrawal
    -- (84 FR 11686) confirms the proper-adjustment test remains.
    let issue := if remaining.upper == 0 then none else some {combinedIssue with
      message := "under §304(a)(1), §301(c)(2) and Reg. §1.302-2(c), identify an authorized destination for the positive residual deemed-stock basis when the seller retains no actual acquirer stock: an identified attribution holder’s acquirer shares, the seller’s retained issuer shares, or another applicable treatment"}
    (⟨basis,remaining,issue⟩ : ConstructiveBasis304)
  let directDeemedBasis := if noDirectShares || corpRows.isSome then none else do
    let basis ← shareholderBasis
    if basis == 0 then return (⟨0,0⟩ : MoneyBounds)
    -- An all-dividend redemption has no §301(c)(2) recovery. A corporate
    -- seller can still lose up to the nontaxed dividend amount under §1059.
    if maximumExcess == 0 then
      return ⟨if knownIndividual then basis else basis-priority.redemptionProperty,basis⟩
    if !ordinaryBasis then none else
      let directConsumedUpper := a.distributionStockBasis
      let minimumRecovery := actualRecovery.getD 0
      let maximumRecovery := actualRecovery.getD maximumExcess
      let recoveredFromDeemedLower := directConsumedUpper.elim 0 (minimumRecovery - ·)
      return ⟨basis-maximumRecovery,basis-recoveredFromDeemedLower⟩
  let note ← purchaseDebt.bind (fun n => treatment.map (n,·)) |>.mapM fun (n,exchange) => do
    if exchange then
      if lot.basis > lot.value && !seller.allowableLossLots.contains lot.id then return none
      return some (← taxableInstallment n x.date lot.value lot.basis)
    -- §301(d) gives the distributed at-par note FMV basis at issue. Its face
    -- amount is already in redemptionProperty, so collections add no gain.
    return some (← installmentTimeline n x.date n.principal 0 0 0 0 "redemptionDistribution301")
  let posting : RelatedPosting := {
    owner := seller.id, lot := lot.id, priority, exchangeTreatment := treatment,
    dividendSources := if tracedSources && treatment != some true then some projections else none,
    dividendSourceReview,
    deemedLotCategories := do
      let q ← deemed
      let b ← q.lots.find? (·.lot == lot.id)
      return ⟨q.internationalLots.any (fun i => i.lot == lot.id && i.resetToMarket),
        q.lossDuplicationLots.contains lot.id, b.recognized > 0⟩
    redeemedCorporation := if route == .subsidiary then a.issuer else a.acquirer
    acquiringDividend := acquirerDividend, issuingDividend := issuerDividend, excessOverEP := excess
    returnedBasis := actualRecovery, gainAboveBasis := aboveBasis
    redemptionNote := note.join
    sellerRealizedGain := if fullPurchase && treatment == some true then some ((lot.value : Int) - lot.basis) else none
    acquiredLotBasis := if parentPurchase then a.subsidiaryStockAcquisitionCosts.map (lot.value+·)
      else if fullPurchase && route == .brotherSister && treatment == some true then some lot.value else corporateBasis
    sellerBasisOfStockSold := if fullPurchase && treatment == some true then some lot.basis else none
    stockPurchaseDate := if parentPurchase || (fullPurchase && route == .brotherSister && treatment == some true) then some x.date else none
    blockRecovery := excess.bind fun _ => parentRows
    beforeRedemptionBasis := if noDirectShares then shareholderBasis else a.retainedParentBasis.map (· + lot.basis)
    remainingParentBasisBounds := parentRange
    remainingParentBasis := parentRange.bind fun r => if r.lower == r.upper then some r.lower else none
    sellerBasisAddedToAcquirerStock := if noDirectShares then some 0
      else if a.corporateDividend.isSome && route == .brotherSister then remainingCorporate
      else directDeemedBasis.bind fun bounds => if bounds.lower == bounds.upper then some bounds.lower else none
    directDeemedBasisBounds := directDeemedBasis
    constructiveOwnershipBasis := constructive
    corporateDividendBlocks := corpRows
    basisAdjustmentDate1059 := if treatment == some false && excess.any (· < priceProperty)
      then a.corporateDividend.map (·.exDividendDate) else none
    international := do
      let n ← notice
      let p ← deemed
      let r ← p.internationalLots.head?
      -- The 2025 §1.304-7(d), Example 2 assumes a Notice §4.01 GRA for
      -- DT's deemed transfer through a foreign partnership. The 2016
      -- withdrawal cites the Notice for the replacement of the earlier
      -- proposed approach. The question here is its scope for a direct
      -- shareholder and the claimed redemption coverage, not the example.
      let issue := {foreignInteraction with
        message := "§1.304-7(d), Example 2 assumes a compliant Notice 2012-15 GRA for its deemed partnership transfer; determine the Notice's scope for this direct shareholder's deemed issuance and any claimed redemption coverage"}
      return ⟨"Notice 2012-15 §4",r.additionalGain367a,min r.additionalGain367a n.earnings1248,
        r.contingentGraGain.getD 0,excluded,issue⟩}
  if let some note := jointNote then
    let tangiblePrice := fun id => a.jointNoteDistributedAssetLots.map (fun _ => distributedValue id)
    let price : JointTargetPrice304 := ⟨targetCash,note.principal,lot.value-priceProperty,tangiblePrice lot.id⟩
    let companionPrices ← (seller.lots.filter (·.id != lot.id)).mapM fun l => do
      let cash ← allocate seller.cash l.value total
      let financed := (seller.purchaseNote.bind (fun n => n.lots.find? (·.lot == l.id))).elim 0 FinancedLot.principal
      return (l.id,(⟨cash,financed,l.value-(cash+financed+distributedValue l.id),tangiblePrice l.id⟩ : JointTargetPrice304))
    let cashByParcel := (lot.id,0) :: companionPrices.map (fun (id,row) => (id,row.cash + distributedValue id))
    let companionLedger := seller.purchaseNote.map fun n =>
      {n with lots := n.lots.map (fun f =>
        if f.lot == lot.id then FinancedLot.unfinanced lot.id else f)}
    -- Closing expense and recapture records follow the retained parcels
    -- even when the disposed stock took the entire purchaser note.
    let residualNote := companionLedger.filter (fun n => n.principal != 0 ||
      n.lots.any (fun l => l.sellingCosts+l.recapture > 0))
    let residual := {seller with
      cash := seller.cash-targetCash, otherBoot := seller.otherBoot-note.principal-distributedValue lot.id,
      purchaseNote := residualNote,
      distributedAssets := seller.distributedAssets.map (fun _ =>
        tracedAssets.filterMap (fun (id,asset) => if id != lot.id then some asset else none)),
      bootBasisToCorporation := seller.bootBasisToCorporation.map (fun basis =>
        basis - (targetDistributed.map (·.basis)).sum)}
    let supportsCompanion := price.issuerStock > 0 && seller.investmentContract.isNone && seller.zeroValueFacts.isNone &&
      x.integration == .independent &&
      x.distributions.all (fun d => d.corporateTransferor != seller.id && d.shareholder != seller.id) &&
      x.qualified355ControlTable.isNone
    let assessCompanion := fun (remaining : Transferor) purchased =>
      let parties := x.parties.map fun p => if p.id == seller.id then remaining else p
      captureLeg (formProportionate {x with
        parties, existingAssets := x.existingAssets ++ purchased, relatedAcquisition := none}
        (cashAllocations := [(seller.id,cashByParcel)]))
    let redemptionAssets := targetDistributed.map fun asset =>
      (⟨asset.lot,asset.value,asset.value-asset.basis⟩ : JointRedemptionProperty)
    let mut known := { posting with
      jointTargetPrice := some price, jointCompanionPrices := some companionPrices,
      jointNoteDistributedAssetLots := a.jointNoteDistributedAssetLots,
      redemptionPropertyAssets := a.jointNoteDistributedAssetLots.map fun _ => redemptionAssets,
      redemptionPropertyGain311 := a.jointNoteDistributedAssetLots.map fun _ =>
        (redemptionAssets.map (·.recognized311)).sum}
    if treatment == some false && note.sellingCosts == 0 then
      let timing ← installmentTimeline note x.date note.principal 0 0 0 0 "redemptionDistribution301"
      known := {known with redemptionNote := some timing}
      -- Documented all-dividend treatment and one directly held actual
      -- class leave the entire pre-redemption share basis in that class.
      let claimantSupported := a.corporateDividend.isSome ||
        (a.individualSeller == some true && maximumExcess == 0 && a.distributionStockBasis.isNone)
      if supportsCompanion && route == .brotherSister && claimantSupported then
        if let [cls] := seller.issuedClasses then
          if let [held] := x.holdings.filter (·.owner == seller.id) then
            if held.stockClass == cls.stockClass && held.shares == cls.shares then
              let preRedemption := {residual with
                stockValue := residual.stockValue + priceProperty,
                issuedClasses := [{cls with value := cls.value + priceProperty}]}
              let before ← assessCompanion preRedemption []
              let regimes : List Settlement × List TaxableSettlement := match before with
                | .qualified rows => (rows,[])
                | .mixed rows taxed => (rows,taxed)
                | _ => ([],[])
              let (qualified,taxable) := regimes
              if let some q := qualified.find? (·.owner == seller.id) then
                let q := {q with section351Trace := q.section351Trace.map fun t =>
                  section351Trace t.control t.route residual}
                let finish := fun (row : Settlement) =>
                  let rows := qualified.map (fun p => if p.owner == seller.id then row else p)
                  if taxable.isEmpty then FormationResult.qualified rows else .mixed rows taxable
                let basis := q.aggregateStockBasis
                let redemption := {known with
                  acquiredLotBasis := (q.lots.find? (·.lot == lot.id)).map (·.corporateBasis)
                  beforeRedemptionBasis := some basis}
                if let some corp := a.corporateDividend then
                  let blocks ← a.redemptionSchedule.mapM (fun schedule =>
                    recoveryByBlock schedule preRedemption.stockValue basis priceProperty maximumExcess)
                  let totalBasis := (blocks.map (fun rows => (rows.map (·.redeemedBasis)).sum)).orElse fun _ =>
                    if corp.blocks.all (·.basis.isSome) then some (corp.blocks.filterMap (·.basis)).sum else none
                  let beforeRows := qualified.map (fun p => if p.owner == seller.id then q else p)
                  let some redeemed := totalBasis | do
                    let pending := FormationResult.pendingRedemptionBasis beforeRows seller.id
                      (basis-priceProperty) basis corporateDividendReturnIssue taxable
                    return .stockPurchaseWithFormation (.relatedRedemption redemption) pending
                  if redeemed > basis then throw (review .invalid "jointNoteCorporateBasis" "§1059(e)(1)(A)(iii), §358"
                    "redeemed share basis cannot exceed the pre-redemption stock basis")
                  let rows ← corp.post priceProperty (some redeemed) excess blocks
                  let recovery := if excess == some 0 then some 0 else do return (← (← rows).mapM (·.returnedBasis)).sum
                  let bounds := rows.elim (⟨basis-redeemed,basis⟩ : MoneyBounds) (afterCorporateDividend basis redeemed)
                  let redemption := {redemption with
                    corporateDividendBlocks := rows
                    returnedBasis := recovery, gainAboveBasis := (do return (← excess) - (← recovery))}
                  if bounds.lower == bounds.upper then
                    let cls := q.stockClasses.map fun (id,n,_) => (id,n,bounds.lower)
                    return .stockPurchaseWithFormation (.relatedRedemption redemption)
                      (finish {q with aggregateStockBasis := bounds.lower, stockClasses := cls, originalPropertyClasses := cls})
                  return .stockPurchaseWithFormation (.relatedRedemption redemption)
                    (.pendingRedemptionBasis beforeRows seller.id bounds.lower bounds.upper corporateDividendReturnIssue taxable)
                return .stockPurchaseWithFormation (.relatedRedemption {redemption with
                  returnedBasis := some 0, gainAboveBasis := some 0}) (finish q)
    if treatment == some true then
      if let some schedule := a.issuerSaleSchedule then
        let blocks ← checkedBlocks schedule lot.value lot.basis priceProperty
        let sold ← blocks.mapM fun b => do
          let basis ← allocate b.basis b.redeemedValue b.value
          return (⟨b.id,b.redeemedValue,basis,(b.redeemedValue : Int)-basis⟩ : IssuerSaleSlice304)
        let basis := (sold.map (·.sellerBasis)).sum
        let costs := a.jointNoteRedemptionSellingCosts.orElse (fun _ =>
          if note.sellingCosts == 0 then some 0 else none)
        let timing ← costs.bind (fun costs => if priceProperty < basis+costs &&
            !seller.allowableLossLots.contains lot.id then none else some costs) |>.mapM (fun costs =>
          taxableInstallment {note with sellingCosts := costs} x.date priceProperty basis)
        known := {known with
          sellerRealizedGain := costs.map (fun costs => (priceProperty : Int)-basis-costs)
          sellerBasisOfStockSold := some basis, acquiredLotBasis := some priceProperty
          stockPurchaseDate := some x.date, issuerStockSales := some sold, redemptionNote := timing}
        let organization := a.jointNoteShareholderOrganizationCost.elim 0 (·.amount)
        if let some soldCosts := costs then
          let fee := note.sellingCosts - soldCosts - organization
          if !supportsCompanion then
            return .stockPurchaseWithFormation (.relatedRedemption known) (.undeterminedLeg splitNoteIssue)
          -- Retain the documented gross weights after cutting the sold target
          -- block. Reweighting would shift §351 boot to other parcels.
          let remaining := {residual with
            lots := seller.lots.map (fun l => if l.id == lot.id then
              {l with value := price.issuerStock, basis := l.basis-basis} else l)}
          let purchased : Position := ⟨a.acquirer,lot.exposure,priceProperty⟩
          let rest ← assessCompanion remaining [purchased]
          if fee > 0 then
            let ownQualified : Option Settlement := match rest with
              | .qualified rows | .mixed rows _ => rows.find? (fun (row : Settlement) => row.owner == seller.id)
              | _ => none
            let taxableHolder := match rest with
              | .taxable _ rows | .mixed _ rows => rows.any (fun (row : TaxableSettlement) => row.owner == seller.id)
              | _ => false
            if taxableHolder then
              if let (some target, some finance) := (a.jointNoteShareholderFacilitativeCost.bind
                  (·.taxableDispositionLot),companionLedger) then
                if let some asset := remaining.lots.find? (·.id == target) then
                  if finance.lots.any (·.lot == target) then
                    let revised := {finance with lots := finance.lots.map fun r => if r.lot == target then
                      let costs := r.sellingCosts+fee
                      {r with sellingCosts := costs, recapture := min r.recapture (asset.value-(asset.basis+costs))}
                      else r}
                    return .stockPurchaseWithFormation (.relatedRedemption known)
                      (← assessCompanion {remaining with purchaseNote := some revised} [purchased])
            let fitsBasis := remaining.lots.all (fun l => l.basis+fee ≤ l.value)
            let totalFMV := (remaining.lots.map (·.value)).sum
            let margins ← remaining.lots.mapM fun l => do
              let boot ← allocatedBoot remaining l totalFMV none cashByParcel
              return boot == 0 || l.basis+boot+fee ≤ l.value
            let invariantGain := ownQualified.bind fun q =>
              if margins.all id then q.exchangeGain else none
            let bounds := if fitsBasis then ownQualified.elim [] fun (q : Settlement) =>
              q.lots.filterMap fun (row : BasisLot) => (remaining.lots.find? (·.id == row.lot)).map fun l =>
                (⟨row.lot,row.corporateBasis,min l.value (row.corporateBasis+fee)⟩ : LiabilityBasisRange)
              else []
            let issue := if a.jointNoteShareholderFacilitativeCost.isNone then
              review .missing "jointNoteCompanionCostRecords" "Reg. §1.263(a)-5(b),(k), §§358, 453"
                "identify who paid the remaining fee, its amount and service, and whether it relates to the sale, organization, or retained property exchange"
            else if ownQualified.isSome then
              -- Reg. §1.263(a)-5(a)(5) requires capitalization in a §351
              -- transfer. Paragraph (g)(1) reserves the basis treatment.
              {splitNoteIssue with message :=
                "Reg. §1.263(a)-5(a)(5),(b) requires capitalization of the documented shareholder fee. Paragraph (g)(1) is reserved. Determine whether the fee increases received-stock basis under §358, the pre-transfer asset basis carried over under §362, or another capital account."}
            else
              review .missing "jointNoteTaxableFeeAllocation" "Reg. §§1.263(a)-1(e)(1), 1.263(a)-4"
                "allocate the shareholder fee between disposition of the identified retained property and acquisition of replacement stock for the separately taxable companion"
            return .stockPurchaseWithFormation (.relatedRedemption known)
              (.pendingJointNoteCompanionCost seller.id fee rest invariantGain bounds issue)
          if organization == 0 then return .stockPurchaseWithFormation (.relatedRedemption known) rest
          -- The documented shareholder bill is a cost of its issued shares.
          -- It changes neither the disposed share basis nor the note terms.
          let add := List.map (fun (id,n,b) => (id,n,b+organization))
          let addStockBasis := fun (row : Settlement) => if row.owner == seller.id then
              {row with
                aggregateStockBasis := row.aggregateStockBasis+organization
                stockClasses := add row.stockClasses, originalPropertyClasses := add row.originalPropertyClasses}
            else row
          let addStockCost := fun (row : TaxableSettlement) => if row.owner == seller.id then
              {row with stockCost := row.stockCost+organization, originalPropertyClasses := add row.originalPropertyClasses}
            else row
          let posted (formation : FormationResult) : FormationResult :=
            .stockPurchaseWithFormation (.relatedRedemption {known with shareholderOrganizationBasis := some organization}) formation
          match rest with
          | .qualified q => return posted (.qualified (q.map addStockBasis))
          | .taxable authority t => return posted (.taxable authority (t.map addStockCost))
          | .mixed q t => return posted (.mixed (q.map addStockBasis) (t.map addStockCost))
          | _ => return .stockPurchaseWithFormation (.relatedRedemption known) rest
    let issue := if treatment.isNone then
        review .missing "jointNoteRedemptionCharacter" "§§301, 302, 304"
          "establish whether the traced cash and note redemption is treated as a distribution or a share sale"
      else if treatment == some true && a.issuerSaleSchedule.isNone then
        review .missing "jointNoteSoldShares" "§§302(a), 304(b)(3), 453"
          "identify the blocks sold for the traced cash and note and their allocable adjusted bases"
      else if treatment == some true && note.sellingCosts > 0 && a.jointNoteRedemptionSellingCosts.isNone then
        review .missing "jointNoteStockExpenses" "§§302(a), 453"
          "document the part of target costs charged to the shares sold for cash and the note"
      else splitNoteIssue
    return .stockPurchaseWithFormation (.relatedRedemption known) (.undeterminedLeg issue)
  if issuerBoot > 0 && !jointIssuerInstruments then
    return .stockPurchaseWithFormation (.relatedRedemption {posting with remainingParentBasis := none})
      (.undeterminedLeg combinedIssue)
  if jointCash || jointIssuerInstruments then
    if route == .brotherSister && treatment == some true then
      if let some schedule := a.issuerSaleSchedule then
        let blocks ← checkedBlocks schedule lot.value lot.basis priceProperty
        let parts ← blocks.mapM fun b => do
          let sold ← allocate b.basis b.redeemedValue b.value
          return (⟨b.id,b.redeemedValue,sold,(b.redeemedValue : Int)-sold⟩ : IssuerSaleSlice304)
        let soldBasis : Nat := (parts.map (·.sellerBasis)).sum
        let purchase := FormationResult.relatedRedemption {posting with
          sellerRealizedGain := some ((priceProperty : Int) - soldBasis), sellerBasisOfStockSold := some soldBasis
          acquiredLotBasis := some priceProperty, stockPurchaseDate := some x.date, issuerStockSales := some parts}
        if jointIssuerInstruments then
          if x.integration != .independent || !x.distributions.isEmpty || x.qualified355ControlTable.isSome then
            return .stockPurchaseWithFormation purchase (.undeterminedLeg combinedIssue)
          -- The sold shares have their own proceeds and traced basis. Only the
          -- retained portion supplies gain or loss on the remaining exchange for acquirer stock or warrants.
          let residual := {seller with cash := 0, lots := [{lot with
            value := lot.value-priceProperty, basis := lot.basis-soldBasis}]}
          let parties := x.parties.map fun p => if p.id == seller.id then residual else p
          let purchased : Position := ⟨seller.id,lot.exposure,priceProperty⟩
          let rest ← captureLeg (formProportionate {x with
            parties, existingAssets := x.existingAssets ++ [purchased], relatedAcquisition := none})
          return .stockPurchaseWithFormation purchase rest
        let (qs,ts,reason) : List Settlement × List TaxableSettlement × String := match result with
          | .qualified q => (q,[],"")
          | .taxable authority t => ([],t,authority)
          | .mixed q t => (q,t,"")
          | _ => ([],[],"")
        if qs.any (fun p => p.owner == seller.id) then
          -- Allocate the original joint cash across assets before removing the
          -- sold shares. Apply §362(e)(2) only to the property actually contributed.
          let (initial,_,gain) ← formationLots x.date seller (some lot.id) []
          let residual := {seller with
            cash := seller.cash-priceProperty, lots := seller.lots.map fun l => if l.id == lot.id then
              {l with value := l.value-priceProperty,basis := l.basis-soldBasis} else l}
          let entries := initial.map fun b => if b.lot == lot.id then
            {b with corporateBasis := b.corporateBasis-soldBasis,stockBasis := b.stockBasis-soldBasis} else b
          let continuation ← finishSettlement x.date residual none (entries,[],gain) false false
          let updated := qs.map fun p => if p.owner == seller.id then continuation else p
          let formation := if ts.isEmpty then FormationResult.qualified updated else .mixed updated ts
          return .stockPurchaseWithFormation purchase formation
        if ts.any (fun p => p.owner == seller.id) then
          if lot.basis - soldBasis > lot.value - priceProperty && !seller.allowableLossLots.contains lot.id then
            return .stockPurchaseWithFormation purchase (.undeterminedLeg combinedIssue)
          let others := ts.map fun p => if p.owner != seller.id then p else {p with
            assetResults := p.assetResults.map fun (id,gain,basis) => if id == lot.id then
              (id,gain - ((priceProperty : Int)-soldBasis),basis-priceProperty) else (id,gain,basis)}
          let formation := if qs.isEmpty then FormationResult.taxable reason others else .mixed qs others
          return .stockPurchaseWithFormation purchase formation
        return .stockPurchaseWithFormation purchase (.undeterminedLeg combinedIssue)
    -- The formation entry includes the stock contribution at carryover basis.
    -- The §301 basis recovery is applied after this issuance.
    let (ps,ts) := match result with
      | .qualified qs => (qs,[])
      | .mixed qs taxable => (qs,taxable)
      | _ => ([],[])
    let replaceSeller := fun (entry : Settlement) => ps.map fun q =>
      if q.owner != seller.id then q
      else {entry with section351Trace := q.section351Trace.map fun t => {t with cash := t.cash-priceProperty}}
    let tracedClass := match seller.issuedClasses with
      | [c] => match x.holdings.filter (·.owner == seller.id) with
        | [h] => h.stockClass == c.stockClass && h.shares == c.shares
        | _ => false
      | _ => false
    -- §301(c)(2) applies to the amount exceeding E&P. A known zero
    -- remainder needs no traced block basis. A potentially corporate
    -- shareholder still has a separate §1059 calculation.
    let fullyCoveredIssuerCash := jointIssuerInstruments && excess == some 0 &&
      seller.stockValue > 0 &&
      a.redemptionSchedule.isNone && a.distributionStockBasis.isNone &&
      !x.foreignParty && x.international.isNone && !x.reorganizationPlan && !x.bankruptcyStockForDebt &&
      x.qualified355ControlTable.isNone && x.ordinary355ControlTable.isNone
    if ps.any (·.owner == seller.id) then
      if route == .brotherSister && (a.individualSeller == some true || jointCorporate) && treatment == some false &&
          x.integration == .independent && x.distributions.isEmpty &&
          (tracedClass || (fullyCoveredIssuerCash && a.individualSeller == some true)) then
        let settled ← settleWithDividend x.date seller (some lot.id)
        let basis := settled.aggregateStockBasis
        if a.distributionStockBasis.any (· > basis) then
          throw (review .invalid "redemptionBasisLimit" "§301(c)(2), §358" "available basis exceeds the holder's entire pre-redemption basis")
        let maxRows ← a.redemptionSchedule.mapM fun schedule =>
          recoveryByBlock schedule (seller.stockValue + priceProperty) basis priceProperty maximumExcess
        let finalFormation := fun settled =>
          if ts.isEmpty then FormationResult.qualified (replaceSeller settled) else .mixed (replaceSeller settled) ts
        let afterRecovery := fun (amount : Nat) =>
          let classes := settled.stockClasses.map fun (id,n,_) => (id,n,amount)
          {settled with aggregateStockBasis := amount, stockClasses := classes, originalPropertyClasses := classes}
        if let some f := a.corporateDividend then
          let declared := (f.blocks.filterMap (·.basis)).sum
          if declared > basis then
            throw (review .invalid "corporateRedeemedBasis" "§1059(e)(1)(A)(iii)" "redeemed-share basis exceeds the aggregate pre-redemption share basis")
          let tracedTotal := maxRows.map (fun rs => (rs.map (·.redeemedBasis)).sum)
          let recorded := if f.blocks.all (·.basis.isSome) then some declared else none
          let some redeemed := tracedTotal.orElse (fun _ => recorded) | do
            let red := {posting with
              beforeRedemptionBasis := some basis, acquiredLotBasis := (settled.lots.find? (·.lot == lot.id)).map (·.corporateBasis)}
            return .stockPurchaseWithFormation (.relatedRedemption red)
              (.pendingRedemptionBasis (replaceSeller settled) seller.id (basis-priceProperty) basis corporateDividendReturnIssue ts)
          let rows ← f.post priceProperty (some redeemed) excess maxRows
          let recovery := if excess == some 0 then some 0 else do return (← (← rows).mapM (·.returnedBasis)).sum
          let bounds := rows.elim (⟨basis-redeemed,basis⟩ : MoneyBounds) (afterCorporateDividend basis redeemed)
          let red := {posting with
            corporateDividendBlocks := rows,returnedBasis := recovery,
            gainAboveBasis := (do return (← excess)-(← recovery)), beforeRedemptionBasis := some basis,
            acquiredLotBasis := (settled.lots.find? (·.lot == lot.id)).map (·.corporateBasis)}
          if bounds.lower == bounds.upper then
            return .stockPurchaseWithFormation (.relatedRedemption red) (finalFormation (afterRecovery bounds.lower))
          return .stockPurchaseWithFormation (.relatedRedemption red)
            (.pendingRedemptionBasis (replaceSeller settled) seller.id bounds.lower bounds.upper corporateDividendReturnIssue ts)
        let maxRecovery := maxRows.elim (min maximumExcess (a.distributionStockBasis.getD basis))
          (fun rows => (rows.map (·.recovered)).sum)
        let recovered := if maxRecovery == 0 then some 0 else
          excess.bind fun n => if maxRows.isSome then some maxRecovery else
            a.distributionStockBasis.map (min n)
        let redemption := {posting with
          acquiredLotBasis := (settled.lots.find? (·.lot == lot.id)).map (·.corporateBasis), beforeRedemptionBasis := some basis
          blockRecovery := excess.bind fun _ => maxRows
          returnedBasis := recovered, gainAboveBasis := (do return (← excess) - (← recovered))}
        if let some r := recovered then
          -- A zero recovery leaves the actual issued-class ledger intact.
          -- The single-class guard still governs any positive adjustment.
          let after := if r == 0 then settled else afterRecovery (basis-r)
          return .stockPurchaseWithFormation (.relatedRedemption redemption)
            (finalFormation after)
        let issue := review .missing "redemptionBasisFacts" "§301(c), §304(b)(2)" "establish available E&P and identify the basis of the shares receiving the distribution"
        return .stockPurchaseWithFormation (.relatedRedemption redemption)
          (.pendingRedemptionBasis (replaceSeller settled) seller.id (basis - maxRecovery) basis issue ts)
    -- The known §302(d) distribution takes only the stock parcel's ratable
    -- cash under §304(b)(3). Sections 301(c) and 1059 then act on the
    -- redemption, without changing the independently computed parcel postings.
    let pendingCorporate := (jointCash || fullyCoveredIssuerCash) && route == .brotherSister && treatment == some false &&
      a.individualSeller != some true && a.corporateDividend.isNone &&
      a.distributionStockBasis.isNone && a.redemptionSchedule.isNone &&
      !x.foreignParty && x.international.isNone && x.integration == .independent &&
      x.distributions.isEmpty && x.qualified355ControlTable.isNone &&
      a.potentialAcquiringSource.isNone && a.potentialIssuingSource.isNone &&
      (tracedClass || fullyCoveredIssuerCash)
    if pendingCorporate then
      let jointBasisIssue := review .missing "jointRedemptionBasis304" "§304(b)(3), §§301(c), 1059"
        "establish the seller's dividend treatment, redeemed block basis and any applicable corporate dividend deduction"
      if ps.any (fun p => p.owner == seller.id) then
        let settled ← settleWithDividend x.date seller (some lot.id)
        let red := {posting with
          beforeRedemptionBasis := some settled.aggregateStockBasis,
          acquiredLotBasis := (settled.lots.find? (·.lot == lot.id)).map (·.corporateBasis)}
        let before := replaceSeller settled
        -- The §1059 nontaxed dividend and §301(c)(2) basis recovery are
        -- bounded by disjoint portions of this one redemption payment.
        return .stockPurchaseWithFormation (.relatedRedemption red)
          (.pendingRedemptionBasis before seller.id
            (settled.aggregateStockBasis-priceProperty) settled.aggregateStockBasis jointBasisIssue ts)
      if x.parties.length == 1 && seller.purchaseNote.isNone && seller.earnouts.isNone &&
          seller.expenseSchedule.isNone then
        let sales := match result with | .taxable _ [p] => p.assetResults | _ => []
        let operating := sales.filter fun (id,gain,_) => id != lot.id && gain ≥ 0 &&
          seller.lots.any (fun l => l.id == id && match l.exposure with
            | .operating _ => true
            | _ => false)
        if !operating.isEmpty then
          return .stockPurchaseWithFormation (.relatedRedemption posting)
            (.pendingJointRedemption seller.id operating jointBasisIssue)
    let purchase := if jointIssuerInstruments then {posting with remainingParentBasis := none} else posting
    return .stockPurchaseWithFormation (.relatedRedemption purchase) (.undeterminedLeg combinedIssue)
  if tracedStockDebt then
    return .stockPurchaseWithFormation (.relatedRedemption posting) (.undeterminedLeg combinedIssue)
  if x.parties.length > 1 then return .stockPurchaseWithFormation (.relatedRedemption posting) (companionPostings seller.id result)
  return .relatedRedemption posting

def jointControlOutcome (ordinary special : List Holding) (fixed selected : List Nat) : Bool × Bool :=
  (controls (selected ++ fixed) ordinary, controls (selected ++ fixed) special)

def jointControlExcluded (low high wanted : Bool × Bool) : Bool :=
  (low.1 && !wanted.1) || (low.2 && !wanted.2) || (wanted.1 && !high.1) || (wanted.2 && !high.2)

/-- Find a qualifying subset for one pair of control outcomes. Both tests
are monotone as eligible owners join. Testing the two ends first avoids
enumerating subsets when all completions agree, or one threshold cannot hold. -/
def jointControlWitness (ordinary special : List Holding) (wanted : Bool × Bool)
    (fixed : List Nat) : List Nat → List Nat → Option (List Nat)
  | remaining, chosen =>
    let low := jointControlOutcome ordinary special fixed chosen
    let high := jointControlOutcome ordinary special fixed (remaining ++ chosen)
    if low = wanted then some chosen else if high = wanted then some (remaining ++ chosen)
    else if jointControlExcluded low high wanted then none
    else match remaining with
      | [] => none
      | owner :: rest =>
        (jointControlWitness ordinary special wanted fixed rest chosen).orElse fun _ =>
          jointControlWitness ordinary special wanted fixed rest (owner :: chosen)

/-- Reconstruct the cash subscribers and property at the issue date.
The same lots and owners determine formation treatment and statement duties. -/
def underwritingIssuance (x : Exchange) : Except FormationReview Exchange := do
  let mut parties := x.parties
  for u in x.cashUnderwritings do
    let principal := !u.agent && !u.transitory
    if principal && u.principalResale.isNone then
      throw (review .missing "principalResaleFacts" "Reg. §1.351-1(a)(3)" "supply the issue price, resale date and intervening basis adjustment")
    if let some r := u.principalResale then
      if !principal || r.issuerCash == 0 || !calendarDate r.resaleDate || r.resaleDate < x.date then
        throw (review .invalid "principalResaleTerms" "Reg. §1.351-1(a)(3)" "principal resale terms require a valid issue price and a sale on or after the issue date")
    let contributor := if principal then u.underwriter else u.purchaser
    let issueCash := (u.principalResale.map (·.issuerCash)).getD u.cash
    if u.purchaser == u.underwriter || u.cash == 0 || u.shares == 0 then
      throw (review .invalid "underwritingParties" "Reg. §1.351-1(a)(3)" "invalid cash purchaser, intermediary, price or share quantity")
    let prior := parties.find? fun p => p.id == contributor
    let buyer := prior.getD {id := contributor, lots := [], stockValue := 0}
    if buyer.stockValue > 0 && buyer.issuedClasses.isEmpty then
      throw (review .missing "cashPurchaserBlocks" "Reg. §1.351-1(a)(3)" "supply the existing purchaser's issued share blocks")
    let oldBlock := buyer.issuedClasses.find? fun c => c.stockClass == u.stockClass
    let block : IssuedClass := ⟨u.stockClass, u.shares + (oldBlock.map (·.shares)).getD 0,
                                 issueCash + (oldBlock.map (·.value)).getD 0⟩
    let binding := principal && x.integration == .bindingSale
    let holder := if binding then u.purchaser else contributor
    let required := if binding then (x.cashUnderwritings.filterMap fun v =>
      if v.purchaser == holder && v.stockClass == u.stockClass then some v.shares else none).sum else block.shares
    if !x.holdings.any (fun h => h.owner == holder && h.stockClass == u.stockClass && h.shares >= required) then
      throw (review .invalid "underwritingHoldings" "Reg. §1.351-1(a)(3)" "purchaser must hold the documented issuer shares")
    let cashLot : Lot := ⟨u.cashLot,.money,issueCash,issueCash,false,x.date⟩
    let blocks := (buyer.issuedClasses.filter (fun c => c.stockClass != u.stockClass)) ++ [block]
    let note := buyer.purchaseNote.map fun n => {n with lots := n.lots ++ [FinancedLot.unfinanced cashLot.id]}
    let costs := buyer.expenseSchedule.map fun s => match s.allocation with
      | .residual cs => {s with allocation := .residual (cs ++ [(cashLot.id,1)])}
      | _ => s
    let updated := {buyer with
      lots := buyer.lots ++ [cashLot], purchaseNote := note, expenseSchedule := costs,
      stockValue := buyer.stockValue + issueCash, issuedClasses := blocks}
    parties := if prior.isSome then parties.map (fun p => if p.id == contributor then updated else p) else parties ++ [updated]
  return {x with parties, cashUnderwritings := []}

/-- A zero-value conveyance can leave another contributor's treatment determined.
Evaluate the two extreme contributor sets on the same cap table and portfolio.
The disputed transferors' own deductions and basis remain separate issues. -/
private def zeroOwnerCompanions (x : Exchange) : Except FormationReview (Option FormationResult) := do
  let (disputed, rest) := x.parties.partition (fun p => allZeroProperty p && !p.establishedZeroExchange)
  if disputed.isEmpty || (rest.isEmpty && x.cashUnderwritings.isEmpty) ||
      x.integration != .independent || !x.founderTransfers.isEmpty ||
      x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory) ||
        disputed.any (fun p => p.id == u.underwriter || p.id == u.purchaser)) ||
      x.relatedAcquisition.isSome || x.international.isSome || x.bankruptcyStockForDebt ||
      x.reorganizationPlan then return none
  for p in disputed do
    if p.stockValue + p.cash + p.otherBoot + p.services + p.nonsecurityClaim + p.accruedInterest +
        p.nonqualifiedPreferred + p.debt + p.deductibleDebt > 0 || !p.issuedClasses.isEmpty ||
        !p.preferredIssues.isEmpty || p.purchaseNote.isSome || p.earnouts.isSome || p.expenseSchedule.isSome ||
        p.issuerDebtFacts.isSome || p.distributedAssets.isSome || !p.debtAllocation.isEmpty ||
        p.bootBasisToCorporation.isSome || p.transferredBusinessException.isSome || p.nonexcepted358hAmount.isSome ||
        p.lots.any (fun l => l.exposure == .money && l.basis != 0) then return none
  -- §351(c)(1) restores the distributed shares to the corporate
  -- transferor for the control calculation in both eligibility scenarios.
  -- Validate the distribution before dropping any zero-value transferors.
  let table ← checkedFormationHoldings x
  for p in disputed do validateZeroShareTrace p table
  let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
  let rest := x.parties.filter (fun p => !disputed.any (·.id == p.id))
  let positions := disputed.flatMap fun p => p.lots.map fun l => (⟨p.id,l.exposure,l.value⟩ : Position)
  -- A proved stock exchange contributes even if another parcel belonging
  -- to that owner still requires a title-to-consideration determination.
  let fixed := (disputed.filter (fun p => !p.zeroStockExchanges.isEmpty)).map (·.id)
  let possible := (disputed.filter (fun p => !fixed.contains p.id && !p.nominalForQualification)).map (·.id)
  let known := fixed ++ contributingOwners rest
  let views ← distributionViews x
  if let some (distributor,ordinary) := views then
    -- A positive-value distributor and at least one other surviving party
    -- can have different results for the same disputed-owner subset.
    if rest.length > 1 && rest.any (·.id == distributor) then
      let companion := {x with parties := rest}
      let mut cases := []
      let identical := decide (ordinary.Perm table)
      for flags in [(false,false),(false,true),(true,false),(true,true)] do
        if identical && flags.1 != flags.2 then continue
        if let some owners := jointControlWitness ordinary table flags known possible [] then
          let result ← captureLeg (formProportionate companion positions (fixed ++ owners))
          cases := cases ++ [(flags.1,flags.2,owners,result)]
      return some (.pendingZeroControlViews (disputed.map (·.id)) possible known distributor zeroExchangeEvidence cases)
  -- When the disputed party is the distributor, every surviving party uses
  -- the ordinary table. A sole surviving distributor uses its special table.
  let table := if let some (distributor,ordinary) := views then
      if rest.any (·.id == distributor) then table else ordinary
    else table
  let companion := {x with
    parties := rest, holdings := table, distributions := [],
    qualified355ControlTable := none, ordinary355ControlTable := none, distributor355 := none}
  let low ← captureLeg (formProportionate companion positions fixed)
  let high ← if controls known table == controls (possible ++ known) table then pure none else do
    let result ← captureLeg (formProportionate companion positions (fixed ++ possible))
    pure (if result == low then none else some result)
  return some (.pendingZeroOwners (disputed.map (·.id)) zeroExchangeEvidence low high)

/-- A bare binding disposition supplies the final control register, but no
independently traced opening issue, delivery, or owner-to-owner stock price.
Only the operating companions' original property exchange is assessed. -/
private def bareBindingZeroCompanions (x : Exchange) :
    Except FormationReview (Option FormationResult) := do
  if x.integration != .bindingSale || x.bindingOldShareSale.isSome || x.bindingNewShareSale.isSome ||
      x.relatedAcquisition.isSome || x.stockSaleSeries.isSome || x.international.isSome ||
      x.foreignParty || x.foreignAssetTransfer.isSome || x.reorganizationPlan || x.assetPlan.isSome ||
      x.bankruptcyStockForDebt || x.soleOwnerContribution.isSome ||
      x.qualified355ControlTable.isSome ||
      x.ordinary355ControlTable.isSome || x.distributor355.isSome ||
      !x.founderTransfers.isEmpty ||
      x.postLookThrough.isSome || x.investment.ricOrReit || x.investment.plannedCompany.isSome ||
      x.investment.subsidiaryStructure.isSome then return none
  let operating := fun e => match e with | Exposure.operating _ => true | _ => false
  let simple := fun (p : Transferor) =>
    !p.lots.isEmpty && p.lots.all (fun l => operating l.exposure) &&
      !p.nominalForQualification && p.stockValue > 0 &&
      p.services+p.accruedInterest+p.nonsecurityClaim+p.nonqualifiedPreferred+
        p.debt+p.deductibleDebt == 0 &&
      !p.avoidance && p.issuerDebtFacts.isNone && p.issuerPurchaseRights.isNone &&
      p.restrictedServiceAwards.isNone && p.preferredIssues.isEmpty && p.purchaseNote.isNone &&
      (p.earnouts.getD []).isEmpty && p.expenseSchedule.isNone &&
      p.operatingPurchaseDebt.isNone && p.investmentContract.isNone &&
      p.investmentContractLots.isNone && p.investmentContractPrice.isNone &&
      p.propertyBarters.isNone
  let (disputed, rest) := x.parties.partition (fun p =>
    p.completeZeroShareTrace && p.lots.any (·.value > 0) && !p.zeroStockExchanges.isEmpty)
  let listed := fun a => match a with | Exposure.security .. => true | _ => false
  if disputed.isEmpty || (rest.isEmpty && x.cashUnderwritings.isEmpty) ||
      x.distributions.any (fun d => !rest.any (·.id == d.corporateTransferor) ||
        disputed.any (fun p => p.id == d.corporateTransferor || p.id == d.shareholder)) ||
      x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory) ||
        disputed.any (fun p => p.id == u.underwriter || p.id == u.purchaser) ||
        x.distributions.any (fun d => d.corporateTransferor == u.purchaser || d.shareholder == u.purchaser)) ||
      !x.existingAssets.all (fun a => operating a.exposure || listed a.exposure) ||
      !x.parties.all simple || rest.any (fun p =>
        p.cash+p.otherBoot != 0 || p.zeroValueFacts.isSome || p.lots.any (·.value == 0)) then return none
  validateExchangeContext x
  let table ← checkedFormationHoldings x
  for p in disputed do
    let _ ← validateFormationAmounts p
    if p.lots.any (fun l => !calendarDate l.acquired || l.acquired > x.date) then
      throw (review .invalid "bindingZeroLotDate" "§351(a)" "identify a valid acquisition date for each dated transfer parcel")
    match validateZeroShareTrace p table true true with
    | .ok _ => pure ()
    | .error r =>
      if r.code != "missingPooledZeroValuePrice" && r.code != "zeroIssueCashTerms" then throw r
  let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
  let possible := disputed.map (·.id)
  let rest := x.parties.filter (fun p => !possible.contains p.id)
  let table ← checkedFormationHoldings x
  let known := contributingOwners rest
  -- Each operating parcel was delivered under the documented closing.
  -- Whether the delivered stock qualifies affects the contributor group,
  -- while the same operating property enters the issuer's portfolio in both views.
  let issue := review .missing "bindingZeroStockDelivery" "§351(a), §368(c)"
    "reconcile the zero and positive issue blocks to the binding delivery and document separately priced stock and other consideration"
  let positions := disputed.flatMap fun p => p.lots.map fun l => (⟨p.id,l.exposure,l.value⟩ : Position)
  let companion := {x with parties := rest}
  let lower ← captureLeg (formProportionate companion positions)
  let upper ← if controls known table == controls (possible ++ known) table then pure none
    else some <$> captureLeg (formProportionate companion positions possible)
  return some (.pendingZeroOwners possible issue lower upper)

private def financedStockTerms := review .invalid "financedStockTerms" "§304(b)(3), §453" "identify a separate domestic stock purchase, its total price and its traced at-par note principal"

private def targetPurchaseAmounts (p : Transferor) (priceBasis : Bool)
    (originalFMV : List (Nat × Nat) := []) : List TargetPurchaseAmount304 :=
  p.lots.map fun l =>
    let realized := (l.value : Int)-l.basis
    let denied := (p.section267CashLossLots.getD []).contains l.id
    let recognized := if denied then some 0
      else if realized ≥ 0 || p.allowableLossLots.contains l.id then some realized
      else none
    let lossReview := if recognized.isSome then none else some
      (review .missing "targetStockLossTreatment" "§§1001, 267, 1091"
        "establish the block's related-party and other loss disallowances")
    ⟨l.id,l.value,l.basis,realized,recognized,if priceBasis then some l.value else none,lossReview,originalFMV.lookup l.id⟩

private def standaloneTargetBlocks := review .invalid "standaloneTargetBlocks" "§304(a), §1001"
  "identify every dated positive-price block sold by the same seller from the issuing corporation exactly once"

private def settleDeemedTargetBlocks (date owner price : Nat) (reduceStock : Bool) (lots : List Lot) :
    Except FormationReview (List DeemedTargetBlock304) := do
  let deemed ← settle date {id := owner, lots := lots, stockValue := price, reduceStock := reduceStock}
  return (lots.zip deemed.lots).map fun (lot, posting) =>
    ⟨lot.id,lot.value,lot.basis,posting.corporateBasis,deemed.lossDuplicationLots.contains lot.id⟩

private def assessStandaloneTargetBlocks (x : Exchange) (a : RelatedAcquisition)
    (extra : List Nat) (priorCashSale : Bool) : Except FormationReview FormationResult := do
  let some seller := x.parties.find? (·.id == a.owner) | throw standaloneTargetBlocks
  let companions := x.parties.filter (·.id != a.owner)
  checkTransferorIds x
  let named := a.lot :: extra
  let some anchor := seller.lots.find? (·.id == a.lot) | throw standaloneTargetBlocks
  if extra.isEmpty || !named.Nodup || named.length != seller.lots.length ||
      !seller.lots.all (fun l => named.contains l.id && l.value > 0 &&
        l.exposure.stockIssuer? == some a.issuer && calendarDate l.acquired && l.acquired <= x.date) ||
      a.separateCashPrice.any (· != seller.cash) then throw standaloneTargetBlocks
  if let some schedule := a.standaloneTargetBlockPrices then
    let prices := schedule.cashByLot
    let ids := prices.map Prod.fst
    if !ids.Nodup || ids.length != named.length || ((prices.map Prod.snd).sum != seller.cash) ||
        prices.any (fun (id,price) => !named.contains id || price == 0) then throw targetBlockPriceIssue
  let priced := {seller with lots := seller.lots.map fun l =>
    {l with value := ((a.standaloneTargetBlockPrices.elim [] (·.cashByLot)).lookup l.id).getD l.value}}
  let differentPrice := seller.cash != (seller.lots.map (·.value)).sum ||
    (seller.lots.zip priced.lots).any (fun (l,p) => l.value != p.value)
  if x.integration != .independent || x.foreignParty || x.international.isSome ||
      x.bankruptcyStockForDebt || x.reorganizationPlan || !x.founderTransfers.isEmpty ||
      !x.cashUnderwritings.isEmpty ||
      (!x.distributions.isEmpty && (companions.isEmpty ||
        x.distributions.any (fun d => d.corporateTransferor == seller.id || d.shareholder == seller.id))) ||
      x.qualified355ControlTable.isSome ||
      (differentPrice && !a.standaloneTargetBlockPrices.any (fun schedule => schedule.bonaFideCashOnly &&
        !schedule.recordReference.trimAscii.isEmpty)) ||
      seller.stockValue+seller.otherBoot+seller.nonqualifiedPreferred+seller.debt+seller.deductibleDebt+
        seller.services+seller.nonsecurityClaim+seller.accruedInterest != 0 ||
      !seller.issuedClasses.isEmpty || !seller.preferredIssues.isEmpty || !seller.debtAllocation.isEmpty ||
      seller.issuerDebtFacts.isSome || seller.issuerPurchaseRights.isSome || seller.expenseSchedule.isSome ||
      seller.purchaseNote.isSome || seller.earnouts.isSome || seller.propertyBarters.isSome ||
      seller.restrictedServiceAwards.isSome || seller.distributedAssets.isSome ||
      seller.investmentContract.isSome || !a.debts.isEmpty || a.separateNotePrice.isSome ||
      a.ratableCashExchange == some true || a.bankFormation.isSome || a.issuerSaleSchedule.isSome ||
      a.redemptionSchedule.isSome || a.distributionStockBasis.isSome || a.retainedParentBasis.isSome ||
      a.corporateDividend.isSome || a.proprietaryGroup.isSome then throw combinedIssue
  let votes := fun (rows : List Holding) => (rows.map (fun h => h.shares*h.votesPerShare)).sum
  let direct := votes (x.holdings.filter (·.owner == seller.id))
  let attributed := a.sellersInAcquirer.votes
  if direct * attributed.outstanding > votes x.holdings * attributed.owned then
    throw (review .invalid "standaloneTargetOwnership" "§304(c)"
      "the attributed purchaser vote cannot be lower than the seller's direct votes")
  let lossFacts := seller.allowableLossLots ++ seller.section267CashLossLots.getD []
  if !lossFacts.Nodup || lossFacts.any (fun id =>
      !priced.lots.any (fun l => l.id == id && l.basis > l.value)) then throw cashLossFacts
  -- Use the single-acquisition assessor for transaction-level §304 priority
  -- and §302 treatment. No basis or gain for a real block comes from this row.
  let totalBasis := (seller.lots.map (·.basis)).sum
  let originalFMV := if a.standaloneTargetBlockPrices.isSome then seller.lots.map (fun l => (l.id,l.value)) else []
  let bundle := {anchor with value := seller.cash, basis := totalBasis}
  let aggregate := {seller with
    lots := [bundle]
    allowableLossLots := if totalBasis > seller.cash then [a.lot] else []
    section267CashLossLots := none}
  let result ← assessSingleAcquisition {x with
    parties := [aggregate]
    distributions := [], cashUnderwritings := []
    relatedAcquisition := some {a with additionalTargetLots := none, standaloneTargetBlockPrices := none}} priorCashSale
  let purchase : FormationResult ← match result with
    | .taxable why [_] =>
      let amounts := targetPurchaseAmounts priced true originalFMV
      let saleRows := amounts.filterMap fun l =>
        l.recognized.map (fun n => (l.lot,n,l.proceeds))
      let posted : TaxableSettlement := {
        owner := seller.id
        assetResults := saleRows
        stockCost := 0
        serviceIncome := 0
        bootPropertyBasis := some 0
        preInstallmentRealized := amounts.map (fun l => (l.lot,l.realized))
        targetPurchaseAmounts := some amounts}
      pure (.taxable why [posted])
    | .relatedRedemption r =>
      let ids := some (seller.lots.map (·.id))
      if r.exchangeTreatment != some true then
        -- The corporation acquires each deemed contribution parcel before
        -- the redemption. E&P and residual shareholder basis affect §301
        -- recovery without changing these §362 amounts or filing categories.
        -- A sale-price concession changes consideration, not the identified
        -- property FMV. Preserve §304 priority and character without assuming
        -- what the discounted deemed issue is worth under §§351 and 362.
        let deemed ← if !differentPrice && r.priority.route == .brotherSister && r.exchangeTreatment == some false then
          some <$> settleDeemedTargetBlocks x.date seller.id seller.cash
            (a.reduceDeemedStock.getD seller.reduceStock) seller.lots
          else pure none
        let assessed := {r with
          purchasedTargetLotIds := ids
          acquiredLotBasis := deemed.map (fun rows => (rows.map (·.corporateBasis)).sum)
          deemedLotCategories := none
          deemedTargetBlocks := deemed}
        if let (some acquiring, some issuing) := (r.acquiringDividend, r.issuingDividend) then
          if deemed.isSome && acquiring+issuing == seller.cash then pure (.relatedRedemption assessed)
          else pure (.relatedRedemption {assessed with
            targetBasisReview := some combinedIssue
            sellerBasisAddedToAcquirerStock := none
            directDeemedBasisBounds := none
            returnedBasis := none
            gainAboveBasis := none
            constructiveOwnershipBasis := none
            remainingParentBasis := none
            remainingParentBasisBounds := none
            beforeRedemptionBasis := none
            blockRecovery := none
            sellerRealizedGain := none
            sellerBasisOfStockSold := none
            stockPurchaseDate := none})
        else
          pure (.relatedRedemption {assessed with
            targetBasisReview := some combinedIssue
            sellerBasisAddedToAcquirerStock := none
            directDeemedBasisBounds := none
            returnedBasis := none
            gainAboveBasis := none
            constructiveOwnershipBasis := none
            remainingParentBasis := none
            remainingParentBasisBounds := none
            beforeRedemptionBasis := none
            blockRecovery := none
            sellerRealizedGain := none
            sellerBasisOfStockSold := none
            stockPurchaseDate := none})
      else
        let amounts := targetPurchaseAmounts priced (r.acquiredLotBasis == some seller.cash) originalFMV
        let slices := amounts.map fun l =>
          (⟨l.lot,l.proceeds,l.sellerBasis,l.realized⟩ : IssuerSaleSlice304)
        pure (.relatedRedemption {r with
          purchasedTargetLotIds := ids
          purchasedTargetBlocks := some slices
          targetPurchaseAmounts := some amounts})
    | _ => throw combinedIssue
  if companions.isEmpty then return purchase
  let acquired := seller.lots.map fun l => (⟨a.acquirer, l.exposure, l.value⟩ : Position)
  let formation := {x with
    relatedAcquisition := none, parties := companions,
    existingAssets := x.existingAssets ++ acquired}
  let companion ← captureLeg (assessSingleAcquisition formation priorCashSale)
  return .stockPurchaseWithFormation purchase companion

private def assessDirect (x : Exchange) (priorCashSale : Bool := false)
    (unsettledForeignOwner : Option Nat := none) : Except FormationReview FormationResult := do
  let some a := x.relatedAcquisition | do
    if unsettledForeignOwner.isSome && x.founderTransfers.isEmpty then
      return ← formProportionate x (priorCashSale := priorCashSale) (unsettledForeignOwner := unsettledForeignOwner)
    return ← assessSingleAcquisition x priorCashSale
  if x.reorganizationPlan then throw mergerGap
  if let some extra := a.additionalTargetLots then
    return ← assessStandaloneTargetBlocks x a extra priorCashSale
  if a.separateNotePrice.isSome && (a.separateCashPrice.isSome || a.ratableCashExchange.getD false ||
      a.bankFormation.isSome || x.international.isSome || x.bankruptcyStockForDebt) then
    throw financedStockTerms
  if a.ratableCashExchange.getD false then return ← assessSingleAcquisition x priorCashSale
  checkTransferorIds x
  let some seller := x.parties.find? (fun p => p.id == a.owner) | return ← assessSingleAcquisition x priorCashSale
  let some lot := seller.lots.find? (fun l => l.id == a.lot) | return ← assessSingleAcquisition x priorCashSale
  let singleCash := seller.lots.length == 1 && seller.cash == lot.value &&
    seller.stockValue + seller.otherBoot + seller.nonqualifiedPreferred + seller.debt + seller.deductibleDebt == 0
  let companion := x.parties.length > 1 || seller.lots.length > 1 || !x.founderTransfers.isEmpty ||
    seller.services + seller.nonsecurityClaim + seller.accruedInterest > 0 || seller.issuerDebtFacts.isSome
  -- If this seller conveys just the one stock lot, its entire at-par note
  -- and cash identify the sale price even when another founder contributes property.
  let wholeNote := companion && (pureRedemptionNote x seller a).isSome
  let stockNote := if a.separateNotePrice.isSome || wholeNote then seller.purchaseNote.bind (·.keepLots [lot.id]) else none
  if a.separateNotePrice.isSome &&
      !stockNote.any (fun n => n.lots.all (fun f => f.permittedStockPurchaseNote a.route)) then
    throw financedStockTerms
  let some gross := (a.separateNotePrice.orElse (fun _ => a.separateCashPrice)).orElse
      (fun _ => if (singleCash && companion) || wholeNote then some lot.value else none)
    | return ← assessSingleAcquisition x priorCashSale
  let principal := stockNote.elim 0 PurchaseNote.principal
  let price := gross - principal
  if gross == 0 || gross != lot.value || principal > gross || price > seller.cash || !a.debts.isEmpty ||
      a.bankFormation.any (fun b => b.securities != 0) ||
      seller.debtAllocation.any (fun (id,n) => id == lot.id && n != 0) then
    throw (review .invalid "separateStockPrice" "§304(b)(3)" "cash price must cover the stock lot alone and reconcile to the seller's cash without attached liabilities or securities")
  if !companion then
    if !singleCash && (pureRedemptionNote x seller a).isNone then throw (review .invalid "unassignedSaleConsideration" "§304(b)(3)" "consideration remains after the only lot is sold for cash")
    return ← assessSingleAcquisition x priorCashSale
  -- The sale uses the same dated facts. Deemed temporary shares do not
  -- enter the separately priced operating issue's actual ownership register.
  let sold : Transferor := {
    id := seller.id, lots := [lot], cash := price, stockValue := 0, purchaseNote := stockNote, otherBoot := principal,
    reduceStock := seller.lots.length == 1 && seller.reduceStock
    allowableLossLots := seller.allowableLossLots.filter (· == lot.id)}
  let stockInternational := x.international.map fun f =>
    let owners := (f.owners.filter (·.owner == seller.id)).map fun o =>
      {o with lots := o.lots.filter (·.lot == lot.id)}
    {f with owners}
  let sale : Exchange := {
    date := x.date, parties := [sold], holdings := x.holdings,
    auditSection351 := x.auditSection351, international := stockInternational,
    relatedAcquisition := some a, unresolved := x.unresolved, foreignParty := x.foreignParty}
  let purchase ← captureLeg (do
    if stockInternational.any (·.notice304.isNone) then
      validatePurchaseIdentity a lot
      throw (review .missing "foreign304Notice" "Notice 2012-15 §4; §304(b)(5)"
        "document the separately priced foreign deemed contribution and redemption notice findings")
    assessSingleAcquisition sale)
  let lots := seller.lots.filter (fun l => l.id != lot.id)
  let residual := {seller with
    purchaseNote := seller.purchaseNote.bind (·.keepLots (lots.map (·.id)))
    lots, expenseSchedule := seller.expenseSchedule.map (·.keepLots (lots.map (·.id))),
    cash := seller.cash-price, otherBoot := seller.otherBoot-principal,
    debtAllocation := seller.debtAllocation.filter (fun (id,_) => id != lot.id),
    allowableLossLots := seller.allowableLossLots.filter (· != lot.id)}
  let removeSeller := residual.lots.isEmpty && residual.stockValue + residual.cash + residual.otherBoot +
    residual.nonqualifiedPreferred + residual.debt + residual.deductibleDebt + residual.services +
    residual.nonsecurityClaim + residual.accruedInterest == 0 && residual.issuedClasses.isEmpty &&
    residual.debtAllocation.isEmpty && residual.issuerDebtFacts.isNone
  let parties := x.parties.filterMap fun p =>
    if p.id != seller.id then some p else if removeSeller then none else some residual
  let operatingInternational := x.international.map fun f =>
    let owners := (f.owners.filter (fun o => parties.any (·.id == o.owner))).map fun o =>
      {o with lots := o.lots.filter (·.lot != lot.id)}
    {f with notice304 := none, owners}
  let formation := {x with
    relatedAcquisition := none, parties, international := operatingInternational,
    existingAssets := x.existingAssets ++ [⟨a.acquirer,lot.exposure,lot.value⟩]}
  let result ← captureLeg (assessSingleAcquisition formation)
  return .stockPurchaseWithFormation purchase result

private def initialOwnerClasses (owner : Nat) (result : FormationResult) : Option (List (Nat × Nat × Nat)) :=
  let qualified (ps : List Settlement) := (ps.find? fun p => p.owner == owner).map (·.originalPropertyClasses)
  let taxable (ps : List TaxableSettlement) := (ps.find? fun p => p.owner == owner).map (·.originalPropertyClasses)
  match result with
  | .qualified ps | .qualifiedPending ps _ => qualified ps
  | .pendingRedemptionBasis ps seller _ _ _ ts => if seller == owner then none else (qualified ps).orElse fun _ => taxable ts
  | .taxable _ ps => taxable ps
  | .mixed qs ts | .pendingFounderFormation qs ts _ => (qualified qs).orElse fun _ => taxable ts
  | .pendingDebtAllocation first .. | .pendingNoteSources first _ => initialOwnerClasses owner first
  | .stockPurchaseWithFormation _ other => initialOwnerClasses owner other
  | .principalUnderwriting issuance _ => initialOwnerClasses owner issuance
  | _ => none

private def principalPosting (x : Exchange) (result : FormationResult) (u : CashUnderwriting) (r : PrincipalResale) :
    Except FormationReview PrincipalResalePosting := do
  let proceeds : Int := (u.cash : Int) - r.sellingCosts.getD 0
  let mut original : Option Nat := none
  if let some classes := initialOwnerClasses u.underwriter result then
    let cls := classes.find? fun (c,_,_) => c == u.stockClass
    let shares : Nat := (cls.map fun (_,n,_) => n).getD 0
    let resold : Nat := (x.cashUnderwritings.filterMap fun v =>
      if v.principalResale.isSome && v.underwriter == u.underwriter && v.stockClass == u.stockClass then some v.shares else none).sum
    let shifted : Nat := (x.founderTransfers.filterMap fun t => if t.payer == u.underwriter &&
      t.sourceTransfer.isNone && t.stockClass.getD u.stockClass == u.stockClass then some t.shares else none).sum
    if resold + shifted > shares then
      throw (review .invalid "principalSourceShares" "§1012; Reg. §1.351-1(a)(3)" "resales and founder transfers exceed the original issue block")
    original := some (← allocate ((cls.map (fun (_,_,b) => b)).getD 0) u.shares shares)
  let adjusted ← original.mapM fun b => do
    let adjusted := (b : Int) + r.basisAdjustment
    if adjusted < 0 then throw (review .invalid "principalBasisAdjustment" "§1011" "adjustment exceeds the basis of the resold shares")
    pure adjusted.toNat
  return {underwriter := u.underwriter, purchaser := u.purchaser, cashLot := u.cashLot,
          stockClass := u.stockClass, shares := u.shares, resaleDate := r.resaleDate,
          issuerCash := r.issuerCash, proceeds, originalBasis := original, adjustedBasis := adjusted,
          realized := adjusted.map (fun b => proceeds - b), purchaserBasis := u.cash + r.purchaserCosts.getD 0}

/-- Basis numerators and their common denominator for the stock and the
common-stock warrant issued for a single surrendered security. -/
def courtSecurityBases (basis stock warrant : Nat) : Nat × Nat × Nat :=
  if warrant == 0 then (basis,0,1) else (basis*stock,basis*warrant,stock+warrant)

theorem courtSecurityBases_conserve (b stock warrant : Nat) :
    let (s,w,d) := courtSecurityBases b stock warrant
    s+w = b*d := by
  simp only [courtSecurityBases]
  split <;> simp [Nat.mul_add]

/-- Compute the postings for one validated §351(e)(2) payment, conditional on
the independently determined reorganization regime. -/
def courtPost (p : Transferor) (pay : CourtPayment) (typeG : Option Bool) : CourtPaymentPosting := Id.run do
  let source := if typeG == some false then pay.assets else pay.assets ++ pay.commonWarrantAssets.getD []
  let assets := source.map fun s =>
    let realized := (s.value : Int) - s.basis
    let gain := typeG.bind fun g => if g then some 0 else
      if realized >= 0 || p.allowableLossLots.contains s.lot then some realized else none
    (⟨s,gain,typeG.map (fun g => if g then s.basis else s.value)⟩ : CourtAssetPosting)
  let issued := p.distributedAssets.getD []
  let recognizedSecurity := pay.replacementSecurity.filter (fun _ =>
    typeG == some true && pay.claim.any (·.security))
  let qualifyingSecurityValue := recognizedSecurity.elim 0 (fun r => min r.oldStatedPrincipal r.newStatedPrincipal)
  let delivered := pay.creditorBoot issued - qualifyingSecurityValue
  let realized := pay.claim.map fun c => (pay.claimPayment : Int) - c.holderBasis
  let qualifies := if typeG == some false || pay.claim.any (fun c => !c.security) then some false
    else do return (← typeG) && (← pay.claim).security
  let boot := pay.claim.map fun c => bootGain pay.claimPayment c.holderBasis delivered
  let recognized := qualifies.bind fun q => if q then boot.map Int.ofNat else realized.bind fun n =>
    if n >= 0 then some n else (pay.claim.bind (·.allowableHolderLoss)).map fun allowed => if allowed then n else 0
  let basis := qualifies.bind fun q => if q then do
      return (← pay.claim).holderBasis + (← boot) - delivered
    else some (pay.value issued)
  let warrants := pay.warrantValue
  let stock := pay.value issued
  let (stockBasis,warrantBasis,basisUnits) := match qualifies,basis with
    | some true,some b =>
      if qualifyingSecurityValue > 0 then
        (some (b*stock),some (b*warrants),stock+warrants+qualifyingSecurityValue)
      else
        let (s,w,d) := courtSecurityBases b stock warrants
        (some s,some w,d)
    | _,_ => (basis,if qualifies == some false || warrants == 0 then some warrants else none,1)
  let replacement := pay.replacementSecurity.map fun r =>
    let securityBoot := qualifies.map (fun q => if q then r.newStatedPrincipal-qualifyingSecurityValue else r.newStatedPrincipal)
    let amount := do
      let boot ← securityBoot
      let remaining ← basis
      return remaining*qualifyingSecurityValue+boot*basisUnits
    (⟨r,amount,securityBoot⟩ : CourtReplacementSecurityPosting)
  let dividend := qualifies.bind fun q => if !q then some 0 else boot.bind fun n =>
    if n == 0 || (pay.cash.bind (·.dividendEffect)) == some false || (pay.cash.bind (·.ratableEP)) == some 0 then some 0
    else if (pay.cash.bind (·.dividendEffect)) == some true then (pay.cash.bind (·.ratableEP)).map (min n) else none
  let exchangeGain := do return (← recognized) - ((← dividend) : Int)
  let gross := pay.claim.map fun c => c.adjustedIssuePrice - pay.claimPayment
  let taxable := pay.claim.bind fun c =>
    let n := c.adjustedIssuePrice - pay.claimPayment
    if n == 0 || c.title11Discharge then some 0 else c.otherExcluded.map (n - ·)
  return ⟨typeG,p.id,pay.creditor,pay.claimId,pay.stockClass,pay.shares,pay.value issued,pay.cashPaid,assets,
    typeG.map (fun _ => 0),realized,recognized,stockBasis,warrants,warrantBasis,basisUnits,dividend,exchangeGain,gross,taxable,
    ((pay.property issued).filter (fun a => !pay.replacementSecurity.any (·.lot == a.lot))).map (·.post false),
    (pay.debtorCollateral.getD []).map CourtCollateral.post,pay.noteAssetSources,replacement,none,none,none⟩

/-- The failed C/D classification alone does not establish a liquidation.
The record here documents a taxable ordinary acquisition and a separate,
completed single-holder liquidation. A §351 control group would require a
different first-step basis analysis. -/
private def assessFailedAcquisitive (x : Exchange) (m : DirectAssetPlan) (t : Transferor) :
    Except FormationReview FormationResult := do
  let reviewFacts := review .invalid "failedAcquisitiveLiquidation" "§§331, 334(a), 336; Reg. §1.1001-2"
    "reconcile the separate purchase and complete liquidation records, stock ownership, consideration, date and any loss lists"
  let some f := m.failedAcquisitiveLiquidation | do
    let failed := if m.acquisitiveTransfer.any (fun a =>
        a.substantiallyAll != some true || a.completeDistribution != some true) then
      "the submitted plan findings fail the substantially-all or complete distribution requirement for C and D"
    else if m.acquisitiveTransfer.any (fun a => !a.votingStockFor368) then
      "the submitted stock fails C voting consideration and the target group lacks D control"
    else "the submitted voting consideration is below the C threshold and the target group lacks D control"
    throw {mergerGap with message := "the submitted form excludes direct A treatment; " ++ failed ++
      "; establish the actual asset-sale price, complete liquidation and stock cancellation or identify another applicable regime"}
  let some firstLot := t.lots.head? | throw reviewFacts
  if m.shareholders.isEmpty then throw reviewFacts
  let parentOpt := f.parentLiquidation
  if f.consolidatedMembers.isSome && parentOpt.isSome then throw reviewFacts
  if (f.consolidatedMembers.isSome) != f.consolidatedVotesOutstanding.isSome ||
      (f.consolidatedMembers.isSome) != f.consolidatedValueOutstanding.isSome then
    throw reviewFacts
  let assets := t.distributedAssets.getD []
  let assigned := m.shareholders.flatMap (·.acquirerLots)
  if (t.otherBoot > 0 && t.distributedAssets.isNone) ||
      !(assets.map (·.lot)).Nodup || !assigned.Nodup || assigned.length != assets.length ||
      (assets.map (·.value)).sum != t.otherBoot ||
      !assets.all (fun a => assigned.contains a.lot) ||
      (m.shareholders.map (fun h => h.nonqualifiedPreferred.getD 0)).sum != t.nonqualifiedPreferred ||
      t.lots.any (fun l => assets.any (·.lot == l.id)) then
    throw reviewFacts
  let holderOtherProp (h : MergerShareholder) : Nat :=
    ((assets.filter (fun a => h.acquirerLots.contains a.lot)).map (·.value)).sum +
      h.nonqualifiedPreferred.getD 0
  let qualifies332 := parentOpt.any fun p =>
    p.votesOutstanding > 0 && p.valueOutstanding > 0 &&
    p.votesOwned ≤ p.votesOutstanding && p.valueOwned ≤ p.valueOutstanding &&
    p.votesOwned * 5 ≥ 4 * p.votesOutstanding && p.valueOwned * 5 ≥ 4 * p.valueOutstanding &&
    p.continuousFromPlan && p.timelyCompleteCancellation && p.paymentForStock
  let allCash := t.stockValue == 0
  let totalShares := (m.shareholders.map (·.sharesReceived)).sum
  if (if allCash then totalShares != 0 || f.stockValueAtDistribution != 0 || (t.cash + t.otherBoot + t.nonqualifiedPreferred) == 0
      else totalShares == 0) ||
      (m.shareholders.map (·.cash)).sum != t.cash ||
      !(m.shareholders.map (·.owner)).Nodup ||
      m.shareholders.any (fun h => h.owner == t.id || h.owner == m.acquirer ||
        h.blocks.isEmpty || !(h.blocks.map (·.block)).Nodup || h.blocks.any (·.value == 0)) then
    throw reviewFacts
  let holderSplits ← m.shareholders.mapM fun h => do
    let hStockDist ← if allCash then pure 0 else allocate f.stockValueAtDistribution h.sharesReceived totalShares
    let hStockPurchase ← if allCash then pure 0 else allocate t.stockValue h.sharesReceived totalShares
    let hOtherProp := holderOtherProp h
    let specifiedSum := (h.blocks.filterMap (·.specifiedBoot)).sum
    if (h.blocks.map (·.value)).sum != h.cash + hOtherProp + hStockDist ||
        specifiedSum > h.cash + hOtherProp ||
        (h.blocks.all (·.specifiedBoot.isSome) && specifiedSum != h.cash + hOtherProp) then
      throw reviewFacts
    return (h, hStockDist, hStockPurchase, hOtherProp)
  let prefIds := f.section1504a4PreferredShareholders.getD []
  let prefValid : Bool := match f.section1504a4PreferredShareholders with
    | none => true
    | some prefs => (parentOpt.isSome || f.consolidatedMembers.isSome) && !prefs.isEmpty && prefs.Nodup &&
        prefs.all (fun id => m.shareholders.any (·.owner == id)) &&
        parentOpt.all (fun p => !prefs.contains p.parent) &&
        f.consolidatedMembers.all (fun ms => ms.all fun cm => !prefs.contains cm.member)
  let totalProceeds := t.cash + t.otherBoot + t.nonqualifiedPreferred + f.stockValueAtDistribution
  let relatedValid : Bool := match f.relatedPartyShareholders with
    | none => true
    | some rel => rel.Nodup &&
        rel.all (fun id => m.shareholders.any (·.owner == id)) &&
        parentOpt.all (fun p =>
          !(p.votesOwned * 2 > p.votesOutstanding || p.valueOwned * 2 > p.valueOutstanding) ||
          rel.contains p.parent) &&
        f.consolidatedMembers.all (fun ms => ms.all fun cm =>
          match f.consolidatedVotesOutstanding, f.consolidatedValueOutstanding with
          | some vOut, some valOut =>
            !(cm.votesOwned * 2 > vOut || cm.valueOwned * 2 > valOut) || rel.contains cm.member
          | _, _ => true) &&
        holderSplits.all (fun (h, hStockDist, _, hOtherProp) =>
          !((h.cash + hOtherProp + hStockDist) * 2 > totalProceeds) || rel.contains h.owner)
  let prefProceeds := (holderSplits.filterMap fun (h, hStockDist, _, hOtherProp) =>
    if prefIds.contains h.owner then some (h.cash + hOtherProp + hStockDist) else none).sum
  let nonPrefProceeds := totalProceeds - prefProceeds
  let otherNonPref := m.shareholders.filter fun h =>
    parentOpt.all (·.parent != h.owner) &&
    f.consolidatedMembers.all (fun ms => !ms.any (·.member == h.owner)) &&
    !prefIds.contains h.owner
  let parentValid : Bool := match parentOpt with
    | none => true
    | some parent =>
      parent.votesOutstanding > 0 && parent.valueOutstanding > 0 &&
      parent.votesOwned ≤ parent.votesOutstanding && parent.valueOwned ≤ parent.valueOutstanding &&
      parent.paymentForStock && parent.timelyCompleteCancellation &&
      f.soleIndividualShareholder.isNone &&
      match holderSplits.find? (fun (h, _, _, _) => h.owner == parent.parent) with
      | none => false
      | some (hP, hPStockDist, _, hPOtherProp) =>
        if otherNonPref.isEmpty then
          parent.votesOwned == parent.votesOutstanding && parent.valueOwned == parent.valueOutstanding
        else
          parent.valueOwned < parent.valueOutstanding &&
          (hP.cash + hPOtherProp + hPStockDist) * parent.valueOutstanding == nonPrefProceeds * parent.valueOwned
  let consolidatedValid : Bool := match f.consolidatedMembers, f.consolidatedVotesOutstanding, f.consolidatedValueOutstanding with
    | none, none, none => true
    | some ms, some vOut, some valOut =>
      !ms.isEmpty && (ms.map (·.member)).Nodup &&
      vOut > 0 && valOut > 0 &&
      (ms.map (·.votesOwned)).sum ≤ vOut &&
      (ms.map (·.valueOwned)).sum ≤ valOut &&
      ms.all (fun cm => cm.paymentForStock && cm.timelyCompleteCancellation &&
        !prefIds.contains cm.member &&
        m.shareholders.any (·.owner == cm.member)) &&
      f.soleIndividualShareholder.isNone &&
      (let cmProceeds := (holderSplits.filterMap fun (h, hStockDist, _, hOtherProp) =>
         if ms.any (·.member == h.owner) then some (h.cash + hOtherProp + hStockDist) else none).sum
       let cmVal := (ms.map (·.valueOwned)).sum
       if otherNonPref.isEmpty then
         (ms.map (·.votesOwned)).sum == vOut && cmVal == valOut && cmProceeds == nonPrefProceeds
       else
         cmVal < valOut && cmProceeds * valOut == nonPrefProceeds * cmVal)
    | _, _, _ => false
  let consolidatedQualifies332 : Bool := match f.consolidatedMembers, f.consolidatedVotesOutstanding, f.consolidatedValueOutstanding with
    | some ms, some vOut, some valOut =>
      consolidatedValid &&
      (ms.map (·.votesOwned)).sum * 5 ≥ 4 * vOut &&
      (ms.map (·.valueOwned)).sum * 5 ≥ 4 * valOut &&
      ms.all (·.continuousFromPlan)
    | _, _, _ => false
  let proRata := allCash || holderSplits.all fun (h, _, _, hOtherProp) =>
    (h.cash + hOtherProp) * totalShares == h.sharesReceived * (t.cash + t.otherBoot + t.nonqualifiedPreferred)
  -- Non-pro-rata multi-holder liquidation losses may implicate §336(d)(1)
  -- related-party disallowance beyond this model's pro-rata loss rule.
  if parentValid && consolidatedValid && relatedValid && prefValid &&
      !(qualifies332 || consolidatedQualifies332) &&
      f.stockValueAtDistribution < t.stockValue && !proRata &&
      (m.shareholders.length > 1 || parentOpt.isSome || f.consolidatedMembers.isSome) &&
      f.relatedPartyShareholders.isNone then
    throw mergerGap
  if !m.acquisitiveTransfer.any (fun a => a.substantiallyAll.isSome && a.completeDistribution == some true) ||
      (t.lots.any (fun l => l.basis > l.value) && m.acquisitiveTransfer.any (fun a =>
        a.targetGroupAfter.votes.owned * 2 > a.targetGroupAfter.votes.outstanding ||
        a.targetGroupAfter.value.owned * 2 > a.targetGroupAfter.value.outstanding)) ||
      x.parties.length != 1 || x.foreignParty || x.international.isSome || m.targetDivisiveDistribution.isSome ||
      x.forwardTriangularMerger.isSome || x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome || x.foreignAssetTransfer.isSome || x.stockSaleSeries.isSome ||
      x.bindingOldShareSale.isSome || x.inKindRedemption.isSome || x.stockConduitRedemption.isSome ||
      t.avoidance ||
      m.shareholders.any (fun h => !h.targetProperty.isEmpty ||
        h.dividendEffect == some true) ||
      t.issuerPurchaseRights.isSome ||
      !(t.earnouts.getD []).isEmpty || t.operatingPurchaseDebt.isSome || t.propertyBarters.isSome ||
      t.investmentContract.isSome || t.restrictedServiceAwards.isSome ||
      !f.targetSolventDomesticCCorporation || !f.ordinaryTaxRegimesOnly ||
      !f.onlyRemainingAssetsAreSaleProceeds || ((t.debt + t.deductibleDebt) > 0 && !f.debtTreatedAsSaleProceeds) ||
      (parentOpt.isSome && m.shareholders.length > 1 && f.allIndividualShareholders != some true) ||
      (f.consolidatedMembers.isSome && !otherNonPref.isEmpty && f.allIndividualShareholders != some true) then
    throw mergerGap
  if parentOpt.isSome then
    if !parentValid then throw reviewFacts
  else if f.consolidatedMembers.isSome then
    if !consolidatedValid then throw reviewFacts
  else if let [holder] := m.shareholders then
    if f.soleIndividualShareholder != some holder.owner then throw reviewFacts
  else if f.allIndividualShareholders != some true then throw reviewFacts
  if !relatedValid || !prefValid || f.saleReference.trimAscii.toString.isEmpty || f.liquidationReference.trimAscii.toString.isEmpty ||
      !calendarDate f.liquidationDate || f.liquidationDate / 10000 != 2025 || f.liquidationDate < x.date then
    throw reviewFacts
  if allCash then
    let expected := x.holdings
    let matchesOwnership := fun (table : List Holding) =>
      table.length == expected.length && expected.all (table.contains ·)
    if !t.issuedClasses.isEmpty || expected.isEmpty ||
        !(expected.map (fun h => (h.owner,h.stockClass))).Nodup ||
        expected.any (fun h => h.shares == 0 || h.owner == t.id || h.owner == m.acquirer ||
          expected.any (fun k => h.stockClass == k.stockClass && h.votesPerShare != k.votesPerShare)) ||
        !matchesOwnership f.ownershipAfterSale ||
        m.targetPreDistributionHoldings.any (fun table => !matchesOwnership table) then
      throw reviewFacts
  else
    let settledClass : IssuedClass := ⟨m.stockClass,totalShares,t.stockValue⟩
    if !t.issuedClasses.isEmpty && t.issuedClasses != [settledClass] then throw reviewFacts
    let receivedRows ← m.shareholders.filterMapM fun h => do
      let rows := x.holdings.filter (fun row => row.owner == h.owner && row.stockClass == m.stockClass)
      if h.sharesReceived == 0 then
        if rows.isEmpty then return none else throw reviewFacts
      let [row] := rows | throw reviewFacts
      if row.shares != h.sharesReceived || row.votesPerShare == 0 then throw reviewFacts
      return some row
    let some firstReceived := receivedRows.head? | throw reviewFacts
    if receivedRows.any (·.votesPerShare != firstReceived.votesPerShare) then throw reviewFacts
    let expected := ⟨t.id, m.stockClass, totalShares, firstReceived.votesPerShare⟩ ::
      x.holdings.filter (fun row => !(row.stockClass == m.stockClass && m.shareholders.any (·.owner == row.owner)))
    let matchesOwnership := fun (table : List Holding) =>
      table.length == expected.length && expected.all (table.contains ·)
    if !(expected.map (fun h => (h.owner,h.stockClass))).Nodup ||
        expected.any (fun h => h.shares == 0 || h.owner == m.acquirer ||
          expected.any (fun k => h.stockClass == k.stockClass && h.votesPerShare != k.votesPerShare)) ||
        !matchesOwnership f.ownershipAfterSale || m.targetPreDistributionHoldings.any (fun table => !matchesOwnership table) then
      throw reviewFacts
  if controls [t.id] f.ownershipAfterSale then throw mergerGap
  if f.soldLotHistory.isSome && (t.lots.length > 1 || f.soldLotHistories.isSome) then
    throw reviewFacts
  if let some hs := f.soldLotHistories then
    if !(hs.map (·.lot)).Nodup || hs.any (fun e => !t.lots.any (·.id == e.lot)) then
      throw reviewFacts
  -- This mixed price has already passed the cash-only loss validation.
  -- General clearance identifies realized loss lots. A mandatory
  -- §336(d)(2) basis reduction may still eliminate a lot's loss.
  if !t.allowableLossLots.Nodup ||
      t.allowableLossLots.any (fun id => !t.lots.any (fun l => l.id == id && l.basis > l.value)) then
    throw reviewFacts
  let missingSaleLoss := review .missing "liquidationSaleLossHistory" "§336(d)(2)"
    "establish the sold lot's taxable acquisition or trace its contribution basis, value, liquidation plan date and any required loss-purpose finding"
  let lotPostings ← t.lots.mapM fun lot => do
    let lossHistory := if t.lots.length == 1 then
      f.soldLotHistory.orElse (fun () => f.soldLotHistories.bind fun hs => (hs.find? (·.lot == lot.id)).map (·.history))
    else f.soldLotHistories.bind fun hs => (hs.find? (·.lot == lot.id)).map (·.history)
    if lossHistory.any (fun h => h.reference.trimAscii.toString.isEmpty || !calendarDate h.acquisitionDate ||
        h.acquisitionDate > x.date || h.acquisitionDate < lot.acquired ||
        (h.kind == .taxableCost && h.acquisitionDate != lot.acquired) ||
        h.planAdopted.any (fun d => !calendarDate d || d > f.liquidationDate)) then
      throw reviewFacts
    let lotRealized : Int := (lot.value : Int) - lot.basis
    let lotRecognized := if lot.basis ≤ lot.value then some lotRealized
      else lossHistory.bind fun h => match h.kind with
        | .taxableCost => some lotRealized
        | .contribution => do
          let openingExcess : Option Nat := do
            pure ((← h.acquisitionBasis) - (← h.acquisitionValue))
          if openingExcess == some 0 then return lotRealized
          let deemed : Option Bool := h.planAdopted.map fun adopted =>
            let year := adopted / 10000 - 2
            let month := adopted / 100 % 100
            -- Roll the prescribed calendar date back two years. The last
            -- available day of February bounds a leap-day anniversary.
            let day := min (adopted % 100) (Legal.daysIn year month)
            let cutoff := year * 10000 + month * 100 + day
            decide (h.acquisitionDate > cutoff)
          let lossPlan ← if deemed == some true || h.principalLossPurpose == some true then some true
            else if deemed == some false then h.principalLossPurpose else none
          let openingCut ← if lossPlan then openingExcess else some 0
          pure (-(Int.ofNat ((lot.basis - openingCut) - lot.value)))
    let lotReview := if lotRecognized.isSome then none else some missingSaleLoss
    return (⟨lot.id, lot.value, lot.basis, lotRealized, lotRecognized, lotReview, lot.value⟩ :
      FailedAcquisitiveLotPosting)
  let saleAmountRealized := (t.lots.map (·.value)).sum
  let saleRealized := (lotPostings.map (·.saleRealized)).sum
  let recognizedSale := if lotPostings.all (·.saleRecognized.isSome) then
    some ((lotPostings.filterMap (·.saleRecognized)).sum) else none
  let saleLoss := if recognizedSale.isSome then none else some missingSaleLoss
  let cash := t.cash
  let stockAtDistribution := f.stockValueAtDistribution
  let indexed := holderSplits.zipIdx
  let assets := indexed.flatMap fun ((h, _, hStockPurchase, hOtherProp), idx) =>
    (if h.cash > 0 then [(3 * idx, h.cash)] else []) ++
    (if h.sharesReceived > 0 then [(3 * idx + 1, hStockPurchase)] else []) ++
    (if hOtherProp > 0 then [(3 * idx + 2, hOtherProp)] else [])
  let rows : List LiquidatingLot := indexed.flatMap fun ((h, hStockDist, hStockPurchase, hOtherProp), idx) =>
    (if h.cash > 0 then [{ id := 3 * idx, recipient := h.owner, value := h.cash }] else []) ++
    (if h.sharesReceived > 0 then
      [{ id := 3 * idx + 1, recipient := h.owner, value := hStockDist,
         allowedLoss := some (if !proRata && f.relatedPartyShareholders.any (·.contains h.owner) then 0
           else hStockPurchase - hStockDist) }] else []) ++
    (if hOtherProp > 0 then [{ id := 3 * idx + 2, recipient := h.owner, value := hOtherProp }] else [])
  let books : Books := {
    assets
    stock := m.shareholders.map fun h => (h.owner, (h.blocks.map (·.basis)).sum) }
  let (corporateResult, shareholderResult, received, section332Parent, sec332Ids, deferredGain) ←
    match f.consolidatedMembers, f.consolidatedVotesOutstanding, f.consolidatedValueOutstanding with
    | some ms, some vOut, some valOut => do
      let out ← (assessConsolidatedLiquidation books rows vOut valOut ms).mapError fun _ => reviewFacts
      pure (out.corporateResult, out.shareholderResult, out.received, out.section337Distributee,
        out.section332Members, if out.section332Members.isEmpty then none else some out.deferredIntercompanyGain)
    | _, _, _ => do
      let out ← (assessLiquidation books rows parentOpt).mapError fun _ => reviewFacts
      let s332 := if qualifies332 then parentOpt.map (·.parent) else none
      pure (out.corporateResult, out.shareholderResult, out.received, s332,
        s332.elim [] (fun id => [id]), none)
  let holderPostings ← indexed.mapM fun ((h, hStockDist, _, hOtherProp), idx) => do
    let some (_, holderGain) := shareholderResult.find? (·.1 == h.owner) | throw reviewFacts
    let isParent := sec332Ids.contains h.owner
    let holderStockBasis := if h.sharesReceived == 0 then 0 else
      ((received.find? (fun (o, id, _) => o == h.owner && id == 3 * idx + 1)).map (·.2.2)).getD 0
    let otherPropBasis := if hOtherProp == 0 then none else
      some (((received.find? (fun (o, id, _) => o == h.owner && id == 3 * idx + 2)).map (·.2.2)).getD 0)
    let blockPostings := h.blocks.map fun b =>
      (⟨b.block, b.value, b.basis, if isParent then 0 else (b.value : Int) - b.basis⟩ :
        FailedAcquisitiveBlockPosting)
    return (⟨h.owner, isParent, h.cash, h.sharesReceived, hStockDist,
      holderGain, holderStockBasis, blockPostings,
      if hOtherProp == 0 then none else some hOtherProp, otherPropBasis⟩ : FailedAcquisitiveHolderPosting)
  let some firstPosting := holderPostings.head? | throw reviewFacts
  let oldShareholder := (section332Parent.orElse (fun () => sec332Ids.head?)).getD firstPosting.owner
  let shareholderRecognized := (holderPostings.map (·.recognized)).sum
  let shareholderStockBasis := (holderPostings.map (·.stockBasis)).sum
  let totalOtherProp := t.otherBoot + t.nonqualifiedPreferred
  return .taxableAcquisitiveLiquidation
    ⟨t.id,m.acquirer,oldShareholder,x.date,f.liquidationDate,firstLot.id,saleAmountRealized,
      saleRealized,recognizedSale,saleLoss,corporateResult,
      saleAmountRealized,0,cash,totalShares,stockAtDistribution,shareholderRecognized,shareholderStockBasis,
      section332Parent,holderPostings,lotPostings,
      if sec332Ids.isEmpty then none else some sec332Ids,
      deferredGain,
      if t.deductibleDebt > 0 then some t.deductibleDebt else none,
      if totalOtherProp > 0 then some totalOtherProp else none⟩

/-- Direct domestic statutory merger. The target distributes all consideration,
and its shareholders take bases by reference to their own surrendered shares.
Reg. §1.362-4(c)(1) consequently preserves the transferred asset bases even
when the merger also satisfies §351. Ordinary co-contributors are assessed
using the cap table restored under §351(c)(1). -/
private def validateDisjointMerger355 (x : Exchange) (m : DirectAssetPlan)
    (table : List Holding) (companions : List Transferor)
    (extraFixed : List (Nat × Nat × Nat) := []) : Except FormationReview Unit := do
  let ok : Bool := match x.qualified355ControlTable, x.distributor355.bind (fun d => companions.find? (·.id == d)) with
    | some special, some distParty =>
      let dist := distParty.id
      let completeIssue (p : Transferor) : Bool :=
        (p.issuedClasses.map (·.value)).sum == p.stockValue &&
          p.closingServiceIncome + p.nonqualifiedPreferred + p.nonsecurityClaim + p.accruedInterest == 0 &&
          p.issuerDebtFacts.isNone && p.preferredIssues.isEmpty && p.issuerPurchaseRights.isNone &&
          p.restrictedServiceAwards.isNone && p.zeroStockExchanges.isEmpty
      let sharesIn (rows : List Holding) (cls : Nat) : Nat :=
        ((rows.filter (·.stockClass == cls)).map (·.shares)).sum
      let actualInTable (owner cls : Nat) : Nat :=
        ((table.filter (fun k => k.owner == owner && k.stockClass == cls)).map (·.shares)).sum
      let distReceived (cls : Nat) : Nat :=
        ((distParty.issuedClasses.filter (·.stockClass == cls)).map (·.shares)).sum
      let fixed : List (Nat × Nat × Nat) :=
        (table.filter (·.owner == m.target)).map (fun h => (h.owner, h.stockClass, h.shares)) ++
        (companions.filter (·.id != dist)).flatMap (fun p =>
          p.issuedClasses.map (fun c => (p.id, c.stockClass, c.shares))) ++
        extraFixed
      let preservesFixed := fixed.all fun (owner, cls, _) =>
        let count := (fixed.filterMap fun (o, c, n) => if o == owner && c == cls then some n else none).sum
        special.any (fun h => h.owner == owner && h.stockClass == cls && count ≤ h.shares)
      let ordOk := x.ordinary355ControlTable.all fun ord =>
        ord.length == table.length && table.all ord.contains
      let specialValid :=
        !special.isEmpty &&
        (special.map (fun h => (h.owner, h.stockClass))).Nodup &&
        special.all (fun h => h.shares > 0 && table.any (fun k =>
          k.stockClass == h.stockClass && k.votesPerShare == h.votesPerShare)) &&
        (table.map (·.stockClass)).all (fun cls => sharesIn special cls == sharesIn table cls) &&
        (special.map (·.stockClass)).all (fun cls => sharesIn special cls == sharesIn table cls) &&
        special.all (fun h =>
          if h.owner == dist then h.shares ≤ actualInTable dist h.stockClass + distReceived h.stockClass
          else h.shares ≤ actualInTable h.owner h.stockClass) &&
        preservesFixed
      !distParty.lots.isEmpty && distParty.stockValue > 0 &&
        companions.all (fun p => p.stockValue == 0 || completeIssue p) &&
        ordOk && specialValid
    | _, _ => false
  if !ok then throw invalidOrdinaryTable

private def assessMerger (x : Exchange) (m : DirectAssetPlan)
    (courtAssets : Option (List Position) := none)
    (testCourtControlGroup : Bool := false)
    (extraFixed355 : List (Nat × Nat × Nat) := [])
    (gDivisive355 : Bool := false) : Except FormationReview FormationResult := do
  validateExchangeContext x
  checkTransferorIds x
  if !x.reorganizationPlan || m.target == m.acquirer || x.parties.any (·.id == m.acquirer) ||
      x.holdings.any (fun h => h.owner == m.target || h.owner == m.acquirer) then
    throw (review .invalid "mergerParties" "§368(a)(1)(A)" "identify distinct disappearing target and surviving acquirer and the post-merger holders")
  let some t := x.parties.find? (·.id == m.target) |
    throw (review .invalid "mergerTarget" "§361(a)" "identify the transferor whose assets pass to the survivor")
  if !testCourtControlGroup && m.courtGCompanionGroup.isSome then
    throw (review .invalid "courtGCompanionFinding" "§351(a), §368(a)(1)(G)"
      "the court control-group finding belongs to a direct Type G plan with a qualifying section 355 distribution")
  let divisiveFindingInvalid := review .invalid "mergerDivisiveDistributionFinding" "§§355, 357(c)(1)(B), 368(a)(1)(D)"
    "match the dated legal finding to the target, stock issuer, plan distributions and actual pre-distribution target control"
  if let some finding := m.targetDivisiveDistribution then
    if finding.target != t.id || finding.acquirer != m.acquirer ||
        !calendarDate finding.distributionDate || finding.distributionDate < x.date ||
        finding.distributionDate / 10000 != 2025 || finding.reference.trimAscii.toString.isEmpty ||
        (finding.jointlyQualifies && (courtAssets.isSome || t.stockValue == 0 ||
          m.commonRequirements == some false)) then
      throw divisiveFindingInvalid
  let companion := x.parties.filter (·.id != t.id)
  let companionBoot := companion.filter (·.otherBoot > 0)
  let outsidePlan := m.companionBootOutsidePlan.getD []
  -- The companion's own settlement handles a separately priced survivor
  -- promise. A shareholder of the target with consideration in both
  -- capacities still needs an independent companion finding.
  let financingLinked := fun (p : Transferor) =>
    (p.purchaseNote.isSome || !(p.earnouts.getD []).isEmpty) &&
      m.shareholders.any (·.owner == p.id) && outsidePlan.lookup p.id != some true
  if !(outsidePlan.map Prod.fst).Nodup ||
      !outsidePlan.all (fun (owner,_) => companionBoot.any (·.id == owner)) then
    throw (review .invalid "mergerCompanionBootOwner" "§351(f)"
      "identify each companion receiving noncash boot once")
  if courtAssets.isNone && (m.statutoryMerger.isNone || m.commonRequirements.isNone) then
    throw (review .missing "mergerFindings" "§368(a)(1)(A)" "establish statutory succession, cessation and applicable reorganization prerequisites")
  let disjointFounderTransfers := !x.foreignParty && x.international.isNone &&
    x.foreignAssetTransfer.isNone && x.integration == .independent && !companion.isEmpty &&
    x.founderTransfers.all fun ft =>
      ft.payer != m.target && ft.recipient != m.target &&
      ft.payer != m.acquirer && ft.recipient != m.acquirer &&
      !m.shareholders.any (fun h => h.owner == ft.payer || h.owner == ft.recipient) &&
      !x.distributions.any (fun d =>
        ft.payer == d.corporateTransferor || ft.recipient == d.corporateTransferor ||
        ft.payer == d.shareholder || ft.recipient == d.shareholder) &&
      !x.cashUnderwritings.any (fun u =>
        ft.payer == u.purchaser || ft.recipient == u.purchaser ||
        ft.payer == u.underwriter || ft.recipient == u.underwriter)
  let disjointCompanion355 := !x.foreignParty && x.international.isNone &&
    x.foreignAssetTransfer.isNone && x.integration == .independent &&
    x.founderTransfers.isEmpty && x.distributions.isEmpty &&
    x.qualified355ControlTable.isSome &&
    x.distributor355.any fun dist =>
      dist != m.target && dist != m.acquirer &&
      !m.shareholders.any (·.owner == dist) &&
      companion.any (·.id == dist) &&
      !x.cashUnderwritings.any (fun u => u.purchaser == dist || u.underwriter == dist)
  let targetWarrants := t.issuerPurchaseRights.elim 0 (·.warrants)
  if (courtAssets.isNone && m.commonRequirements != some true) || m.commonRequirements == some false ||
      x.relatedAcquisition.isSome || x.bankruptcyStockForDebt || x.courtG.isSome ||
      x.courtPayments.isSome || x.bankruptcyStockUsed.isSome || x.courtRetainedConsideration.isSome ||
      (!x.founderTransfers.isEmpty && !disjointFounderTransfers) ||
      (!x.cashUnderwritings.isEmpty && (courtAssets.isSome || x.foreignParty || x.international.isSome ||
        x.cashUnderwritings.any (fun u => u.principalResale.isSome || (!u.agent && !u.transitory) ||
          u.purchaser == m.target || u.purchaser == m.acquirer || m.shareholders.any (·.owner == u.purchaser)))) ||
      (!x.distributions.isEmpty && (x.foreignParty || x.international.isSome ||
        x.distributions.any (fun d => d.corporateTransferor == m.target || d.corporateTransferor == m.acquirer ||
          d.shareholder == m.target || d.shareholder == m.acquirer ||
          m.shareholders.any (fun h => h.owner == d.corporateTransferor || h.owner == d.shareholder) ||
          x.cashUnderwritings.any (fun u => d.corporateTransferor == u.purchaser || d.shareholder == u.purchaser)))) ||
      ((x.qualified355ControlTable.isSome || x.ordinary355ControlTable.isSome || x.distributor355.isSome) && !disjointCompanion355) ||
      x.integration != .independent || t.purchaseNote.isSome || t.issuerDebtFacts.isSome ||
      t.issuerPurchaseRights.any (·.stockRights > 0) ||
      (targetWarrants > 0 && (x.foreignParty || x.international.isSome ||
        x.foreignAssetTransfer.isSome || x.bindingOldShareSale.isSome)) || !(t.earnouts.getD []).isEmpty ||
      t.expenseSchedule.any (fun s => x.foreignParty || x.international.isSome ||
        t.deductibleDebt == 0 || s.avoidanceDetermination ||
        s.obligations.any (fun o => o.sellerPrice != .closing || !o.expresslyAssumed ||
          o.previouslyDeducted > 0 || o.price != o.expense || o.conditional)) ||
      (t.avoidance && (x.foreignParty || x.international.isSome ||
        t.expenseSchedule.isSome || (t.lots.length > 1 && t.debt + t.deductibleDebt > 0))) ||
      !t.debtAllocation.isEmpty ||
      (t.debt > (t.lots.map (·.basis)).sum && (x.foreignParty || x.international.isSome)) ||
      t.services+t.nonsecurityClaim+t.accruedInterest != 0 ||
      (t.nonqualifiedPreferred > 0 && (gDivisive355 || !companion.isEmpty ||
        !x.cashUnderwritings.isEmpty || x.bindingOldShareSale.isSome ||
        m.targetDivisiveDistribution.isSome || m.targetPreDistributionHoldings.isSome)) ||
      t.reduceStock || t.nominalForQualification || !t.preferredIssues.isEmpty ||
      (!companionBoot.isEmpty && (x.foreignParty || x.international.isSome ||
        (courtAssets.isSome && companionBoot.any (fun p => m.shareholders.any (·.owner == p.id))) ||
        companionBoot.any (fun p => p.issuerPurchaseRights.isSome &&
          m.shareholders.any (·.owner == p.id)))) then throw mergerGap
  if let some s := t.expenseSchedule then
    validateExpenses s x.date t.deductibleDebt t.debt (t.lots.map (·.id))
  if companion.any financingLinked then
    throw (review .missing "mergerCompanionFinancingTrace" "§§351(b), 356, 361"
      "distinguish financing paid for the companion's own property from financing paid for the same person's target shares")
  let thirdPartyStock := fun issuer => issuer != m.target && issuer != m.acquirer
  let portfolioStock := fun exposure => match exposure with
    | Exposure.security issuer _ | .instrument .corporateStock issuer _ _ => thirdPartyStock issuer
    | _ => false
  let portfolioValue := ((t.lots.filter (fun l => portfolioStock l.exposure)).map (·.value)).sum
  let operatingValue := ((t.lots.filter (fun l => match l.exposure with
    | .operating _ => true | _ => false)).map (·.value)).sum
  -- Keep this extension within adjudicated Type A plans with a predominantly
  -- operating target. Cash does not dilute the direct stock percentage
  -- under §368(a)(2)(F)(iii)–(iv). The common requirements finding still
  -- covers any applicable investment-company and subsidiary rules.
  let directPortfolio := courtAssets.isNone &&
    ((m.statutoryMerger == some true && m.acquisitiveTransfer.isNone) ||
      (m.statutoryMerger == some false && m.acquisitiveTransfer.isSome && m.failedAcquisitiveLiquidation.isNone)) &&
    !x.foreignParty && x.international.isNone &&
    portfolioValue < operatingValue
  let allCashLiquidation := courtAssets.isNone &&
    m.statutoryMerger == some false && m.acquisitiveTransfer.isSome &&
    m.failedAcquisitiveLiquidation.isSome && t.stockValue == 0
  if (t.stockValue == 0 && !allCashLiquidation) || t.lots.isEmpty || t.lots.any (fun l => l.value == 0 ||
      !(match l.exposure with
        | .operating _ | .money => true
        | e => directPortfolio && portfolioStock e)) then throw mergerGap
  if t.lots.any (fun l => !calendarDate l.acquired || l.acquired > x.date ||
        (l.exposure == .money && l.basis != l.value)) ||
      (t.lots.map (·.value)).sum != t.stockValue+t.cash+t.otherBoot+t.nonqualifiedPreferred+t.debt+t.deductibleDebt+targetWarrants then
    throw (review .invalid "mergerAssets" "§361, §362(b)" "reconcile the target assets, dates, money basis and acquirer consideration")
  let assets := t.distributedAssets.getD []
  if (t.otherBoot > 0 && t.distributedAssets.isNone) ||
      companionBoot.any (fun p => tangibleBoot p > 0 && p.distributedAssets.isNone) then
    throw (review .missing "mergerBootSource" "§351(f), §361(b),(c)" "identify each ordinary boot asset supplied by the acquirer")
  let assigned := m.shareholders.flatMap (·.acquirerLots)
  let targetLots := m.shareholders.flatMap (·.targetProperty)
  let companionAssets := companionBoot.flatMap fun p => p.distributedAssets.getD []
  let allIds := (x.parties.flatMap fun p => p.lots.map (·.id)) ++
    (assets ++ targetLots ++ companionAssets).map (·.lot)
  if !allIds.Nodup || !assigned.Nodup || assigned.length != assets.length ||
      (assets.map (·.value)).sum != t.otherBoot ||
      !assets.all (fun a => assigned.contains a.lot) || (m.shareholders.map (·.cash)).sum != t.cash || (m.shareholders.map (fun h => h.nonqualifiedPreferred.getD 0)).sum != t.nonqualifiedPreferred || (m.shareholders.map (fun h => h.acquirerWarrants.getD 0)).sum != targetWarrants ||
      !(m.shareholders.map (·.owner)).Nodup || m.shareholders.any (fun h => h.owner == t.id || h.owner == m.acquirer) then
    throw (review .invalid "mergerDistribution" "§361(b),(c), §356" "trace every acquirer asset and dollar of cash to one shareholder and distinguish target-owned property")
  let route ← if courtAssets.isSome then pure (some "G") else match m.statutoryMerger, m.acquisitiveTransfer with
    | some true, none => pure (some "A")
    | some false, some f => do
      if !f.targetGroupAfter.valid then
        throw (review .invalid "acquisitiveControl" "§368(a)(2)(H), §304(c)" "supply valid target group ownership by vote and value")
      if f.substantiallyAll.isNone || f.completeDistribution.isNone then
        throw (review .missing "acquisitiveFindings" "§354(b), §368(a)(2)(G)" "establish substantially-all acquisition and complete plan distribution")
      let totalVotes := (x.holdings.map (fun h => h.shares*h.votesPerShare)).sum
      let group := x.holdings.filter (fun h => m.shareholders.any (·.owner == h.owner))
      let groupVotes := (group.map (fun h => h.shares*h.votesPerShare)).sum
      let lowValue := x.holdings.all (·.stockClass == m.stockClass) &&
        (group.map (·.shares)).sum*f.targetGroupAfter.value.outstanding >
        (x.holdings.map (·.shares)).sum*f.targetGroupAfter.value.owned
      if lowValue || groupVotes*f.targetGroupAfter.votes.outstanding > totalVotes*f.targetGroupAfter.votes.owned ||
          (f.votingStockFor368 && !x.holdings.any (fun h => h.stockClass == m.stockClass && h.votesPerShare > 0)) then
        throw (review .invalid "acquisitiveVotes" "§368(a)(1)(C),(D)" "reconcile voting rights and direct holdings with the attributed group vote and value")
      let gross := (t.lots.map (·.value)).sum + (targetLots.map (·.value)).sum
      pure (acquisitiveType f t.stockValue (t.cash+t.otherBoot+t.nonqualifiedPreferred+targetWarrants) gross)
    | _,_ => throw mergerGap
  let some route := route | return ← assessFailedAcquisitive x m t
  if m.failedAcquisitiveLiquidation.isSome then
    throw (review .invalid "liquidationWithReorganization" "§§331, 368"
      "the completed taxable-liquidation evidence conflicts with the established reorganization route for this transfer")
  -- The direct A model vests assets and ends the target's separate
  -- existence together. A separate actual distribution of controlled stock
  -- requires a transfer/distribution sequence beyond that model.
  if route == "A" && m.targetDivisiveDistribution.any (·.jointlyQualifies) then
    throw mergerGap
  let route := if route == "C" && m.targetDivisiveDistribution.any (·.jointlyQualifies) then "D" else route
  let holders ← m.shareholders.mapM (·.post t.id m.acquirer assets)
  let shares := (holders.map (·.sharesReceived)).sum
  if (holders.map (·.stockValue)).sum != t.stockValue || holders.any (fun h =>
      h.stockValue*shares != t.stockValue*h.sharesReceived) ||
      (!t.issuedClasses.isEmpty && t.issuedClasses != [⟨m.stockClass,shares,t.stockValue⟩]) then
    throw (review .invalid "mergerStockTrace" "§354, §358" "reconcile all shareholder consideration to one issued common class with a consistent per-share value")
  if x.holdings.any (fun h => h.shares == 0 || x.holdings.any (fun k =>
      h.stockClass == k.stockClass && h.votesPerShare != k.votesPerShare)) then
    throw (review .invalid "mergerCapTable" "§351(c)(1)" "reconcile positive outstanding shares and consistent class voting rights")
  let table ← directMergerIssueHoldings x t.id m.stockClass holders
  if let some snapshot := m.targetPreDistributionHoldings then
    let targetBlock := fun (rows : List Holding) => rows.filter (·.owner == t.id)
    if !(snapshot.map (fun h => (h.owner,h.stockClass))).Nodup ||
        snapshot.any (fun h => h.shares == 0 || h.owner == m.acquirer ||
          snapshot.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)) ||
        targetBlock snapshot != targetBlock table then
      throw (review .invalid "mergerPreDistributionHoldings" "§355(a)(1)(A), §368(c)"
        "reconcile the target's acquired shares and class against the register immediately before its distribution")
  if m.targetDivisiveDistribution.any (·.jointlyQualifies) &&
      !m.targetPreDistributionHoldings.any (controls [t.id]) then
    throw divisiveFindingInvalid
  let bootReviews := companionBoot.filterMap fun p =>
    if tangibleBoot p == 0 || outsidePlan.lookup p.id == some true then none else
      some (p.id, review .missing "mergerCompanionBootRegime" "§351(f), §311(b)"
        "document whether §351(f) applies to the separately priced companion or establish the issuer's treatment under the plan")
  let evaluateCompanion : Except FormationReview FormationResult := do
    let merged := t.lots.map fun l => (⟨t.id,l.exposure,l.value⟩ : Position)
    let baseClosing := {x with
      parties := companion
      holdings := table
      reorganizationPlan := false
      assetPlan := none}
    let closing ← if baseClosing.cashUnderwritings.isEmpty then pure baseClosing else underwritingIssuance baseClosing
    if disjointCompanion355 then
      validateDisjointMerger355 closing m table closing.parties extraFixed355
    let evaluate := fun owners => captureLeg (
      if closing.founderTransfers.isEmpty then
        formProportionate closing (courtAssets.getD [] ++ merged) owners
          (issuerBootReviews := bootReviews) (separateMergerCompanions := courtAssets.isNone)
      else
        formDisproportionate closing (courtAssets.getD [] ++ merged) owners
          (issuerBootReviews := bootReviews) (separateMergerCompanions := courtAssets.isNone))
    if !testCourtControlGroup then return ← evaluate [t.id]
    let independentSales := companion.filter (cashAssetSeller closing)
    if independentSales.length == companion.length then return ← evaluate []
    -- Outside this direct operating portfolio, membership of the target can
    -- affect diversification as well as control. The linked investment
    -- assessment needs a separate portfolio trace before either arm is known.
    let operating := fun exposure => match exposure with
      | Exposure.operating _ => true
      | _ => false
    let operatingOrMoney := fun exposure => match exposure with
      | Exposure.operating _ | .money => true
      | _ => false
    let allPositions := closing.existingAssets ++ courtAssets.getD [] ++ merged ++
      companion.flatMap (fun p => p.lots.map fun l => (⟨p.id, l.exposure, l.value⟩ : Position))
    let opSum := ((allPositions.filter (fun p => operating p.exposure)).map (·.value)).sum
    let moneySum := ((allPositions.filter (fun p => p.exposure == .money)).map (·.value)).sum
    let nonInvestmentMix := !closing.investment.ricOrReit && !closing.investment.laterDiversification &&
      (closing.existingAssets ++ courtAssets.getD [] ++ merged).all (fun p => operating p.exposure) &&
      companion.all (fun p => p.lots.all (fun l => operatingOrMoney l.exposure)) &&
      moneySum ≤ 4 * opSum
    if closing.postLookThrough.isSome || closing.investment.plannedCompany.isSome ||
        closing.investment.subsidiaryStructure.isSome ||
        (!nonInvestmentMix &&
          ((closing.existingAssets ++ courtAssets.getD [] ++ merged).any (fun p => !operating p.exposure) ||
           companion.any (fun p => p.lots.any (fun l => !operating l.exposure)))) then
      if independentSales.isEmpty then return .undeterminedLeg mergerGap
      -- The cash disposition is independent. The subset register cannot
      -- support an audit of the unresolved stock transferors' control group.
      let .taxable _ rows ← captureLeg (formProportionate {closing with
        parties := independentSales, auditSection351 := none}) | return .undeterminedLeg mergerGap
      return .cashSalesPendingFormation rows mergerGap
    if let some counts := m.courtGCompanionGroup then
      return ← evaluate (if counts then [t.id] else [])
    let withTarget ← evaluate [t.id]
    let withoutTarget ← evaluate []
    -- Trace ownership differs by hypothesis. Ignore trace alone when
    -- comparing the amounts, and identify actual cash-only purchases once.
    let noTraceQ := fun (p : Settlement) => {p with section351Trace := none}
    let noTraceT := fun (p : TaxableSettlement) => {p with section351Trace := none}
    let stripTrace (r : FormationResult) : FormationResult := match r with
      | .qualified qs => .qualified (qs.map noTraceQ)
      | .taxable why ts => .taxable why (ts.map noTraceT)
      | .mixed qs ts => .mixed (qs.map noTraceQ) (ts.map noTraceT)
      | _ => r
    let low := stripTrace withoutTarget
    let high := stripTrace withTarget
    if low == high then pure low else do
      let taxableRows := fun (r : FormationResult) => match r with
        | .taxable _ ts | .mixed _ ts => ts
        | _ => []
      let actualCash := (taxableRows low).filter fun row =>
        closing.parties.any (fun p => p.id == row.owner && cashAssetSeller closing p) &&
          (taxableRows high).contains row
      let cashOwners := actualCash.map (·.owner)
      let removeCash (r : FormationResult) : FormationResult := match r with
        | .taxable why ts => .taxable why (ts.filter fun q => !cashOwners.contains q.owner)
        | .mixed qs ts => .mixed qs (ts.filter fun q => !cashOwners.contains q.owner)
        | _ => r
      let finding := review .missing "courtGCompanionControl" "§351(a), §368(a)(3)(C)"
        "establish whether the G transferor's property-for-stock exchange belongs to the companion's section 351 control group"
      return .pendingCourtGControlGroup t.id finding actualCash (removeCash withoutTarget) (removeCash withTarget)
  let rest ← if companion.isEmpty && x.cashUnderwritings.isEmpty then pure none else some <$> evaluateCompanion
  let targetGain := (holders.flatMap (·.property)).map (·.targetDistributionGain)
  let carryover := t.lots.map (fun l => (⟨l.id,l.basis⟩ : MergerAssetBasis))
  let excess := t.debt - (t.lots.map (·.basis)).sum
  -- A liability-gain allocation cannot increase a parcel already at or above
  -- fair value. Its carryover basis is known even while the total is pending.
  let fixedBases := (t.lots.filter (fun lot => lot.value ≤ lot.basis)).map
    (fun lot => (⟨lot.id,lot.basis⟩ : MergerAssetBasis))
  let assessDebt : Except FormationReview (Option Nat × List MergerAssetBasis × Option FormationReview) := do
    if t.avoidance then
      let deemedMoney := t.debt + t.deductibleDebt
      match t.lots with
      | [lot] =>
        let gain := bootGain lot.value lot.basis deemedMoney
        return (some gain, [⟨lot.id, mergerDebtAssetBasis lot.basis lot.value gain⟩], none)
      | _ => return (some 0, carryover, none)
    if excess == 0 then return (some 0,carryover,none)
    let withGain : Nat → Option Nat × List MergerAssetBasis × Option FormationReview := fun gain =>
      if gain == 0 then (some 0,carryover,none) else
      match t.lots with
      | [lot] => (some gain,[⟨lot.id,mergerDebtAssetBasis lot.basis lot.value gain⟩],none)
      -- The divisive D/§355 gain total does not identify the §362(b)
      -- increment for each acquired parcel. The §362(d) ceiling prevents
      -- increases above value; the collateral register is not an allocation.
      | _ => (some gain,fixedBases,some (review .gap "mergerDebtBasisAllocation" "§362(b),(d)"
          "determine the §362(b) parcel attribution of the divisive D liability gain and the treatment of any increment limited by §362(d)"))
    -- Rev. Rul. 2007-8 excludes the ordinary §351 overlap for A, C and
    -- qualifying acquisitive D/G plans. The court caller verifies the
    -- substantially-all acquisition and complete distribution for G.
    -- The separate statutory D/§355 trigger follows the target's own distribution.
    if route == "A" || (route == "G" && !gDivisive355) then return (some 0,carryover,none)
    if route == "G" && gDivisive355 then return withGain excess
    if m.targetDivisiveDistribution.any (·.jointlyQualifies) then return withGain excess
    if m.targetDivisiveDistribution.any (!·.jointlyQualifies) ||
        m.targetPreDistributionHoldings.any (fun snapshot => !controls [t.id] snapshot) then
      return (some 0,carryover,none)
    return (none,fixedBases,some (review .missing "mergerDebtSection355" "§357(c)(1)(B), §355(a)(1)(A)"
      "supply the actual pre-distribution register or a dated legal finding for the joint D and section 355 distribution"))
  let (exchangeGain,bases,debtReview) ← assessDebt
  let basisRanges := if debtReview.isSome then exchangeGain.elim [] fun gain =>
    t.lots.map (fun l => LiabilityBasisRange.ofGain l.id l.basis l.value gain)
    else []
  let constraints := if debtReview.isSome then exchangeGain.map fun gain =>
    LiabilityBasisConstraints.ofCaps gain (t.lots.map fun l => LiabilityBasisCapacity.ofParcel l.id l.basis l.value)
    else none
  return .directReorganization
    ⟨route,t.id,m.acquirer,exchangeGain,targetGain.sum,0,bases,holders,debtReview,basisRanges,constraints⟩ rest

def mergerCashStockParcel (seller : Transferor) : Option Lot := do
  let [stock] := seller.lots | none
  if stock.exposure.stockIssuer?.isNone || seller.cash == 0 || stock.value == 0 ||
      seller.stockValue+seller.otherBoot+seller.debt+seller.deductibleDebt+seller.services+
        seller.nonsecurityClaim+seller.accruedInterest+seller.nonqualifiedPreferred != 0 ||
      !seller.issuedClasses.isEmpty || !seller.preferredIssues.isEmpty ||
      !seller.debtAllocation.isEmpty || seller.issuerDebtFacts.isSome ||
      seller.issuerPurchaseRights.isSome || seller.purchaseNote.isSome ||
      !(seller.earnouts.getD []).isEmpty || seller.expenseSchedule.isSome ||
      seller.zeroValueFacts.isSome || seller.propertyBarters.isSome ||
      seller.operatingPurchaseDebt.isSome || seller.investmentContract.isSome ||
      seller.investmentContractLots.isSome || seller.investmentContractPrice.isSome ||
      seller.distributedAssets.any (!·.isEmpty) || seller.restrictedServiceAwards.isSome then none
  else some stock

private def stockPurchaseOwnership := review .missing "stockPurchaseOwnership" "§304(a),(c), §318"
  "identify the buying and issuing corporations and document actual and attributed ownership to determine the cash purchase treatment"

/-- A cash-only purchase of third-party stock supplies no survivor shares
for the actual merger transferors. The acquired stock nonetheless enters
the surviving company's asset mix for the independent §351(e) assessment. -/
private def mergerRelatedStockSeller (a : RelatedAcquisition) (seller : Transferor) : Option (List Lot) :=
  if a.ratableCashExchange.getD false || a.bankFormation.isSome ||
      a.proprietaryGroup.isSome || !a.debts.isEmpty then none
  else if let some extra := a.additionalTargetLots then
    let soldIds := a.lot :: extra
    if a.separateNotePrice.isSome || !soldIds.Nodup || seller.lots.length != soldIds.length ||
        seller.lots.any (fun l => !soldIds.contains l.id || l.value == 0 || l.exposure.stockIssuer?.isNone) ||
        seller.cash == 0 ||
        seller.stockValue+seller.otherBoot+seller.debt+seller.deductibleDebt+seller.services+
          seller.nonsecurityClaim+seller.accruedInterest+seller.nonqualifiedPreferred != 0 ||
        !seller.issuedClasses.isEmpty || !seller.preferredIssues.isEmpty ||
        !seller.debtAllocation.isEmpty || seller.issuerDebtFacts.isSome ||
        seller.issuerPurchaseRights.isSome || seller.purchaseNote.isSome ||
        !(seller.earnouts.getD []).isEmpty || seller.expenseSchedule.isSome ||
        seller.zeroValueFacts.isSome || seller.propertyBarters.isSome ||
        seller.operatingPurchaseDebt.isSome || seller.investmentContract.isSome ||
        seller.investmentContractLots.isSome || seller.investmentContractPrice.isSome ||
        seller.distributedAssets.any (!·.isEmpty) || seller.restrictedServiceAwards.isSome then none
    else some seller.lots
  else if a.separateNotePrice.isSome || seller.purchaseNote.isSome then
    match seller.lots, seller.purchaseNote with
    | [stock], some note =>
      if stock.exposure.stockIssuer?.isNone || stock.value == 0 ||
          seller.otherBoot != note.principal ||
          seller.stockValue+seller.debt+seller.deductibleDebt+seller.services+
            seller.nonsecurityClaim+seller.accruedInterest+seller.nonqualifiedPreferred != 0 ||
          !seller.issuedClasses.isEmpty || !seller.preferredIssues.isEmpty ||
          !seller.debtAllocation.isEmpty || seller.issuerDebtFacts.isSome ||
          seller.issuerPurchaseRights.isSome ||
          !(seller.earnouts.getD []).isEmpty || seller.expenseSchedule.isSome ||
          seller.zeroValueFacts.isSome || seller.propertyBarters.isSome ||
          seller.operatingPurchaseDebt.isSome || seller.investmentContract.isSome ||
          seller.investmentContractLots.isSome || seller.investmentContractPrice.isSome ||
          seller.distributedAssets.any (!·.isEmpty) || seller.restrictedServiceAwards.isSome then none
      else some [stock]
    | _, _ => none
  else (mergerCashStockParcel seller).map (fun stock => [stock])

private def splitMergerRelatedStockSeller (a : RelatedAcquisition) (seller : Transferor) :
    Option (Transferor × Option Transferor × List Lot) :=
  match mergerRelatedStockSeller a seller with
  | some soldLots => some (seller, none, soldLots)
  | none =>
    let overlapsSold (soldIds : List Nat) : Bool :=
      seller.debtAllocation.any (fun (id, n) => soldIds.contains id && n != 0) ||
      (seller.earnouts.getD []).any (fun e => soldIds.contains e.lot) ||
      (seller.zeroValueFacts.getD []).any (fun f => soldIds.contains f.lot) ||
      (seller.propertyBarters.getD []).any (fun b => soldIds.contains b.surrenderedLot) ||
      (seller.abandonmentDeductibleDebt.getD []).any (fun (id, n) => soldIds.contains id && n != 0) ||
      seller.investmentContractLots.any (fun ids => ids.any (soldIds.contains ·)) ||
      (seller.investmentContract.isSome && seller.investmentContractLots.isNone) ||
      seller.pooledZeroValuePrice.any (fun p => p.positiveLots.any (soldIds.contains ·)) ||
      seller.operatingPurchaseDebt.any (fun d => d.purchasedLots.all (fun ids => ids.any (soldIds.contains ·))) ||
      seller.expenseSchedule.any (fun s => match s.allocation with
        | .relativeValues => true
        | .residual classes => classes.any (fun (id, _) => soldIds.contains id))
    if a.ratableCashExchange.getD false ||
        a.bankFormation.isSome || a.proprietaryGroup.isSome || !a.debts.isEmpty then none
    else if let some extra := a.additionalTargetLots then do
      let soldIds := a.lot :: extra
      if extra.isEmpty || a.separateNotePrice.isSome || !soldIds.Nodup then none
      let soldLots := seller.lots.filter (fun l => soldIds.contains l.id)
      let residualLots := seller.lots.filter (fun l => !soldIds.contains l.id)
      if soldLots.length != soldIds.length || residualLots.isEmpty || overlapsSold soldIds ||
          seller.purchaseNote.any (fun n => n.lots.any (fun f => soldIds.contains f.lot && f.hasEconomicNoteTerms)) ||
          soldLots.any (fun l => l.value == 0 || l.exposure.stockIssuer?.isNone) then none
      let gross ← a.separateCashPrice
      if gross != (soldLots.map (·.value)).sum || gross > seller.cash then none
      let sold : Transferor := {
        id := seller.id, lots := soldLots, cash := gross, stockValue := 0,
        allowableLossLots := seller.allowableLossLots.filter (soldIds.contains ·),
        section267CashLossLots := seller.section267CashLossLots.map (·.filter (soldIds.contains ·)) }
      let residual : Transferor := {
        seller with
        lots := residualLots
        purchaseNote := seller.purchaseNote.bind (·.keepLots (residualLots.map (·.id)))
        expenseSchedule := seller.expenseSchedule.map (·.keepLots (residualLots.map (·.id)))
        cash := seller.cash - gross
        debtAllocation := seller.debtAllocation.filter (fun (id, _) => !soldIds.contains id)
        allowableLossLots := seller.allowableLossLots.filter (fun id => !soldIds.contains id)
        section267CashLossLots := seller.section267CashLossLots.map (·.filter (fun id => !soldIds.contains id)) }
      some (sold, some residual, soldLots)
    else do
      let lot ← seller.lots.find? (·.id == a.lot)
      let residualLots := seller.lots.filter (·.id != lot.id)
      if lot.value == 0 || lot.exposure.stockIssuer?.isNone || residualLots.isEmpty then none
      let stockNote := if a.separateNotePrice.isSome then seller.purchaseNote.bind (·.keepLots [lot.id]) else none
      if a.separateNotePrice.isSome &&
          !stockNote.any (fun n => n.lots.all (fun f => f.permittedStockPurchaseNote a.route)) then none
      if a.separateNotePrice.isNone &&
          seller.purchaseNote.any (fun n => n.lots.any (fun f => f.lot == lot.id && f.hasEconomicNoteTerms)) then none
      let gross ← a.separateNotePrice.orElse (fun () => a.separateCashPrice)
      let principal := stockNote.elim 0 PurchaseNote.principal
      if gross != lot.value || principal > gross || gross - principal > seller.cash ||
          principal > seller.otherBoot || overlapsSold [lot.id] then none
      let price := gross - principal
      let sold : Transferor := {
        id := seller.id, lots := [lot], cash := price, stockValue := 0,
        purchaseNote := stockNote, otherBoot := principal,
        allowableLossLots := seller.allowableLossLots.filter (· == lot.id),
        section267CashLossLots := seller.section267CashLossLots.map (·.filter (· == lot.id)) }
      let residual : Transferor := {
        seller with
        lots := residualLots
        purchaseNote := seller.purchaseNote.bind (·.keepLots (residualLots.map (·.id)))
        expenseSchedule := seller.expenseSchedule.map (·.keepLots (residualLots.map (·.id)))
        cash := seller.cash - price
        otherBoot := seller.otherBoot - principal
        debtAllocation := seller.debtAllocation.filter (fun (id, _) => id != lot.id)
        allowableLossLots := seller.allowableLossLots.filter (· != lot.id),
        section267CashLossLots := seller.section267CashLossLots.map (·.filter (· != lot.id)) }
      some (sold, some residual, [lot])

private def assessMergerAndStockPurchase (x : Exchange) (m : DirectAssetPlan) :
    Except FormationReview FormationResult := do
  -- Public assessment has reconciled the old sale against the register
  -- before the target's distribution. Final holdings still include the
  -- buyer's shares when the ordinary merger restores the target's own issue.
  if x.bindingOldShareSale.any (fun s => (mergerBindingRegister x s m).isSome) then
    return ← assessMerger {x with integration := .independent, bindingOldShareSale := none} m
  if !x.reorganizationPlan || x.integration != .independent || x.foreignParty ||
      x.international.isSome || x.foreignAssetTransfer.isSome || x.stockSaleSeries.isSome ||
      x.bankruptcyStockForDebt || x.priorShareSurrender.isSome then return ← assessMerger x m
  let priced ← match x.relatedAcquisition with
    | some a => do
      checkTransferorIds x
      let some seller := x.parties.find? (·.id == a.owner) | throw missingRelatedSeller
      let some stock := seller.lots.find? (·.id == a.lot) | throw missingRelatedLot
      validatePurchaseIdentity a stock
      let some (sold, residualOpt, soldLots) := (if a.acquirer != m.acquirer then none else splitMergerRelatedStockSeller a seller)
        | throw mergerGap
      if residualOpt.isNone && a.additionalTargetLots.isNone && a.separateNotePrice.isNone && seller.purchaseNote.isNone then
        if seller.cash != stock.value || a.separateCashPrice.any (· != seller.cash) then throw relatedPriceIssue
      pure (some (seller, sold, residualOpt, soldLots))
    | none => pure (match x.parties.filterMap (fun p => do
        let stock ← mergerCashStockParcel p
        if p.cash == stock.value then some (p, p, none, [stock]) else none) with
      | [priced] => some priced
      | _ => none)
  let some (seller, sold, residualOpt, soldLots) := priced | return ← assessMerger x m
  checkTransferorIds x
  if seller.id == m.target || seller.id == m.acquirer ||
      soldLots.any (fun stock => stock.exposure.stockIssuer?.any (fun issuer => issuer == m.target || issuer == m.acquirer)) ||
      m.shareholders.any (·.owner == seller.id) ||
      x.distributions.any (fun d => d.corporateTransferor == seller.id || d.shareholder == seller.id) ||
      x.distributor355.any (· == seller.id) ||
      x.cashUnderwritings.any (fun u => u.purchaser == seller.id || u.underwriter == seller.id) ||
      x.founderTransfers.any (fun t => t.payer == seller.id || t.recipient == seller.id) then throw mergerGap
  let sale := {x with
    parties := [sold], reorganizationPlan := false, assetPlan := none,
    distributions := [], cashUnderwritings := [], founderTransfers := [],
    qualified355ControlTable := none, ordinary355ControlTable := none,
    distributor355 := none}
  let purchase ← if x.relatedAcquisition.isSome then captureLeg (assessDirect sale) else do
    let .stocklessReferral .. ← formProportionate sale | throw mergerGap
    pure (.undeterminedLeg stockPurchaseOwnership)
  let remaining := {x with
    relatedAcquisition := none,
    parties := x.parties.filterMap (fun p => if p.id != seller.id then some p else residualOpt),
    existingAssets := x.existingAssets ++ soldLots.map (fun stock => ⟨m.acquirer, stock.exposure, stock.value⟩)}
  let plan ← match purchase with
    | .undeterminedLeg _ => assessMerger remaining m
    | _ => captureLeg (assessMerger remaining m)
  return .stockPurchaseWithFormation purchase plan

/-- Carry the retained property-issue blocks into the final founder register.
Creditor shares do not form part of these blocks. The ordinary founder
assessor then verifies each chronological source block and recovers its actual
issuance and tax basis before the later payment. -/
private def courtFounderClosing (x : Exchange) : Except FormationReview Exchange := do
  let allIssues := x.parties.flatMap (·.issuedClasses)
  let classes := (allIssues.map (·.stockClass)).eraseDups
  let reversed ← x.founderTransfers.mapM fun t => do
    let cls ← transferredClass classes t
    if t.payer == t.recipient || t.shares == 0 || !classes.contains cls ||
        !x.parties.any (·.id == t.payer) || !x.parties.any (·.id == t.recipient) then
      throw (review .invalid "courtFounderParticipants" "§351(e)(2), Reg. §1.351-1(b)"
        "identify the retained property-issue class and distinct parties to the subsequent founder transfer")
    return ({t with payer := t.recipient, recipient := t.payer},cls)
  let people ← x.parties.mapM fun p => do
    if !(p.issuedClasses.map (·.stockClass)).Nodup ||
        (p.issuedClasses.map (·.value)).sum != p.stockValue ||
        p.issuedClasses.any (fun c => c.shares == 0 || c.value == 0) then
      throw (review .invalid "courtFounderIssues" "§351(e)(2), Reg. §1.351-1(b)"
        "reconcile the property issue by class after creditor payments and before founder transfers")
    let mut final := []
    for cls in classes do
      let initial := (p.issuedClasses.find? (·.stockClass == cls)).elim 0 (·.shares)
      let n ← originalCount initial p.id cls reversed
      if n > 0 then
        let rows := allIssues.filter (·.stockClass == cls)
        let value ← allocate (rows.map (·.value)).sum n (rows.map (·.shares)).sum
        final := final ++ [⟨cls,n,value⟩]
    return {p with issuedClasses := final, stockValue := (final.map (·.value)).sum}
  return {x with parties := people}

private def assessCourt (x : Exchange) (payments : List CourtPayment) : Except FormationReview FormationResult := do
  validateExchangeContext x
  checkTransferorIds x
  if !x.bankruptcyStockForDebt || (!x.reorganizationPlan && x.courtG.isSome) then
    throw (review .invalid "courtPlanContext" "§351(e)(2), §368(a)(3)" "court allocations require a qualifying case and G findings require a reorganization plan")
  let issued := x.parties.flatMap fun p => p.distributedAssets.getD []
  let collateral := payments.flatMap fun r => r.debtorCollateral.getD []
  let occupied := (x.parties.flatMap fun p => p.lots.map (·.id)) ++ issued.map (·.lot) ++
    (x.assetPlan.elim [] fun m => (m.shareholders.flatMap (·.targetProperty)).map (·.lot))
  if !(collateral.map (·.lot)).Nodup || collateral.any (fun a => occupied.contains a.lot) then
    throw (review .invalid "courtCollateralIdentity" "§351(e)(2), §361(c)(3), §1001"
      "identify each debtor-origin collateral parcel separately from assets received by the acquirer or passed to shareholders")
  let assignedProperty := payments.flatMap fun r => r.propertyLots.getD []
  if issued.any (fun a => x.parties.any (fun p => p.lots.any (·.id == a.lot))) ||
      !assignedProperty.Nodup || !payments.all (fun r => (r.propertyLots.getD []).all (fun id =>
      x.parties.any (fun p => p.id == r.debtor && (p.distributedAssets.getD []).any (·.lot == id)))) then
    throw (review .invalid "courtPropertyTrace" "§351(e)(2), §361(b)(3)" "trace each acquirer-origin boot lot to one debtor and creditor")
  let payments ← payments.mapM fun r => do
    let some id := r.proRataLot | return r
    let source : Option (Lot × IssuedClass) := do
      let p ← x.parties.find? (fun p => p.id == r.debtor)
      let l ← p.lots.find? (fun l => l.id == id)
      let c ← p.issuedClasses.find? (fun c => c.stockClass == r.stockClass)
      return (l,c)
    let some (l,c) := source | throw (review .invalid "courtProRataSource" "§351(e)(2), §1011" "identify the debtor's homogeneous source lot and stock issue")
    if !r.assets.isEmpty || l.value == 0 || c.shares == 0 then
      throw (review .invalid "courtProRataTerms" "§351(e)(2), §1011" "use a positive-value source lot and one allocation method")
    let v := (← allocate c.value r.shares c.shares) + r.bootPaid issued
    let b ← allocate l.basis v l.value
    return {r with assets := [⟨id,v,b⟩]}
  let total := (payments.map (·.value issued)).sum
  if x.bankruptcyStockUsed.any (· != total) || !(payments.map (fun r => (r.debtor,r.claimId))).Nodup then
    throw (review .invalid "courtPaymentTotal" "§351(e)(2)" "court payments must match the declared total with distinct claims for each debtor")
  let has355 := x.qualified355ControlTable.isSome || x.distributor355.isSome ||
    x.ordinary355ControlTable.isSome
  let g355 := x.reorganizationPlan && x.assetPlan.isSome && has355
  let founderActivity := !x.founderTransfers.isEmpty
  let founderDistDisjoint := x.founderTransfers.all fun ft =>
    !x.distributions.any (fun d =>
      ft.payer == d.corporateTransferor || ft.recipient == d.corporateTransferor ||
      ft.payer == d.shareholder || ft.recipient == d.shareholder)
  let gFounderActivity := x.reorganizationPlan && x.assetPlan.isSome &&
    founderDistDisjoint && !x.foreignParty && x.international.isNone &&
    x.foreignAssetTransfer.isNone && x.integration == .independent &&
    x.founderTransfers.all fun ft =>
      !payments.any (fun r => r.debtor == ft.payer || r.debtor == ft.recipient ||
        r.creditor == ft.payer || r.creditor == ft.recipient) &&
      x.assetPlan.all (fun m => ft.payer != m.target && ft.recipient != m.target &&
        ft.payer != m.acquirer && ft.recipient != m.acquirer &&
        !m.shareholders.any (fun h => h.owner == ft.payer || h.owner == ft.recipient))
  let gDistribution := x.reorganizationPlan && x.assetPlan.isSome &&
    !x.foreignParty && x.international.isNone && x.foreignAssetTransfer.isNone &&
    x.integration == .independent &&
    x.distributions.all (fun d =>
      !payments.any (fun r => r.debtor == d.corporateTransferor || r.debtor == d.shareholder ||
        r.creditor == d.corporateTransferor || r.creditor == d.shareholder) &&
      x.assetPlan.all (fun m => d.corporateTransferor != m.target && d.shareholder != m.target &&
        d.corporateTransferor != m.acquirer && d.shareholder != m.acquirer &&
        !m.shareholders.any (fun h => h.owner == d.corporateTransferor || h.owner == d.shareholder)))
  if !x.cashUnderwritings.isEmpty || x.relatedAcquisition.isSome ||
      (x.reorganizationPlan && ((!x.distributions.isEmpty && !gDistribution) || (has355 && !g355))) ||
      (x.reorganizationPlan && x.assetPlan.isSome && x.parties.any (fun p =>
        (p.otherBoot > 0 || p.issuerPurchaseRights.isSome) &&
        !payments.any (·.debtor == p.id) && payments.any (·.creditor == p.id))) ||
      (founderActivity && !gFounderActivity && (x.reorganizationPlan || x.assetPlan.isSome || has355 ||
        !founderDistDisjoint || x.foreignParty || x.international.isSome ||
        x.integration != .independent || payments.any (fun r =>
          x.founderTransfers.any (fun t => t.payer == r.creditor || t.recipient == r.creditor)))) then
    throw courtPlanGap
  let table := x.holdings
  if table.isEmpty || !(table.map (fun h => (h.owner,h.stockClass))).Nodup ||
      table.any (fun h => h.shares == 0 || table.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)) then
    throw (review .invalid "courtHoldings" "§351(a),(e)(2)" "supply the integrated final ownership table with consistent shares and voting rights")
  let gOwner := ((x.courtG.bind (·.debtor)).orElse (fun _ => x.assetPlan.map (·.target))).orElse fun _ =>
    match x.parties with | [p] => some p.id | _ => none
  for r in payments do
    let some p := x.parties.find? (fun p => p.id == r.debtor)
      | throw (review .invalid "courtDebtor" "§351(e)(2)" "the debtor must own the contributed property")
    let onlyWarrants := r.shares == 0 && r.warrantValue > 0 && r.assets.isEmpty && r.bootPaid issued == 0
    if r.creditor == r.debtor || (!onlyWarrants && (r.shares == 0 || r.assets.isEmpty)) || !(r.assets.map (·.lot)).Nodup ||
        r.assets.any (fun s => s.value == 0 || !p.lots.any (fun l => l.id == s.lot)) then
      throw (review .invalid "courtAssetTrace" "§351(e)(2)" "trace each positive payment to assets of its debtor and to a distinct creditor")
    if r.commonWarrantAssets.any (fun ws => ws.isEmpty || !(ws.map (·.lot)).Nodup ||
        ws.any (fun a => a.value == 0 || !p.lots.any (·.id == a.lot))) then
      throw (review .invalid "courtWarrantSource" "§351(e)(2), §361" "trace the price of the common warrants to positive portions of the debtor’s contributed assets")
    if let some notes := r.noteAssetSources then
      let property := r.property issued
      let sources := (notes.map Prod.snd).eraseDups
      let sourceValue := fun sourceId =>
        (property.filterMap fun note =>
          if notes.contains (note.lot,sourceId) then some note.value else none).sum
      if notes.isEmpty || !(notes.map Prod.fst).Nodup || notes.length != property.length ||
          property.any (fun note => note.value == 0 || note.basis != note.value ||
            !notes.any (·.1 == note.lot)) ||
          sources.any (fun sourceId => !r.assets.any (fun slice =>
            slice.lot == sourceId && sourceValue sourceId ≤ slice.value && p.lots.any (fun l =>
              l.id == sourceId && l.value == slice.value && l.basis == slice.basis))) ||
          payments.any (fun other => other.debtor == r.debtor && other.claimId != r.claimId &&
            other.assets.any (fun s => sources.contains s.lot)) then
        throw (review .invalid "courtNoteSource" "§351(e)(2), §1001"
          "reconcile at-par creditor boot notes to identified whole parcels and their corresponding creditor payment")
    if let some security := r.replacementSecurity then
      let validDeemedStockRecap : Bool := match security.deemedStockRecapitalization with
        | none => true
        | some rec =>
          let shortfall := x.reorganizationPlan && !gOwner.any (· != r.debtor) &&
            r.claimPayment < security.surrenderedFairValue
          if !shortfall then false
          else if !rec.noDeemedTransferToOtherParty then
            rec.reference.any (fun s => !s.trimAscii.toString.isEmpty) &&
            rec.priorEligibleBlocks.all (·.isEmpty) &&
            rec.receivedStockEconomicallyEligible != some false
          else
            let priorBlocks := rec.priorEligibleBlocks.getD []
            let receivedEligible := rec.receivedStockEconomicallyEligible.getD true
            let anotherPayment := payments.any fun other => other.creditor == r.creditor &&
              (other.debtor != r.debtor || other.claimId != r.claimId)
            let creditorHasPlanShares :=
              x.assetPlan.any (fun m => m.shareholders.any (·.owner == r.creditor)) ||
              x.distributions.any (·.shareholder == r.creditor) ||
              x.founderTransfers.any (fun t => t.payer == r.creditor || t.recipient == r.creditor)
            let classes := (priorBlocks.map (·.stockClass) ++
              (if receivedEligible then [r.stockClass] else [])).eraseDups
            !(priorBlocks.isEmpty && !receivedEligible) &&
            (!receivedEligible || (r.shares > 0 && r.value issued > 0)) &&
            (priorBlocks.map (·.block)).Nodup &&
            priorBlocks.all (fun b => b.shares > 0 && b.value > 0) &&
            (receivedEligible || !priorBlocks.any (·.stockClass == r.stockClass)) &&
            priorBlocks.all (fun b1 => priorBlocks.all fun b2 =>
              b1.stockClass != b2.stockClass || b1.value * b2.shares == b2.value * b1.shares) &&
            priorBlocks.all (fun b =>
              b.stockClass != r.stockClass || b.value * r.shares == b.shares * r.value issued) &&
            priorBlocks.all (fun b =>
              table.any fun h => h.owner == r.creditor && h.stockClass == b.stockClass && b.shares ≤ h.shares) &&
            (anotherPayment || creditorHasPlanShares || classes.all fun cls =>
              table.any fun h => h.owner == r.creditor && h.stockClass == cls &&
                h.shares == (if cls == r.stockClass then r.shares else 0) +
                  (priorBlocks.filterMap fun b => if b.stockClass == cls then some b.shares else none).sum)
      if !validDeemedStockRecap || security.oldStatedPrincipal == 0 || security.newStatedPrincipal == 0 ||
          security.surrenderedFairValue == 0 || !r.claim.any (·.security) || !r.noteAssetSources.any (fun rows => rows.any (·.1 == security.lot)) ||
          !(r.property issued).any (fun note => note.lot == security.lot && note.value == security.newStatedPrincipal) then
        throw (review .invalid "courtReplacementSecurity" "§§354(a), 356(d), 358"
          "identify the old security principal and fair value and match the at-par replacement note to its creditor")
      -- For an above-value receipt, §§1001 and 356 use the actual payment
      -- once its entirety is traced to the exchange.
      let untracedSurplus := security.surrenderedFairValue < r.claimPayment &&
        !security.exclusiveExchangeReference.any (fun ref => !ref.trimAscii.isEmpty)
      if x.reorganizationPlan && untracedSurplus then
        throw {courtPlanGap with message :=
          "trace the value received above the surrendered security's fair value to the exchange rather than a separate payment or benefit"}
    if r.claim.any (fun c => c.otherExcluded.any (fun n => n > c.adjustedIssuePrice-r.claimPayment || c.title11Discharge && n != 0)) then
      throw (review .invalid "courtDischargeExclusion" "§108(a),(d)(2)" "alternative exclusions cannot exceed discharge or duplicate the title 11 exclusion")
    if onlyWarrants then continue
    let some cls := p.issuedClasses.find? (fun c => c.stockClass == r.stockClass)
      | throw (review .missing "courtIssuedClass" "§351(e)(2)" "identify the issued share class from which the debtor paid the creditor")
    if cls.value*r.shares != cls.shares*(r.value issued) then
      throw (review .invalid "courtShareValue" "§351(e)(2)" "property allocations must equal the value of the delivered shares")
  let assigned := x.courtRetainedConsideration.getD []
  if !assigned.Nodup || assigned.any (fun id => !payments.any (fun r => r.debtor == id)) then
    throw (review .invalid "courtConsiderationOwner" "§351(b),(e)(2)" "identify each debtor with a documented residual allocation once")
  let allClasses := x.parties.flatMap (·.issuedClasses)
  if allClasses.any (fun c => allClasses.any (fun k => k.stockClass == c.stockClass && k.shares*c.value != c.shares*k.value)) then
    throw (review .invalid "courtClassPrice" "§351(e)(2)" "shares of the same class must have the same issue-date unit value")
  let deliveryTrace := x.courtG.bind (·.retainedNoteDistributions)
  let gNoteIssue := review .missing "courtRetainedNoteDelivery" "§§354(b)(1), 361(b),(c)"
    "trace the purchaser note to the creditor or shareholder that received it in the court plan, or establish its retention outside the plan"
  let mut pendingRetainedNote := false
  let mut retained := []
  let mut incoming := []
  for p in x.parties do
    let pp := payments.filter (fun r => r.debtor == p.id)
    if pp.isEmpty then
      retained := retained ++ [p]
      continue
    if !(p.issuedClasses.map (·.stockClass)).Nodup || (p.issuedClasses.map (·.value)).sum != p.stockValue ||
        p.issuedClasses.any (fun c => c.shares == 0 || c.value == 0) then
      throw (review .invalid "courtIssueBlocks" "§351(e)(2)" "initial share blocks must reconcile to the debtor's property consideration")
    let distributedCash := (pp.map CourtPayment.cashPaid).sum
    if distributedCash > p.cash then
      throw (review .invalid "courtCashTrace" "§351(e)(2), §361(b)" "creditors received more plan cash than the acquirer paid this debtor")
    let delivered := pp.flatMap (·.property issued)
    let propertyValue := (delivered.map (·.value)).sum
    let warrants := (pp.map CourtPayment.warrantValue).sum
    let issuedWarrants := p.issuerPurchaseRights.elim 0 (·.warrants)
    if warrants > issuedWarrants then
      throw (review .invalid "courtWarrantValue" "§351(e)(2), Reg. §1.356-3(b)"
        "the warrants assigned to creditors exceed the issuer warrants this debtor received")
    let possibleG := x.reorganizationPlan && gOwner.all (· == p.id)
    let gWarrants := if possibleG then warrants else 0
    let remainingRights := p.issuerPurchaseRights.map fun i => {i with warrants := i.warrants-gWarrants}
    let remainingBoot := p.otherBoot - propertyValue - gWarrants
    let equityWarrants := if possibleG && x.assetPlan.any (fun m => m.target == p.id && m.shareholders.any (·.acquirerWarrants.isSome))
      then remainingRights.elim 0 (·.warrants) else 0
    let remainingAssets := p.distributedAssets.map fun rows => rows.filter (!assignedProperty.contains ·.lot)
    let noteTrace := if possibleG then deliveryTrace else none
    let extra := p.cash - distributedCash + remainingBoot + p.nonqualifiedPreferred + p.debt + p.deductibleDebt
    -- A note that accounts for the whole residual price traces it to
    -- retained property. Reconcile the financed lots after materializing
    -- both the explicit and the proportional creditor slices below.
    let tracedRetainedNote := p.purchaseNote.any (·.principal == extra)
    let cleanGExpenses := p.expenseSchedule.all fun s =>
      p.deductibleDebt > 0 && !s.avoidanceDetermination &&
      s.obligations.all (fun o => o.sellerPrice == .closing && o.expresslyAssumed &&
        o.previouslyDeducted == 0 && o.price == o.expense && !o.conditional)
    let gAssumedDebt := !x.foreignParty && x.international.isNone &&
      (!p.avoidance || (p.expenseSchedule.isNone && (p.lots.length == 1 || p.debt + p.deductibleDebt == 0))) &&
      p.debtAllocation.isEmpty && cleanGExpenses
    let equityPrice := x.assetPlan.any (fun m => m.target == p.id &&
      (p.nonqualifiedPreferred == 0 || (x.parties.length == 1 && !has355 && x.cashUnderwritings.isEmpty && x.bindingOldShareSale.isNone)) &&
      (m.shareholders.map (fun h => h.nonqualifiedPreferred.getD 0)).sum == p.nonqualifiedPreferred &&
      (p.debt + p.deductibleDebt == 0 || gAssumedDebt) &&
      (m.shareholders.map (·.cash)).sum == p.cash-distributedCash &&
      (m.shareholders.flatMap (·.acquirerLots)).length ==
        (remainingAssets.getD []).length + (noteTrace.getD []).length)
    -- In an ordinary exchange the warrant-funded portions stay with the
    -- debtor's §351 analysis, even though the warrants then pay a creditor.
    if extra > warrants-gWarrants && !assigned.contains p.id && !equityPrice && !tracedRetainedNote then
      throw courtPlanGap
    if !p.debtAllocation.isEmpty then
      let ids := p.debtAllocation.map Prod.fst
      if !ids.Nodup || ids.length != p.lots.length || !p.lots.all (fun l => ids.contains l.id) ||
          (p.debtAllocation.map Prod.snd).sum != p.debt then
        throw (review .invalid "courtDebtAllocation" "§351(e)(2), §357" "initial assumed liability allocations must reconcile to the debtor's lots")
    let used := (pp.map (·.value issued)).sum
    let stockCuts := pp.flatMap (·.assets)
    let warrantCuts := pp.flatMap fun r => r.commonWarrantAssets.getD []
    let allCuts := stockCuts ++ warrantCuts
    let cuts := if possibleG then allCuts else stockCuts
    let mut lots := []
    for l in p.lots do
      let parts := cuts.filter (fun s => s.lot == l.id)
      let v := (parts.map (·.value)).sum
      let b := (parts.map (·.basis)).sum
      let traced := allCuts.filter (fun s => s.lot == l.id)
      let tracedValue := (traced.map (·.value)).sum
      let tracedBasis := (traced.map (·.basis)).sum
      if !calendarDate l.acquired || l.acquired > x.date || tracedValue > l.value || tracedBasis > l.basis ||
          (!traced.isEmpty && tracedValue == l.value && tracedBasis != l.basis) ||
          (l.exposure == .money && (l.basis != l.value || traced.any (fun s => s.basis != s.value))) then
        throw (review .invalid "courtSliceBasis" "§351(e)(2), §1011" "dated property slices must conserve value and adjusted basis and money must have face basis")
      if !parts.isEmpty then incoming := ⟨p.id,l.exposure,v⟩ :: incoming
      if parts.isEmpty || v < l.value then lots := lots ++ [{l with value := l.value-v, basis := l.basis-b}]
    let mut classes := []
    for c in p.issuedClasses do
      let sent := pp.filter (fun r => r.stockClass == c.stockClass)
      let shares := (sent.map (·.shares)).sum
      if shares > c.shares then throw (review .invalid "courtIssueQuantity" "§351(e)(2)" "the debtor paid more shares than it received in this class")
      if shares < c.shares then classes := classes ++ [{c with shares := c.shares-shares, value := c.value-(sent.map (·.value issued)).sum}]
    if (p.lots.map (·.value)).sum != p.stockValue + extra + distributedCash + propertyValue + gWarrants + equityWarrants then
      throw (review .invalid "courtAssetPrice" "§351(e)(2)" "the initial property exchange must reconcile before separating creditor shares")
    if p.debtAllocation.any (fun (id,n) => n > 0 && !lots.any (fun l => l.id == id)) ||
        ((extra + equityWarrants) > 0 && lots.isEmpty) then
      throw (review .invalid "courtDebtTrace" "§351(e)(2), §357" "consideration assigned to retained assets needs an actual retained source")
    let debt := p.debtAllocation.filter (fun (id,_) => lots.any (fun l => l.id == id))
    let noteRows := p.purchaseNote.elim [] (·.lots)
    if noteRows.any (fun f => f.hasEconomicNoteTerms && !lots.any (·.id == f.lot)) then
      throw (review .invalid "courtFinancedCreditorSource" "§351(e)(2), §453"
        "the retained purchase-note ledger assigns amounts to property fully used for a creditor payment. Identify any acquirer note delivered to the creditor as separate boot")
    let retainedNote := p.purchaseNote.bind (·.keepLots (lots.map (·.id)))
    if let some note := retainedNote then
      if stockCuts.any (fun cut => note.lots.any (fun f =>
          f.lot == cut.lot && f.hasEconomicNoteTerms)) then
        validatePurchaseNote note x.date (remainingBoot - (if equityWarrants > 0 then 0 else remainingRights.elim 0 (·.value)))
          (p.debt+p.deductibleDebt) (lots.map fun l => (l.id,l.value,l.basis))
    for e in p.earnouts.getD [] do
      if stockCuts.any (·.lot == e.lot) then
        let invalidEarnoutSource := review .invalid "courtEarnoutCreditorSource" "§351(e)(2), §453"
          "match the retained earnout to an actual parcel slice after deducting the creditor's documented value and basis"
        let some lot := lots.find? (fun l => l.id == e.lot && e.valuedRightAmount + e.qualifyingDebt ≤ l.value)
          | throw invalidEarnoutSource
        validateEarnout e (x.date/10000) lot.value lot.basis (requireCollectionRecords := false)
    let mut remainingAssets := remainingAssets
    let mut retainedNote := retainedNote
    if let some trace := noteTrace then
      let invalidRetainedNote := review .invalid "courtRetainedNoteDistribution" "§§354, 356, 361(b),(c), 453B"
        "match each unencumbered at-par acquirer note and its retained source to one documented shareholder delivery"
      let some plan := x.assetPlan | throw invalidRetainedNote
      let some note := retainedNote | throw invalidRetainedNote
      let financed := note.lots.filter (·.hasEconomicNoteTerms)
      let ids := trace.map Prod.snd
      let assigned := plan.shareholders.flatMap (·.acquirerLots)
      if trace.isEmpty || plan.target != p.id || trace.length != financed.length ||
          !(trace.map Prod.fst).Nodup || !ids.Nodup || note.principal > remainingBoot ||
          ids.any (fun id => !assigned.contains id || issued.any (·.lot == id)) ||
          financed.any (fun f => f.principal == 0 || !trace.any (·.1 == f.lot) ||
            f.qualifyingDebt+f.otherDebt+f.sellingCosts+f.recapture != 0 ||
            f.relatedBuyer.isSome || f.receipts.any (fun r => r.date == x.date)) then throw invalidRetainedNote
      let rows := trace.filterMap fun (source,id) =>
        (financed.find? (·.lot == source)).map fun f => (⟨id,f.principal,f.principal⟩ : DistributedAsset)
      remainingAssets := some ((remainingAssets.getD []) ++ rows)
      retainedNote := none
    else if possibleG && retainedNote.isSome then
      pendingRetainedNote := true
    if !lots.isEmpty || p.services + p.nonsecurityClaim + p.accruedInterest > 0 || p.issuerDebtFacts.isSome then
      retained := retained ++ [{p with
        lots, purchaseNote := retainedNote,
        expenseSchedule := p.expenseSchedule.map (·.keepLots (lots.map (·.id))),
        otherBoot := remainingBoot, issuerPurchaseRights := remainingRights, distributedAssets := remainingAssets,
        bootBasisToCorporation := p.bootBasisToCorporation.map (· - (delivered.map (·.basis)).sum)
        cash := p.cash-distributedCash, stockValue := p.stockValue-used, issuedClasses := classes, debtAllocation := debt}]
  -- A creditor can receive the same class from multiple debtors and also retain
  -- its own original issue. Reconcile these blocks together against the final table.
  let deliveries := payments.filterMap fun r =>
    if r.shares > 0 then some (r.creditor,r.stockClass,r.shares) else none
  let equityShares := x.assetPlan.elim [] fun m =>
    m.shareholders.filterMap fun h => if h.sharesReceived > 0 then some (h.owner,m.stockClass,h.sharesReceived) else none
  let distributedBy := fun owner cls => ((x.distributions.filter fun d =>
    d.corporateTransferor == owner && d.stockClass == cls).map (·.shares)).sum
  for d in x.distributions do
    let shares := (retained.filter (·.id == d.corporateTransferor)).flatMap fun p =>
      (p.issuedClasses.filter (·.stockClass == d.stockClass)).map (·.shares)
    if d.shares == 0 || d.corporateTransferor == d.shareholder ||
        distributedBy d.corporateTransferor d.stockClass > shares.sum then
      throw (review .invalid "courtRetainedDistribution" "§351(c)(1), (e)(2)"
        "trace shareholder distributions to shares remaining in the donor issue after creditor payments")
  let retainedHeld := retained.flatMap fun p =>
    if x.assetPlan.any (·.target == p.id) then [] else p.issuedClasses.filterMap fun c =>
      let n := c.shares - distributedBy p.id c.stockClass
      if n == 0 then none else some (p.id,c.stockClass,n)
  let shareholderDeliveries := x.distributions.map fun d => (d.shareholder,d.stockClass,d.shares)
  -- An adjudicated §355 register can include restored shares no longer
  -- physically held by the distributor. Creditor deliveries remain physical.
  let adjudicatedRegisters := x.qualified355ControlTable.isSome && x.distributions.isEmpty
  let owned := deliveries ++ equityShares ++ (if adjudicatedRegisters then [] else retainedHeld) ++ shareholderDeliveries
  let ownershipAtPayment ← if founderActivity && !gFounderActivity then founderIssueHoldings {x with parties := retained}
    else pure table
  for (owner,cls,_) in owned do
    let count := (owned.filterMap fun (o,c,n) => if o == owner && c == cls then some n else none).sum
    if !ownershipAtPayment.any (fun h => h.owner == owner && h.stockClass == cls && count <= h.shares) then
      throw (review .invalid "courtFinalOwner" "§351(a),(e)(2)" "final holdings must cover distinct creditor deliveries, shareholder distributions and retained shares by owner and class")
  if (x.courtG.bind (·.debtor)).any (fun id => !payments.any (fun r => r.debtor == id)) then
    throw (review .invalid "courtGDebtor" "§368(a)(1)(G)" "the identified G debtor must be a transferor making plan payments")
  let remainingGDebtor := retained.find? (fun p => some p.id == gOwner)
  let hasRemainder := remainingGDebtor.isSome
  let gFacts := x.reorganizationPlan && gOwner.isSome && x.courtG.any (fun g =>
    g.corporatePartiesAndContinuity && g.courtApprovedPlan && g.substantiallyAllAssets && g.distributesAllProperties)
  let residual := {x with
    parties := retained, bankruptcyStockForDebt := false, bankruptcyStockUsed := none,
    courtG := none, courtPayments := none, courtRetainedConsideration := none}
  let ordinaryRemainder : Except FormationReview FormationResult := do
    let some special := x.qualified355ControlTable |
      throw unmatchedDistributor
    let some distributor := x.distributor355.orElse (fun () =>
      if x.parties.length == 1 then x.parties.head?.map (·.id) else none) |
      throw distributorIdentity
    if !retained.any (fun p => p.id == distributor && !p.lots.isEmpty && p.stockValue > 0) then
      throw unknownDistributor
    if !adjudicatedRegisters && !x.distributions.any (·.corporateTransferor == distributor) then
      throw (review .missing "court355DistributionTrace" "§351(c)(1)–(2), (e)(2)"
        "identify the distribution of retained shares separately from the creditor deliveries")
    let physicalView ← controlTable {residual with qualified355ControlTable := none}
    let ordinary := x.ordinary355ControlTable.getD physicalView
    let sharesIn := fun (rows : List Holding) cls =>
      ((rows.filter (·.stockClass == cls)).map (·.shares)).sum
    let validAgainst := fun (rows base : List Holding) =>
      !rows.isEmpty && (rows.map (fun h => (h.owner,h.stockClass))).Nodup &&
        rows.all (fun h => h.shares > 0 && base.any
          (fun k => k.stockClass == h.stockClass && k.votesPerShare == h.votesPerShare))
    let fixed := deliveries ++ retained.flatMap (fun p => p.issuedClasses.map
      (fun c => (p.id,c.stockClass,c.shares)))
    let completeIssue := fun (p : Transferor) =>
      (p.issuedClasses.map (·.value)).sum == p.stockValue &&
        p.closingServiceIncome + p.nonqualifiedPreferred + p.nonsecurityClaim + p.accruedInterest == 0 &&
        p.issuerDebtFacts.isNone && p.preferredIssues.isEmpty && p.issuerPurchaseRights.isNone &&
        p.restrictedServiceAwards.isNone && p.zeroStockExchanges.isEmpty
    let knownIssue := fun owner =>
      (retained.filter (·.id == owner)).all completeIssue
    let preservesFixed := fun (view : List Holding) =>
      fixed.all fun (owner,cls,_) =>
        let count := (fixed.filterMap fun (o,c,n) => if o == owner && c == cls then some n else none).sum
        view.any (fun h => h.owner == owner && h.stockClass == cls && count <= h.shares)
    let restoresOnlyIssued := fun (h : Holding) =>
      let actual := ((physicalView.filter (fun k =>
        k.owner == h.owner && k.stockClass == h.stockClass)).map (·.shares)).sum
      let received := (retained.flatMap fun p =>
        if p.id != h.owner then [] else
          (p.issuedClasses.filter (·.stockClass == h.stockClass)).map (·.shares)).sum
      !knownIssue h.owner || h.shares <= actual + received
    if adjudicatedRegisters then
      if x.ordinary355ControlTable.isSome && (!validAgainst ordinary physicalView ||
          physicalView.any (fun h => sharesIn ordinary h.stockClass != sharesIn physicalView h.stockClass) ||
          !preservesFixed ordinary || !ordinary.all restoresOnlyIssued) then
        throw invalidOrdinaryTable
    else if ordinary.length != physicalView.length || !physicalView.all (fun h => ordinary.contains h) then
      throw invalidOrdinaryTable
    -- The ordinary view already restores the distributed issue. Disregarding
    -- later activity cannot transfer unrelated outstanding shares to an owner.
    let supportedSpecialHolding := fun (h : Holding) =>
      let ordinaryHeld := ((ordinary.filter (fun k =>
        k.owner == h.owner && k.stockClass == h.stockClass)).map (·.shares)).sum
      let fitsOrdinary := if adjudicatedRegisters && x.ordinary355ControlTable.isNone then
        restoresOnlyIssued h else h.shares <= ordinaryHeld
      fitsOrdinary && sharesIn special h.stockClass <= sharesIn ordinary h.stockClass
    if !validAgainst special ordinary || !preservesFixed special || !special.all supportedSpecialHolding then
      throw (review .invalid "court355ControlView" "§351(c)(2), (e)(2)"
        "the special table must preserve voting rights and fixed share blocks without restoring unrelated shares")
    let adjusted := {residual with
      distributions := []
      distributor355 := some distributor
      ordinary355ControlTable := some ordinary}
    if !adjudicatedRegisters || x.ordinary355ControlTable.isSome || retained.length == 1 then
      return ← formProportionate adjusted incoming (reviewCourtLosses := true)
    -- A missing owner-by-owner ordinary table still fixes the class totals.
    -- Every ordinary table contains the shares evidenced in the special view.
    -- Restoring shareholder deliveries cannot add more than the retained issue.
    let owners := contributingOwners retained
    let inGroup := fun (h : Holding) => owners.contains h.owner
    let classes := (ordinary.map (·.stockClass)).eraseDups
    let completeGroupIssues := (retained.filter (fun p => owners.contains p.id)).all completeIssue
    let extrema := fun upper => classes.flatMap fun cls =>
      let votes := (ordinary.find? (·.stockClass == cls)).elim 0 (·.votesPerShare)
      let total := sharesIn ordinary cls
      let member := sharesIn (special.filter inGroup) cls
      let outside := sharesIn (special.filter (fun h => !inGroup h)) cls
      let issued := (retained.flatMap fun p => if owners.contains p.id then
        (p.issuedClasses.filter (·.stockClass == cls)).map (·.shares) else []).sum
      let actual := sharesIn (ordinary.filter inGroup) cls
      let group := if !upper then member
        else if completeGroupIssues then min (total-outside) (actual+issued)
        else total-outside
      ([⟨0,cls,group,votes⟩,⟨1,cls,total-group,votes⟩] : List Holding)
    let assess := fun decision =>
      formProportionate adjusted incoming (ordinary355Decision := some (distributor,decision)) (reviewCourtLosses := true)
    if controls [0] (extrema false) then return ← assess true
    if !controls [0] (extrema true) then return ← assess false
    let low ← captureLeg (assess false)
    let high ← captureLeg (assess true)
    if low == high then return low
    let selectCompleted := fun (keep : Nat → Bool) (r : FormationResult) =>
      let keepQ := fun (q : Settlement) => keep q.owner
      let keepT := fun (q : TaxableSettlement) => keep q.owner
      match r with
      | .qualified qs => some (FormationResult.qualified (qs.filter keepQ))
      | .taxable _ ts => some (.taxable "§1001: taxable exchange" (ts.filter keepT))
      | .mixed qs ts =>
        let qs := qs.filter keepQ
        let ts := ts.filter keepT
        if ts.isEmpty then some (.qualified qs)
        else if qs.isEmpty then some (.taxable "§1001: taxable exchange" ts)
        else some (.mixed qs ts)
      | _ => none
    let isolate := fun keep r => match r with
      | .qualifiedGainPending pending completed => do
        let selected ← selectCompleted keep completed
        let pending := pending.filter (fun p => keep p.owner)
        return if pending.isEmpty then selected else .qualifiedGainPending pending selected
      | _ => selectCompleted keep r
    let forDistributor := fun owner => owner == distributor
    let forOthers := fun owner => owner != distributor
    let conditional := fun r => match r with
      | .undeterminedLeg _ => some r
      | _ => isolate forOthers r
    let knownLow := isolate forDistributor low
    let knownHigh := isolate forDistributor high
    let determined := if knownLow == knownHigh then knownLow else none
    return .pendingOrdinary355Control distributor
      ((retained.filter (fun p => forOthers p.id)).map (·.id)) ordinaryControlView
      (determined.getD (.undeterminedLeg ordinaryControlView))
      (conditional low) (conditional high)
  let equity ← x.assetPlan.mapM fun m => do
    if pendingRetainedNote then return .undeterminedLeg gNoteIssue
    let invalidEquity := review .invalid "courtEquityTrace" "§354(b), §368(a)(1)(G)"
      "identify the same G debtor, its creditor payments and the distinct property and shares delivered to old shareholders"
    if !x.reorganizationPlan || some m.target != gOwner || !payments.any (·.debtor == m.target) ||
        equityShares.isEmpty || payments.any (·.creditor == m.acquirer) ||
        m.shareholders.any (fun h => h.targetProperty.any (fun a =>
          issued.any (·.lot == a.lot) || x.parties.any (fun p => p.lots.any (·.id == a.lot)))) then
      throw invalidEquity
    let some debtor := remainingGDebtor | throw invalidEquity
    if !gFacts then return .undeterminedLeg courtPlanGap
    if !g355 then return ← captureLeg (assessMerger residual m (some incoming))
    -- Restrict this overlap to an adjudicated distribution by the G transferor
    -- allowing cash and traced tangible/target-property boot, non-excess assumed
    -- debt, and clean deductible liabilities, with all remaining shares exchanged
    -- by old holders. The ordinary view restores those shares once for other participants.
    let some special := x.qualified355ControlTable | throw unmatchedDistributor
    let some distributor := x.distributor355.orElse (fun () =>
      if retained.length == 1 then some m.target else none) | throw distributorIdentity
    let disjointGCompanion355 := !x.foreignParty && x.international.isNone &&
      x.foreignAssetTransfer.isNone && x.integration == .independent &&
      x.founderTransfers.isEmpty && x.distributions.isEmpty &&
      distributor != m.acquirer && !m.shareholders.any (·.owner == distributor) &&
      !payments.any (fun r => r.debtor == distributor || r.creditor == distributor) &&
      retained.any (fun p => p.id == distributor && !p.lots.isEmpty && p.stockValue > 0)
    if distributor != m.target then
      if disjointGCompanion355 then
        return ← captureLeg (assessMerger {residual with distributor355 := some distributor} m (some incoming) (extraFixed355 := deliveries))
      else throw courtPlanGap
    if x.foreignParty || x.international.isSome ||
        (debtor.debt > (debtor.lots.map (·.basis)).sum && debtor.lots.length > 1) ||
        (debtor.avoidance && ((debtor.lots.length > 1 && debtor.debt + debtor.deductibleDebt > 0) || debtor.expenseSchedule.isSome)) ||
        !debtor.debtAllocation.isEmpty ||
        debtor.issuerPurchaseRights.any (·.stockRights > 0) ||
        !(debtor.earnouts.getD []).isEmpty then
      throw courtPlanGap
    let shareholderRows := m.shareholders.filterMap fun h => if h.sharesReceived > 0 then
      some (⟨m.target,h.owner,m.stockClass,h.sharesReceived,none⟩ : ShareDistribution) else none
    let ordinary ← controlTable {residual with distributions := residual.distributions ++ shareholderRows, qualified355ControlTable := none}
    if x.ordinary355ControlTable.any (fun supplied => supplied.length != ordinary.length ||
        !ordinary.all (fun h => supplied.contains h)) then throw invalidOrdinaryTable
    let fixed := deliveries ++ retained.flatMap (fun p => p.issuedClasses.map
      (fun c => (p.id,c.stockClass,c.shares)))
    if special.isEmpty || !(special.map (fun h => (h.owner,h.stockClass))).Nodup ||
        !controls [m.target] special ||
        special.any (fun h => h.shares == 0 || !ordinary.any (fun k =>
          h.owner == k.owner && h.stockClass == k.stockClass &&
          h.votesPerShare == k.votesPerShare && h.shares <= k.shares)) ||
        fixed.any (fun (owner,cls,_) =>
          let count := (fixed.filterMap fun (o,c,n) => if o == owner && c == cls then some n else none).sum
          !special.any (fun h => h.owner == owner && h.stockClass == cls && count <= h.shares)) then
      throw (review .invalid "courtG355Control" "§355(a)(1), §368(c)"
        "reconcile the G distributor's control and preserve the separately issued creditor and retained stock")
    -- Type G takes priority for the target's exchange. The personal §351(c)(2)
    -- view does not apply to the companion's own transfer.
    captureLeg (assessMerger {residual with
      qualified355ControlTable := none
      ordinary355ControlTable := none
      distributor355 := none} m (some incoming) (testCourtControlGroup := true) (gDivisive355 := true))
  let typeG := if !x.reorganizationPlan then some false else if let some result := equity then
    match result with | .directReorganization .. => some true | _ => none
    else if gFacts && !hasRemainder && payments.any (fun r => some r.debtor == gOwner && r.claim.any (·.security))
    then some true else none
  let traced := payments.filterMap fun r => (x.parties.find? (·.id == r.debtor)).map fun p => (p,r)
  let posts ← traced.mapM fun (p,r) => do
    let post := courtPost p r (if gOwner.any (· != r.debtor) then some false else typeG)
    -- Deemed shares under Reg. §1.358-2(a)(2)(iii)(A) affect §358 basis.
    -- They do not add received consideration to §§1001 and 356.
    if let some n := r.replacementSecurity.filter (fun n =>
        post.typeG != some false && r.claimPayment < n.surrenderedFairValue) then
      -- A creditor with other payments needs the complete exchange perimeter
      -- before comparing the fair values required by (a)(2)(iii)(A).
      let anotherPayment := payments.any fun other => other.creditor == r.creditor &&
        (other.debtor != r.debtor || other.claimId != r.claimId)
      -- Paragraph (a)(2)(viii) can exclude an overlapping §351 exchange
      -- when the creditor transfers other property or has a covered
      -- election or assumption of liabilities.
      let creditorTransfersAssets := x.parties.any (·.id == r.creditor)
      let initialDeemedStockBasis ←
        if post.typeG != some true ||
            anotherPayment || creditorTransfersAssets then pure none else do
          let some claim := r.claim | pure none
          let some gain := post.creditorRecognized.map Int.toNat | pure none
          let qualifying := min n.oldStatedPrincipal n.newStatedPrincipal
          let delivered := r.creditorBoot (p.distributedAssets.getD []) - qualifying
          let adjustedBasis := claim.holderBasis + gain - delivered
          let shortfall := n.surrenderedFairValue - r.claimPayment
          let weight := post.stockValue + post.commonWarrantValue + shortfall + qualifying
          let stock ← allocate adjustedBasis post.stockValue weight
          let warrant ← if post.commonWarrantValue == 0 then pure none else some <$> allocate adjustedBasis post.commonWarrantValue weight
          let deemed ← allocate adjustedBasis shortfall weight
          let security ← allocate adjustedBasis qualifying weight
          pure (some (⟨stock,shortfall,deemed,security + (n.newStatedPrincipal - qualifying),warrant⟩ :
            CourtDeemedStockInitialBasis))
      let creditorHasPlanShares :=
        x.assetPlan.any (fun m => m.shareholders.any (·.owner == r.creditor)) ||
        x.distributions.any (·.shareholder == r.creditor) ||
        x.founderTransfers.any (fun t => t.payer == r.creditor || t.recipient == r.creditor)
      let finalDeemedStockBasis : Option CourtDeemedStockFinalBasis ←
        match initialDeemedStockBasis, n.deemedStockRecapitalization with
        | some initial, some rec =>
          if creditorHasPlanShares then pure none
          else if !rec.noDeemedTransferToOtherParty then
            pure (some ⟨true, initial.deemedStockValue, initial.deemedStockBasis, 0,
              initial.actualStockBasis, initial.replacementSecurityBasis, [], initial.actualStockBasis,
              initial.initialWarrantBasis⟩)
          else
            let priorBlocks := rec.priorEligibleBlocks.getD []
            let receivedEligible := rec.receivedStockEconomicallyEligible.getD true
            let receivedWeight := if receivedEligible then post.stockValue else 0
            let totalEligible := receivedWeight + (priorBlocks.map (·.value)).sum
            let recapToReceived ← allocate initial.deemedStockBasis receivedWeight totalEligible
            let priorPostings ← priorBlocks.mapM fun b => do
              let added ← allocate initial.deemedStockBasis b.value totalEligible
              return (⟨b.block, b.stockClass, b.shares, b.value, b.basis, added, b.basis + added⟩ :
                CourtDeemedStockBlockPosting)
            let finalReceived := initial.actualStockBasis + recapToReceived
            let totalStock := finalReceived + (priorPostings.map (·.finalBasis)).sum
            pure (some ⟨false, 0, 0, recapToReceived, finalReceived,
              initial.replacementSecurityBasis, priorPostings, totalStock,
              initial.initialWarrantBasis⟩)
        | _, _ => pure none
      if let some fin := finalDeemedStockBasis then
        return {post with
          creditorStockBasis := some fin.finalReceivedStockBasis
          creditorWarrantBasis := if post.commonWarrantValue == 0 then some 0 else fin.finalWarrantBasis
          creditorBasisDenominator := 1
          replacementSecurity := post.replacementSecurity.map fun s => {s with basis := some fin.finalReplacementSecurityBasis}
          initialDeemedStockBasis
          finalDeemedStockBasis := some fin
          creditorBasisReview := none}
      let replacement := post.replacementSecurity.map fun n =>
        {n with basis := n.amountTreatedAsBoot.filter (· == n.newStatedPrincipal)}
      return {post with
        creditorStockBasis := none
        creditorWarrantBasis := if post.commonWarrantValue == 0 then some 0 else none
        creditorBasisDenominator := 1
        replacementSecurity := replacement
        initialDeemedStockBasis
        creditorBasisReview := some {courtPlanGap with
          message := "reconcile all surrendered instruments and consideration for this creditor, identify economically eligible previously owned issuing-corporation classes and their values, and trace any transfer and recapitalization under Reg. §1.358-2(a)(2)(iii)(A), to determine final stock and security bases if §§354 and 356 apply"}}
    let stockBasis ← post.creditorStockBasis.mapM fun b => allocate b 1 post.creditorBasisDenominator
    let warrantBasis ← post.creditorWarrantBasis.mapM fun b => allocate b 1 post.creditorBasisDenominator
    let replacement ← post.replacementSecurity.mapM fun n => do
      let basis ← n.basis.mapM fun b => allocate b 1 post.creditorBasisDenominator
      return {n with basis}
    return {post with
      creditorStockBasis := stockBasis, creditorWarrantBasis := warrantBasis,
      creditorBasisDenominator := 1, replacementSecurity := replacement}
  let pendingWarrants := typeG.isNone && payments.any (fun r => r.warrantValue > 0 && gOwner.all (· == r.debtor))
  let remainder ← if let some outcome := equity then pure outcome
    else if pendingRetainedNote then pure (.undeterminedLeg gNoteIssue)
    else if pendingWarrants then pure (.undeterminedLeg courtPlanGap)
    else if has355 then captureLeg ordinaryRemainder
    else if retained.isEmpty then pure (.otherTreatment "§351(e)(2): no remaining property exchange")
    else if typeG.isNone && (gOwner.isNone || hasRemainder) then pure (.undeterminedLeg courtPlanGap)
    else if founderActivity then captureLeg (do
      let closing ← courtFounderClosing residual
      formDisproportionate closing incoming)
    else captureLeg (formProportionate {residual with reorganizationPlan := false} incoming)
  let plan := FormationResult.courtPlan typeG posts remainder
  let years := x.courtTaxYears.getD []
  if years.isEmpty then return plan
  let owners := years.map (·.debtor)
  if !owners.Nodup || !owners.all (fun id => payments.any (·.debtor == id)) then
    throw (review .invalid "courtTaxYearDebtor" "§108(b)(1)"
      "identify each separate-return debtor once and match it to the plan claims")
  let mut annual := []
  let mut pending := []
  for y in years do
    let own := payments.filter (·.debtor == y.debtor)
    let amounts := y.subjectFromOtherExclusions.getD []
    if !(amounts.map Prod.fst).Nodup || !amounts.all (fun (id,n) => own.any (fun r =>
        r.claimId == id && r.claim.any (fun c => !c.title11Discharge &&
          n ≤ (c.otherExcluded.getD (c.adjustedIssuePrice-r.claimPayment))))) then
      throw (review .invalid "courtExclusionTrace" "§108(a),(b)"
        "identify each non-Title-11 claim once and reconcile the reduction to the available exclusion")
    let assessed : Except FormationReview CourtAttributePosting := do
      let debts ← own.mapM fun r => do
        let some c := r.claim | throw (review .missing "courtExcludedPrincipal" "§108(a),(b)"
          "establish the adjusted issue price and exclusion for all this debtor's claims")
        let gross := c.adjustedIssuePrice-r.claimPayment
        if c.title11Discharge then return (r.claimId,gross)
        if let some (_,n) := amounts.find? (·.1 == r.claimId) then return (r.claimId,n)
        if gross == 0 || c.otherExcluded == some 0 then return (r.claimId,0)
        throw (review .missing "courtExclusionCategory" "§108(b)(1)"
          "identify the portion of the other discharge exclusion subject to attribute reduction")
      let some sr := y.successorRegister | return ← y.post (x.date/10000) debts (some x.date)
      let invalid := review .invalid "courtSuccessorRegister" "§381(a)(2), Reg. §§1.108-7(c), 1.1017-1(b)(4)"
        "reconcile transferred parcels, acquirer identity and post-tax basis adjustments to the G exchange"
      let some register := y.ordinaryBasisRegister | throw invalid
      if typeG == some false || gOwner.any (· != y.debtor) || sr.acquirer == y.debtor ||
          x.assetPlan.any (·.acquirer != sr.acquirer) then throw invalid
      if typeG.isNone then throw (review .missing "courtSuccessionFinding" "§381(a)(2), §354(b)(1)"
        "determine whether the direct G transfer carries the debtor's attributes to this acquirer")
      let transferred := (posts.filter (·.debtor == y.debtor)).flatMap (fun r => r.assets.filterMap fun b =>
        b.corporateBasis.map fun n => (b.lot,n))
      let transferred := transferred ++ (match equity with
        | some (.directReorganization m _) => m.acquiredAssets.map fun b => (b.lot,b.basis)
        | _ => [])
      let debtorLots := ((x.parties.find? (·.id == y.debtor)).map (·.lots)).getD []
      let ids := sr.parcels.map (·.lot)
      if !ids.Nodup || (sr.parcels.filterMap (·.electedReduction)).sum > y.electedBasisFirst || register.property.any (fun b => debtorLots.any (·.id == b.lot)) ||
          !debtorLots.all (fun l => l.exposure == .money || ids.contains l.id) then throw invalid
      let traces ← sr.parcels.mapM fun b => do
        let pieces := transferred.filter (·.1 == b.lot)
        let basis := (pieces.map Prod.snd).sum
        let elected : Nat := b.electedReduction.getD 0
        let opening := (basis : Int) + b.adjustment - elected
        if pieces.isEmpty || opening < 0 || !debtorLots.any (fun l => l.id == b.lot && l.exposure != .money) then throw invalid
        return ((⟨b.lot,b.category,opening.toNat,b.securedClaim⟩ : CourtBasisLot),
          (⟨b.lot,sr.acquirer,basis,b.adjustment,elected,opening.toNat,none⟩ : CourtSuccessorBasis))
      let combined := {register with property := register.property ++ traces.map Prod.fst}
      let result ← {y with ordinaryBasisRegister := some combined}.post (x.date/10000) debts (some x.date)
      let balances := result.laterAttributes.elim [] fun a => a.property.getD a.determinedWhenPartial
      return {result with successorBases := traces.map fun (_,b) => {b with
        afterOrdinaryReduction := (balances.find? (·.lot == b.lot)).map (·.remaining)}}
    match assessed with
    | .ok a => annual := annual ++ [a]
    | .error why =>
      if why.kind != .missing then throw why
      pending := pending ++ [(y.debtor,why)]
  return .courtAttributeReductions plan annual pending

/-- A new, independent cash subscriber through a qualified underwriter
contributes directly to the issuer under Reg. §1.351-1(a)(3). Normalize
the subscription before computing the retained court exchange, so the
cash cannot become debtor property or part of a creditor's asset source. -/
private def courtUnderwritingIssuance (x : Exchange) (payments : List CourtPayment) :
    Except FormationReview Exchange := do
  let cleanCompanionPurchaser (p : Transferor) : Bool :=
    p.stockValue > 0 && !p.lots.isEmpty && !p.issuedClasses.isEmpty &&
    (p.issuedClasses.map (·.stockClass)).Nodup &&
    p.cash + p.otherBoot + p.nonqualifiedPreferred + p.debt + p.deductibleDebt +
      p.services + p.nonsecurityClaim + p.accruedInterest == 0 &&
    p.purchaseNote.isNone && (p.earnouts.getD []).isEmpty && p.issuerPurchaseRights.isNone &&
    p.issuerDebtFacts.isNone && p.preferredIssues.isEmpty && p.expenseSchedule.isNone &&
    p.debtAllocation.isEmpty && p.zeroValueFacts.isNone && p.investmentContract.isNone &&
    p.investmentContractLots.isNone && p.propertyBarters.isNone && p.operatingPurchaseDebt.isNone &&
    p.restrictedServiceAwards.isNone && p.zeroStockExchanges.isEmpty &&
    p.distributedAssets.all (·.isEmpty) &&
    !p.reduceStock && !p.avoidance && !p.nominalForQualification
  if x.cashUnderwritings.isEmpty ||
      (x.reorganizationPlan && (x.assetPlan.isNone || x.courtG.isNone)) ||
      (!x.reorganizationPlan && x.assetPlan.isSome) ||
      x.foreignParty || x.international.isSome || x.foreignAssetTransfer.isSome ||
      x.integration != .independent ||
      ((x.qualified355ControlTable.isSome || x.ordinary355ControlTable.isSome || x.distributor355.isSome) &&
        ((!x.founderTransfers.isEmpty && !(x.reorganizationPlan && x.assetPlan.any (fun m =>
            x.distributor355 == some m.target))) ||
         ((x.qualified355ControlTable.isSome || x.ordinary355ControlTable.isSome) &&
           x.distributor355.isNone && x.parties.length == 1 &&
           x.parties.any (fun p => x.cashUnderwritings.any (fun u =>
             u.purchaser == p.id || u.underwriter == p.id))) ||
         x.distributor355.any (fun d => x.cashUnderwritings.any (fun u =>
           u.purchaser == d || u.underwriter == d)))) ||
      x.distributions.any (fun d => x.cashUnderwritings.any (fun u =>
        d.corporateTransferor == u.purchaser || d.shareholder == u.purchaser ||
        d.corporateTransferor == u.underwriter || d.shareholder == u.underwriter)) ||
      x.assetPlan.any (fun m => x.cashUnderwritings.any (fun u =>
        u.purchaser == m.target || u.purchaser == m.acquirer ||
        u.underwriter == m.target || u.underwriter == m.acquirer ||
        m.shareholders.any (fun h => h.owner == u.purchaser || h.owner == u.underwriter))) ||
      (!x.founderTransfers.isEmpty && (x.founderTransfers.any (fun ft =>
          x.distributions.any (fun d =>
            ft.payer == d.corporateTransferor || ft.recipient == d.corporateTransferor ||
            ft.payer == d.shareholder || ft.recipient == d.shareholder)) ||
        (x.reorganizationPlan && x.founderTransfers.any (fun ft =>
          payments.any (fun r => r.debtor == ft.payer || r.debtor == ft.recipient ||
            r.creditor == ft.payer || r.creditor == ft.recipient) ||
          x.assetPlan.any (fun m => ft.payer == m.target || ft.recipient == m.target ||
            ft.payer == m.acquirer || ft.recipient == m.acquirer ||
            m.shareholders.any (fun h => h.owner == ft.payer || h.owner == ft.recipient)))) ||
        x.founderTransfers.any (fun t => x.cashUnderwritings.any (fun u =>
          t.payer == u.purchaser || t.recipient == u.purchaser ||
          t.payer == u.underwriter || t.recipient == u.underwriter)))) ||
      x.relatedAcquisition.isSome || x.stockSaleSeries.isSome ||
      !(x.cashUnderwritings.map (fun u => (u.purchaser,u.stockClass))).Nodup ||
      x.cashUnderwritings.any (fun u => (!u.agent && !u.transitory) || u.principalResale.isSome ||
        x.parties.any (fun p => p.id == u.underwriter || (p.id == u.purchaser && !cleanCompanionPurchaser p)) ||
        payments.any (fun p => p.debtor == u.purchaser || p.creditor == u.purchaser ||
          p.debtor == u.underwriter || p.creditor == u.underwriter) ||
        x.holdings.any (fun h => h.owner == u.purchaser &&
          h.shares > ((x.parties.filter (·.id == h.owner)).flatMap (fun p =>
            (p.issuedClasses.filter (·.stockClass == h.stockClass)).map (·.shares))).sum +
            ((x.cashUnderwritings.filter fun v =>
              v.purchaser == h.owner && v.stockClass == h.stockClass).map (·.shares)).sum))
    then return x
  let direct ← underwritingIssuance x
  let direct := if (x.qualified355ControlTable.isSome || x.ordinary355ControlTable.isSome) &&
      x.distributor355.isNone && x.parties.length == 1 then
    {direct with distributor355 := x.parties.head?.map (·.id)}
  else direct
  checkTransferorIds direct
  return direct

/-- Separate a standalone domestic §304 cash or financed-note stock purchase
(including multi-block cash sales) from a disjoint ordinary or direct Type G
court plan so each leg is assessed without mixing the purchased stock into
debtor consideration or creditor sources. -/
private def assessCourtAndStockPurchase (x : Exchange) (payments : List CourtPayment) :
    Except FormationReview FormationResult := do
  let fallback := do return ← assessCourt (← courtUnderwritingIssuance x payments) payments
  let some a := x.relatedAcquisition | do
    if x.foreignParty || x.international.isSome || x.foreignAssetTransfer.isSome ||
        x.stockSaleSeries.isSome || x.priorShareSurrender.isSome ||
        x.integration != .independent then fallback
    else
      let candidates := x.parties.filterMap fun p => do
        let stock ← mergerCashStockParcel p
        if p.cash == stock.value then some (p, stock) else none
      let [(seller, stock)] := candidates | fallback
      if !x.assetPlan.all (fun m => seller.id != m.target && seller.id != m.acquirer &&
            !m.shareholders.any (·.owner == seller.id) &&
            !stock.exposure.stockIssuer?.any (fun i => i == m.target || i == m.acquirer)) ||
          payments.any (fun r => r.debtor == seller.id || r.creditor == seller.id ||
            stock.exposure.stockIssuer?.any (· == r.debtor)) ||
          x.distributions.any (fun d => d.corporateTransferor == seller.id || d.shareholder == seller.id) ||
          x.distributor355.any (· == seller.id) ||
          x.cashUnderwritings.any (fun u => u.purchaser == seller.id || u.underwriter == seller.id) ||
          x.founderTransfers.any (fun t => t.payer == seller.id || t.recipient == seller.id) then
        fallback
      else
        checkTransferorIds x
        let sale := {x with
          parties := [seller], reorganizationPlan := false, assetPlan := none,
          bankruptcyStockForDebt := false, bankruptcyStockUsed := none,
          courtG := none, courtPayments := none, courtTaxYears := none,
          courtRetainedConsideration := none, distributions := [],
          cashUnderwritings := [], founderTransfers := [],
          qualified355ControlTable := none, ordinary355ControlTable := none,
          distributor355 := none}
        match ← formProportionate sale with
        | .stocklessReferral .. =>
          let remaining := {x with
            parties := x.parties.filter (·.id != seller.id),
            existingAssets := x.existingAssets ++ [⟨x.assetPlan.elim seller.id (·.acquirer), stock.exposure, stock.value⟩]}
          let courtResult ← assessCourt (← courtUnderwritingIssuance remaining payments) payments
          return .stockPurchaseWithFormation (.undeterminedLeg stockPurchaseOwnership) courtResult
        | _ => fallback
  if x.foreignParty || x.international.isSome || x.foreignAssetTransfer.isSome ||
      x.stockSaleSeries.isSome || x.priorShareSurrender.isSome || x.integration != .independent ||
      a.ratableCashExchange.getD false || a.bankFormation.isSome ||
      a.proprietaryGroup.isSome || !a.debts.isEmpty then fallback
  else
    let some seller := x.parties.find? (·.id == a.owner) | fallback
    let some stock := seller.lots.find? (·.id == a.lot) | fallback
    let some (sold, residualOpt, soldLots) := splitMergerRelatedStockSeller a seller | fallback
    if (residualOpt.isNone && a.additionalTargetLots.isNone && a.separateNotePrice.isNone && seller.purchaseNote.isNone &&
          (seller.cash != stock.value || a.separateCashPrice.any (· != seller.cash))) ||
        !x.assetPlan.all (fun m => a.acquirer == m.acquirer && seller.id != m.target &&
          seller.id != m.acquirer && !m.shareholders.any (·.owner == seller.id) &&
          soldLots.all (fun s => !s.exposure.stockIssuer?.any (fun i => i == m.target || i == m.acquirer))) ||
        payments.any (fun r => r.debtor == seller.id || r.creditor == seller.id ||
          soldLots.any (fun s => s.exposure.stockIssuer?.any (· == r.debtor))) ||
        x.distributions.any (fun d => d.corporateTransferor == seller.id || d.shareholder == seller.id) ||
        x.distributor355.any (· == seller.id) ||
        x.cashUnderwritings.any (fun u => u.purchaser == seller.id || u.underwriter == seller.id) ||
        x.founderTransfers.any (fun t => t.payer == seller.id || t.recipient == seller.id) then
      fallback
    else do
      checkTransferorIds x
      validatePurchaseIdentity a stock
      let sale := {x with
        parties := [sold], reorganizationPlan := false, assetPlan := none,
        bankruptcyStockForDebt := false, bankruptcyStockUsed := none,
        courtG := none, courtPayments := none, courtTaxYears := none,
        courtRetainedConsideration := none, distributions := [],
        cashUnderwritings := [], founderTransfers := [],
        qualified355ControlTable := none, ordinary355ControlTable := none,
        distributor355 := none}
      let purchase ← captureLeg (assessDirect sale)
      let remaining := {x with
        relatedAcquisition := none,
        parties := x.parties.filterMap (fun p => if p.id != seller.id then some p else residualOpt),
        existingAssets := x.existingAssets ++ soldLots.map (fun s => ⟨a.acquirer, s.exposure, s.value⟩)}
      let courtResult ← captureLeg (assessCourt (← courtUnderwritingIssuance remaining payments) payments)
      return .stockPurchaseWithFormation purchase courtResult

private def operatingLots (p : Transferor) : Bool :=
  !p.lots.isEmpty && p.lots.all fun l =>
    l.value > 0 && (match l.exposure with | .operating _ => true | _ => false)

/-- This is a direct, positive-value transfer with an ordinary consideration
ledger and no identified new issue. Its own legal characterization remains open. -/
private def unclassifiedOperatingTransfer (p : Transferor) : Bool :=
  operatingLots p && p.cash + p.debt + p.otherBoot == (p.lots.map (·.value)).sum &&
  p.stockValue+p.nonqualifiedPreferred+p.services+p.nonsecurityClaim+
    p.accruedInterest+p.deductibleDebt == 0 &&
  p.operatingPurchaseDebt.isNone && p.purchaseNote.isNone && p.earnouts.isNone &&
  p.issuerPurchaseRights.isNone && p.issuerDebtFacts.isNone && p.restrictedServiceAwards.isNone &&
  p.issuedClasses.isEmpty && p.preferredIssues.isEmpty &&
  p.investmentContract.isNone && p.investmentContractLots.isNone && p.investmentContractPrice.isNone &&
  p.zeroValueFacts.isNone && p.expenseSchedule.isNone && p.distributedAssets.isNone &&
  p.propertyBarters.isNone && p.section267CashLossLots.isNone && p.allowableLossLots.isEmpty &&
  p.bootBasisToCorporation.isNone && p.abandonmentDeductibleDebt.isNone &&
  p.transferredBusinessException.isNone && p.nonexcepted358hAmount.isNone &&
  !p.avoidance && !p.reduceStock

def withoutStocklessOperatingTransfers (x : Exchange) (transfers : List StocklessOperatingTransfer) : Exchange :=
  let owners := transfers.map (·.owner)
  let property := (x.parties.filter (fun p => owners.contains p.id)).flatMap fun p =>
    p.lots.map fun l => (⟨p.id,l.exposure,l.value⟩ : Position)
  {x with
    parties := x.parties.filter (fun p => !owners.contains p.id),
    existingAssets := x.existingAssets ++ property}

private def stocklessMaximumControls (documented disputed : List Transferor)
    (table : List Holding) : Bool :=
  controls (contributingOwners documented ++ disputed.map (·.id)) table

/-- On the same reconciled register, deciding that any subset of the disputed
owners contributed property for stock cannot reverse a failed maximum test. -/
theorem stocklessMaximumControls_failed (documented disputed : List Transferor)
    (admitted : List Nat) (table : List Holding)
    (covered : ∀ owner, admitted.contains owner = true →
      (disputed.map (·.id)).contains owner = true)
    (failed : stocklessMaximumControls documented disputed table = false) :
    controls (contributingOwners documented ++ admitted) table = false := by
  let known := contributingOwners documented
  let possible := disputed.map (·.id)
  have subset (owner : Nat) :
      (known ++ admitted).contains owner = true → (known ++ possible).contains owner = true := by
    simp only [List.contains_append, Bool.or_eq_true]
    exact fun h => h.elim Or.inl (fun extra => Or.inr (covered owner extra))
  cases h : controls (known ++ admitted) table with
  | false => rfl
  | true =>
    have passes := controls_grows (known ++ admitted) (known ++ possible) subset table h
    change controls (known ++ possible) table = false at failed
    rw [failed] at passes
    contradiction

private def stocklessOperatingCompanion (x : Exchange) (maximumFailureOnly := false) :
    Except FormationReview (Option FormationResult) := do
  if x.integration != .independent || x.foreignParty || x.international.isSome ||
      x.relatedAcquisition.isSome || x.stockSaleSeries.isSome || x.reorganizationPlan ||
      x.bankruptcyStockForDebt || x.soleOwnerContribution.isSome ||
      x.postLookThrough.isSome || x.investment.subsidiaryStructure.isSome ||
      x.qualified355ControlTable.isSome ||
      x.ordinary355ControlTable.isSome || x.distributor355.isSome ||
      !x.founderTransfers.isEmpty ||
      x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory)) then return none
  let (pending0, rest0) := x.parties.partition (fun p => unclassifiedOperatingTransfer p && !cashAssetSeller x p)
  let underwrittenIds := x.cashUnderwritings.flatMap fun u => [u.purchaser, u.underwriter]
  if pending0.isEmpty || pending0.any (fun p => underwrittenIds.contains p.id) ||
      x.distributions.any (fun d =>
        pending0.any (fun p => p.id == d.corporateTransferor || p.id == d.shareholder) ||
        underwrittenIds.contains d.corporateTransferor || underwrittenIds.contains d.shareholder) ||
      rest0.any (fun p =>
        !(cashAssetSeller x p) && (!operatingLots p || p.stockValue == 0 ||
          p.nominalForQualification || p.zeroValueFacts.isSome ||
          p.investmentContract.isSome || p.investmentContractLots.isSome)) then return none
  let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
  let (pending, rest) := x.parties.partition (fun p => unclassifiedOperatingTransfer p && !cashAssetSeller x p)
  validateExchangeContext x
  checkTransferorIds x
  let table ← checkedFormationHoldings x
  let debtWithoutCash := pending.all (fun p => p.cash == 0 && p.debt > 0)
  -- The early pass proves maximum-group failure for mixed consideration.
  -- The ordinary pass retains the existing debt-without-cash determination.
  if maximumFailureOnly == debtWithoutCash then return none
  -- This bound admits even the disputed owners to the property-for-stock
  -- group. With fixed shares and no alternative control register, any
  -- feasible direct group is a subset. Its portfolio cannot repair control.
  if !debtWithoutCash && (rest.isEmpty || stocklessMaximumControls rest pending table) then return none
  for p in pending do
    if p.lots.any (fun l => !calendarDate l.acquired || l.acquired > x.date) then
      throw (review .invalid "stocklessOperatingDates" "§351(a), §1001"
        "identify valid acquisition dates on the independently transferred operating parcels")
    validateLotDebt p
  let rows := pending.map fun p => (⟨p.id,p.lots.map (·.id),p.debt⟩ : StocklessOperatingTransfer)
  let equityIssue := review .missing "stocklessOperatingEquity" "§351(a), Lessinger; Reg. §1.1001-2"
    "identify any capital contribution or actual or constructive stock consideration and establish the character of the debt relief"
  let controllers := pending.filter (fun p => controls [p.id] table)
  let issue := if !debtWithoutCash then
      review .missing "stocklessOperatingConsideration" "§351(a), §§1001, 1031"
        "establish the character of the operating property transfers, their recipients and their actual nonstock consideration"
    else if !controllers.isEmpty then equityIssue
    else if pending.all (·.otherBoot > 0) then
      review .missing "stocklessLeveragedBarter" "§§1001, 1031; Reg. §1.1001-2"
        "identify the exchanged property, its character and adjusted basis, and the assumption or collateral terms"
    else review .missing "stocklessOperatingDebt" "§1001, Reg. §1.1001-2"
      "identify the buyer's assumption or nonrecourse collateral terms and trace any additional property before determining the disposition"
  let companion ← if rest.isEmpty then
      pure (.otherTreatment "§351(a): no separate stock exchange")
    else if !controllers.isEmpty && rest.any (fun p => !(cashAssetSeller x p)) then
      pure (.undeterminedLeg equityIssue)
    else captureLeg (formProportionate (withoutStocklessOperatingTransfers x rows))
  return some (.stocklessOperatingTransfer rows issue companion)

/-- The original cash ledger identifies a single price apart from the other
transferors' direct operating contributions. It does not identify the tax buyer. -/
private def cashFinancialSeller (x : Exchange) (eligible : Exposure → Bool)
    (underwrittenLots : List Nat := []) :
    Option (List Transferor × Transferor × Lot) := do
  if x.integration != .independent || x.foreignParty || x.international.isSome ||
      x.foreignAssetTransfer.isSome || x.relatedAcquisition.isSome || x.stockSaleSeries.isSome ||
      x.reorganizationPlan || x.assetPlan.isSome || x.forwardTriangularMerger.isSome || x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome ||
      x.bankruptcyStockForDebt || x.soleOwnerContribution.isSome || x.soleOwnerFixedSenior.isSome ||
      x.postLookThrough.isSome || x.investment.subsidiaryStructure.isSome ||
      x.qualified355ControlTable.isSome ||
      x.ordinary355ControlTable.isSome || x.distributor355.isSome ||
      !x.founderTransfers.isEmpty ||
      x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory)) then none else do
  let (candidates, rest) := x.parties.partition fun p =>
    p.cash > 0 && p.lots.any (fun l => eligible l.exposure) &&
      p.stockValue + p.otherBoot + p.nonqualifiedPreferred + p.services +
      p.nonsecurityClaim + p.accruedInterest + p.debt + p.deductibleDebt == 0
  let [seller] := candidates | none
  let [lot] := seller.lots | none
  if !eligible lot.exposure || lot.value != seller.cash ||
      x.distributions.any (fun d => d.corporateTransferor == seller.id || d.shareholder == seller.id) ||
      x.cashUnderwritings.any (fun u => u.underwriter == seller.id || u.purchaser == seller.id) ||
      !seller.issuedClasses.isEmpty || !seller.preferredIssues.isEmpty ||
      seller.purchaseNote.isSome || !(seller.earnouts.getD []).isEmpty || seller.issuerPurchaseRights.isSome ||
      seller.issuerDebtFacts.isSome || !(seller.restrictedServiceAwards.getD []).isEmpty ||
      seller.expenseSchedule.isSome || !(seller.distributedAssets.getD []).isEmpty ||
      seller.propertyBarters.isSome || seller.operatingPurchaseDebt.isSome ||
      !(seller.zeroValueFacts.getD []).isEmpty || seller.investmentContract.isSome ||
      seller.investmentContractLots.isSome || seller.investmentContractPrice.isSome || !seller.debtAllocation.isEmpty ||
      seller.section267CashLossLots.isSome || seller.bootBasisToCorporation.isSome ||
      seller.abandonmentDeductibleDebt.isSome || seller.transferredBusinessException.isSome ||
      seller.nonexcepted358hAmount.isSome || seller.reduceStock || seller.avoidance ||
      seller.nominalForQualification ||
      rest.any (fun p => !(cashAssetSeller x p) &&
        (!(!p.lots.isEmpty && p.lots.all (fun l => l.value > 0 &&
          (match l.exposure with | .operating _ => true | .money => underwrittenLots.contains l.id | _ => false))) ||
          p.stockValue == 0 || p.investmentContract.isSome ||
          p.investmentContractLots.isSome || p.investmentContractPrice.isSome)) then none else
  return (rest,seller,lot)

/-- A single, independently priced cash purchase of corporate stock. The
ownership evidence for §§304 and 318 is separate from the closing ledger. -/
def untracedCashStockPurchase (x : Exchange) : Option (Exchange × Transferor × Lot) := do
  let (rest,seller,lot) ← cashFinancialSeller x (fun e => e.stockIssuer?.isSome)
  let existingAssets := x.existingAssets ++ [⟨seller.id,lot.exposure,lot.value⟩]
  return ({x with parties := rest, existingAssets}, seller, lot)

private def untracedStockPurchaseResult (x : Exchange) (priorCashSale : Bool) :
    Except FormationReview (Option FormationResult) := do
  let some (rest, seller, lot) := untracedCashStockPurchase x | return none
  checkTransferorIds x
  -- Keep the same validation as the internal no-stock handoff. In
  -- particular, removing the seller must not erase invalid lot dates.
  let .stocklessReferral .. ← formProportionate x (priorCashSale := priorCashSale) | return none
  let rest ← if rest.cashUnderwritings.isEmpty then pure rest else underwritingIssuance rest
  let companion ← if rest.parties.isEmpty then pure (.otherTreatment "§351(a): no separate stock exchange")
    else do
      let table ← checkedFormationHoldings rest
      let assess := fun () => captureLeg (formProportionate rest (priorCashSale := priorCashSale))
      let pending (issue : FormationReview) : Except FormationReview FormationResult := do
        let cashSellers := rest.parties.filter (cashAssetSeller rest)
        if cashSellers.isEmpty then return .undeterminedLeg issue
        let .taxable _ rows ← captureLeg (formProportionate {rest with parties := cashSellers}
          (priorCashSale := priorCashSale)) | return .undeterminedLeg issue
        return .cashSalesPendingFormation rows issue
      if !controls (contributingOwners rest.parties) table || x.investment.plannedCompany.isSome then
        -- A documented plan supplies the actual later portfolio under (c)(2).
        -- It does not depend on the characterization of the earlier cash sale.
        assess ()
      else do
        let contributed := rest.parties.flatMap fun p =>
          p.lots.map fun l => (⟨p.id,l.exposure,l.value⟩ : Position)
        let holdings := x.existingAssets ++ contributed ++ [⟨seller.id,.unknownInvestment,lot.value⟩]
        -- For the supplied direct assets, counting the acquired stock at
        -- full investment value bounds the ratio even if it is disregarded.
        match investmentAssetTest holdings rest.investment with
        | .ok (some false) => assess ()
        | .error issue =>
          if issue.kind == .invalid then throw issue
          else pending issue
        | _ =>
          pending (review .missing "stockPurchaseInvestment" "§351(e), Reg. §1.351-1(c)"
            "establish the issuer relationship, applicable post-closing or planned assets, and investment-company treatment")
  return some (.stockPurchaseWithFormation (.undeterminedLeg stockPurchaseOwnership) companion)

private def assessPoolAlternatives (x : Exchange) (baseline : Except FormationReview FormationResult) :
    Except FormationReview FormationResult := do
  if (x.investment.underlyingEntities.getD []).isEmpty then return ← baseline
  let check := match baseline with
    | .ok (.qualified _) => true
    | .error issue => issue.code == "investmentAssetUse"
    | _ => false
  if !check || x.integration != .independent || x.foreignParty || x.international.isSome ||
      x.relatedAcquisition.isSome || x.stockSaleSeries.isSome || !x.existingAssets.isEmpty ||
      x.postLookThrough.isSome || x.qualified355ControlTable.isSome ||
      x.ordinary355ControlTable.isSome || x.distributor355.isSome || !x.founderTransfers.isEmpty ||
      x.bankruptcyStockForDebt || x.reorganizationPlan || x.priorShareSurrender.isSome ||
      x.courtPayments.isSome || x.preferredTransition.isSome ||
      x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory) ||
        x.distributions.any (fun d => d.corporateTransferor == u.purchaser || d.shareholder == u.purchaser ||
          d.corporateTransferor == u.underwriter || d.shareholder == u.underwriter)) ||
      x.foreignAssetTransfer.isSome || x.forwardTriangularMerger.isSome || x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome || x.assetPlan.isSome ||
      x.inKindRedemption.isSome || x.stockConduitRedemption.isSome ||
      x.awardPropertySubscription.isSome then return ← baseline
  let direct ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
  if direct.parties.any (fun p => p.stockValue == 0 ||
      p.cash+p.otherBoot+p.nonqualifiedPreferred+p.debt+p.deductibleDebt+p.services+
        p.nonsecurityClaim+p.accruedInterest > 0 ||
      p.nominalForQualification || !p.preferredIssues.isEmpty || p.investmentContract.isSome ||
      p.issuerDebtFacts.isSome || p.zeroValueFacts.isSome || p.purchaseNote.isSome ||
      p.earnouts.isSome || p.expenseSchedule.isSome || p.propertyBarters.isSome ||
      p.operatingPurchaseDebt.isSome || p.restrictedServiceAwards.isSome ||
      p.issuerPurchaseRights.isSome) then return ← baseline
  let holdings := direct.parties.flatMap fun p => p.lots.map fun l => (⟨p.id,l.exposure,l.value⟩ : Position)
  let some values ← noncorporatePoolAlternatives holdings direct.investment (documentedRatablePositions direct) | return ← baseline
  let interests := direct.parties.flatMap fun p => p.lots.filterMap fun l =>
    match l.exposure with
    | .interest id _ (.otherEntity _) => if id == values.entity && l.value > 0 then some (p.id,l.id) else none
    | _ => none
  let terms : List NoncorporatePoolInterestTerms := direct.investment.noncorporatePoolInterestTerms.getD []
  if terms.length != interests.length || !(interests.all fun pair =>
      (terms.filter fun t => t.owner == pair.1 && t.lot == pair.2 && t.entity == values.entity &&
        t.ratable && !t.reference.trimAscii.isEmpty).length == 1) then
    return ← baseline
  if direct.auditSection351 != some true || 5*values.withoutPartial > 4*values.totalAssetValue ||
      5*values.interimPartial ≤ 4*values.totalAssetValue then return ← baseline
  let without ← formProportionate direct (poolScenario :=
    some (values.entity,some .noApplicablePartialLookThrough2025))
  let interim ← formProportionate direct (poolScenario :=
    some (values.entity,some .interimLegislativeHistory2025))
  match without, interim with
  | .qualified _, .taxable .. => pure (.noncorporatePoolAlternatives values without interim)
  | _, _ => baseline

/-- Project companions only after the full ordinary ledger has been validated.
The maximum-group calculation uses the entire fixed register. The portfolio
branches are conditional on the disputed interest actually being sold for the
recorded cash in a separate disposition, with or without receipt by the issuer. -/
private def stocklessCompanionResult (x : Exchange) (result : FormationResult)
    (underwrittenLots : List Nat := []) (underwrittenIds : List Nat := []) :
    Except FormationReview FormationResult := do
  let .stocklessReferral rows issue _ _ _ := result | return result
  if x.integration != .independent || x.foreignParty || x.international.isSome ||
      x.foreignAssetTransfer.isSome || x.relatedAcquisition.isSome || x.stockSaleSeries.isSome ||
      x.reorganizationPlan || x.assetPlan.isSome || x.forwardTriangularMerger.isSome || x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome ||
      x.bankruptcyStockForDebt || x.soleOwnerContribution.isSome || x.soleOwnerFixedSenior.isSome ||
      x.bindingNewShareSale.isSome || x.bindingOldShareSale.isSome || x.priorShareSurrender.isSome ||
      x.distributor355.isSome || x.qualified355ControlTable.isSome ||
      x.ordinary355ControlTable.isSome ||
      !x.founderTransfers.isEmpty || !x.cashUnderwritings.isEmpty ||
      x.inKindRedemption.isSome || x.stockConduitRedemption.isSome then
    return result
  let (pending,rest) := x.parties.partition (fun p => rows.any (·.owner == p.id))
  let operatingOrUnderwritten := fun (p : Transferor) =>
    !p.lots.isEmpty && p.lots.all fun l =>
      l.value > 0 && match l.exposure with
        | .operating _ => true
        | .money => underwrittenLots.contains l.id
        | _ => false
  if rest.isEmpty || pending.any (fun p => p.issuerDebtFacts.isSome ||
      p.services+p.nonsecurityClaim+p.accruedInterest != 0 ||
      underwrittenIds.contains p.id ||
      (p.lots.any (fun l => l.exposure.stockIssuer?.isSome) && !stocklessRightsPrice x p)) ||
      x.distributions.any (fun d =>
        pending.any (fun p => p.id == d.corporateTransferor || p.id == d.shareholder) ||
        underwrittenIds.contains d.corporateTransferor || underwrittenIds.contains d.shareholder) ||
      rest.any (fun p => !cashAssetSeller x p &&
      (!operatingOrUnderwritten p || p.stockValue == 0 || p.issuedClasses.isEmpty || p.nominalForQualification ||
        p.zeroValueFacts.isSome || p.investmentContract.isSome ||
        p.investmentContractLots.isSome || p.investmentContractPrice.isSome)) then return result
  let table ← checkedFormationHoldings x
  let companion := {x with parties := rest}
  if !stocklessMaximumControls rest pending table then
    let determined ← captureLeg (formProportionate companion)
    return .stocklessReferral rows issue (some determined) none none
  let some (_,seller,lot) := cashFinancialSeller x (fun exposure =>
    match exposure with | .interest .. => true | _ => false) (underwrittenLots := underwrittenLots)
    | return result
  if pending.map (·.id) != [seller.id] || x.investment.plannedCompany.isSome ||
      x.postLookThrough.isSome || x.investment.subsidiaryStructure.isSome then return result
  let absent := {companion with investment := if x.existingAssets.isEmpty then
    {x.investment with existingPoolDiversifies := none} else x.investment}
  let held := {companion with existingAssets := x.existingAssets ++ [⟨seller.id,lot.exposure,lot.value⟩]}
  let outside ← captureLeg (formProportionate absent)
  let inside ← captureLeg (formProportionate held)
  return .stocklessReferral rows issue none (some outside) (some inside)

/-- Assess the exchange and any deemed transfers between founders under Reg. §1.351-1(b). -/
private def assessOrdinaryLeg (x : Exchange) (priorCashSale : Bool)
    (unsettledForeignOwner : Option Nat := none) (fixedStocklessRegister := true) :
    Except FormationReview FormationResult := do
  if let some result ← untracedStockPurchaseResult x priorCashSale then return result
  if let some result ← stocklessOperatingCompanion x then return result
  if let some result ← zeroOwnerCompanions x then return result
  if let some result ← bareBindingZeroCompanions x then return result
  if x.cashUnderwritings.isEmpty then
    if x.relatedAcquisition.isNone && x.founderTransfers.isEmpty && x.stockSaleSeries.isNone &&
        x.parties.any (·.investmentContractLots.isSome) then
      return ← formProportionate x (directContractSplit := true)
    let result ← assessDirect x priorCashSale (unsettledForeignOwner := unsettledForeignOwner)
    if !fixedStocklessRegister || priorCashSale || unsettledForeignOwner.isSome then return result
    stocklessCompanionResult x result
  else do
    let linkedAward := x.founderTransfers.any fun t =>
      (t.serviceFacts.bind (·.restrictedIssuerAward)).any fun a =>
        a.priceExchange.any (!·.independentClosingAfterFounderIssuance)
    let badRelatedUW := x.relatedAcquisition.any fun a =>
      (a.additionalTargetLots.isSome || a.ratableCashExchange.getD false ||
        x.parties.any (fun p => p.id == a.owner && p.purchaseNote.isSome)) &&
      x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory) ||
        u.purchaser == a.owner || u.underwriter == a.owner ||
        u.purchaser == a.acquirer || u.purchaser == a.issuer)
    if (linkedAward && x.cashUnderwritings.any (fun u => u.principalResale.isSome ||
        !(u.agent || u.transitory) || x.parties.any (fun p => p.id == u.purchaser || p.id == u.underwriter))) ||
        badRelatedUW then
      return ← assessDirect x
    let direct ← underwritingIssuance x
    let issuance ← assessDirect direct
    let principals := x.cashUnderwritings.filterMap fun u => u.principalResale.map (fun r => (u,r))
    if principals.isEmpty then
      if !fixedStocklessRegister || priorCashSale || unsettledForeignOwner.isSome ||
          x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory)) then
        return issuance
      return ← stocklessCompanionResult direct issuance
        (underwrittenLots := x.cashUnderwritings.map (·.cashLot))
        (underwrittenIds := x.cashUnderwritings.flatMap fun u => [u.purchaser, u.underwriter])
    return .principalUnderwriting issuance (← principals.mapM fun (u,r) => principalPosting x issuance u r)

/-- An independently priced operating parcel can be acquired by a shareholder
or outsider for another parcel, including a separately identified cash difference. -/
private def zeroIssueAfterBarter (p : Transferor) (rights : List Lot) : Transferor :=
  {p with
    lots := rights
    propertyBarters := none
    cash := 0
    otherBoot := 0
    bootBasisToCorporation := none
    distributedAssets := none
    debt := 0
    debtAllocation := []
    allowableLossLots := p.allowableLossLots.filter (fun id => rights.any (·.id == id))}

/-- The stock subscription contributes no part of the barter price or the
assumed debt. Its owner and issue are those recorded in the original facts. -/
theorem zeroIssueAfterBarter_price (p : Transferor) (rights : List Lot) :
    let issue := zeroIssueAfterBarter p rights
    issue.cash = 0 ∧ issue.otherBoot = 0 ∧ issue.debt = 0 ∧
      issue.distributedAssets = none ∧ issue.zeroValueFacts = p.zeroValueFacts ∧
      issue.id = p.id := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A stockless barter may accompany the same owner's documented stock-only
zero-FMV exchange. Keep all priced consideration in the barter. Both legs
still pass their usual parcel, price, share, and tax validations. -/
def barterAndZeroIssue (p : Transferor) : Option (Transferor × Transferor) := do
  let facts ← p.zeroValueFacts
  let (rights,barterLots) := p.lots.partition (·.value == 0)
  if rights.isEmpty || barterLots.isEmpty || p.propertyBarters.isNone ||
      !rights.all (fun l => facts.any (·.lot == l.id)) || p.nominalForQualification || p.avoidance ||
      !(p.restrictedServiceAwards.getD []).isEmpty || p.operatingPurchaseDebt.isSome ||
      p.investmentContract.isSome || p.investmentContractLots.isSome || p.investmentContractPrice.isSome ||
      p.pooledZeroValuePrice.isSome || p.section267CashLossLots.isSome ||
      !facts.all (fun f => rights.any (·.id == f.lot) &&
        (f.title == .conveyed || f.stockExchange.isSome)) then none
  else
    let barter : Transferor := {p with
      lots := barterLots
      zeroValueFacts := none
      allowableLossLots := p.allowableLossLots.filter (fun id => barterLots.any (·.id == id))}
    if ordinaryBarter barter then some (barter,zeroIssueAfterBarter p rights) else none

/-- A claimed separate price must identify the entire other stock purchase,
with no parcel appearing on both sides. Its failure is inconsistent evidence. -/
private def reconcilesBarterIndependentPrice (p : Transferor) : Bool := Id.run do
  let [contract] := p.propertyBarters.getD [] | return false
  let some price := contract.independentPrice | return false
  let [replacement] := p.distributedAssets.getD [] | return false
  let [swapLot] := p.lots.filter (·.id == contract.surrenderedLot) | return false
  let stockLots := p.lots.filter (·.id != swapLot.id)
  return !price.closingReference.trimAscii.isEmpty && price.stockLots.Nodup &&
    price.stockLots.length == stockLots.length && stockLots.all (fun lot => price.stockLots.contains lot.id) &&
    contract.receivedLot == replacement.lot && replacement.value == p.otherBoot &&
    p.stockValue > 0 && !p.issuedClasses.isEmpty && !stockLots.isEmpty &&
    (stockLots.map (·.value)).sum == p.stockValue + p.deductibleDebt &&
    swapLot.value == replacement.value+p.cash+p.debt &&
    p.debtAllocation.all (fun (lot,_) => lot == swapLot.id) &&
    p.expenseSchedule.all (fun s => expensePreviouslyDeductedPrice s.obligations == 0 &&
      match s.allocation with
      | .residual classes => classes.all (fun (lot,_) => lot != swapLot.id)
      | _ => true)

/-- A separately priced property-only stock subscription can accompany a
one-parcel barter. Identify both sides of the swap and match each complete
price before reusing the ordinary barter and stock-issue evaluators. -/
def barterAndSeparateIssue (p : Transferor) : Option (Transferor × Transferor) :=
  (barterAndZeroIssue p).orElse fun _ => do
    let [contract] := p.propertyBarters.getD [] | none
    let [swapLot] := p.lots.filter (·.id == contract.surrenderedLot) | none
    let stockLots := p.lots.filter (·.id != swapLot.id)
    if !reconcilesBarterIndependentPrice p ||
        contract.surrenderedKind == .usMoney || swapLot.exposure == .money ||
        !p.preferredIssues.isEmpty || stockLots.any (fun lot => lot.value == 0) ||
        p.nominalForQualification || p.avoidance || p.pooledZeroValuePrice.isSome ||
        p.zeroValueFacts.isSome || p.restrictedServiceAwards.isSome || p.operatingPurchaseDebt.isSome ||
        p.investmentContract.isSome || p.investmentContractLots.isSome || p.investmentContractPrice.isSome ||
        p.section267CashLossLots.isSome || p.abandonmentDeductibleDebt.isSome then none
    else
      let barter := {p with
        lots := [swapLot]
        stockValue := 0
        deductibleDebt := 0
        expenseSchedule := none
        transferredBusinessException := none
        nonexcepted358hAmount := none
        issuedClasses := []
        reduceStock := false
        allowableLossLots := p.allowableLossLots.filter (· == swapLot.id)}
      if ordinaryBarter barter then some (barter,zeroIssueAfterBarter p stockLots) else none

private def barterContext (x : Exchange) (p : Transferor) : Bool :=
  (x.integration == .independent || (x.integration == .bindingSale &&
      (x.bindingOldShareSale.orElse (fun _ => x.bindingNewShareSale.map (·.sale))).any
        (fun s => independentBindingBarter s p))) &&
    !x.foreignParty && x.international.isNone &&
    !x.reorganizationPlan && x.assetPlan.isNone && !x.bankruptcyStockForDebt && x.courtPayments.isNone &&
    x.inKindRedemption.isNone && x.soleOwnerContribution.isNone && x.stockSaleSeries.isNone &&
    x.cashUnderwritings.all (fun u => u.underwriter != p.id && u.purchaser != p.id) && x.founderTransfers.isEmpty &&
    x.distributions.all (fun d => d.corporateTransferor != p.id && d.shareholder != p.id) &&
    x.qualified355ControlTable.isNone && !(x.relatedAcquisition.any (·.owner == p.id))

private def barterTrace := review .invalid "barterTrace" "§351(a), §§1001, 1031"
  "identify both exchanged parcels, their bases, values and dates, and reconcile the one-way cash payment"

private def barterTerms := review .missing "barterContracts" "§1001, §1031, Reg. §1.1031(j)-1"
  "identify the outgoing and replacement parcels and any independently priced contracts or exchange groups"

/-- The most inclusive possible contributor group must fail before applying
§1031 to an integrated stock and domestic land price. This test uses the
actual independent closing register without an alternative statutory view. -/
private def failedControlLandBarter (x : Exchange) (p : Transferor) :
    Option (BarterFacts × Lot × DistributedAsset) := Id.run do
  let some [contract] := p.propertyBarters | return none
  let [lot] := p.lots | return none
  let [received] := p.distributedAssets.getD [] | return none
  let shares := p.issuedClasses.map (·.stockClass)
  if x.integration == .independent && barterContext x p && x.relatedAcquisition.isNone &&
    x.cashUnderwritings.all (fun u => u.principalResale.isNone && (u.agent || u.transitory)) &&
    x.priorShareSurrender.isNone &&
    x.awardPropertySubscription.isNone && x.stockConduitRedemption.isNone &&
    (match checkedFormationHoldings x with
      | .ok table => !controls (x.parties.map (·.id) ++ x.cashUnderwritings.map (·.purchaser)) table
      | .error _ => false) &&
    contract.surrenderedKind == .usLand && contract.receivedKind == .usLand &&
    contract.surrenderedLot == lot.id && contract.receivedLot == received.lot &&
    contract.surrenderedLot != contract.receivedLot && contract.independentPrice.isNone &&
    (match lot.exposure with | .operating _ => true | _ => false) &&
    !shares.isEmpty && shares.Nodup && p.issuedClasses.all (fun c => c.value > 0 && c.shares > 0) &&
    (p.issuedClasses.map (·.value)).sum == p.stockValue &&
    p.otherBoot == received.value && received.value > 0 &&
    lot.value == p.stockValue + received.value + p.cash + p.debt &&
    (if p.debt == 0 then p.debtAllocation.isEmpty || p.debtAllocation == [(lot.id,0)]
     else p.debtAllocation == [(lot.id,p.debt)]) &&
    p.deductibleDebt + p.nonqualifiedPreferred + p.services + p.nonsecurityClaim + p.accruedInterest == 0 &&
    p.preferredIssues.isEmpty && p.purchaseNote.isNone && p.issuerPurchaseRights.isNone &&
    p.issuerDebtFacts.isNone && (p.earnouts.getD []).isEmpty && p.expenseSchedule.isNone &&
    p.operatingPurchaseDebt.isNone && p.zeroValueFacts.isNone && p.restrictedServiceAwards.isNone &&
    p.investmentContract.isNone && p.investmentContractPrice.isNone && p.investmentContractLots.isNone &&
    p.section267CashLossLots.isNone && p.datedSecurity.isNone && p.couponSecurities.isEmpty then
    return some (contract,lot,received)
  return none

private def postBarters (x : Exchange) (p : Transferor) :
    Except FormationReview (List BarterPosting × List (Nat × FormationReview)) := do
  if let some (contract,lot,received) := failedControlLandBarter x p then
    if !calendarDate lot.acquired || lot.acquired > x.date ||
        p.issuedClasses.any (fun c => !x.holdings.any (fun h =>
          h.owner == p.id && h.stockClass == c.stockClass && c.shares ≤ h.shares)) ||
        (p.allowableLossLots.contains lot.id && contract.transferor.lossAllowed == some false) then
      throw barterTrace
    let classIds := (x.holdings.map (·.stockClass)).eraseDups
    let directMajority := fun (before : Bool) => !classIds.isEmpty && classIds.all fun cls =>
      let members := x.holdings.filter (·.stockClass == cls)
      let all := (members.map (·.shares)).sum
      let owned := ((members.filter (·.owner == p.id)).map (·.shares)).sum
      let issued := ((p.issuedClasses.filter (·.stockClass == cls)).map (·.shares)).sum
      (owned - (if before then issued else 0)) * 2 > all
    -- More than half of every class by number proves more than half by
    -- value without relative class weights. Subtract this person's new
    -- shares and retain the larger total to establish a pre-closing bound.
    let related := contract.transferorIsIndividual == some true && directMajority true
    let unresolvedRelation := directMajority false && !related
    let sellerLoss := if p.allowableLossLots.contains lot.id then some true else contract.transferor.lossAllowed
    if related && (contract.unrelated == some true ||
        (lot.basis > lot.value && sellerLoss == some true) ||
        (received.basis > received.value && contract.corporation.lossAllowed == some true)) then
      throw (review .invalid "barterRelatedParty" "§1031(f)(3), §267(a)(1),(b)(2)"
        "the individual owns more than half of the value before and after the exchange; reconcile related-party and loss findings")
    let eligibility := if related then {contract with unrelated := some false}
      else if unresolvedRelation then {contract with unrelated := none} else contract
    let allowed := fun finding => if related then some false else if unresolvedRelation then none else finding
    let transferor := barterSide lot.basis received.value 0 (p.cash+p.debt+p.stockValue)
      (eligibility.eligible contract.transferor) (allowed sellerLoss)
    -- Stock issued by the corporation is additional consideration. Section
    -- 1032 measures that issue independently of the gain on the land.
    let issuer := barterSide received.basis lot.value (p.cash+p.debt+p.stockValue) 0
      (eligibility.eligible contract.corporation) (allowed contract.corporation.lossAllowed)
    return ([{
      owner := p.id, surrenderedLot := lot.id, receivedLot := received.lot
      cashToOwner := p.cash, cashToCorporation := 0, liabilityAssumed := p.debt
      transferor, corporation := issuer, stockReceivedBasis := some p.stockValue }],[])
  let cashContracts := (p.propertyBarters.getD []).filter (·.surrenderedKind == .usMoney)
  let cashIds := cashContracts.map (·.surrenderedLot)
  let incoming := p.lots.filter (fun l => l.exposure != .money || cashIds.contains l.id)
  let money := p.lots.filter (·.exposure == .money)
  let paid := (money.map (·.value)).sum
  let outgoing := p.distributedAssets.getD []
  if p.lots.any (fun a => !calendarDate a.acquired || a.acquired > x.date) ||
      money.any (fun a => a.basis != a.value) || (p.lots.map (·.value)).sum != p.otherBoot+p.cash+p.debt ||
      (p.debt > 0 && (outgoing.map (·.value)).sum != p.otherBoot) ||
      !(p.debtAllocation.map Prod.fst).Nodup || (p.debtAllocation.map Prod.snd).sum != p.debt ||
      p.debtAllocation.any (fun (id,d) => !incoming.any (fun a => a.id == id && d ≤ a.value)) then throw barterTrace
  let contracts ← match p.propertyBarters,incoming,outgoing with
    | some rows,_,_ => pure rows
    | none,[l],[v] => pure [{surrenderedLot := l.id,receivedLot := v.lot,surrenderedKind := .unknown,receivedKind := .unknown}]
    | _,_,_ => return ([],[(p.id,barterTerms)])
  let fromIds := contracts.map (·.surrenderedLot)
  let toIds := contracts.map (·.receivedLot)
  if !fromIds.Nodup || !toIds.Nodup || contracts.length != incoming.length || contracts.length != outgoing.length then
    throw barterTrace
  let rows ← contracts.mapM fun f => do
    let some l := incoming.find? (·.id == f.surrenderedLot) | throw barterTrace
    let some v := outgoing.find? (·.lot == f.receivedLot) | throw barterTrace
    let cashPurchase := f.surrenderedKind == .usMoney
    if v.value == 0 || (p.allowableLossLots.contains l.id && f.transferor.lossAllowed == some false) ||
        cashPurchase != (l.exposure == .money) || f.receivedKind == .usMoney ||
        (cashPurchase && (l.value != v.value || f.receivedKind == .unknown)) then throw barterTrace
    let ownerLoss := if p.allowableLossLots.contains l.id then some true else f.transferor.lossAllowed
    let debt := (p.debtAllocation.lookup l.id).getD 0
    let toOwner := l.value-debt-v.value
    let toCorporation := v.value-(l.value-debt)
    -- Cash paid can offset the owner's mortgage relief for §1031 boot.
    -- Cash received by the corporation does not offset the liability it assumes.
    let ownerReceipts := toOwner + debt
    let ownerSide := barterSide l.basis v.value (toCorporation-ownerReceipts) (ownerReceipts-toCorporation)
      (f.eligible f.transferor) ownerLoss
    let corporationSide := barterSide v.basis l.value (toOwner+debt) toCorporation
      (f.eligible f.corporation) f.corporation.lossAllowed
    return (⟨p.id,l.id,v.lot,toOwner,if cashPurchase then l.value else toCorporation,
      ownerSide,corporationSide,debt,none⟩ : BarterPosting)
  if (rows.map (·.cashToOwner)).sum != p.cash || (rows.map (·.cashToCorporation)).sum != paid then throw barterTrace
  return (rows,[])

/-- Equipment on either side rules out §1031. A complete domestic
one-parcel price paid in issuer shares and other property is an ordinary
exchange with noncash boot, even if the closing record calls it a barter. -/
private def ineligibleBarterBoot (p : Transferor) : Bool := Id.run do
  let some [contract] := p.propertyBarters | return false
  let [lot] := p.lots | return false
  let [outgoing] := p.distributedAssets.getD [] | return false
  let supported := fun k => k == BarterKind.equipment || k == .usLand
  return contract.surrenderedLot == lot.id && contract.receivedLot == outgoing.lot &&
    contract.surrenderedLot != contract.receivedLot &&
    supported contract.surrenderedKind && supported contract.receivedKind &&
    (contract.surrenderedKind == .equipment || contract.receivedKind == .equipment) &&
    (match lot.exposure with | .operating _ => true | _ => false) &&
    p.stockValue > 0 && p.otherBoot > 0 && p.otherBoot == outgoing.value &&
    p.stockValue + p.otherBoot + p.cash == lot.value &&
    p.debt+p.deductibleDebt+p.nonqualifiedPreferred+p.services+p.nonsecurityClaim+p.accruedInterest == 0 &&
    p.debtAllocation.isEmpty && p.preferredIssues.isEmpty && p.purchaseNote.isNone &&
    p.issuerPurchaseRights.isNone && p.issuerDebtFacts.isNone && (p.earnouts.getD []).isEmpty &&
    p.expenseSchedule.isNone && p.operatingPurchaseDebt.isNone && p.zeroValueFacts.isNone &&
    p.restrictedServiceAwards.isNone && p.investmentContract.isNone &&
    p.investmentContractPrice.isNone && p.investmentContractLots.isNone

private def assessIndividualFormation (input : Exchange) (priorCashSale : Bool := false)
    (unsettledForeignOwner : Option Nat := none) : Except FormationReview FormationResult := do
  let input := {input with relatedAcquisition := input.relatedAcquisition.map fun a =>
    match inferredWholeStockNotePrice input a with
    | some price => {a with separateNotePrice := some price, ratableCashExchange := none}
    | none => a}
  let nonlikeBoot := fun p => input.integration == .independent && barterContext input p && ineligibleBarterBoot p
  let input := if input.parties.any nonlikeBoot then
    {input with parties := input.parties.map fun p =>
      if nonlikeBoot p then
        let allowed := (p.propertyBarters.getD []).filterMap fun contract =>
          if contract.transferor.lossAllowed == some true &&
              p.lots.any (fun lot => lot.id == contract.surrenderedLot && lot.basis > lot.value) then
            some contract.surrenderedLot else none
        {p with allowableLossLots := (p.allowableLossLots ++ allowed).eraseDups}
      else p}
    else input
  for p in input.parties do
    if cashAssetSeller input p && !p.debtAllocation.isEmpty then
      let ids := p.debtAllocation.map Prod.fst
      if !ids.Nodup || (p.debtAllocation.map Prod.snd).sum != p.debt ||
          p.debtAllocation.any (fun (id,n) => !p.lots.any (fun l => l.id == id && n ≤ l.value)) then
        throw (review .invalid "cashPurchaseDebt" "§1001(b), Reg. §1.1001-2"
          "reconcile ordinary purchase-price debt to the gross price and identify each encumbered lot once")
    let standalonePrice := input.relatedAcquisition.any fun a =>
      a.owner == p.id && a.additionalTargetLots.isSome && a.standaloneTargetBlockPrices.isSome
    let closed := (p.earnouts.getD []).findSome? (fun e => e.closedLoss.map fun f => (e.lot,f))
    let denied := p.section267CashLossLots.getD []
    let contradictsClosingLoss := closed.any fun (lot,f) =>
      !p.allowableLossLots.Nodup || !denied.Nodup ||
      p.allowableLossLots.any (fun id => id != lot || !f.closingLossAllowed) ||
      denied.any (fun id => id != lot || f.closingLossAllowed)
    let invalidCashLoss := closed.isNone && !standalonePrice && !denied.isEmpty &&
      (!(cashAssetSeller input p || stocklessRightsPurchase input p false || nonlikeBoot p) || !denied.Nodup ||
        denied.any (fun id => p.allowableLossLots.contains id || !p.lots.any (fun l => l.id == id &&
          (l.basis > l.value || (p.expenseSchedule.isSome && l.basis > 0)))))
    if contradictsClosingLoss || invalidCashLoss then throw cashLossFacts
  let input ← if input.parties.any (fun p => rightsValue p > 0) then do
    let disjointMergerCompanionRights (p : Transferor) : Bool :=
      !input.foreignParty && input.international.isNone &&
      input.assetPlan.any fun m =>
        p.id != m.target && p.id != m.acquirer &&
        !m.shareholders.any (·.owner == p.id) &&
        !(input.courtPayments.getD []).any (fun r => r.debtor == p.id || r.creditor == p.id)
    let directMergerTargetWarrants (p : Transferor) : Bool :=
      !input.foreignParty && input.international.isNone && input.foreignAssetTransfer.isNone &&
      input.reorganizationPlan && (input.courtPayments.getD []).isEmpty &&
      !input.bankruptcyStockForDebt && input.courtG.isNone &&
      input.forwardTriangularMerger.isNone && input.reverseTriangularMerger.isNone &&
      input.typeBReorganization.isNone &&
      input.typeERecapitalization.isNone && input.typeFReorganization.isNone && input.triangularTypeCMerger.isNone &&
      input.assetPlan.any (fun m => p.id == m.target && m.shareholders.any (·.acquirerWarrants.isSome)) &&
      p.issuerPurchaseRights.any (fun r => r.stockRights == 0 && r.warrants > 0)
    let creditorWarrants (p : Transferor) : Nat :=
      ((input.courtPayments.getD []).filter (·.debtor == p.id) |>.map CourtPayment.warrantValue).sum
    let gEquityWarrants (p : Transferor) : Bool :=
      !input.foreignParty && input.international.isNone && input.foreignAssetTransfer.isNone &&
      input.reorganizationPlan && input.bankruptcyStockForDebt &&
      !(input.courtPayments.getD []).isEmpty &&
      input.forwardTriangularMerger.isNone && input.reverseTriangularMerger.isNone &&
      input.typeBReorganization.isNone &&
      input.typeERecapitalization.isNone && input.typeFReorganization.isNone && input.triangularTypeCMerger.isNone &&
      input.assetPlan.any (fun m => p.id == m.target && m.shareholders.any (·.acquirerWarrants.isSome)) &&
      p.issuerPurchaseRights.any (fun r => r.stockRights == 0 && r.warrants > 0)
    if (input.reorganizationPlan || input.assetPlan.isSome) && input.parties.any (fun p =>
        !disjointMergerCompanionRights p && !directMergerTargetWarrants p && !gEquityWarrants p &&
        rightsValue p > 0 && (p.issuerPurchaseRights.any (·.stockRights > 0) ||
        creditorWarrants p < rightsValue p)) then throw mergerGap
    if input.international.isSome then throw foreignInteraction
    pure {input with parties := input.parties.map fun p =>
      if directMergerTargetWarrants p then p
      else if gEquityWarrants p then {p with otherBoot := p.otherBoot + creditorWarrants p}
      else {p with otherBoot := p.otherBoot + rightsValue p}}
    else pure input
  validateInternational input
  let distributed := input.parties.flatMap fun p => p.distributedAssets.getD []
  if !(distributed.map (·.lot)).Nodup then
    throw (review .invalid "distributedLotIdentity" "§351(f), §311" "identify each distributed asset or allocated asset portion once")
  for p in input.parties do
    if p.expenseSchedule.any (fun s => s.obligations.any (fun o => (o.installmentPriceEvent.isSome || o.installmentAllocation.isSome) &&
        (p.purchaseNote.isNone || !o.conditional))) then
      throw (review .invalid "orphanConditionalReceipt" "§453, §1001" "attach a conditional price event to a contingent expense tranche in a financed sale")
    let creditorSource := fun id => (input.courtPayments.getD []).any fun r =>
      r.debtor == p.id && (r.proRataLot == some id || r.assets.any (·.lot == id) ||
        (input.reorganizationPlan && (r.commonWarrantAssets.getD []).any (·.lot == id)))
    if let some es := p.earnouts then
      if es.isEmpty || !(es.map (·.lot)).Nodup || !es.all (fun e => p.lots.any (·.id == e.lot)) ||
          (es.map (·.valuedRightAmount)).sum > p.otherBoot - rightsValue p || (es.map (earnoutAssumedDebt p.purchaseNote)).sum != p.debt ||
          (!p.debtAllocation.isEmpty && (!(p.debtAllocation.map Prod.fst).Nodup ||
            (p.debtAllocation.map Prod.snd).sum != p.debt ||
            p.debtAllocation.any (fun (id,n) => !p.lots.any (·.id == id) ||
              n != ((es.find? (·.lot == id)).map (earnoutAssumedDebt p.purchaseNote)).getD 0))) then
        throw (review .invalid "earnoutTrace" "§453, §351(b)" "identify every earnout lot and reconcile the rights and qualifying mortgage amounts to the consideration")
      let valuedCash := es.filterMap fun e => e.rightValue.bind (fun _ => e.fixedCashAtClosing.map (e.lot,·))
      let explicitCash := (valuedCash.map Prod.snd).sum
      let noteFace := p.purchaseNote.elim 0 PurchaseNote.principal
      let noteSharesPrice := valuedCash.any (fun (lot,_) =>
        p.purchaseNote.any (fun n => n.lots.any (fun r => r.lot == lot && r.principal > 0)))
      if explicitCash > p.cash || (valuedCash.length == p.lots.length && explicitCash != p.cash) ||
          (noteSharesPrice && noteFace+(es.map (·.valuedRightAmount)).sum > p.otherBoot-rightsValue p) then
        throw contingentClosingPriceIssue
      -- The traced fixed cash should not absorb note or stock consideration
      -- in a common price. A physically separate operating sale can use it.
      let unseparatedStock := p.stockValue+p.nonqualifiedPreferred > 0 &&
        valuedCash.any (fun (id,_) =>
          !es.any (fun e => e.lot == id && earnoutClosingStock p e > 0) &&
          !p.operatingPurchaseDebt.any (fun terms => terms.purchasedLots.any (·.contains id)))
      if noteSharesPrice || unseparatedStock then
        for (id,_) in valuedCash do
          if let (some e,some l) := (es.find? (·.lot == id),p.lots.find? (·.id == id)) then
            validateEarnoutRecords e (input.date/10000) l.value l.basis (requireCollectionRecords := false)
        throw contingentClosingPriceMissing
      let unsupportedClosedLoss := es.any (·.closedLoss.isSome) &&
          (es.length != 1 || p.lots.length != 1 || p.stockValue+p.debt+p.services+
            p.nonqualifiedPreferred+p.nonsecurityClaim+p.accruedInterest != 0 ||
            p.otherBoot != (es.map (·.valuedRightAmount)).sum || p.issuerDebtFacts.isSome ||
            p.issuerPurchaseRights.isSome || p.operatingPurchaseDebt.isSome || p.propertyBarters.isSome ||
            p.distributedAssets.isSome || input.bankruptcyStockForDebt || input.relatedAcquisition.isSome ||
            input.foreignParty || input.reorganizationPlan || input.integration != .independent ||
            p.lots.any (fun l => l.value != p.cash+p.otherBoot))
      if unsupportedClosedLoss || (p.purchaseNote.isSome && !tracedControlledPackage p) ||
          p.expenseSchedule.isSome || p.deductibleDebt > 0 ||
          input.international.isSome ||
          input.assetPlan.any (fun plan => plan.target == p.id || input.bankruptcyStockForDebt) ||
          (input.bankruptcyStockForDebt && ((input.courtPayments.getD []).isEmpty ||
            (input.reorganizationPlan && es.any (fun e => creditorSource e.lot)))) ||
          input.relatedAcquisition.any (fun a => a.owner == p.id && (a.separateCashPrice.isNone || es.any (·.lot == a.lot))) ||
          p.zeroValueFacts.any (fun fs => fs.any (fun f => match f.title with
            | .extinguished _ => es.any (·.lot == f.lot) | _ => false)) then throw contingentIssue
      for e in es do
        if let some l := p.lots.find? (·.id == e.lot) then
          let awaitingPrice := standaloneMissingEarnoutPrice p e && input.integration == .independent &&
            !input.bankruptcyStockForDebt && !input.reorganizationPlan && !input.foreignParty &&
            input.relatedAcquisition.isNone && input.assetPlan.isNone && input.founderTransfers.isEmpty
          if !input.bankruptcyStockForDebt || !creditorSource e.lot then
            match validateEarnout e (input.date/10000) l.value l.basis (requireCollectionRecords := false)
                (otherClosingConsideration := earnoutClosingStock p e) with
            | .ok () => pure ()
            | .error why =>
              if !awaitingPrice || why.code != "earnoutClosingPriceEvidence" then throw why
          if e.rightValue.isNone && !tracedControlledPackage p && !awaitingPrice then throw contingentIssue
    if let some assets := p.distributedAssets then
      if (assets.map (·.value)).sum != tangibleBoot p ||
          p.bootBasisToCorporation.any (· != (assets.map (·.basis)).sum) then
        throw (review .invalid "distributedAssetTotals" "§351(f), §311" "reconcile each distributed asset to the non-note property consideration and any supplied total basis")
    if let some note := p.purchaseNote then
      validatePurchaseNote note input.date (p.otherBoot - rightsValue p) (p.debt+p.deductibleDebt) (p.lots.map fun l => (l.id,l.value,l.basis))
      if p.debtAllocation.any (fun (id,counted) =>
          note.lots.any (fun l => l.lot == id && (counted > l.qualifyingDebt+l.otherDebt ||
            l.qualifyingDebt+l.otherDebt-counted > p.deductibleDebt))) then
        throw (review .invalid "noteDebtTrace" "§357, §453" "the per-lot purchase price and formation schedules allocate different assumed debts")
      if let some a := input.relatedAcquisition then
        if a.owner == p.id then
          if let some trace := a.jointNoteDistributedAssetLots then
            let assets := p.distributedAssets.getD []
            let ids := trace.map Prod.fst
            if assets.isEmpty || !ids.Nodup || ids.length != assets.length ||
                !(assets.map (·.lot)).Nodup || !assets.all (fun asset => ids.contains asset.lot) ||
                !trace.all (fun (_,lot) => p.lots.any (·.id == lot)) then throw jointNoteTraceIssue
            if (jointTargetNote input p a).isNone then throw splitNoteIssue
        if a.owner == p.id && a.separateNotePrice.isNone && (pureRedemptionNote input p a).isNone &&
            (a.separateCashPrice.isNone || !note.lots.any (fun f => f.lot == a.lot && !f.hasEconomicNoteTerms)) then
          if !a.ratableCashExchange.getD false then
            throw (review .missing "notePurchasePriceTrace" "§§304, 351, 453"
              "identify the independent stock price and allocation of cash and the purchaser note, or establish a joint price")
          if a.route != .ordinary && (jointTargetNote input p a).isNone then
            let issue := splitNoteIssue
            if let some bounds ← mixedJointNotePrice input p a note then
              return .pendingJointNotePrice bounds issue
            throw issue
      if p.zeroValueFacts.any (fun fs => fs.any (fun f => match f.title with
          | .extinguished _ => note.lots.any (fun l => l.lot == f.lot && l.hasEconomicNoteTerms)
          | _ => false)) then
        throw (review .invalid "extinguishedNoteSource" "§351, §453"
          "trace the financing and receipts to separately priced property actually conveyed")
    if let some s := p.expenseSchedule then
      match barterAndSeparateIssue p with
      | some (_, issue) => validateExpenses s input.date issue.deductibleDebt 0 (issue.lots.map (·.id))
      | none => validateExpenses s input.date p.deductibleDebt p.debt (p.lots.map (·.id))
  if let some a := input.relatedAcquisition then
    if a.jointNoteDistributedAssetLots.isSome &&
        !input.parties.any (fun p => p.id == a.owner && p.purchaseNote.isSome) then throw jointNoteTraceIssue
  let input ← if input.parties.any (fun p => p.zeroValueFacts.isSome || p.lots.any (fun l => l.value == 0)) then do
    checkTransferorIds input
    if input.cashUnderwritings.any (fun u => input.parties.any (fun p => p.lots.any (fun l => l.id == u.cashLot))) then
      throw (review .invalid "cashLotIdentity" "§351(a)" "underwriter cash lot duplicates an original lot")
    pure {input with parties := ← input.parties.mapM (prepareZeroValueLots input.date)}
    else pure input
  let x ← preparePreferred input
  if let some f := x.soleOwnerContribution then return ← assessSoleOwner x f
  if let ([p],[h]) := (x.parties,x.holdings) then
    if p.id == h.owner && !p.lots.isEmpty && p.lots.any (·.value > 0) &&
        p.stockValue+p.services+p.accruedInterest+p.nonsecurityClaim+p.nonqualifiedPreferred+
          p.cash+p.otherBoot+p.debt+p.deductibleDebt == 0 &&
        !x.reorganizationPlan && !x.bankruptcyStockForDebt && x.relatedAcquisition.isNone &&
        x.founderTransfers.isEmpty && x.cashUnderwritings.isEmpty && x.integration == .independent then
      throw (review .missing "existingOwnerContribution" "§351(a), Lessinger"
        "establish the shareholder's capital contribution and prior sole ownership, or identify the actual consideration")
  if let some payments := x.courtPayments then
    if !payments.isEmpty || !x.bankruptcyStockForDebt || x.bankruptcyStockUsed.any (· != 0) then
      return ← assessCourtAndStockPurchase x payments
  if let some merger := x.assetPlan then return ← assessMergerAndStockPurchase x merger
  if !(x.courtRetainedConsideration.getD []).isEmpty && (x.courtPayments.getD []).isEmpty then
    throw (review .invalid "courtAllocationWithoutPayment" "§351(e)(2)" "remaining consideration evidence requires a traced court payment")
  if x.courtG.isSome && (x.courtPayments.getD []).isEmpty then
    throw (review .missing "courtGPayments" "§368(a)(1)(G)" "trace the creditor exchanges under the proposed G reorganization")
  let x := if x.courtPayments.isSome then {x with bankruptcyStockUsed := some 0} else x
  -- Include any untraced barter owner before separating contract legs.
  if unsettledForeignOwner.isNone then
    if let some result ← stocklessOperatingCompanion x (maximumFailureOnly := true) then return result
  let legs := x.parties.map fun p =>
    if barterContext x p then
      match barterAndSeparateIssue p with
      | some (barter,issue) => (some barter,some issue)
      | none => if ordinaryBarter p || (failedControlLandBarter x p).isSome then (some p,none) else (none,some p)
    else (none,some p)
  let sellers := legs.filterMap Prod.fst
  let others := legs.filterMap Prod.snd
  if sellers.isEmpty then return ← assessOrdinaryLeg x priorCashSale (unsettledForeignOwner := unsettledForeignOwner)
  validateExchangeContext x priorCashSale
  let _ ← checkedFormationHoldings x
  let postings ← sellers.mapM (postBarters x)
  let rows := postings.flatMap Prod.fst
  let openContracts := postings.flatMap Prod.snd
  if others.isEmpty && x.cashUnderwritings.isEmpty then return .propertyBarters rows openContracts none
  let bought := sellers.flatMap fun p => p.lots.map fun l => (⟨p.id,l.exposure,l.value⟩ : Position)
  let remainder := {x with parties := others, existingAssets := x.existingAssets ++ bought}
  let companion ← captureLeg (do
    -- Only contracts whose full consideration was traced permit this
    -- ownership bound to omit a barter-only owner. A separately issued
    -- zero-FMV subscription remains in the remainder.
    let fixedRegister := unsettledForeignOwner.isNone && openContracts.isEmpty &&
      sellers.all (·.propertyBarters.isSome)
    if fixedRegister then
      if let some result ← stocklessOperatingCompanion remainder (maximumFailureOnly := true) then return result
    assessOrdinaryLeg remainder priorCashSale (fixedStocklessRegister := fixedRegister))
  return .propertyBarters rows openContracts (some companion)

def sharesBeforeIssue (closing issued : Nat) : Option Nat :=
  if issued ≤ closing then some (closing-issued) else none

/-- These service shares enter the closing tax ownership table. A restricted
award without an election stays outside that table until the later event. -/
def Transferor.electedServiceIssues (p : Transferor) : List IssuedClass :=
  (p.restrictedServiceAwards.getD []).filterMap fun a =>
    if a.validElection then some ⟨a.stockClass,a.shares,a.grantValue⟩ else none

def Transferor.hasTracedIssues (p : Transferor) : Bool :=
  p.nonsecurityClaim + p.accruedInterest + p.nonqualifiedPreferred == 0 &&
  p.datedSecurity.all (·.principalStock == 0) && p.preferredIssues.isEmpty &&
  (p.issuedClasses.map (·.value)).sum == p.stockValue &&
  ((p.restrictedServiceAwards.getD []).map (·.grantValue)).sum == p.services

/-- For reconstruction of an independent issuance, an identified preferred
share is outstanding stock whether §351(g) treats its receipt as boot or as
qualifying stock. This view is used only for the physical register. -/
private def physicalIssueRegister (x : Exchange) : Exchange :=
  if !(x.courtPayments.getD []).isEmpty || x.assetPlan.isSome then x else
  {x with parties := x.parties.map fun p => {p with
    stockValue := p.stockValue + (p.preferredIssues.map (·.value)).sum,
    issuedClasses := p.issuedClasses ++ p.preferredIssues.map (·.toIssuedClass),
    preferredIssues := []}}

/-- The earlier cash purchase can be reconstructed without a duplicate
share register when all the shares in a later separate issue are identified. -/
def StockSaleSeries304.hasTracedCompanionIssue (s : StockSaleSeries304) (x : Exchange) : Bool :=
  let x := physicalIssueRegister x
  s.purchasesBeforeCompanion == some true && x.parties.all Transferor.hasTracedIssues &&
    x.parties.any (fun p => p.stockValue + p.services > 0)

/-- Undo only the later, identified original issues. Creditor deliveries and
old-shareholder distributions allocate those shares to their final holders.
This table is the physical ownership after the cash purchases and before the
later issue, including a direct court exchange. Attributed §304 control still comes from the seller records. -/
def courtOpeningHoldings (x : Exchange) : Except FormationReview (List Holding) := do
  let invalid := review .invalid "courtOpeningShares" "§304(a), §351(a),(e)(2)"
    "issued and delivered shares must conserve the final holdings for every owner and class"
  let x := physicalIssueRegister x
  let payments := x.courtPayments.getD []
  if !x.parties.all Transferor.hasTracedIssues then
    throw (review .missing "preCourtShareIssues" "§304(a), §351(a),(e)(2)"
      "identify each actual issue block before reconstructing physical ownership at the earlier cash purchase")
  let transferred := payments.map fun r => (r.debtor,r.creditor,r.stockClass,r.shares)
  let transferred := transferred ++ x.assetPlan.elim [] (fun m => m.shareholders.map fun h =>
    (m.target,h.owner,m.stockClass,h.sharesReceived))
  let residual ← x.parties.mapM fun p => p.issuedClasses.mapM fun c => do
    let sent := (transferred.filterMap fun (src,_,cls,n) =>
      if src == p.id && cls == c.stockClass then some n else none).sum
    if sent > c.shares then throw invalid else return (p.id,c.stockClass,c.shares-sent)
  if transferred.any (fun (src,_,cls,n) => n > 0 &&
      !x.parties.any (fun p => p.id == src && p.issuedClasses.any (·.stockClass == cls))) then throw invalid
  let awards := x.parties.flatMap fun p => p.electedServiceIssues.map fun a => (p.id,a.stockClass,a.shares)
  let newShares := residual.flatten ++ awards ++ transferred.map fun (_,dst,cls,n) => (dst,cls,n)
  if newShares.any (fun (o,c,n) => n > 0 && !x.holdings.any (fun h => h.owner == o && h.stockClass == c)) then throw invalid
  let rows ← x.holdings.mapM fun h => do
    let issued := (newShares.filterMap fun (o,c,n) =>
      if o == h.owner && c == h.stockClass then some n else none).sum
    let some opening := sharesBeforeIssue h.shares issued | throw invalid
    return {h with shares := opening}
  return rows.filter (·.shares > 0)

/-- On an independent issue, changing the rights of the preferred shares can
change later recognition, while every earlier owner's class and vote count
depends only on the physical shares issued. -/
theorem courtOpeningHoldings_preferredTerms (x : Exchange) (change : PreferredIssue → PreferredIssue)
    (fixed : ∀ i, (change i).toIssuedClass = i.toIssuedClass)
    (court : x.courtPayments.getD [] = []) (plan : x.assetPlan = none) :
    courtOpeningHoldings {x with parties := x.parties.map fun p =>
      {p with preferredIssues := p.preferredIssues.map change}} = courtOpeningHoldings x := by
  simp only [courtOpeningHoldings, physicalIssueRegister, court, plan, List.isEmpty_nil,
    Bool.not_true, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    List.map_map, Function.comp_def, fixed]

/-- Remove only the separately priced cash-sale parcel, retaining the same
taxpayer for a later independent contribution and its actual filing. -/
def StockSaleSeries304.companionParty (s : StockSaleSeries304) (p : Transferor) : Option Transferor := do
  let some a := s.sales.find? (·.owner == p.id) | return p
  let sold := a.lot :: a.additionalTargetLots.getD []
  let lots := p.lots.filter (fun l => !sold.contains l.id)
  if lots.isEmpty then none else
    some {p with
      lots, cash := p.cash - a.separateCashPrice.getD 0,
      allowableLossLots := p.allowableLossLots.filter (· != a.lot)}

/-- Property for which a stock-only subscription supplies no second
target-stock purchase. Other issuers' securities may need a separate analysis. -/
private def ordinarySubscriptionAsset : Exposure → Bool
  | .operating _ | .money => true
  | _ => false

/-- A single integrated closing can include stock-only transferors alongside
several cash sellers. Validate the named owners against the target lots, the
actual consideration and the two complete ownership tables before testing
control separately for each seller. -/
private def seriesProprietaryGroup (x : Exchange) (s : StockSaleSeries304) (issuer buyer : Nat)
    (retained : List Nat) : Except FormationReview ProprietaryGroup304 := do
  let invalid := review .invalid "seriesProprietaryGroup" "§304(c)(2)(B), Reg. §1.304-5(b)"
    "reconcile the same-closing target lots, stock-only participants, retained interests and both ownership tables"
  let sellers := s.sales.map (·.owner)
  let participants := x.parties.map (·.id)
  if !retained.Nodup || !retained.all participants.contains || participants.contains issuer ||
      participants.contains buyer || participants.length ≤ sellers.length || s.relatedSales == some false ||
      s.purchasesBeforeCompanion == some true then throw invalid
  if s.timeline.isSome || !(s.corporateLinks.getD []).isEmpty || !(s.intermediaryBlocks.getD []).isEmpty ||
      s.sales.any (fun a => !(a.indirectOwnership.getD []).isEmpty) then throw combinedIssue
  let votes := fun (hs : List Holding) => (hs.map (fun h => h.shares*h.votesPerShare)).sum
  let holdings ← if x.distributions.isEmpty then pure x.holdings else checkedFormationHoldings x
  let lots ← x.parties.mapM fun p => do
    let cashSeller := sellers.contains p.id
    let targets := p.lots.filter fun l => l.exposure.stockIssuer? == some issuer
    let bundle := s.sales.any fun a => a.owner == p.id && a.additionalTargetLots.isSome
    if p.lots.length > 1 && ((cashSeller && !bundle) || p.lots.any (fun l =>
        l.exposure.stockIssuer? != some issuer && !ordinarySubscriptionAsset l.exposure)) then throw combinedIssue
    if p.lots.isEmpty || p.lots.any (·.value == 0) ||
        (targets.isEmpty && (cashSeller || retained.contains p.id || !p.lots.all (fun l => ordinarySubscriptionAsset l.exposure))) ||
        (!targets.isEmpty && (blockControl304 s.issuerBlocks [p.id]).value.owned == 0) then throw invalid
    let owned := holdings.filter fun h => h.owner == p.id && h.shares > 0
    let attributed := blockControl304 s.acquirerBlocks [p.id]
    if !targets.isEmpty && ((!owned.isEmpty && !retained.contains p.id) || (retained.contains p.id && attributed.value.owned == 0) ||
        votes owned * attributed.votes.outstanding > votes holdings * attributed.votes.owned) then throw invalid
    if !cashSeller then
      let nonStock := p.cash+p.otherBoot+p.debt+p.deductibleDebt
      if (!targets.isEmpty && (nonStock > 0 || p.expenseSchedule.isSome)) ||
          p.services+p.nonsecurityClaim+p.accruedInterest+
          p.nonqualifiedPreferred+rightsValue p > 0 || !p.preferredIssues.isEmpty || p.purchaseNote.isSome ||
          p.issuerDebtFacts.isSome || !(p.earnouts.getD []).isEmpty then throw combinedIssue
      if p.stockValue == 0 || p.stockValue + nonStock != (p.lots.map (·.value)).sum || owned.isEmpty ||
          (!targets.isEmpty && !retained.contains p.id) then throw invalid
    return targets.map fun l => (p.id,l.id)
  return ⟨lots.flatten,retained,s.issuerBlocks,s.acquirerBlocks⟩

def StockSellerResult.deemedSeller : StockSellerResult → Bool
  | .redemption r => r.priority.route == .brotherSister && r.exchangeTreatment == some false
  | _ => false

def missingDeemedCharacter := review .missing "deemedReportCharacter" "§304(a)(1), §302"
    "determine whether section 301 applies and creates a deemed contribution"

def StockSellerResult.deemedUncertainty : StockSellerResult → Option FormationReview
  | .pending why => some why
  | .redemption r => if r.priority.route == .brotherSister && r.exchangeTreatment.isNone
      then some missingDeemedCharacter else none
  | .ordinarySale _ => none

def jointSeriesFacts := review .invalid "jointSeriesIssueFacts" "§304(a)(1),(b)(3), §351(a)"
  "reconcile the common closing, deemed contributors, qualifying share classes, votes, prices and the full issue value"

private def jointSeriesTiming := review .missing "jointSeriesTiming" "§304(a)(1), Reg. §1.351-1(a)(1)"
  "identify the timing and share terms of the actual stock issue relative to each §301 deemed issue and redemption"

/-- Ownership immediately after the joint issue and before redemption. Shares
in this table use one common subdivision per physical share. It is used only
for control and reporting thresholds. The actual share blocks retain their
original share counts on the tax postings. -/
private def jointSeriesUnits (x : Exchange) (s : StockSaleSeries304) (issue : JointSeriesIssue304) : Nat :=
  match issue with
  | .recorded d _ => d
  | .atIssuePrice cls =>
    let classes := (x.parties.filterMap s.companionParty).flatMap (·.issuedClasses)
    match classes.find? (·.stockClass == cls) with
    | some c => (deemedShareUnits304 c.value c.shares 1).1
    | none => 1

def jointSeriesHoldings (x : Exchange) (owners : List Nat) (issue : JointSeriesIssue304) :
    Except FormationReview (List Holding) := do
  let some s := x.stockSaleSeries | throw jointSeriesFacts
  let physical ← checkedFormationHoldings x
  let actual := x.parties.filterMap s.companionParty
  let classes := actual.flatMap (·.issuedClasses)
  let prices ← owners.mapM fun owner => do
    let some p := x.parties.find? (·.id == owner) | throw jointSeriesFacts
    let some sale := s.sales.find? (·.owner == owner) | throw jointSeriesFacts
    let ids := sale.lot :: sale.additionalTargetLots.getD []
    let price := (p.lots.map (·.value)).sum
    if !ids.Nodup || !(p.lots.map (·.id)).Nodup || ids.length != p.lots.length ||
        !p.lots.all (fun l => ids.contains l.id) || price != p.cash then throw jointSeriesFacts
    return (owner,price)
  if owners.isEmpty || !owners.Nodup || (owners.length > 1 && s.simultaneousDeemedIssue == some false) then throw jointSeriesFacts
  if actual.any (fun p => !p.issuedClasses.isEmpty && (!p.hasTracedIssues ||
      !(p.issuedClasses.map (·.stockClass)).Nodup || p.issuedClasses.any (fun c =>
        !physical.any (fun h => h.owner == p.id && h.stockClass == c.stockClass && h.shares ≥ c.shares)))) || classes.any (fun c =>
      c.value == 0 || c.shares == 0 || classes.any (fun d => d.stockClass == c.stockClass &&
        d.value*c.shares != c.value*d.shares)) then throw jointSeriesFacts
  let (units,blocks) ← match issue with
    | .atIssuePrice cls => do
      let some c := classes.find? (·.stockClass == cls) | throw (review .missing "deemedClassPrice" "§304(a)(1), §351(a)"
        "identify an actual block at the deemed class price or supply the valued deemed share schedule")
      let some h := x.holdings.find? (·.stockClass == cls) | throw jointSeriesFacts
      let units := (deemedShareUnits304 c.value c.shares 1).1
      let bs := prices.map fun (owner,v) =>
        ((⟨owner,cls,(deemedShareUnits304 c.value c.shares v).2,h.votesPerShare⟩ : Holding),v)
      pure (units,bs)
    | .recorded d bs => pure (d,bs)
  if units == 0 || !(blocks.map (fun (h,_) => (h.owner,h.stockClass))).Nodup ||
      prices.any (fun (o,v) => ((blocks.filter (fun (h,_) => h.owner == o)).map Prod.snd).sum != v) ||
      blocks.any (fun (h,v) => !owners.contains h.owner || h.shares == 0 || v == 0 ||
        x.holdings.any (fun k => h.stockClass == k.stockClass && h.votesPerShare != k.votesPerShare) ||
        classes.any (fun c => c.stockClass == h.stockClass && h.shares*c.value != v*units*c.shares) ||
        blocks.any (fun (k,w) => k.stockClass == h.stockClass &&
          (k.votesPerShare != h.votesPerShare || k.shares*v != h.shares*w))) then throw jointSeriesFacts
  let mut table := x.holdings.map fun h => {h with shares := h.shares*units}
  for (h,_) in blocks do
    let same := fun k : Holding => h.owner == k.owner && h.stockClass == k.stockClass
    let prior := (table.find? same).elim 0 Holding.shares
    table := {h with shares := prior+h.shares} :: table.filter (fun k => !same k)
  return table

/-- Direct votes shown in the physical register are a lower bound for the
same seller's separately established §304 attributed vote fraction. -/
private def saleSnapshotCoversDirectVotes (r : SaleSnapshot304) : Bool :=
  let votes := fun rows : List Holding => (rows.map (fun h => h.shares*h.votesPerShare)).sum
  let attributed := (blockControl304 r.acquirerBlocks [r.owner]).votes
  votes (r.holdings.filter (·.owner == r.owner)) * attributed.outstanding ≤
    votes r.holdings * attributed.owned

private def assessStockSaleSeries (x : Exchange) (s : StockSaleSeries304) : Except FormationReview FormationResult := do
  checkTransferorIds x
  let ids := s.sales.map (·.owner)
  let parties := x.parties.map (·.id)
  let invalid := review .invalid "stockSaleSeriesFacts" "§304(a),(c), Reg. §1.304-2(b)"
    "reconcile the distinct sellers, corporations, ownership blocks and individual control fractions"
  let tableOwners := if s.proprietaryOwners.isSome then parties else ids
  if x.relatedAcquisition.isSome || ids.isEmpty ||
      (ids.length < 2 && (x.courtPayments.getD []).isEmpty) || !ids.Nodup || !parties.Nodup ||
      !validControlBlocks304 tableOwners s.issuerBlocks || !validControlBlocks304 tableOwners s.acquirerBlocks then throw invalid
  let some first := s.sales.head? | throw invalid
  if !ids.all parties.contains || ids.contains first.acquirer || ids.contains first.issuer ||
      first.issuer == first.acquirer then throw invalid
  if s.jointFormationIssue.isSome && s.proprietaryOwners.isNone then throw jointSeriesFacts
  let afterIssue := s.timeline.bind (·.salesAfterIndependentIssue)
  if let some later := afterIssue then
    if !later.Nodup || !later.all ids.contains || s.proprietaryOwners.isSome || s.purchasesBeforeCompanion.isSome ||
        !(x.courtPayments.getD []).isEmpty || !(physicalIssueRegister x).parties.any (fun p => p.stockValue+p.services > 0) then throw invalid
  let group ← s.proprietaryOwners.mapM (seriesProprietaryGroup x s first.issuer first.acquirer)
  let s := if group.isSome then {s with relatedSales := some true} else s
  let court := !(x.courtPayments.getD []).isEmpty
  let adjustedControl := x.qualified355ControlTable.isSome || x.distributor355.isSome ||
    x.ordinary355ControlTable.isSome
  -- The plan's §351(c)(2) control views do not identify the earlier physical
  -- §304 ownership. Here every seller must instead have a dated sale register.
  let separateCourtSales := court && (x.qualified355ControlTable.isSome || !x.distributions.isEmpty) &&
    s.timeline.isSome && s.purchasesBeforeCompanion == some true && group.isNone
  let separateDistributedSales := !court && !adjustedControl && !x.distributions.isEmpty &&
    s.timeline.isSome && s.purchasesBeforeCompanion == some true && afterIssue.isNone && group.isNone &&
    x.distributions.all (fun d => !ids.contains d.corporateTransferor && !ids.contains d.shareholder &&
      d.corporateTransferor != first.acquirer && d.shareholder != first.acquirer)
  let separateUnderwrittenSales := !court && !adjustedControl && !x.cashUnderwritings.isEmpty &&
    s.timeline.isSome && s.purchasesBeforeCompanion == some true && afterIssue.isNone && group.isNone &&
    x.cashUnderwritings.all (fun u => u.principalResale.isNone && (u.agent || u.transitory) &&
      !ids.contains u.purchaser && u.purchaser != first.acquirer)
  let groupDistributedSales := !court && !adjustedControl && !x.distributions.isEmpty &&
    group.isSome && afterIssue.isNone &&
    x.distributions.all (fun d =>
      !ids.contains d.corporateTransferor && !ids.contains d.shareholder &&
      !(s.proprietaryOwners.getD []).contains d.corporateTransferor &&
      !(s.proprietaryOwners.getD []).contains d.shareholder &&
      d.corporateTransferor != first.issuer && d.corporateTransferor != first.acquirer &&
      d.shareholder != first.issuer && d.shareholder != first.acquirer &&
      x.cashUnderwritings.all (fun u =>
        d.corporateTransferor != u.purchaser && d.shareholder != u.purchaser &&
        d.corporateTransferor != u.underwriter && d.shareholder != u.underwriter))
  let groupUnderwrittenSales := !court && !adjustedControl && !x.cashUnderwritings.isEmpty &&
    group.isSome && afterIssue.isNone &&
    x.cashUnderwritings.all (fun u => u.principalResale.isNone && (u.agent || u.transitory) &&
      !parties.contains u.purchaser && !parties.contains u.underwriter &&
      u.purchaser != first.issuer && u.purchaser != first.acquirer &&
      u.underwriter != first.issuer && u.underwriter != first.acquirer)
  let mixedSeller := x.parties.any (fun p => ids.contains p.id && p.lots.length > 1 && (s.companionParty p).isSome)
  if s.sales.any (fun a => a.potentialAcquiringSource.isSome || a.potentialIssuingSource.isSome || a.proprietaryGroup.isSome) ||
      ((mixedSeller || parties.length != ids.length) && group.isNone && s.purchasesBeforeCompanion != some true && afterIssue.isNone) || x.foreignParty ||
      x.international.isSome || x.soleOwnerContribution.isSome ||
      !x.founderTransfers.isEmpty ||
      (!x.cashUnderwritings.isEmpty && !separateUnderwrittenSales && !groupUnderwrittenSales) ||
      ((adjustedControl || !x.distributions.isEmpty) && !separateCourtSales && !separateDistributedSales && !groupDistributedSales) ||
      x.integration != .independent || s.sales.any (·.standaloneTargetBlockPrices.isSome) then throw combinedIssue
  if groupUnderwrittenSales then
    let norm ← underwritingIssuance x
    checkTransferorIds norm
  let saleDateHoldings ← if court then do
      if !x.bankruptcyStockForDebt || s.purchasesBeforeCompanion != some true ||
          (x.courtPayments.getD []).any (fun r => ids.contains r.debtor || r.debtor == first.acquirer) ||
          x.assetPlan.any (·.acquirer != first.acquirer) ||
          (x.courtTaxYears.getD []).any (fun y => y.successorRegister.any (·.acquirer != first.acquirer)) then throw invalid
      -- The dated path reads each validated snapshot directly and does not
      -- derive opening ownership from the later plan's physical register.
      if separateCourtSales then pure [] else
        let before ← courtOpeningHoldings x
        if before.isEmpty then throw invalid
        pure before
    else do
      if x.reorganizationPlan || x.assetPlan.isSome || x.bankruptcyStockForDebt || x.courtPayments.isSome ||
          x.courtG.isSome || x.courtRetainedConsideration.isSome || x.bankruptcyStockUsed.isSome then throw combinedIssue
      if separateDistributedSales || separateUnderwrittenSales then pure []
      else if mixedSeller || s.hasTracedCompanionIssue x || afterIssue.isSome then do
        let openingInput ← if groupDistributedSales then
            pure {x with holdings := ← checkedFormationHoldings x, distributions := []}
          else pure x
        courtOpeningHoldings openingInput
      else if groupDistributedSales then checkedFormationHoldings x
      else pure x.holdings
  if let some t := s.timeline then
    let invalidDate := review .invalid "saleTimeline304" "§304(a),(c), Reg. §1.304-2(b)"
      "identify the seller, actual closing date, physical shares and attributed ownership at each sale and at both endpoints"
    let snapshots := t.snapshots
    let datedOwners := snapshots.map (·.owner)
    let years := t.years.map (·.year)
    let dates := snapshots.map (·.date)
    let firstDate := dates.foldl min (dates.head?.getD x.date)
    if x.date/10000 != 2025 || snapshots.any (fun r => calendarDate r.date && (r.date/10000 < 2024 || (afterIssue.isSome && r.date/10000 > 2025))) then
      throw (review .scope "saleTimelineVersion" "§304(a), Reg. §1.304-2(b)"
        "the 2025 formation version covers dated domestic cash purchases beginning in calendar 2024")
    if !calendarDate x.date || !datedOwners.Nodup || datedOwners.length != ids.length ||
        !ids.all datedOwners.contains || !s.validTable t.finalIssuer || !s.validTable t.finalAcquirer ||
        snapshots.any (fun r =>
          let later := s.sellsAfterIssue r.owner
          let atPurchase := if later then x.holdings else saleDateHoldings
          !calendarDate r.date || (if later then r.date < x.date else r.date > x.date) ||
          ((separateCourtSales || separateDistributedSales || separateUnderwrittenSales) && (r.date == x.date || !saleSnapshotCoversDirectVotes r)) ||
          (afterIssue.isSome && (r.holdings.length != atPurchase.length || !atPurchase.all r.holdings.contains)) ||
          !s.validTable r.issuerBlocks || !s.validTable r.acquirerBlocks || r.holdings.isEmpty ||
          !(r.holdings.map (fun h => (h.owner,h.stockClass))).Nodup ||
          r.holdings.any (fun h => h.shares == 0 || r.holdings.any (fun k => h.stockClass == k.stockClass && h.votesPerShare != k.votesPerShare))) ||
        !(snapshots.filter (·.date == firstDate)).any (fun r =>
          r.issuerBlocks.length == s.issuerBlocks.length && s.issuerBlocks.all r.issuerBlocks.contains &&
          r.acquirerBlocks.length == s.acquirerBlocks.length && s.acquirerBlocks.all r.acquirerBlocks.contains) then throw invalidDate
    let validPools := match t.sourcePeriods with
      | some periods => years.isEmpty &&
        validEarningsPeriods304 dates periods.acquiring s.acquiringDividendBudget &&
        validEarningsPeriods304 dates periods.issuing s.issuingDividendBudget
      | none => years.Nodup && years.all (fun y => dates.any (fun d => d/10000 == y)) &&
        dates.all (fun d => years.contains (d/10000)) &&
        (t.years.map (·.acquiringBudget)).sum == s.acquiringDividendBudget &&
        (t.years.map (·.issuingBudget)).sum == s.issuingDividendBudget
    if !validPools then
      throw (review .invalid "saleYearPools304" "§304(b)(2), §316"
        "reconcile each corporation’s tax periods, dates and earnings with its own total")
  let tables := s.intermediaryBlocks.getD []
  let mut corporate := s.corporateLinks.getD []
  -- A measured corporation-to-corporation stake is common to this ownership
  -- snapshot, even if supplied on one legacy seller record. Repeated
  -- observations must agree as ratios. Seller stakes require identified blocks.
  for sale in s.sales do
    let links := sale.indirectOwnership.getD []
    if !(links.map (fun e => (e.holder,e.corporation))).Nodup then throw invalid
    for e in links do
      if !e.stake.valid || e.holder == e.corporation then throw invalid
      if !ids.contains e.holder && !ids.contains e.corporation then
        if let some prior := corporate.find? (fun r => r.holder == e.holder && r.corporation == e.corporation) then
          if !e.stake.sameRatio prior.stake then throw invalid
        else corporate := e :: corporate
      else if let some bs := tables.lookup e.corporation then
        if e.holder == sale.owner && !e.stake.sameRatio (blockControl304 bs [sale.owner]) then throw invalid
  let s := {s with corporateLinks := some corporate}
  if !(tables.map Prod.fst).Nodup || tables.any (fun (corp,blocks) =>
      ids.contains corp || corp == first.issuer || corp == first.acquirer || !s.validTable blocks) ||
      !((first.issuer,first.acquirer) :: corporate.map (fun e => (e.holder,e.corporation))).Nodup ||
      corporate.any (fun e => ids.contains e.holder || ids.contains e.corporation ||
        e.holder == e.corporation || !e.stake.valid) then throw invalid
  let issuerGroup := blockControl304 s.issuerBlocks ids
  let buyerGroup := blockControl304 s.acquirerBlocks ids
  let evaluate := fun (a : RelatedAcquisition) => do
    let some p := x.parties.find? (·.id == a.owner) | throw invalid
    let snap := s.snapshot a.owner
    let atIssuer := snap.elim s.issuerBlocks (·.issuerBlocks)
    let atBuyer := snap.elim s.acquirerBlocks (·.acquirerBlocks)
    if a.issuer != first.issuer || a.acquirer != first.acquirer ||
        (snap.isNone && !a.issuerInAcquirer.sameRatio first.issuerInAcquirer) ||
        !a.sellersInIssuer.sameRatio (blockControl304 atIssuer [a.owner]) ||
        !a.sellersInAcquirer.sameRatio (blockControl304 atBuyer [a.owner]) then throw invalid
    let some anchor := p.lots.find? (·.id == a.lot) | throw invalid
    let seller := p
    let blocks := p.lots
    let bundle := a.additionalTargetLots.isSome
    let lot ← if let some extra := a.additionalTargetLots then do
      let named := a.lot :: extra
      if extra.isEmpty || !named.Nodup || !(blocks.map (·.id)).Nodup ||
          named.length != blocks.length || !blocks.all (fun l => named.contains l.id &&
            l.value > 0 && l.exposure == anchor.exposure && calendarDate l.acquired &&
            l.acquired ≤ snap.elim x.date (·.date)) then throw invalid
      let datedIndependent := s.timeline.isSome && (s.purchasesBeforeCompanion == some true || afterIssue.isSome)
      if (group.isNone && !datedIndependent) || !a.debts.isEmpty || p.cash != (blocks.map (·.value)).sum ||
          a.separateCashPrice.any (· != p.cash) || a.separateNotePrice.isSome ||
          a.ratableCashExchange == some true || a.redemptionSchedule.isSome ||
          a.issuerSaleSchedule.isSome || a.retainedParentBasis.isSome || a.corporateDividend.isSome then
        throw combinedIssue
      let allowed := p.allowableLossLots
      let denied := p.section267CashLossLots.getD []
      if !(allowed ++ denied).Nodup || (allowed ++ denied).any (fun id =>
          !blocks.any (fun l => l.id == id && l.basis > l.value)) then throw cashLossFacts
      pure {anchor with value := p.cash, basis := (blocks.map (·.basis)).sum}
      else pure anchor
    -- The composite row runs seller-level control and redemption classification.
    -- It is never a source for recognized amounts on the actual target blocks.
    let p ← if bundle then pure {p with
      lots := [lot]
      section267CashLossLots := none
      allowableLossLots := if lot.basis > lot.value then [lot.id] else []}
      else if p.lots.length == 1 then pure p else do
      let rest := p.lots.filter (·.id != a.lot)
      if a.separateCashPrice.any (· != lot.value) then throw invalid
      if court || a.separateCashPrice.isNone || p.cash != lot.value || !rest.all (fun l => match l.exposure with
            | .operating _ => l.value > 0 | _ => false) ||
          (rest.map (·.value)).sum != p.stockValue + (p.preferredIssues.map (·.value)).sum ||
          p.services + p.otherBoot + p.nonqualifiedPreferred +
            p.deductibleDebt + p.debt + p.nonsecurityClaim + p.accruedInterest != 0 ||
          p.purchaseNote.isSome || p.expenseSchedule.isSome ||
          p.issuerDebtFacts.isSome || p.earnouts.isSome || p.issuerPurchaseRights.isSome ||
          p.investmentContract.isSome || p.propertyBarters.isSome || !p.debtAllocation.isEmpty then throw combinedIssue
      pure ({
        id := p.id, lots := [lot], cash := p.cash, stockValue := 0,
        allowableLossLots := p.allowableLossLots.filter (· == lot.id)} : Transferor)
    if lot.exposure.stockIssuer? != some a.issuer then throw invalid
    if lot.value == 0 || p.cash != lot.value || p.stockValue+p.nonqualifiedPreferred+p.otherBoot+
        p.services+p.nonsecurityClaim+p.accruedInterest+p.debt+p.deductibleDebt+rightsValue p != 0 ||
        !p.issuedClasses.isEmpty || !p.preferredIssues.isEmpty || p.issuerDebtFacts.isSome ||
        p.purchaseNote.isSome || p.earnouts.isSome || p.expenseSchedule.isSome ||
        (a.indirectOwnership.getD []).any (fun e => ids.contains e.corporation ||
          (ids.contains e.holder && (e.holder != a.owner || (tables.lookup e.corporation).isNone))) then throw combinedIssue
    let individual := {a with indirectOwnership := some (s.controlLinks a.owner [a.owner])}
    let groupLinks := s.controlLinks a.owner ids
    let controlsBoth := fun (issuer buyer : Control304) =>
      let edges := [⟨a.owner,a.issuer,issuer⟩,⟨a.owner,a.acquirer,buyer⟩] ++ groupLinks
      reachesCorporation edges a.issuer [a.owner] edges.length &&
        reachesCorporation edges a.acquirer [a.owner] edges.length
    let endpointControl := s.timeline.any fun t =>
      controlsBoth issuerGroup buyerGroup &&
        controlsBoth (blockControl304 t.finalIssuer ids) (blockControl304 t.finalAcquirer ids)
    let grouped := {a with
      sellersInIssuer := if endpointControl then issuerGroup else blockControl304 atIssuer ids,
      sellersInAcquirer := if endpointControl then buyerGroup else blockControl304 atBuyer ids,
      indirectOwnership := some groupLinks}
    let chosen := if s.relatedSales == some true then grouped else individual
    let chosen := {chosen with proprietaryGroup := group, additionalTargetLots := none}
    let one := {x with
      stockSaleSeries := none, relatedAcquisition := some chosen, parties := [p],
      date := snap.elim x.date (·.date), holdings := snap.elim saleDateHoldings (·.holdings), bankruptcyStockForDebt := false, bankruptcyStockUsed := none,
      reorganizationPlan := false, assetPlan := none, courtPayments := none, courtG := none,
      courtRetainedConsideration := none, courtTaxYears := none, distributions := [],
      cashUnderwritings := [],
      qualified355ControlTable := none, ordinary355ControlTable := none, distributor355 := none}
    -- The earlier-year entry is private to a documented domestic cash purchase.
    -- The surrounding formation still enters through the 2025 evaluator.
    let runSale := fun (z : Exchange) => assessIndividualFormation z (priorCashSale := snap.isSome && z.date/10000 == 2024)
    let result ← captureLeg (runSale one)
    if s.relatedSales.isNone && individual.route != grouped.route then
      let _ ← captureLeg (runSale {one with relatedAcquisition := some grouped})
      return (p.id, StockSellerResult.pending (review .missing "relatedSalesFinding" "Reg. §1.304-2(b)"
        "establish whether the sellers' stock purchases form a related series"))
    match result with
    | .relatedRedemption r =>
      if bundle then
        if r.priority.route == .brotherSister && r.exchangeTreatment == some false then
          -- §304(a)(1) deems a single contribution by the seller. Apply the
          -- §362(e)(2) aggregate test to that contribution and assign any cut
          -- among its actual loss blocks before computing filing categories.
          let postings ← settleDeemedTargetBlocks one.date seller.id p.cash
            (a.reduceDeemedStock.getD seller.reduceStock) blocks
          return (p.id, .redemption {r with
            purchasedTargetLotIds := some (blocks.map (·.id))
            acquiredLotBasis := some ((postings.map (·.corporateBasis)).sum)
            deemedLotCategories := none
            deemedTargetBlocks := some postings})
        if r.exchangeTreatment != some true then
          -- The deemed contribution and distribution can use different basis
          -- adjustments for distinct blocks. Keep classification and any fixed
          -- dividends without treating the aggregate placeholder as a basis result.
          return (p.id, .redemption {r with
            targetBasisReview := some combinedIssue, purchasedTargetLotIds := some (blocks.map (·.id)),
            acquiredLotBasis := none,
            sellerBasisAddedToAcquirerStock := none, directDeemedBasisBounds := none, deemedLotCategories := none,
            returnedBasis := none, gainAboveBasis := none,
            constructiveOwnershipBasis := none, remainingParentBasis := none,
            remainingParentBasisBounds := none, beforeRedemptionBasis := none,
            blockRecovery := none, corporateDividendBlocks := none, basisAdjustmentDate1059 := none})
        let slices := blocks.map fun l => (⟨l.id,l.value,l.basis,(l.value : Int)-l.basis⟩ : IssuerSaleSlice304)
        let amounts := targetPurchaseAmounts seller (r.acquiredLotBasis == some p.cash)
        return (p.id, .redemption {r with
          purchasedTargetBlocks := some slices
          purchasedTargetLotIds := some (blocks.map (·.id))
          targetPurchaseAmounts := some amounts})
      return (p.id, .redemption r)
    | .taxable _ [t] =>
      if bundle then
        let amounts := targetPurchaseAmounts seller true
        let sales := amounts.filterMap fun l =>
          l.recognized.map (fun n => (l.lot,n,l.proceeds))
        return (p.id, .ordinarySale {t with assetResults := sales, targetPurchaseAmounts := some amounts})
      return (p.id, .ordinarySale t)
    | .undeterminedLeg why => return (p.id, .pending why)
    | _ => throw combinedIssue
  let annual := s.currentYearOnly.getD false
  if annual && s.sales.any (fun a => a.acquiringAvailableEP.isSome || a.issuingAvailableEP.isSome) then throw invalid
  let fiscalBudget := review .invalid "seriesDividendBudget" "§304(b)(2), §316"
    "dividends attributed to these sales exceed an available corporate earnings and profits pool"
  let settleYear := fun (sales : List RelatedAcquisition) (budget : SaleYear304) => do
    let preliminary ← sales.mapM evaluate
    let characterized := preliminary.all fun (_,r) => match r with
      | .ordinarySale _ => true | .redemption p => p.exchangeTreatment.isSome | .pending _ => false
    let rows ← if !annual then pure preliminary else if !characterized then do
      -- Unknown §302 character can change the relative allocation. A zero or
      -- fully funded pool still determines amounts for the other, known sellers.
      let maximum := (x.parties.filter (fun p => sales.any (·.owner == p.id)) |>.map (·.cash)).sum
      let available (budget : Nat) := if budget == 0 || budget ≥ maximum then some budget else none
      sales.mapM fun a => evaluate {a with
        acquiringAvailableEP := available budget.acquiringBudget,
        issuingAvailableEP := available budget.issuingBudget}
      else do
      let prices := preliminary.map fun (_,r) => match r with
        | .redemption p => if p.exchangeTreatment == some false then p.priority.redemptionProperty else 0
        | _ => 0
      let total := prices.sum
      if total == 0 then pure preliminary else do
        let firstPool := min total budget.acquiringBudget
        let secondPool := min (total-firstPool) budget.issuingBudget
        (sales.zip prices).mapM fun (a,price) => do
          let firstDividend ← allocate firstPool price total
          let secondDividend ← allocate secondPool price total
          evaluate {a with acquiringAvailableEP := some firstDividend, issuingAvailableEP := some secondDividend}
    let postings := rows.filterMap fun (_,r) => match r with
      | .redemption p => some p | _ => none
    if (postings.filterMap (·.acquiringDividend)).sum > budget.acquiringBudget ||
        (postings.filterMap (·.issuingDividend)).sum > budget.issuingBudget then
      throw fiscalBudget
    return rows
  let rows ← if let some periods := s.timeline.bind (·.sourcePeriods) then do
    let preliminary ← s.sales.mapM evaluate
    let demands := preliminary.map fun (owner,r) =>
      let upper := (x.parties.find? (·.id == owner)).elim 0 (·.cash)
      let (amount,known) := match r with
        | .ordinarySale _ => (0,true)
        | .redemption p => match p.exchangeTreatment with
          | some true => (0,true)
          | some false => (p.priority.redemptionProperty,true)
          | none => (p.priority.redemptionProperty,false)
        | .pending _ => (upper,false)
      (⟨owner,(s.snapshot owner).elim 0 (·.date),amount,known⟩ : DividendDemand304)
    let finalRows ← if !annual then pure preliminary else do
      let first ← periodAllowances304 periods.acquiring demands
      let residual := demands.map fun r => r.afterFirst ((first.lookup r.owner).join)
      let second ← periodAllowances304 periods.issuing residual
      s.sales.mapM fun a => evaluate {a with
        acquiringAvailableEP := (first.lookup a.owner).join, issuingAvailableEP := (second.lookup a.owner).join}
    let within := fun (pools : List EarningsPeriod304) (dividend : RelatedPosting → Option Nat) =>
      pools.all fun pool => (finalRows.filterMap fun (owner,r) =>
        if (s.snapshot owner).any (pool.contains ·.date) then
          match r with | .redemption p => dividend p | _ => none
        else none).sum ≤ pool.availableEP
    if !within periods.acquiring (·.acquiringDividend) || !within periods.issuing (·.issuingDividend) then
      throw fiscalBudget
    pure finalRows
    else if let some t := s.timeline then do
    let byYear ← t.years.mapM fun y => settleYear (s.salesInYear y.year) y
    let results := byYear.flatten
    pure (ids.filterMap fun owner => (results.lookup owner).map (fun r => (owner,r)))
    else settleYear s.sales ⟨x.date/10000,s.acquiringDividendBudget,s.issuingDividendBudget⟩
  let companions := x.parties.filterMap s.companionParty
  let deemed := rows.filterMap fun (owner,r) => if r.deemedSeller then some owner else none
  if group.isSome then
    if let some why := rows.findSome? (fun (_,r) => r.deemedUncertainty) then
      return .stockPurchaseWithFormation (.stockSaleSeries rows) (.undeterminedLeg why)
  if s.jointFormationIssue.isSome && deemed.isEmpty then throw jointSeriesFacts
  if companions.isEmpty && x.cashUnderwritings.isEmpty then return .stockSaleSeries rows
  let parcels := s.sales.flatMap fun a =>
    let named := a.lot :: a.additionalTargetLots.getD []
    let p := x.parties.find? (·.id == a.owner)
    (p.toList.flatMap (·.lots)).filterMap fun l => if named.contains l.id then some (a.owner,l) else none
  if group.isSome && !deemed.isEmpty then
    let some issue := s.jointFormationIssue | return .stockPurchaseWithFormation (.stockSaleSeries rows) (.undeterminedLeg jointSeriesTiming)
    let (contributed,bought) := parcels.partition (fun (owner,_) => deemed.contains owner)
    let acquired := bought.map (fun (_,l) => (⟨first.acquirer,l.exposure,l.value⟩ : Position))
    let incoming := contributed.map (fun (owner,l) => (⟨owner,l.exposure,l.value⟩ : Position))
    let eligible := deemed.filter fun id => !x.parties.any (fun p => p.id == id && p.nominalForQualification)
    let formation ← captureLeg (do
      let norm ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
      let normCompanions := norm.parties.filterMap s.companionParty
      let atIssue ← jointSeriesHoldings norm deemed issue
      let units := jointSeriesUnits norm s issue
      let actual := {norm with
        holdings := atIssue,
        distributions := norm.distributions.map (fun d => {d with shares := d.shares * units}),
        stockSaleSeries := none, parties := normCompanions,
        existingAssets := x.existingAssets ++ acquired}
      formProportionate actual incoming eligible)
    return .stockPurchaseWithFormation (.stockSaleSeries rows) formation
  let purchased := (s.parcelsAtIssue parcels).map fun (_,l) => (⟨first.acquirer,l.exposure,l.value⟩ : Position)
  let remainder := {x with stockSaleSeries := none, parties := companions, existingAssets := x.existingAssets ++ purchased}
  let formation ← captureLeg (assessIndividualFormation remainder)
  return .stockPurchaseWithFormation (.stockSaleSeries rows) formation

/-- Transfer gains attributable to this branch, before §91. A loss or a
deduction question about a realized loss contributes no positive gain. -/
private def branchLotGains (result : FormationResult) (owner : Nat) :
    List (Nat × Option Nat) × List Nat := Id.run do
  let (qs,ts,ps) := match result with
    | .qualified qs => (qs,[],[])
    | .mixed qs ts => (qs,ts,[])
    | .taxable _ ts => ([],ts,[])
    | .pendingOutboundBasis ps qs ts => (qs,ts,ps)
    | _ => ([],[],[])
  let qualified := (qs.filter (·.owner == owner)).flatMap fun q =>
    q.lots.map fun l => (l.lot,some l.recognized)
  let pending := (ps.filter (·.owner == owner)).flatMap fun p =>
    p.lots.map fun l => (l.lot,some l.recognizedAtExchange)
  let taxable := (ts.filter (·.owner == owner)).flatMap fun t =>
    t.internationalSales.map fun l => (l.lot,if l.gainBeforeJurisdiction.any (· ≤ 0) then some 0
      else l.taxableUSGain.map Int.toNat)
  return (qualified ++ pending ++ taxable,(qualified ++ pending).map Prod.fst)

private def assessBranchTransfers (x : Exchange) (f : InternationalExchange) (branches : List BranchTransfer)
    (before : FormationResult) : Except FormationReview FormationResult := do
  let invalid := review .invalid "branchProperty" "§91(a), (c)" "identify each branch, owner and transferred lot once and reconcile ownership with the exchange"
  if !(branches.map (fun b => (b.owner,b.branch))).Nodup ||
      !(branches.flatMap (fun b => b.lots.map (fun id => (b.owner,id)))).Nodup then throw invalid
  let rows ← branches.mapM fun b => do
    let some o := f.owners.find? (·.owner == b.owner) | throw invalid
    let same := branches.filter (·.owner == b.owner)
    let votes := fun (table : List Holding) => (table.map (fun h => h.shares*h.votesPerShare)).sum
    let descriptions := b.lotDescriptions.getD []
    let w := b.ownershipAfter.votes
    if !(descriptions.map Prod.fst).Nodup || descriptions.any (fun (id,_) => !b.lots.contains id) ||
        b.lots.isEmpty || !b.lots.all (fun id => o.lots.any (·.lot == id)) ||
        (b.domesticCorporation && !o.usPerson) ||
        votes (x.holdings.filter (·.owner == b.owner))*w.outstanding > votes x.holdings*w.owned ||
        same.any (fun a => a.domesticCorporation != b.domesticCorporation || a.ownershipAfter != b.ownershipAfter ||
          a.otherDomesticUSShareholder != b.otherDomesticUSShareholder || a.shareholderPFIC != b.shareholderPFIC) ||
        branches.any (fun a => a.controlledForeignCorporation != b.controlledForeignCorporation) then throw invalid
    let (gains,qualifiedLots) := branchLotGains before b.owner
    let actual := (x.parties.find? (·.id == b.owner)).map (·.lots) |>.getD []
    let assets := actual.filterMap fun l => if b.lots.contains l.id then
      some (⟨l.id,l.value,l.basis,descriptions.lookup l.id⟩ : BranchAssetDisclosure) else none
    let classified := b.lots.all (fun lot => gains.any (·.1 == lot))
    let ordinarySale := match before with | .taxable .. => true | _ => false
    b.post x.date f.foreignAcquirer (b.lots.map fun id => (id,(gains.lookup id).join)) assets ordinarySale
      (if classified then some qualifiedLots else none)
  return .foreignBranchTransfer before rows

private def awardHoldingsAgree (x : Exchange) (record : List Holding) : Bool := Id.run do
  let grants := x.parties.flatMap fun p => (p.restrictedServiceAwards.getD []).map fun a => (p.id,a)
  let key := fun (h : Holding) => (h.owner,h.stockClass)
  if grants.isEmpty || !(record.map key).Nodup || !(x.holdings.map key).Nodup then return false
  if grants.any (fun (id,a) => !record.any (fun h => key h == (id,a.stockClass))) then return false
  let mut taxable : List Holding := []
  for h in record do
    let matching := grants.filterMap fun (id,a) => if key h == (id,a.stockClass) then some a else none
    if h.shares == 0 || (matching.map (·.shares)).sum > h.shares ||
        record.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare) then return false
    let unvested := ((matching.filter (fun a => !a.validElection)).map (·.shares)).sum
    if h.shares > unvested then taxable := {h with shares := h.shares - unvested} :: taxable
  return taxable.length == x.holdings.length && taxable.all x.holdings.contains

private def redemptionLoss (gain : Int) (allowed : Option Bool) : Option Int :=
  if gain ≥ 0 then some gain else allowed.map fun use => if use then gain else 0

def InKindRedemption.shareholderOutcome (r : InKindRedemption) (l : Lot) (holdings : List Holding) :
    RedemptionOutcome :=
  let value := r.propertyValueAtRedemption
  let departingGain := (value : Int) - r.redeemedBasis
  let directGain := (value : Int) - l.basis
  {
    contributor := r.contributor, departing := r.departing, deliveredLot := l.id, surrenderedBlock := r.redeemedBlock,
    contributorReceivesOldBlock := true, contributorStockBasis := some value, contributorStockAcquired := some r.redemptionDate,
    contributorRealized := directGain, contributorRecognized := redemptionLoss directGain r.contributorLossAllowed,
    departingRealized := some departingGain, departingRecognized := redemptionLoss departingGain r.departingLossAllowed,
    departingPropertyBasis := some value, departingPropertyAcquired := some r.redemptionDate, corporateBasisBeforeDistribution := none, corporateGain := some 0,
    finalHoldings := holdings.filter (·.owner != r.departing)}

def RedemptionOutcome.afterSeparateIssue (direct : RedemptionOutcome) (basis stockBasis acquired : Nat)
    (realized gain : Int) : RedemptionOutcome :=
  {direct with
    contributorReceivesOldBlock := false, contributorStockBasis := some stockBasis, contributorStockAcquired := some acquired,
    contributorRealized := realized, contributorRecognized := some gain,
    corporateBasisBeforeDistribution := some basis, corporateGain := some (direct.departingPropertyBasis.getD 0-basis)}

/-- When both readings are treated as exchanges, integration changes J’s and V’s
transactions while G conveys the same block for the same property. -/
theorem redemption_departing_stable (r : InKindRedemption) (l : Lot) (hs : List Holding)
    (b s a : Nat) (realized gain : Int) :
    let d := r.shareholderOutcome l hs
    let f := d.afterSeparateIssue b s a realized gain
    (f.departingRecognized,f.departingPropertyBasis,f.surrenderedBlock,f.finalHoldings) =
      (d.departingRecognized,d.departingPropertyBasis,d.surrenderedBlock,d.finalHoldings) := rfl

/-- With unchanged appreciation, a carryover corporate basis and full §351
nonrecognition, the two paths assign the same appreciation to different taxpayers. -/
theorem redemption_gain_attribution (r : InKindRedemption) (l : Lot) (hs : List Holding)
    (h : l.basis ≤ r.propertyValueAtRedemption) :
    let d := r.shareholderOutcome l hs
    let f := d.afterSeparateIssue l.basis l.basis l.acquired d.contributorRealized 0
    d.contributorRecognized = f.corporateGain.map (fun n => (n : Int)) ∧
      f.contributorRecognized = d.corporateGain.map (fun n => (n : Int)) := by
  simp [InKindRedemption.shareholderOutcome, RedemptionOutcome.afterSeparateIssue, redemptionLoss, h, Int.ofNat_sub h]

private def redemptionRegimeReview := review .gap "inKindRedemptionInteraction" "§351(a), §§301, 302, 304, 311, 355"
  "separate the overlapping ownership and consideration for the redemption, any §304 acquisition and the other distribution or reorganization"

private def redemptionCashReview := review .missing "redemptionCashSource" "§§1001, 302(a), 301(b); Kuper, 533 F.2d 152"
  "trace who transferred and received the equalizing cash and whether the cash funded the shareholder purchase or a distinct corporate payment"

private def redemptionExchangeReview := review .missing "redemptionExchangeFinding" "§302(b)–(d), §318"
  "establish the applicable exchange or distribution treatment using pre- and post-redemption attributed ownership"

private def redemptionCompanionTiming := review .missing "redemptionCompanionTiming" "§351(a), Reg. §1.351-1(a)(1)"
  "establish the separate companion issue and its ownership table immediately after the shareholder stock swap"

private def inKindDistribution (amount : Nat) (earnings availableBasis : Option Nat) : InKindDistributionPosting :=
  match earnings with
  | none => {amount,allocationReview := some (review .missing "redemptionDistributionEarnings" "§§301(c), 316"
      "establish the issuer earnings and profits available for this property distribution")}
  | some ep =>
    let dividend := min amount ep
    let excess := amount-dividend
    if excess == 0 then ⟨amount,some dividend,some 0,some 0,some 0,none⟩
    else match availableBasis with
      | some basis => ⟨amount,some dividend,some excess,some (min basis excess),some (excess-basis),none⟩
      | none => {
          amount
          dividend := some dividend
          nondividend := some excess
          allocationReview := some (review .missing "redemptionDistributionBasis" "§301(c)(2)–(3), Reg. §1.302-2(c)"
            "identify the basis to which the nondividend distribution applies and the remaining stock receiving any residual basis")}

private def obligationAtRedemption (r : InKindRedemption) : Except FormationReview (Option InKindObligationPosting) := do
  let inconsistent := review .invalid "inKindObligationFacts" "§§301, 316; Wall, 164 F.2d 462"
    "reconcile the unexercised purchase option or discharged primary duty to the contributor's obligation and the full property payment"
  let tracedCash := r.issuerCashForPurchaseDuty
  if tracedCash.any (fun n => n == 0 || n > r.equalizingCash || r.cashPaidToDeparting != some true ||
      !(r.purchaseTerms.any fun
        | .dischargedPrimaryObligation price _ => price == n
        | .declinedPurchaseOption => false)) then
    throw inconsistent
  match r.purchaseTerms with
  | some .declinedPurchaseOption =>
    if r.personalPurchaseObligation then throw inconsistent
    return none
  | some (.dischargedPrimaryObligation price availableEP) =>
    let matchesPaidPrice := match tracedCash with
      | some n => price == n
      | none => price == r.propertyValueAtRedemption ||
          (r.cashPaidToDeparting == some true && price ≤ r.equalizingCash)
    if !r.personalPurchaseObligation || price == 0 || !matchesPaidPrice then throw inconsistent
    let some earnings := availableEP | return some {
      distributionAmount := some price
      obligationReview := some (review .missing "inKindObligationEarnings" "§§301(c)(1), 316"
        "establish the earnings and profits available when the issuer paid the personal purchase duty")}
    let dividend := min price earnings
    let nondividend := price-dividend
    let remaining := if nondividend == 0 then none else some (review .missing "inKindObligationBasis" "§301(c)(2)–(3)"
      "identify the stock basis available against the constructive distribution exceeding earnings and profits")
    return some ⟨some price,some dividend,some nondividend,remaining⟩
  | none =>
    if !r.personalPurchaseObligation then return none
    return some {obligationReview := some (review .missing "inKindObligationDischarge" "§§301, 316; Wall, 164 F.2d 462"
      "establish whether the issuer's later redemption discharged the continuing shareholder's personal duty")}

/-- Reconstruct the shareholder swap's final register by removing the
nominal issue and substituting the actual shares acquired from the seller. -/
def inKindSwapHoldings (x : Exchange) (r : InKindRedemption) (nominalShares : Nat) : List Holding :=
  (x.holdings.filter (·.owner != r.departing)).map fun h =>
    if h.owner == r.contributor && h.stockClass == r.stockClass then
      {h with shares := h.shares - nominalShares + r.redeemedShares}
    else h

private def settleInKindDistribution (r : InKindRedemption) (row : RedemptionOutcome)
    (basis : Option Nat) : RedemptionOutcome :=
  let amount := if r.cashPaidToDeparting == some true then r.propertyValueAtRedemption+r.equalizingCash
    else r.propertyValueAtRedemption-r.equalizingCash
  if r.qualifies355 then
    let corporateGain := r.corporationNonrecognition355.bind fun qualifies =>
      if qualifies then some 0 else basis.map (r.propertyValueAtRedemption-·)
    let corporationReview := if r.corporationNonrecognition355.isSome then none else
      some (review .missing "redemptionSection355Corporate" "§355(c)–(f), §361(c)"
        "establish the distributing corporation’s separate nonrecognition treatment for the split-off")
    if r.equalizingCash > 0 && r.cashPaidToDeparting != some true then
      {row with
        departingRealized := none
        departingRecognized := none
        departingPropertyBasis := none
        departingPropertyAcquired := none
        corporateGain
        corporationReview
        redemptionReview := some redemptionCashReview}
    else
      let realized := (amount : Int)-r.redeemedBasis
      let recognized := min r.equalizingCash (max 0 realized).toNat
      let dividend := if recognized == 0 then some 0
        else match r.bootDividendEffect355 with
          | some false => some 0
          | some true => r.departingAvailableEP.map (min recognized)
          | none => none
      {row with
        departingRealized := some realized
        departingRecognized := some (recognized : Int)
        departingPropertyBasis := some (r.redeemedBasis+recognized-r.equalizingCash)
        departingPropertyAcquired := r.redeemedAcquired
        corporateGain
        corporationReview
        departingBootDividend := if r.equalizingCash == 0 then none else dividend
        departingBootGain := if r.equalizingCash == 0 then none else dividend.map (recognized-·)
        bootReview := if dividend.isSome then none else
          some (review .missing "redemptionSection356Dividend" "§356(a)(2), Reg. §1.356-1(c)"
            "determine dividend effect under attributed ownership and establish the shareholder’s ratable undistributed earnings and profits")
        redemptionReview := if r.redeemedAcquired.isSome then none else
          some (review .missing "redemptionSection355HoldingDate" "§1223(1), §358"
            "identify the acquisition date of the surrendered distributing-company block")}
  else if r.equalizingCash > 0 && r.cashPaidToDeparting.isNone then
    {row with departingRealized := none,departingRecognized := none,redemptionReview := some redemptionCashReview}
  else
    let exchange := r.exchangeTreatment302.orElse (fun _ =>
      (r.departingOwnership302.bind (·.exchange)).orElse (fun _ =>
        if r.attributedSharesAfter == 0 then some true else none))
    match exchange with
    | some true =>
      let gain := (amount : Int) - r.redeemedBasis
      {row with departingRealized := some gain, departingRecognized := redemptionLoss gain r.departingLossAllowed}
    | some false =>
      if r.equalizingCash > 0 && r.cashPaidToDeparting == some false then
        {row with departingRealized := none, departingRecognized := none, redemptionReview := some redemptionCashReview}
      else
        {row with
          departingRealized := none
          departingRecognized := none
          departingDistribution := some (inKindDistribution amount r.departingAvailableEP r.stockBasisAvailable301)}
    | none =>
      {row with departingRealized := none, departingRecognized := none,redemptionReview := some redemptionExchangeReview}

private def assessInKindRedemption (x : Exchange) (r : InKindRedemption) : Except FormationReview FormationResult := do
  let trace := review .invalid "inKindRedemptionTrace" "§351(a), §§302, 311"
    "reconcile the contributor, corporate issuers, single contributed stock lot, departed shareholder’s block, consideration and dates"
  validateExchangeContext x
  if x.integration != .independent || x.relatedAcquisition.isSome || x.stockSaleSeries.isSome ||
      x.international.isSome || x.assetPlan.isSome || x.reorganizationPlan ||
      x.bankruptcyStockForDebt || x.courtPayments.isSome || x.courtG.isSome || x.courtTaxYears.isSome ||
      x.courtRetainedConsideration.isSome || x.bankruptcyStockUsed.isSome || x.soleOwnerContribution.isSome ||
      (!x.distributions.isEmpty && (x.foreignParty ||
        x.distributions.any (fun d => d.corporateTransferor == r.contributor || d.corporateTransferor == r.departing ||
          d.corporateTransferor == r.acquirer || d.shareholder == r.contributor || d.shareholder == r.departing ||
          d.shareholder == r.acquirer ||
          x.cashUnderwritings.any (fun u => d.corporateTransferor == u.purchaser || d.shareholder == u.purchaser)))) ||
      x.qualified355ControlTable.isSome || x.distributor355.isSome ||
      x.ordinary355ControlTable.isSome || !x.founderTransfers.isEmpty ||
      (!x.cashUnderwritings.isEmpty && (x.foreignParty ||
        x.cashUnderwritings.any (fun u => u.principalResale.isSome || (!u.agent && !u.transitory) ||
          u.purchaser == r.contributor || u.purchaser == r.departing || u.purchaser == r.acquirer ||
          u.underwriter == r.contributor || u.underwriter == r.departing))) then
    throw redemptionRegimeReview
  let some p := x.parties.find? (·.id == r.contributor) | throw trace
  let ([l],[c]) := (p.lots,p.issuedClasses) | throw redemptionRegimeReview
  if p.cash+p.debt+p.deductibleDebt+p.otherBoot+p.nonqualifiedPreferred+p.services+p.nonsecurityClaim+p.accruedInterest != 0 ||
      !p.preferredIssues.isEmpty || p.purchaseNote.isSome || p.issuerPurchaseRights.isSome ||
      p.expenseSchedule.isSome || p.issuerDebtFacts.isSome || !(p.earnouts.getD []).isEmpty then throw redemptionRegimeReview
  let owner := x.holdings.find? fun h => h.owner == r.contributor && h.stockClass == r.stockClass
  let exiting := x.holdings.filter (·.owner == r.departing)
  let (some j,[g]) := (owner,exiting) | throw trace
  if r.contributor != p.id || r.departing == p.id || r.acquirer == r.sourceIssuer ||
      l.exposure.identity != .security r.sourceIssuer r.sourceIssue || r.contributedLot != l.id ||
      c.stockClass != r.stockClass || g.stockClass != r.stockClass || c.shares == 0 ||
      j.shares < c.shares || g.shares != r.redeemedShares || g.shares == 0 ||
      l.value == 0 || c.value != p.stockValue || c.value != l.value ||
      !calendarDate l.acquired || l.acquired > x.date || !calendarDate r.redemptionDate ||
      r.redemptionDate < x.date || r.redemptionDate/10000 != 2025 ||
      !(x.holdings.map (fun h => (h.owner,h.stockClass))).Nodup ||
      x.holdings.any (fun h => h.shares == 0 || x.holdings.any (fun k => h.stockClass == k.stockClass &&
        h.votesPerShare != k.votesPerShare)) then throw trace
  let commonShares := (x.holdings.map (·.shares)).sum
  let oneClass := x.holdings.all (fun h => h.stockClass == r.stockClass && h.votesPerShare > 0)
  let badOwnership := r.departingOwnership302.any fun o =>
    !o.valid || o.ownsAnyStockAfter != (r.attributedSharesAfter > 0) ||
    r.exchangeTreatment302.any (fun finding => o.exchange.any (· != finding)) ||
    (oneClass && (
      o.votesBefore.owned*commonShares < r.redeemedShares*o.votesBefore.outstanding ||
      o.commonBefore.owned*commonShares < r.redeemedShares*o.commonBefore.outstanding ||
      o.votesAfter.owned*(commonShares-r.redeemedShares) != r.attributedSharesAfter*o.votesAfter.outstanding ||
      o.commonAfter.owned*(commonShares-r.redeemedShares) != r.attributedSharesAfter*o.commonAfter.outstanding))
  if badOwnership || x.parties.any (·.id == r.departing) ||
      (r.cashPaidToDeparting == some false && r.equalizingCash > r.propertyValueAtRedemption) ||
      (r.attributedSharesAfter == 0 && r.exchangeTreatment302 == some false) ||
      (!r.qualifies355 && (r.corporationNonrecognition355.isSome || r.bootDividendEffect355.isSome)) ||
      r.redeemedAcquired.any (fun date => !calendarDate date || date > r.redemptionDate) then throw trace
  let duty ← obligationAtRedemption r
  let direct := r.shareholderOutcome l x.holdings
  let cashToDeparting := if r.cashPaidToDeparting == some true then r.equalizingCash else 0
  let cashFromDeparting := if r.cashPaidToDeparting == some false then r.equalizingCash else 0
  let directHoldings := inKindSwapHoldings x r c.shares
  let oldStockValue := r.propertyValueAtRedemption+cashToDeparting-cashFromDeparting
  let departingGain := (oldStockValue : Int)-r.redeemedBasis
  let adjustedPurchaseBasis := if r.issuerCashForPurchaseDuty.isSome &&
      duty.any (·.nondividendAmount != some 0) then none else some oldStockValue
  let swap := {direct with
    contributorStockBasis := adjustedPurchaseBasis, departingRealized := some departingGain,
    departingRecognized := redemptionLoss departingGain r.departingLossAllowed, finalHoldings := directHoldings}
  -- Wall and §301 characterize the cash independently supplied by the issuer.
  -- Under §§1001 and 1012 the seller receives that cash as part of the old
  -- block's price. The buyer also pays over the identified stock lot and any
  -- buyer-funded cash. The independently supplied cash and the cash paid toward
  -- the new basis offset when computing gain on the buyer's delivered stock.
  -- None of this attributes a separate corporate benefit to conduit-only stock.
  let directObligation := if r.character != .separateSteps then
    (duty.filter (·.distributionAmount.isSome)).map fun d =>
      (⟨r.contributor,r.acquirer,r.redemptionDate,d,
        r.issuerCashForPurchaseDuty.map fun _ => oldStockValue⟩ : DirectPurchaseObligationPosting)
    else none
  -- The cash ledger identifies the payment. If the same noncash stock
  -- passed through the issuer, Kuper and Wall leave its legal incidence
  -- dependent on whether the issuer was a conduit or used its own property.
  let directReview := if duty.any (·.distributionAmount.isSome) && r.issuerCashForPurchaseDuty.isNone then
    some (review .gap "integratedRedemptionDuty" "§§1001, 301; Wall, 164 F.2d 462"
      "determine whether the issuer used its own property or only routed the same shares as a conduit under Kuper, and trace the cash and property that actually satisfy the old-stock price")
    else if r.equalizingCash > 0 && r.cashPaidToDeparting.isNone then some redemptionCashReview
    else none
  if x.foreignParty then
    let why := missingInternationalFacts
    -- Values and title flows are known under the direct exchange view even
    -- without the participants' applicable United States tax treatment.
    let knownDirect := if r.character == .separateSteps || directReview.isSome then none else
      some {swap with
        contributorStockBasis := none
        contributorStockAcquired := none
        contributorRecognized := none
        departingRecognized := none
        departingPropertyBasis := none
        departingPropertyAcquired := none
        corporateGain := none}
    let paid := directObligation.map fun row => {row with
      payment := {distributionAmount := row.payment.distributionAmount, obligationReview := some why}}
    return .inKindRedemption r.character knownDirect none none
      (if r.character == .separateSteps then none else some (.undeterminedLeg why))
      (if r.character == .separateSteps then none else directReview.orElse (fun _ => some why))
      (if r.character == .shareholderExchange then none else some why) paid
  let others := x.parties.filter (·.id != r.contributor)
  let directCompanion ← if r.character == .separateSteps || (others.isEmpty && x.cashUnderwritings.isEmpty) then pure none
    else if r.companionIssueAfterSwap != some true then
      pure (some (.undeterminedLeg redemptionCompanionTiming))
    else some <$> captureLeg (assessIndividualFormation {x with
      inKindRedemption := none
      date := r.redemptionDate
      parties := others
      holdings := directHoldings})
  if r.character == .shareholderExchange then
    return .inKindRedemption r.character (if directReview.isNone then some swap else none) none none
      directCompanion directReview none directObligation
  let formal ← captureLeg (assessIndividualFormation {x with inKindRedemption := none})
  let rows := founderIssuanceRows formal
  let posted : Option (Nat × Nat × Nat × Int) := (do
      let q ← rows.1.find? (fun (q : Settlement) => q.owner == r.contributor)
      let parcel ← q.lots.find? (fun (b : BasisLot) => b.lot == l.id)
      return (parcel.corporateBasis,q.aggregateStockBasis,parcel.stockAcquired,(parcel.recognized : Int))).orElse fun _ => do
        let t ← rows.2.find? (fun (t : TaxableSettlement) => t.owner == r.contributor)
        let asset ← t.assetResults.find? (fun (row : Nat × Int × Nat) => row.1 == l.id)
        return (asset.2.2,t.stockCost,x.date,asset.2.1)
  let keepDirect := r.character == .unresolved && directReview.isNone
  let some (basis,stockBasis,acquired,gain) := posted |
    let why := match formal with
      | .undeterminedLeg issue => issue
      | _ => redemptionRegimeReview
    let partlyKnown := {direct with
      contributorReceivesOldBlock := false
      contributorStockBasis := none
      contributorStockAcquired := none
      contributorRealized := (l.value : Int)-l.basis
      contributorRecognized := none
      corporateGain := none
      purchaseObligation := duty}
    return .inKindRedemption r.character (if keepDirect then some swap else none)
      (some (settleInKindDistribution r partlyKnown none)) (some formal)
      directCompanion (if r.character == .unresolved then directReview else none) (some why) directObligation
  let independent := direct.afterSeparateIssue basis stockBasis acquired ((l.value : Int) - l.basis) gain
  let independent := settleInKindDistribution r {independent with purchaseObligation := duty} (some basis)
  return .inKindRedemption r.character (if keepDirect then some swap else none) (some independent)
    (some formal) directCompanion (if r.character == .unresolved then directReview else none) none directObligation

private def validateProprietaryGroup (x : Exchange) (a : RelatedAcquisition) (g : ProprietaryGroup304) :
    Except FormationReview Unit := do
  let invalid := review .invalid "proprietaryGroup304" "§304(c)(2)(B), Reg. §1.304-5(b)"
    "identify the issuer-stock transferors in the same transaction, their retained interests and both attributed stock tables"
  let owners := (g.stockTransfers.map Prod.fst).eraseDups
  let participants := (x.parties.map (·.id) ++ x.cashUnderwritings.map (·.purchaser)).eraseDups
  let targets := x.parties.flatMap fun p => p.lots.filterMap fun l =>
    if l.exposure.stockIssuer? == some a.issuer then some (p.id,l.id) else none
  if !targets.all g.stockTransfers.contains || !(g.stockTransfers.map Prod.snd).Nodup ||
      !g.stockTransfers.contains (a.owner,a.lot) || !g.proprietaryOwners.Nodup ||
      !g.proprietaryOwners.all owners.contains || !validControlBlocks304 participants g.issuerBefore ||
      !validControlBlocks304 participants g.acquirerAfter ||
      !(blockControl304 g.issuerBefore [a.owner]).sameRatio a.sellersInIssuer ||
      !(blockControl304 g.acquirerAfter [a.owner]).sameRatio a.sellersInAcquirer then throw invalid
  if x.stockSaleSeries.isSome || x.international.isSome || x.foreignParty || x.bankruptcyStockForDebt ||
      x.reorganizationPlan || x.integration != .independent || !x.founderTransfers.isEmpty ||
      !(a.indirectOwnership.getD []).isEmpty ||
      x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory) ||
        owners.contains u.purchaser || u.purchaser == a.acquirer || u.purchaser == a.issuer) then throw combinedIssue
  for owner in owners do
    let some p := x.parties.find? (·.id == owner) | throw invalid
    let ids := g.stockTransfers.filterMap fun (o,id) => if o == owner then some id else none
    if ids.any (fun id => !p.lots.any (fun l => l.id == id && l.exposure.stockIssuer? == some a.issuer)) ||
        (blockControl304 g.issuerBefore [owner]).value.owned == 0 then throw invalid
    let owned := x.holdings.filter (fun h => h.owner == owner && h.shares > 0)
    let physicalVotes := (owned.map (fun h => h.shares*h.votesPerShare)).sum
    let totalVotes := (x.holdings.map (fun h => h.shares*h.votesPerShare)).sum
    let stake := blockControl304 g.acquirerAfter [owner]
    if (owner != a.owner && owned.isEmpty) ||
        (!owned.isEmpty && (!g.proprietaryOwners.contains owner || stake.value.owned == 0)) ||
        physicalVotes*stake.votes.outstanding > totalVotes*stake.votes.owned then throw invalid
    if (owner == a.owner && p.lots.length != 1) || p.lots.any (fun l => !ids.contains l.id &&
        (!ordinarySubscriptionAsset l.exposure || l.value == 0)) ||
        p.debt+p.deductibleDebt+p.otherBoot+p.services+p.nonqualifiedPreferred+
        p.nonsecurityClaim+p.accruedInterest != 0 || p.purchaseNote.isSome || !p.preferredIssues.isEmpty ||
        p.issuerDebtFacts.isSome || p.issuerPurchaseRights.isSome || p.expenseSchedule.isSome then throw combinedIssue
    let value := (p.lots.map (·.value)).sum
    if owner == a.owner then
      if p.cash != value || p.stockValue != 0 then throw combinedIssue
    else if p.stockValue != value || p.cash != 0 || !g.proprietaryOwners.contains owner then throw invalid

private def abandonmentRows (x : Exchange) : Except FormationReview (List AbandonmentPosting) := do
  let invalid := review .invalid "abandonmentFacts" "§165(a),(c),(g), Reg. §§1.165-2, 1.165-5(i)"
    "reconcile the abandoned lot, title date, unrecovered basis, property use and absence of consideration or debt relief"
  let mut rows := []
  for p in x.parties do
    let fs := p.zeroValueFacts.getD []
    let surrendered := fs.filter fun f => f.title matches .abandoned ..
    if surrendered.isEmpty && p.abandonmentDeductibleDebt.isNone then continue
    let ids := surrendered.map (·.lot)
    if let some sources := p.abandonmentDeductibleDebt then
      if ids.isEmpty || !(sources.map Prod.fst).Nodup || (sources.map Prod.snd).sum != p.deductibleDebt ||
          sources.any (fun (id,n) => n == 0 || ids.contains id || !p.lots.any (·.id == id)) then throw invalid
    for f in surrendered do
      let .abandoned d use fiscalYearEnd := f.title | continue
      let some l := p.lots.find? (·.id == f.lot) | throw invalid
      if fiscalYearEnd.any (fun e => !calendarDate e || calendarDate (e+1) || e < d || e ≥ d+10000) then throw invalid
      if (p.debt > 0 && p.debtAllocation.isEmpty) || (p.deductibleDebt > 0 && p.abandonmentDeductibleDebt.isNone) then
        throw (review .missing "abandonmentDebtSource" "§165(a), Reg. §1.165-5(i)"
          "identify property bearing the assumed debt to establish an uncompensated surrender")
      if l.value != 0 || !(fs.map (·.lot)).Nodup ||
          p.debtAllocation.any (fun (id,n) => id == l.id && n > 0) ||
          p.purchaseNote.any (fun n => n.lots.any (fun row => row.lot == l.id && row != FinancedLot.unfinanced l.id)) ||
          p.earnouts.any (fun es => es.any (·.lot == l.id)) then throw invalid
      validateZeroHistory x.date d l f.priorLoss
      let operating := match l.exposure with | .operating _ => true | _ => false
      match use with
      | .business lossDate =>
        if fiscalYearEnd.isSome || !operating || !calendarDate lossDate || lossDate < l.acquired || lossDate > x.date ||
            f.priorLoss.any (·.date > lossDate) then throw invalid
      | .personalUse => if fiscalYearEnd.isSome || !operating then throw invalid
      | .investmentStock => if l.exposure.stockIssuer?.isNone then throw invalid
      | .domesticCorporateStock a =>
        if l.exposure.stockIssuer?.isNone || !a.direct.valid || !a.operatingReceipts.valid then throw invalid
      rows := rows ++ [abandonmentPost p.id l d use fiscalYearEnd]
    validateLotDebt p
  return rows

/-- Keep the issued stock, services and other consideration of an owner with
an abandoned parcel. A person with only an abandonment supplies no property
to the §351 control group. All preexisting holdings stay in the denominator. -/
def withoutAbandonments (x : Exchange) (rows : List AbandonmentPosting) : Exchange := Id.run do
  let mut parties := []
  let mut active := []
  for p in x.parties do
    let ids := (rows.filter (·.owner == p.id)).map (·.lot)
    if ids.isEmpty then
      parties := parties ++ [p]
      active := active ++ [p]
      continue
    let q := {p with
      lots := p.lots.filter (fun l => !ids.contains l.id),
      zeroValueFacts := p.zeroValueFacts.map (fun fs => fs.filter (fun f => !ids.contains f.lot)),
      abandonmentDeductibleDebt := none,
      allowableLossLots := p.allowableLossLots.filter (fun id => !ids.contains id),
      debtAllocation := p.debtAllocation.filter (fun (id,_) => !ids.contains id),
      purchaseNote := p.purchaseNote.map (fun n => {n with lots := n.lots.filter (fun l => !ids.contains l.lot)})}
    parties := parties ++ [q]
    if !(q.zeroValueFacts.getD []).isEmpty || !q.allowableLossLots.isEmpty || q.nonexcepted358hAmount.isSome ||
        q.transferredBusinessException.isSome || q.investmentContract.isSome || q.avoidance || !q.lots.isEmpty || q.stockValue+q.cash+q.otherBoot+q.services+q.nonsecurityClaim+
        q.accruedInterest+q.nonqualifiedPreferred+q.debt+q.deductibleDebt > 0 || !q.issuedClasses.isEmpty ||
        !q.preferredIssues.isEmpty || q.issuerDebtFacts.isSome || q.issuerPurchaseRights.isSome ||
        q.expenseSchedule.isSome || q.propertyBarters.isSome || q.restrictedServiceAwards.isSome ||
        q.investmentContractLots.isSome || q.investmentContractPrice.isSome || q.distributedAssets.isSome ||
        q.section267CashLossLots.isSome || q.bootBasisToCorporation.isSome || q.earnouts.isSome ||
        q.purchaseNote.isSome || !q.debtAllocation.isEmpty then active := active ++ [q]
  return {x with parties := if active.isEmpty then parties else active}

private def operatingPurchaseTerms := review .invalid "operatingPurchaseTerms" "§1001(b), Reg. §1.1001-2(a)"
  "reconcile the independently purchased operating parcels, cash, third-party loans and expense consideration"

def conduitSwapHoldings (x : Exchange) (r : StockConduitRedemption) : List Holding :=
  let votes := (x.holdings.find? (·.owner == r.departing)).elim 0 (·.votesPerShare)
  let holders := x.holdings.filter (·.owner != r.departing)
  let participants := (r.blocks.map (·.owner)).filter (· != r.departing)
  let owners := ((holders.map (·.owner)) ++ participants).eraseDups
  owners.map fun owner =>
    ⟨owner,r.stockClass,
      (holders.find? (·.owner == owner)).elim 0 (·.shares) +
      (r.blocks.find? (·.owner == owner)).elim 0 (·.redeemedSharesReceived),votes⟩

/-- A separately identified investor keeps its actual voting block through
the conduit swap. The subsequent issue may use the adjusted register without
assigning any of the redeemed shares to that investor. -/
theorem conduitSwapHoldings_keepsIndependentHolder (x : Exchange) (r : StockConduitRedemption)
    (h : Holding)
    (recorded : ((x.holdings.filter (·.owner != r.departing)).find? (·.owner == h.owner)) = some h)
    (independent : (r.blocks.find? (·.owner == h.owner)) = none)
    (sameClass : r.stockClass = h.stockClass)
    (sameVotes : (x.holdings.find? (·.owner == r.departing)).elim 0 (·.votesPerShare) = h.votesPerShare) :
    h ∈ conduitSwapHoldings x r := by
  have belongs := List.mem_of_find?_eq_some recorded
  unfold conduitSwapHoldings
  apply List.mem_map.mpr
  refine ⟨h.owner, ?_, ?_⟩
  · simp only [List.mem_eraseDups, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨h,belongs,rfl⟩)
  · simp [recorded, independent, sameClass, sameVotes]

def conduitDirectPostings (r : StockConduitRedemption) : Option (List ConduitDirectPosting) :=
  r.directValues.map fun values => values.map fun v =>
    let basis := (r.blocks.find? (·.owner == v.owner)).bind (·.basis)
    let realized := v.acquiredStockValue-v.buyerCashPaid
    ⟨v.owner,v.acquiredStockValue,realized,
      basis.bind fun b => redemptionLoss ((realized : Int)-b) v.lossAllowed⟩

private def conduitDistributionPost (r : StockConduitRedemption) (issue : FormationResult)
    (facts : ConduitDistributionFacts) : ConduitDistributionPosting :=
  let (qualified,taxable) := founderIssuanceRows issue
  let bases := r.blocks.mapM fun block =>
    ((qualified.find? (fun (q : Settlement) => q.owner == block.owner)).bind fun q =>
      (q.lots.find? (fun (b : BasisLot) => b.lot == block.lot)).map (·.corporateBasis)).orElse fun _ => do
      let t ← taxable.find? (fun (t : TaxableSettlement) => t.owner == block.owner)
      let asset ← t.assetResults.find? (fun (row : Nat × Int × Nat) => row.1 == block.lot)
      return asset.2.2
  let cashBasis := facts.capitalContributionBasisIncrease.orElse (fun _ => if r.equalizingCash == 0 then some 0 else none)
  let corporateBasis := bases.bind fun amounts => cashBasis.map (amounts.sum+·)
  let gain := (facts.distributedStockValue : Int)-facts.departingStockBasis
  ⟨corporateBasis,corporateBasis.map (facts.distributedStockValue-·),facts.departingStockBasis,
    facts.distributedStockValue,r.redemptionDate,
    if facts.exchangeTreatment302 then some gain else none,
    if facts.exchangeTreatment302 then redemptionLoss gain facts.departingLossAllowed else none,
    if facts.exchangeTreatment302 then none else
      some (inKindDistribution facts.distributedStockValue facts.availableEP facts.stockBasisAvailable301),
    if corporateBasis.isSome then none else
      some (review .missing "conduitRedemptionBasis" "§§311(b), 362, 1016"
        "establish the basis of every distributed stock block and any separate basis increase from the corporate cash payment")⟩

private def assessStockConduitRedemption (x : Exchange) (r : StockConduitRedemption) :
    Except FormationReview FormationResult := do
  validateExchangeContext x
  let table := x.holdings
  let votes := (table.find? (·.owner == r.departing)).elim 0 (·.votesPerShare)
  let issue := review .invalid "stockConduitTrace" "§§1001, 301, 351; Kuper, 533 F.2d 152"
    "reconcile the contributed stock blocks, their ultimate recipients, the departed shareholder’s entire block, and the separate cash distribution"
  if r.acquirer == r.sourceIssuer || r.redeemedShares == 0 || r.sourceSharesOutstanding == 0 ||
      !calendarDate r.redemptionDate || r.redemptionDate < x.date || r.redemptionDate / 10000 != 2025 ||
      (r.blocks.map (·.shares)).sum != r.sourceSharesOutstanding ||
      (r.blocks.map (·.redeemedSharesReceived)).sum != r.redeemedShares ||
      !(table.map (·.owner)).Nodup || table.any (fun h => h.shares == 0) ||
      !(r.blocks.map (·.owner)).Nodup || !(r.blocks.map (·.lot)).Nodup ||
      r.blocks.any (fun b => b.shares == 0 ||
        ((b.owner == r.departing) != (b.redeemedSharesReceived == 0))) ||
      !r.blocks.any (·.owner == r.departing) ||
      !(table.filter (·.owner == r.departing) |>.any (fun h =>
        h.stockClass == r.stockClass && h.shares == r.redeemedShares)) ||
      table.any (fun h => h.stockClass != r.stockClass || h.votesPerShare == 0 || h.votesPerShare != votes) ||
      r.constructiveDividends.any (fun rows => !(rows.map (·.owner)).Nodup ||
        (rows.map (·.amount)).sum != r.equalizingCash ||
        rows.any (fun row => row.amount == 0 || !table.any (·.owner == row.owner))) then throw issue
  if r.directValues.any (fun rows =>
      !(rows.map (·.owner)).Nodup || rows.any (fun row =>
        row.buyerCashPaid > row.acquiredStockValue ||
        !r.blocks.any (fun block => block.owner == row.owner && block.owner != r.departing))) ||
      r.separateDistribution.any (fun facts =>
        facts.capitalContributionBasisIncrease.any (· > r.equalizingCash)) then throw issue
  let participants := r.blocks.map (·.owner)
  let others := x.parties.filter (fun p => !participants.contains p.id)
  let domestic := !x.foreignParty && x.international.isNone
  let isolated := x.integration == .independent &&
    x.relatedAcquisition.isNone && x.inKindRedemption.isNone && x.soleOwnerContribution.isNone &&
    x.stockSaleSeries.isNone && !x.reorganizationPlan && x.assetPlan.isNone && !x.bankruptcyStockForDebt &&
    x.courtPayments.isNone && x.forwardTriangularMerger.isNone && x.reverseTriangularMerger.isNone && x.typeBReorganization.isNone && x.typeERecapitalization.isNone && x.typeFReorganization.isNone && x.triangularTypeCMerger.isNone && x.foreignAssetTransfer.isNone &&
    (x.distributions.isEmpty || (domestic && x.distributions.all (fun d =>
      !participants.contains d.corporateTransferor && !participants.contains d.shareholder &&
      d.corporateTransferor != r.acquirer && d.shareholder != r.acquirer &&
      !x.cashUnderwritings.any (fun u => d.corporateTransferor == u.purchaser || d.shareholder == u.purchaser)))) &&
    x.qualified355ControlTable.isNone &&
    x.founderTransfers.isEmpty &&
    (x.cashUnderwritings.isEmpty || (domestic && x.cashUnderwritings.all (fun u =>
      u.principalResale.isNone && (u.agent || u.transitory) &&
      !participants.contains u.underwriter && !participants.contains u.purchaser)))
  -- A documented later contribution to the domestic issuer can bring new
  -- property within United States tax jurisdiction. Its separate register
  -- contains no party to the shareholder swap.
  let identifiedLaterIssue := r.character == .shareholderExchange && !others.isEmpty &&
    r.companionIssueAfterSwap == some true
  let separateInboundRegister := identifiedLaterIssue &&
    x.international.any (fun f => !f.foreignAcquirer && !f.owners.isEmpty &&
      f.owners.all (fun o => !participants.contains o.owner))
  let laterInbound := separateInboundRegister && r.foreignScopeConfinedToLaterIssue == some true
  let missingForeign := if x.foreignParty && x.international.isNone ||
      identifiedLaterIssue && x.international.any (fun f => !f.foreignAcquirer && f.owners.isEmpty) ||
      separateInboundRegister && r.foreignScopeConfinedToLaterIssue.isNone then
    some {missingInternationalFacts with message :=
      "identify the parties, issuer jurisdiction and US taxability of the shareholder swap separately from any later contribution"}
    else none
  let directRegime := missingForeign.orElse fun _ =>
    if !isolated || !(domestic || laterInbound) then some redemptionRegimeReview else none
  let directTaxReview := if domestic then none else directRegime
  let directCompanion ← if r.character == .separateSteps then pure none
    else if let some why := directRegime then pure (some (.undeterminedLeg why))
    else if others.isEmpty && x.cashUnderwritings.isEmpty then pure none
    else if r.companionIssueAfterSwap != some true || r.character != .shareholderExchange then
      pure (some (.undeterminedLeg redemptionCompanionTiming))
    else some <$> captureLeg (assessIndividualFormation {x with
      stockConduitRedemption := none
      date := r.redemptionDate
      parties := others
      holdings := conduitSwapHoldings x r})
  if r.character == .shareholderExchange then
    if x.parties.any (fun p => participants.contains p.id) then throw issue
    return .stockConduitRedemption r none directCompanion none directTaxReview
  let separateScope := missingForeign.orElse fun _ =>
    if !isolated || !domestic then some redemptionRegimeReview else none
  let separate ← captureLeg (do
    if let some why := separateScope then throw why
    if !r.blocks.all (fun b => x.parties.any (fun p => p.id == b.owner &&
        p.stockValue > 0 && !p.issuedClasses.isEmpty &&
        p.cash+p.otherBoot+p.debt+p.deductibleDebt+p.services+p.nonqualifiedPreferred+
          p.nonsecurityClaim+p.accruedInterest == 0 &&
        p.lots.any (fun l => l.id == b.lot && l.exposure.identity == .security r.sourceIssuer r.sourceIssue &&
          b.basis.all (· == l.basis)))) then
      throw (review .missing "independentRedemptionIssue" "§351(a), §368(c)"
        "trace the earlier completed stock-for-property issue and the immediate post-issue cap table")
    assessIndividualFormation {x with stockConduitRedemption := none})
  let distribution := r.separateDistribution.bind fun facts =>
    if domestic then some (.inl (conduitDistributionPost r separate facts)) else separateScope.map Sum.inr
  return .stockConduitRedemption r (some separate) directCompanion distribution directTaxReview

private def AcquiredClaimFinding.allStock (f : AcquiredClaimFinding) : List IssuedClass :=
  f.claimStock :: f.earnedInterestStock.toList

private def acquiredClaimFindingIssue := review .invalid "acquiredClaimFinding" "§351(a), (d)(2)–(3)"
  "reconcile the independently documented claim, obligation and closing to the entire purchased slice, separate earned-interest shares, and actual outstanding common shares"

private def Transferor.acquiredFindings (p : Transferor) :=
  p.issuerDebtFacts.bind (·.acquiredClaimFindings)

private def Transferor.acquiredStockLedger (p : Transferor) :=
  p.issuerDebtFacts.bind (·.acquiredClaimStockLedger)

private def Transferor.purchasedTaxableAllocations (p : Transferor) :=
  p.issuerDebtFacts.bind (·.purchasedClaimTaxableAllocations)

private def invalidPurchasedClaimAllocation := review .invalid "purchasedClaimTaxableAllocation" "§§1001, 1011, 1016"
  "match the dated taxable claim to its distinct nonsecurity obligation and reconcile the allocated adjusted basis to the bond and claim total"

private def validatePurchasedTaxableAllocations (x : Exchange) (p : Transferor) :
    Except FormationReview Unit := do
  let some rows := p.purchasedTaxableAllocations | return ()
  if rows.isEmpty || !(rows.map (·.obligation)).Nodup || !(rows.map (·.bond)).Nodup then
    throw invalidPurchasedClaimAllocation
  let underlying (r : PurchasedClaimTaxableAllocation) : Option (AcquiredClaimFinding × DatedIssuerSecurity) := do
    let finding ← (p.acquiredFindings.getD []).find? (fun f => f.bond == r.bond &&
      f.obligation == r.obligation && f.character == .independentNonsecurityDebt)
    let bond ← p.couponSecurities.find? (·.instrument == r.bond)
    return (finding,bond)
  for r in rows do
    let some (finding,bond) := underlying r | throw invalidPurchasedClaimAllocation
    if r.holder != p.id || r.issuer != finding.issuer || r.asOf != x.date ||
        r.basisReference.trimAscii.isEmpty || r.taxableExchangeReference.trimAscii.isEmpty ||
        r.claimAdjustedBasis + r.remainingBondAdjustedBasis != bond.openingBasis ||
        (r.lossAllowed.isSome && r.claimAdjustedBasis ≤ finding.claimStock.value) then
      throw invalidPurchasedClaimAllocation

private def validatePurchasedClaimSettlements (p : Transferor) : Except FormationReview Unit := do
  let some rows := p.issuerDebtFacts.bind (·.purchasedClaimSettlements) | return ()
  let invalid := review .invalid "purchasedClaimSettlement" "§§1001, 1012, 108(e)(8), 351, 358, 1276"
    "match each retirement ledger to the evidenced obligation and reconcile basis and issuer cancellation"
  if rows.isEmpty || !(rows.map (·.obligation)).Nodup then throw invalid
  for row in rows do
    let some finding := (p.acquiredFindings.getD []).find? (·.obligation == row.obligation) | throw invalid
    let some bond := p.couponSecurities.find? (·.instrument == finding.bond) | throw invalid
    if row.recordReference.trimAscii.isEmpty ||
        row.retiredMarketDiscountBondReference.any (fun ref =>
          ref.trimAscii.isEmpty || finding.character != .evidencedBySecurity) ||
        row.claimAdjustedBasis + row.remainingBondAdjustedBasis != bond.openingBasis ||
        row.excludedCancellation > row.adjustedIssuePrice-finding.claimStock.value ||
        (p.purchasedTaxableAllocations.getD []).any (·.obligation == row.obligation) then throw invalid

private def PurchasedClaimSettlement.post (r : PurchasedClaimSettlement)
    (f : AcquiredClaimFinding) (qualifies351 : Bool) : Option PurchasedClaimSettlementPosting := do
  let stockFMV := f.claimStock.value
  let realized := (stockFMV : Int)-r.claimAdjustedBasis
  let ordinary := min realized.toNat r.unincludedMarketDiscount
  let unrecognized := r.unincludedMarketDiscount - ordinary
  -- The original bond can survive a separately acquired claim. Only a
  -- separately identified market-discount bond fully extinguished here
  -- carries the remaining accrual to the exchanged-basis stock.
  let deferred := if qualifies351 && unrecognized > 0 then
    r.retiredMarketDiscountBondReference.map (fun _ => unrecognized) else some 0
  let recognized ← if qualifies351 then some (Int.ofNat ordinary)
                   else if realized ≥ 0 then some realized
                   else r.lossAllowed.map fun allow => if allow then realized else 0
  let basis := if qualifies351 then r.claimAdjustedBasis+ordinary else stockFMV
  let cancellation := r.adjustedIssuePrice-stockFMV
  let acquired := if qualifies351 && r.residualCapitalAsset then f.claimAcquiredOn else f.closing
  return ⟨r.obligation,qualifies351,stockFMV,basis,acquired,r.remainingBondAdjustedBasis,realized,
    recognized,ordinary,unrecognized,deferred,recognized-ordinary,r.residualCapitalAsset,
    cancellation,cancellation-r.excludedCancellation⟩

private def PurchasedClaimTaxableAllocation.post (r : PurchasedClaimTaxableAllocation)
    (stockFMV : Nat) : TaxablePurchasedClaimPosting :=
  let gain := (stockFMV : Int) - r.claimAdjustedBasis
  let recognized := if gain ≥ 0 then some gain else r.lossAllowed.map (fun allowed => if allowed then gain else 0)
  let character := if gain > 0 then some (review .missing "purchasedClaimGainCharacter" "§§1276–1278, 1286"
    "establish discount and any pre-payment separation in ownership for the claim actually disposed of and reconcile prior inclusions") else none
  ⟨r.obligation,r.asOf,stockFMV,r.claimAdjustedBasis,r.remainingBondAdjustedBasis,gain,recognized,character⟩

private theorem PurchasedClaimTaxableAllocation.preservesBasis (r : PurchasedClaimTaxableAllocation)
    (stockFMV original : Nat) (balanced : r.claimAdjustedBasis + r.remainingBondAdjustedBasis = original) :
    (r.post stockFMV).claimAdjustedBasis + (r.post stockFMV).remainingBondAdjustedBasis = original :=
  balanced

private def Transferor.documentedCouponStock (p : Transferor) : List IssuedClass :=
  ((p.acquiredFindings.getD []).flatMap AcquiredClaimFinding.allStock) ++
    p.acquiredStockLedger.elim [] (·.otherCouponStock)

private def validateAcquiredClaimFindings (x : Exchange) (p : Transferor) (table : List Holding)
    (findings : List AcquiredClaimFinding) : Except FormationReview Unit := do
  let shares := p.documentedCouponStock
  let held := table.filter (·.owner == p.id)
  if findings.isEmpty || !(findings.map (·.bond)).Nodup || !(findings.map (·.obligation)).Nodup ||
      findings.any (fun f => f.holder != p.id || f.closing != x.date ||
        f.determinationReference.trimAscii.isEmpty || f.obligationReference.trimAscii.isEmpty ||
        f.closingReference.trimAscii.isEmpty) ||
      shares.any (fun c => c.shares == 0 || c.value == 0 || !held.any (·.stockClass == c.stockClass)) then
    throw acquiredClaimFindingIssue
  for f in findings do
    let some s := p.couponSecurities.find? (·.instrument == f.bond) | throw acquiredClaimFindingIssue
    if s.principal != .outstanding || s.issuer != f.issuer || f.obligation == s.instrument ||
        f.claimAcquiredOn != s.purchasedOn || f.claimHoldingPeriodStart != s.holdingPeriodStart ||
        s.purchasedArrears == 0 || f.claimStock.value != s.purchasedArrears ||
        f.earnedInterestStock.elim 0 (·.value) != s.excludedInterest then
      throw acquiredClaimFindingIssue
  if shares.any (fun c => ((shares.filter (·.stockClass == c.stockClass)).map (·.shares)).sum >
      ((held.filter (·.stockClass == c.stockClass)).map (·.shares)).sum) then throw acquiredClaimFindingIssue

private def Transferor.explainsCouponClosingStock (p : Transferor) (table : List Holding) : Bool :=
  let shares := p.documentedCouponStock
  let prior := p.acquiredStockLedger.elim [] (·.priorStock)
  (shares.map (·.value)).sum == p.accruedInterest &&
  (table.filter (·.owner == p.id)).all fun h =>
    (((p.issuedClasses ++ shares).filter (·.stockClass == h.stockClass)).map (·.shares)).sum +
      ((prior.filter (·.stockClass == h.stockClass)).map (·.shares)).sum == h.shares

private def validateAcquiredStockLedger (p : Transferor) (ledger : AcquiredClaimStockLedger)
    (table : List Holding) : Except FormationReview Unit := do
  let issued := p.issuedClasses ++ p.documentedCouponStock
  if ledger.registerReference.trimAscii.isEmpty ||
      ledger.nonNominalFindingReference.any (·.trimAscii.isEmpty) ||
      (p.issuedClasses.map (·.value)).sum != p.stockValue ||
      !(p.issuedClasses.map (·.stockClass)).Nodup ||
      issued.any (fun c => c.shares == 0 || c.value == 0 ||
        !table.any (fun h => h.owner == p.id && h.stockClass == c.stockClass)) ||
      !(ledger.priorStock.map (·.stockClass)).Nodup ||
      ledger.priorStock.any (fun h => h.owner != p.id || h.shares == 0 ||
        !table.any (fun after => after.owner == p.id && after.stockClass == h.stockClass &&
          after.votesPerShare == h.votesPerShare)) ||
      !p.explainsCouponClosingStock table then throw acquiredClaimFindingIssue

private def Transferor.couponNeedsNonNominality (p : Transferor) : Bool :=
  p.acquiredStockLedger.any (fun l => !l.priorStock.isEmpty && l.nonNominalFindingReference.isNone)

private def AcquiredClaimFinding.canUse (f : AcquiredClaimFinding) (p : Transferor) : Bool :=
  f.character == .independentNonsecurityDebt || !p.couponNeedsNonNominality

private def purchasedCouponRecords (p : Transferor) (s : DatedIssuerSecurity)
    (currentInterest : Option Nat) (registerReconciled : Bool) : List PurchasedCouponRecordNeed :=
  if s.continuingTaxableRetirement.isSome then
    (if s.unincludedMarketDiscount.isNone then [.retirementMarketDiscountEvidence] else []) ++
      (if currentInterest.isNone then [.earlierInterestInclusions] else [])
  else
    let supplied := (p.acquiredFindings.getD []).find? (fun f => f.bond == s.instrument)
    (if s.purchasedArrears > 0 && supplied.isNone then
      [.obligationAndSettlement,.federalClaimCharacter] else []) ++
    (if s.purchasedArrears > 0 && !registerReconciled then [.couponShareRegister] else []) ++
    (if s.purchasedArrears > 0 && p.couponNeedsNonNominality &&
        !supplied.any (·.character == .independentNonsecurityDebt) then [.nonNominality] else []) ++
    (if currentInterest.isNone then [.earlierInterestInclusions] else []) ++
    (if s.purchasedArrears > 0 then [.claimBasisAndPaymentTreatment] else [])

/-- Only separately reconciled ordinary property issues may be projected.
All physical shares still enter the ownership table, including coupon shares. -/
private def withoutPurchasedCoupon (p : Transferor) : Transferor :=
  {p with issuerDebtFacts := none, accruedInterest := 0}

private def separatelyIssuedCouponHolderProperty (p : Transferor) : Bool :=
  operatingLots p && p.stockValue > 0 && !p.issuedClasses.isEmpty &&
  p.acquiredStockLedger.isSome && !p.couponNeedsNonNominality && !p.nominalForQualification

private theorem independentCouponHolderCounts (p : Transferor) (h : separatelyIssuedCouponHolderProperty p) :
    contributingOwners [withoutPurchasedCoupon p] = [p.id] := by
  simp only [separatelyIssuedCouponHolderProperty, Bool.and_eq_true] at h
  have lots := h.1.1.1.1.1
  simp only [operatingLots, Bool.and_eq_true] at lots
  have hv := h.1.1.1.1.2
  have hn := h.2
  have positive : 0 < p.stockValue := of_decide_eq_true hv
  simp only [contributingOwners, List.filter_cons, List.filter_nil]
  simp [withoutPurchasedCoupon, lots.1, positive, hn]

/-- Preserve the dated §351(d)(3) amounts and bound the separate
domestic property exchange by the control groups at both endpoints. -/
private def assessPurchasedArrears (x : Exchange) (holders : List Transferor) :
    Except FormationReview FormationResult := do
  validateExchangeContext x
  let underwrittenLots := x.cashUnderwritings.map (·.cashLot)
  let underwrittenIds := x.cashUnderwritings.flatMap fun u => [u.purchaser, u.underwriter]
  let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
  checkTransferorIds x
  let table ← checkedFormationHoldings x
  let obligations := holders.flatMap fun p =>
    ((p.issuerDebtFacts.bind (·.acquiredClaimFindings)).getD []).map (fun f => (f.issuer,f.obligation))
  if !obligations.Nodup then throw acquiredClaimFindingIssue
  if holders.any (fun p => p.acquiredFindings.isSome || p.acquiredStockLedger.isSome) then
    let blocks := (x.parties.flatMap (fun p => p.issuedClasses ++ p.documentedCouponStock)).filter (·.shares > 0)
    if blocks.any (fun a =>
        blocks.any (fun b => a.stockClass == b.stockClass && a.value*b.shares != b.value*a.shares)) then
      throw acquiredClaimFindingIssue
  let claims ← holders.mergeSort (fun a b => a.id ≤ b.id) |>.flatMapM fun holder => do
    if !table.any (fun h => h.owner == holder.id && h.shares > 0) then
      throw (review .invalid "missingArrearsHolding" "§351(d)(3)" "identify the shares issued to the bondholder")
    if holder.issuerDebtFacts.any (fun f => f.excludedCancellation.any (· > 0)) then throw issuerDebtExclusion
    let rows := match holder.continuingCouponPayments with
      | some rows => rows
      | none => holder.datedSecurity.toList.map (fun s =>
          (⟨s,holder.accruedInterest,holder.issuerDebtFacts.bind (·.interestPreviouslyIncluded)⟩ : ContinuingCouponPayment))
    let findings := holder.acquiredFindings
    if let some fs := findings then validateAcquiredClaimFindings x holder table fs
    if let some ledger := holder.acquiredStockLedger then validateAcquiredStockLedger holder ledger table
    validatePurchasedTaxableAllocations x holder
    validatePurchasedClaimSettlements holder
    let established := findings.filter (fun _ => holder.explainsCouponClosingStock table)
    rows.mergeSort (fun a b => a.security.instrument ≤ b.security.instrument) |>.mapM fun row => do
      let interest := row.security.excludedInterest
      let included := row.interestPreviouslyIncluded
      if included.any (· > interest) then throw issuerInterestInclusion
      let current := if interest == 0 then some 0 else included.map (interest - ·)
      let finding := established.bind (·.find? (fun f => f.bond == row.security.instrument && f.canUse holder))
      let needs := purchasedCouponRecords holder row.security current (holder.explainsCouponClosingStock table)
      let disposition := do
        let claim ← finding
        let allocation ← (holder.purchasedTaxableAllocations.getD []).find? (·.obligation == claim.obligation)
        return allocation.post claim.claimStock.value
      let needs := match disposition with
        | none => needs
        | some p => (needs.filter (· != .claimBasisAndPaymentTreatment)) ++
          (if p.recognizedGain.isNone then [.claimLossAllowance] else [])
      return (⟨holder.id,row.security.instrument,row.security.purchasedArrears,interest,current,
        finding,needs,disposition,row.security.purchasedArrearsRetirement,none⟩ : PendingPurchasedClaim)
  let holderIssues := holders.filter separatelyIssuedCouponHolderProperty
  let known := ((claims.filter (fun c => c.finding.any (·.character == .evidencedBySecurity))).map (·.owner)).eraseDups
  let isTaxableRetirement := fun (claim : PendingPurchasedClaim) =>
    holders.any (fun p => p.id == claim.owner && p.couponSecurities.any (fun s =>
      s.instrument == claim.instrument && s.continuingTaxableRetirement.isSome))
  let possible := ((claims.filter (fun c => c.purchasedArrears > 0 && c.finding.isNone && !isTaxableRetirement c &&
    !known.contains c.owner && !holderIssues.any (·.id == c.owner))).map (·.owner)).eraseDups
  let companions := x.parties.filterMap fun p =>
    if holderIssues.any (·.id == p.id) then some (withoutPurchasedCoupon p)
    else if holders.any (·.id == p.id) then none else some p
  let allTaxableRetirements := (claims.filter (·.purchasedArrears > 0)).all isTaxableRetirement
  let claimIssue := if allTaxableRetirements then marketDiscountEvidence else purchasedArrearsIssue
  let pending := fun (baseControl : Option Section351Control) (minimum maximum : Option FormationResult)
      (companionReview : Option FormationReview) (bounds : Option PurchasedCouponControlBounds) => match claims with
    | [c] => if c.finding.isSome then
        FormationResult.pendingPurchasedClaims claims (some claimIssue) baseControl minimum maximum companionReview bounds
      else FormationResult.pendingPurchasedArrears c.owner c.instrument c.purchasedArrears
        c.excludedInterestStock c.currentInterest claimIssue minimum maximum c.recordsNeeded companionReview bounds
    | _ => FormationResult.pendingPurchasedClaims claims (some claimIssue) baseControl minimum maximum companionReview bounds
  let missingPropertyIssue := review .missing "purchasedCouponPropertyShares" "§351(a), (d)(3), §368(c)"
    "separately reconcile the operating property stock, coupon stock and previously held shares and establish non-nominality if required"
  if holders.any (fun h => operatingLots h && h.stockValue > 0 && !holderIssues.any (·.id == h.id)) then
    return pending none none none (some missingPropertyIssue) none
  -- Isolate the founder's results only where the ordinary closing view and
  -- the investment-company classification cannot change by another route.
  if x.integration != .independent || x.foreignParty || x.international.isSome ||
      x.relatedAcquisition.isSome || x.stockConduitRedemption.isSome || x.inKindRedemption.isSome ||
      x.soleOwnerContribution.isSome || x.recordHoldingsForAwards.isSome ||
      x.qualified355ControlTable.isSome ||
      x.distributor355.isSome || x.ordinary355ControlTable.isSome ||
      x.forwardTriangularMerger.isSome || x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome || x.foreignAssetTransfer.isSome || x.preferredTransition.isSome ||
      x.postLookThrough.isSome || x.investment.subsidiaryStructure.isSome ||
      x.investment.plannedCompany.isSome || x.investment.ricOrReit || x.investment.laterDiversification ||
      (!holderIssues.isEmpty && x.distributions.any (fun d =>
        holderIssues.any (fun h => h.id == d.corporateTransferor || h.id == d.shareholder))) ||
      x.distributions.any (fun d =>
        underwrittenIds.contains d.corporateTransferor || underwrittenIds.contains d.shareholder) ||
      holders.any (fun holder =>
        (holder.cash+holder.debt > 0 && !(holderIssues.any (·.id == holder.id) && separatelyPricedIssuerProperty holder)) ||
        holder.otherBoot+holder.services+holder.deductibleDebt+holder.nonqualifiedPreferred != 0 ||
      (!holder.lots.isEmpty && !holderIssues.any (·.id == holder.id)) ||
      (!holderIssues.any (·.id == holder.id) && (holder.stockValue > 0 || !holder.issuedClasses.isEmpty)) ||
      !holder.preferredIssues.isEmpty ||
      holder.issuerPurchaseRights.isSome || holder.purchaseNote.isSome || holder.earnouts.isSome ||
      holder.expenseSchedule.isSome || holder.distributedAssets.isSome || !ordinaryCouponParcelDebt holder ||
      holder.restrictedServiceAwards.isSome) ||
      x.existingAssets.any (fun l => match l.exposure with | .operating _ => false | _ => true) ||
      companions.any (fun p => p.propertyBarters.isSome || p.operatingPurchaseDebt.isSome ||
        p.purchaseNote.isSome || p.zeroValueFacts.isSome || p.distributedAssets.isSome ||
        p.section267CashLossLots.isSome || cashAssetSeller x p ||
        p.datedSecurity.any (fun s => s.continuingTaxableRetirement.isNone ||
          s.unresolvedPurchasedClaim || !p.lots.isEmpty) ||
        !p.preferredIssues.isEmpty || p.issuerPurchaseRights.isSome ||
        p.investmentContract.isSome || p.earnouts.isSome || p.expenseSchedule.isSome ||
        (p.restrictedServiceAwards.getD []).length > 0 ||
        p.lots.any (fun l => match l.exposure with
          | .operating _ => false
          | .money => !underwrittenLots.contains l.id
          | _ => true)) then
    let sourceIssue := purchasedArrearsIssue
    let issue := {sourceIssue with message :=
      "Trace the coupon and independent property consideration through the actual control and post-transfer asset views. " ++
        sourceIssue.message}
    return pending none none none (some issue) none
  let fixed := known.filter (fun id => !holderIssues.any (·.id == id))
  let owners := fixed ++ contributingOwners companions
  let passesWithout := controls owners table
  let passesWith := controls (possible ++ owners) table
  let bounds := some (⟨owners,possible,passesWithout,passesWith⟩ : PurchasedCouponControlBounds)
  let limit := fun (companion : Option FormationResult) => match companion with
    | some (.qualified _) | some (.qualifiedGainPending ..) => some true
    | some (.taxable ..) => some false
    | none => if companions.isEmpty then some passesWithout else none
    | _ => none
  let finish := fun (companion alternative : Option FormationResult) =>
    let claims := claims.map fun claim => Id.run do
      let some finding := claim.finding | return claim
      let some holder := holders.find? (·.id == claim.owner) | return claim
      let some records := holder.issuerDebtFacts.bind (·.purchasedClaimSettlements) | return claim
      let some record := records.find? (·.obligation == finding.obligation) | return claim
      let control := if finding.character == .independentNonsecurityDebt || !passesWith then some false
        else if passesWithout == passesWith then limit companion else none
      let some qualifies := control | return claim
      let some disposition := record.post finding qualifies | return claim
      return {claim with
        claimSettlement := some disposition
        recordsNeeded := (claim.recordsNeeded.filter (· != .claimBasisAndPaymentTreatment)) ++
          (if disposition.deferredMarketDiscountToStock.isNone then [.marketDiscountStockTreatment] else [])}
    if claims.any (·.claimSettlement.isSome) then
      let complete := fun (claim : PendingPurchasedClaim) => claim.recordsNeeded.isEmpty &&
        (claim.purchasedArrears == 0 || claim.claimSettlement.isSome ||
          claim.purchasedArrearsRetirement.any (fun r => r.marketDiscountOrdinary.isSome &&
            r.otherRecognizedGain.all (fun n => n == 0 || r.residualCapitalAsset.isSome)))
      let determined := alternative.isNone && claims.all complete
      -- After current ordinary recognition, §1276(c)(2)(B) concerns
      -- exchanged-basis nonbond property where (c)(1) does not apply.
      -- Subsection (d)(1)(C) excludes §351 from the separate §1245 analogy.
      let issue := if !allTaxableRetirements &&
          claims.all (fun c => c.recordsNeeded == [.marketDiscountStockTreatment]) then
        {purchasedArrearsIssue with
          message := "under §1276(a)(1), (c)(1)–(2), (d)(1)(C) and §358, establish whether the discount belongs to a disposed market-discount bond without a transferred-basis transferee, a partial principal payment, or a separate claim while the original bond remains outstanding; §1276(c)(2)(B) requires a disposed bond"}
        else claimIssue
      some (FormationResult.pendingPurchasedClaims claims (if determined then none else some issue)
        (some ⟨owners,table,false⟩) companion alternative none bounds)
    else none
  if companions.isEmpty then return (finish none none).getD (pending none none none none bounds)
  let companion := {x with parties := companions}
  let low ← captureLeg (formProportionate companion [] fixed)
  let bothViews := !possible.isEmpty && claims.length == 1 && x.auditSection351 == some true
  let high ← if !bothViews && passesWithout == passesWith then pure none else
    some <$> captureLeg (formProportionate companion [] (possible ++ fixed))
  return (finish (some low) high).getD
    (pending (some ⟨owners,table,false⟩) (some low) high none bounds)

private def assessPendingMarketDiscount (x : Exchange) (holders : List Transferor) :
    Except FormationReview FormationResult := do
  validateExchangeContext x
  let underwrittenLots := x.cashUnderwritings.map (·.cashLot)
  let underwrittenIds := x.cashUnderwritings.flatMap fun u => [u.purchaser, u.underwriter]
  let x ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
  let table ← checkedFormationHoldings x
  let pendingOwners := holders.map (·.id)
  -- The independently priced operating stock issue remains a property
  -- exchange when market discount on the same holder's security is open.
  let separateIssue := fun (p : Transferor) => separatelyPricedIssuerProperty p && !p.nominalForQualification
  let companions := x.parties.filterMap fun p =>
    if !pendingOwners.contains p.id then some p
    else if separateIssue p then some (withoutPurchasedCoupon p) else none
  let bonds ← (holders.mergeSort (fun a b => a.id ≤ b.id)).flatMapM fun p => do
    if !table.any (·.owner == p.id) then
      throw missingIssuedHolding
    (p.couponSecurities.filter (·.needsMarketDiscountReview)).mapM fun s => do
      let included := if let some rows := p.continuingCouponPayments then
        (rows.find? (fun (r : ContinuingCouponPayment) => r.security.instrument == s.instrument)).bind (·.interestPreviouslyIncluded)
        else p.issuerDebtFacts.bind (·.interestPreviouslyIncluded)
      let interest := s.excludedInterest
      if included.any (· > interest) then throw issuerInterestInclusion
      let amounts : Option Int × Nat × Option Int := match s.principal with
        | .outstanding => (none,0,none)
        | .surrendered v a _ =>
          if s.hasEarlierArrearsRetirement then
            let later := s.purchasedArrearsRetirement.map (fun (prior : PurchasedArrearsRetirementPosting) => (v : Int)-prior.remainingBondBasis)
            (later,a-v,some ((v : Int)+s.purchasedArrears-s.openingBasis))
          else (some ((s.propertyStock : Int)-s.openingBasis),a-v,none)
      let (realized,gross,combined) := amounts
      if p.issuerDebtFacts.any (fun (f : IssuerDebtFacts) => f.excludedCancellation.any (· > gross)) then throw issuerDebtExclusion
      return (⟨p.id,s.instrument,s.principalStock,realized,gross,interest,
        if interest == 0 then some 0 else included.map (interest-·), none,combined⟩ : PendingMarketDiscount)
  let issue := if holders.any (fun p => p.couponSecurities.any DatedIssuerSecurity.marketDiscountInteraction)
    then marketDiscountIssue else marketDiscountEvidence
  let pending := FormationResult.pendingMarketDiscount bonds issue
  if companions.isEmpty || x.integration != .independent || x.foreignParty || x.international.isSome ||
      x.relatedAcquisition.isSome || x.stockConduitRedemption.isSome || x.inKindRedemption.isSome ||
      x.soleOwnerContribution.isSome || x.recordHoldingsForAwards.isSome ||
      x.distributions.any (fun d => pendingOwners.contains d.corporateTransferor ||
        pendingOwners.contains d.shareholder ||
        underwrittenIds.contains d.corporateTransferor ||
        underwrittenIds.contains d.shareholder) ||
      x.qualified355ControlTable.isSome || x.preferredTransition.isSome ||
      x.postLookThrough.isSome || x.investment.subsidiaryStructure.isSome ||
      x.investment.plannedCompany.isSome || x.investment.ricOrReit || x.investment.laterDiversification ||
      holders.any (fun p => p.datedSecurity.isNone || p.continuingCouponPayments.isSome ||
        p.datedSecurity.any (fun s => s.principalStock == 0) ||
        (!separateIssue p && (!p.lots.isEmpty || p.stockValue+p.cash > 0 || !p.issuedClasses.isEmpty)) ||
        p.services+p.otherBoot+p.nonqualifiedPreferred+p.debt+p.deductibleDebt > 0 ||
        !p.preferredIssues.isEmpty || p.issuerPurchaseRights.isSome ||
        p.purchaseNote.isSome || p.earnouts.isSome || p.expenseSchedule.isSome || p.restrictedServiceAwards.isSome) ||
      x.existingAssets.any (fun l => match l.exposure with | .operating _ => false | _ => true) ||
      companions.any (fun p => p.propertyBarters.isSome || p.operatingPurchaseDebt.isSome ||
        p.purchaseNote.isSome || p.zeroValueFacts.isSome || p.distributedAssets.isSome ||
        p.section267CashLossLots.isSome || cashAssetSeller x p || !p.preferredIssues.isEmpty ||
        p.issuerPurchaseRights.isSome || p.investmentContract.isSome || p.earnouts.isSome ||
        p.expenseSchedule.isSome || p.restrictedServiceAwards.isSome ||
        p.lots.any (fun l => match l.exposure with
          | .operating _ => false
          | .money => !underwrittenLots.contains l.id
          | _ => true)) then
    return pending none
  let eligible := contributingOwners holders
  let additional := eligible.filter (fun owner => !(contributingOwners companions).contains owner)
  let companion ← captureLeg (formProportionate {x with parties := companions} [] additional)
  match companion with
  | .qualified _ | .taxable .. =>
    let hasControl := controls (eligible ++ contributingOwners companions) table
    let traced := bonds.map fun row =>
      let bounds := do
        let p ← holders.find? (·.id == row.owner)
        let s ← p.datedSecurity
        surrenderBounds s (hasControl && eligible.contains p.id)
      {row with surrender := bounds}
    return .pendingMarketDiscount traced issue (some companion)
  | _ => return pending (some companion)

private def assessIssuance (x : Exchange)
    (unsettledForeignOwner : Option Nat := none) : Except FormationReview FormationResult := do
  if let some a := x.relatedAcquisition then
    if let some g := a.proprietaryGroup then validateProprietaryGroup x a g
  for p in x.parties do
    if let some d := p.operatingPurchaseDebt then
      let expenses := p.expenseSchedule.elim p.deductibleDebt fun e => (e.obligations.map (·.price)).sum
      if d.purchasedLots.isSome || d.expenseIds.isSome || expenses < p.deductibleDebt || d.total + expenses != p.debt + p.deductibleDebt ||
          p.cash + d.total + expenses == 0 || p.cash + d.total + expenses != (p.lots.map (·.value)).sum ||
          p.stockValue+p.otherBoot+p.nonqualifiedPreferred+rightsValue p != 0 ||
          !p.issuedClasses.isEmpty || !p.preferredIssues.isEmpty || p.purchaseNote.isSome ||
          !(p.earnouts.getD []).isEmpty || x.soleOwnerContribution.any (·.owner == p.id) ||
          !p.lots.all (fun l => match l.exposure with | .operating _ => l.value > 0 | _ => false) then
        throw operatingPurchaseTerms
    if p.propertyBarters.isSome then
      -- An exact cashless one-parcel swap can have unallocated debt, but
      -- its complete stated price must still reconcile. Leave mixed ledgers
      -- to the specialized paths, including unvalued contingent payments.
      let completeSwap := p.lots.length == 1 && p.propertyBarters.any (fun terms =>
        terms.length == 1 && terms.all (fun t => p.lots.any (·.id == t.surrenderedLot) &&
          p.distributedAssets.any (fun assets => assets.length == 1 &&
            assets.all (fun a => a.lot == t.receivedLot && a.value == p.otherBoot)))) &&
        p.stockValue+p.cash+p.nonqualifiedPreferred+p.deductibleDebt+p.services+
          p.nonsecurityClaim+p.accruedInterest == 0 &&
        p.issuedClasses.isEmpty && p.preferredIssues.isEmpty &&
        p.purchaseNote.isNone && (p.earnouts.getD []).isEmpty && p.issuerPurchaseRights.isNone &&
        p.issuerDebtFacts.isNone && p.expenseSchedule.isNone && p.operatingPurchaseDebt.isNone &&
        p.investmentContract.isNone && p.investmentContractPrice.isNone && p.investmentContractLots.isNone
      let conflictingLoss := ineligibleBarterBoot p && p.propertyBarters.any (fun terms =>
        terms.any (fun contract => contract.transferor.lossAllowed == some false &&
          p.allowableLossLots.contains contract.surrenderedLot))
      if (completeSwap && p.otherBoot + p.debt != (p.lots.map (·.value)).sum) || conflictingLoss then throw barterTrace
      if (!ordinaryBarter p && (barterAndSeparateIssue p).isNone &&
          !(x.integration == .independent && ineligibleBarterBoot p) && (failedControlLandBarter x p).isNone) ||
          !barterContext x p then
        -- In a documented single domestic price of qualifying like-kind realty
        -- plus stock, with §368(c) control, the same transfer fits both sets
        -- of eligibility facts. Independent review must establish which boot
        -- rule governs the transferor and what follows for §351(f) and basis.
        throw (review .gap "barterInteraction" "§351(a), §§1031, 304"
          "allocate the traced barter through other consideration, encumbrances or linked exchanges; where the same domestic realty transfer meets §351 control and §1031 qualified-use and like-kind findings, identify which boot rule governs the single exchange")
  if x.soleOwnerFixedSenior.isSome && x.soleOwnerContribution.isNone then throw fixedSeniorTrace
  for p in x.parties do
    if let some rows := p.continuingCouponPayments then validateContinuingCoupons x p rows
    else if let some s := p.datedSecurity then validateSecurity x p s
    if (p.acquiredFindings.isSome || p.acquiredStockLedger.isSome) &&
        !p.couponSecurities.any DatedIssuerSecurity.unresolvedPurchasedClaim then throw acquiredClaimFindingIssue
    if (p.purchasedTaxableAllocations.isSome || (p.issuerDebtFacts.bind (·.purchasedClaimSettlements)).isSome) &&
        !p.couponSecurities.any DatedIssuerSecurity.unresolvedPurchasedClaim then throw invalidPurchasedClaimAllocation
    let awards := p.restrictedServiceAwards.getD []
    if !(awards.map (·.block)).Nodup || (awards.map (·.grantValue)).sum > p.services ||
        awards.any (fun a => a.shares == 0 || a.grantValue == 0 || a.firstEvent.any (fun e => !calendarDate e.date || e.date ≤ x.date)) then
      throw (review .invalid "serviceAwardTrace" "§351(d)(1), §83(a)–(b)"
        "identify each nonvested block once, reconcile positive grant values to service stock, and date later events after the transfer")
  if let some record := x.recordHoldingsForAwards then
    if !awardHoldingsAgree x record then
      throw (review .invalid "serviceAwardHoldings" "Reg. §1.83-1(a), §368(c)"
        "reconcile the record ownership of issued award shares to the tax ownership table at closing")
  if let some histories := x.ordinaryGiftHistories then
    let pairs := histories.map fun h => (h.donor,h.donee)
    let belongs := fun (h : FounderGiftHistory) (t : FounderShareTransfer) =>
      t.payer == h.donor && t.recipient == h.donee && t.purpose != .compensation
    if !pairs.Nodup || (histories.map (·.unitsPerDollar)).eraseDups.length > 1 || histories.any (fun h =>
        h.unitsPerDollar == 0 || !x.founderTransfers.any (belongs h) || !h.presentInterestTransfers.Nodup ||
        h.presentInterestTransfers.any (fun i => !(x.founderTransfers[i]?).any (belongs h))) then
      throw (review .invalid "founderGiftHistory" "§351(h)(3), §2503(b)"
        "use one annual history per donor and donee, a common positive dollar unit and valid present-interest transfer indices")
  if x.parties.any (fun p => p.investmentContractLots.any (fun ids => p.investmentContract.isNone ||
      ids.isEmpty || !ids.Nodup || ids.any (fun id => !p.lots.any (·.id == id)))) then
    throw (review .invalid "investmentContractLots" "TRA 1997 §1002(b)(2)" "identify each contract-covered lot once for its transferor")
  for p in x.parties do
    if p.preferredIssues.any (·.bindingContractShares.isSome) then
      validateContractPrice (← classifyPreferredIssues x p)
    else validateContractPrice p
  if x.parties.any (fun p => p.investmentContract.any (fun c => !calendarDate c.bindingSince || c.bindingSince > x.date)) then
    throw (review .invalid "investmentContractDate" "TRA 1997 §1002(b)(2)" "supply the valid effective date of the contract for this property exchange")
  if !(x.courtTaxYears.getD []).isEmpty && (x.courtPayments.getD []).isEmpty then
    throw (review .invalid "courtTaxYearContext" "§108(b), §351(e)(2)" "a court tax-year ledger requires identified court payments")
  let uncertainClaims := x.parties.filter fun p =>
    p.couponSecurities.any DatedIssuerSecurity.unresolvedPurchasedClaim
  let unsettledMarketDiscount := x.parties.filter fun p =>
    p.couponSecurities.any DatedIssuerSecurity.needsMarketDiscountReview
  if !unsettledMarketDiscount.isEmpty && uncertainClaims.isEmpty then
    return ← assessPendingMarketDiscount x unsettledMarketDiscount
  if !uncertainClaims.isEmpty then return ← assessPurchasedArrears x uncertainClaims
  if let some r := x.stockConduitRedemption then return ← assessStockConduitRedemption x r
  if let some r := x.inKindRedemption then return ← assessInKindRedemption x r
  let before ← match x.stockSaleSeries with
    | some s => assessStockSaleSeries x s
    | none => assessIndividualFormation x (unsettledForeignOwner := unsettledForeignOwner)
  let some f := x.international | return before
  let branches := f.branchTransfers.getD []
  if branches.isEmpty then return before
  assessBranchTransfers x f branches before

/-- Split only the contract-identified operating parcels. The remaining seller
keeps all of its equity, cash boot, and unrelated financing. Amounts on the sale
must reconcile before subtraction. No asset or expense belongs to both legs. -/
def separateOperatingPurchases (x : Exchange) : Except FormationReview (List Transferor × Exchange) := do
  let mut sales := []
  let mut people := []
  for p in x.parties do
    let some terms := p.operatingPurchaseDebt | people := people ++ [p]; continue
    let some ids := terms.purchasedLots | people := people ++ [p]; continue
    let (bought,kept) := p.lots.partition (fun l => ids.contains l.id)
    let separateIssuerExchange := p.nonsecurityClaim+p.accruedInterest > 0 ||
      p.datedSecurity.any (·.principalStock > 0)
    if ids.isEmpty || !ids.Nodup || bought.length != ids.length ||
        (kept.isEmpty && !separateIssuerExchange) ||
        bought.any (fun l => l.value == 0 || (match l.exposure with | .operating _ => false | _ => true)) then
      throw operatingPurchaseTerms
    -- Determine which §357(c)(3) obligations and previously deducted amounts
    -- leave with the purchase. The two legs keep their own §1060 classes.
    let lotIds := p.lots.map (·.id)
    if let some sched := p.expenseSchedule then
      validateExpenses sched x.date p.deductibleDebt p.debt lotIds (separateContracts := true)
    if p.purchaseNote.any (fun n => !(n.lots.map (·.lot)).Nodup || n.lots.any (fun l => !lotIds.contains l.lot)) then
      throw operatingPurchaseTerms
    let expenses := p.expenseSchedule.elim [] ExpenseSchedule.obligations
    let expenseIds := terms.expenseIds.getD (expenses.map (·.id))
    if !expenseIds.Nodup || !expenseIds.all (fun i => expenses.any (·.id == i)) then throw operatingPurchaseTerms
    let (soldExpenses,otherExpenses) := expenses.partition (fun e => expenseIds.contains e.id)
    let price := (soldExpenses.map (·.price)).sum
    let counted := expensePreviouslyDeductedPrice soldExpenses
    let value := (bought.map (·.value)).sum
    let saleNote := p.purchaseNote.bind (·.keepLots ids)
    let (soldEarnouts,keptEarnouts) := splitEarnoutsByLot ids (p.earnouts.getD [])
    let saleBoot := saleNote.elim 0 PurchaseNote.principal + (soldEarnouts.map (·.valuedRightAmount)).sum
    let (cashWithFinancing,debt,deductible) := terms.saleAmounts value price counted
    let cash ← match (soldEarnouts.filter (·.rightValue.isNone)) with
      | [] => pure (cashWithFinancing-saleBoot)
      | rights => do
        if rights.length != bought.length || soldEarnouts.length != rights.length ||
            !soldExpenses.isEmpty || terms.total != (rights.map (earnoutAssumedDebt saleNote)).sum then
          throw operatingPurchaseTerms
        pure ((rights.map (fun e => e.fixedCashAtClosing.getD 0)).sum)
    if terms.total + price + saleBoot > value || cash > p.cash || saleBoot > p.otherBoot ||
        debt > p.debt || deductible > p.deductibleDebt ||
        (!p.debtAllocation.isEmpty && ((p.debtAllocation.filter (fun r => ids.contains r.1)).map Prod.snd).sum != debt) ||
        p.investmentContractLots.any (fun cs => cs.any ids.contains) ||
        p.propertyBarters.any (fun bs => bs.any (fun b => ids.contains b.surrenderedLot)) ||
        (saleNote.isNone && p.purchaseNote.any (fun n =>
          n.lots.any (fun l => ids.contains l.lot && l != FinancedLot.unfinanced l.lot))) then
      throw operatingPurchaseTerms
    let schedule := fun (ls : List Lot) (es : List AssumedExpense) => if es.isEmpty then none else
      p.expenseSchedule.map fun sched => {(sched.keepLots (ls.map (·.id))) with obligations := es}
    let keep := fun i => !ids.contains i
    let sale : Transferor := {
      id := p.id, lots := bought, stockValue := 0, cash, debt, deductibleDebt := deductible,
      otherBoot := saleBoot, purchaseNote := saleNote,
      earnouts := if soldEarnouts.isEmpty then none else some soldEarnouts,
      operatingPurchaseDebt := some {terms with purchasedLots := none, expenseIds := none},
      expenseSchedule := schedule bought soldExpenses, allowableLossLots := p.allowableLossLots.filter ids.contains,
      debtAllocation := p.debtAllocation.filter (fun r => ids.contains r.1),
      section267CashLossLots := p.section267CashLossLots.map (·.filter ids.contains)}
    sales := sales ++ [sale]
    people := people ++ [{p with
      lots := kept, cash := p.cash-cash, otherBoot := p.otherBoot-saleBoot, debt := p.debt-debt,
      deductibleDebt := p.deductibleDebt-deductible, operatingPurchaseDebt := none,
      expenseSchedule := schedule kept otherExpenses, allowableLossLots := p.allowableLossLots.filter keep,
      purchaseNote := p.purchaseNote.bind (·.keepLots (kept.map (·.id))),
      earnouts := if keptEarnouts.isEmpty then none else some keptEarnouts,
      debtAllocation := p.debtAllocation.filter (fun r => keep r.1),
      section267CashLossLots := p.section267CashLossLots.map (·.filter keep)}]
  let acquired := sales.flatMap fun p => p.lots.map fun l => (⟨p.id,l.exposure,l.value⟩ : Position)
  return (sales,{x with parties := people, existingAssets := x.existingAssets ++ acquired})

private def assessOperatingPurchasePostings (x : Exchange) (sales : List Transferor) :
    Except FormationReview (List TaxableSettlement) := do
  let mut rows := []
  for p in sales do
    let purchase : Exchange := {
      date := x.date, parties := [p], holdings := x.holdings,
      auditSection351 := x.auditSection351, unresolved := x.unresolved}
    let .taxable _ postings ← assessIndividualFormation purchase | throw operatingPurchaseTerms
    rows := rows ++ postings
  return rows

private def assessPurchaseAndIssuance (x : Exchange)
    (unsettledForeignOwner : Option Nat := none) : Except FormationReview FormationResult := do
  if !x.parties.any (fun p => p.operatingPurchaseDebt.any (·.purchasedLots.isSome)) then return ← assessIssuance x unsettledForeignOwner
  validateExchangeContext x
  checkTransferorIds x
  if x.foreignParty || x.international.isSome then throw foreignInteraction
  let (sales,remaining) ← separateOperatingPurchases x
  let rows ← assessOperatingPurchasePostings x sales
  return .operatingAssetPurchase rows (← captureLeg (assessIssuance remaining unsettledForeignOwner))

/-- After the public purchase partition, a successful domestic purchase
posting has the companion assessed solely on the remaining exchange.
The lemma applies to any valid seller basis allocation or receipt schedule
that leaves that remaining exchange unchanged. -/
theorem assessPurchaseAndIssuance_companion (x remaining : Exchange) (sales : List Transferor)
    (otherOwner : Option Nat) (rows : List TaxableSettlement) (companion : FormationResult)
    (split : x.parties.any (fun p => p.operatingPurchaseDebt.any (·.purchasedLots.isSome)) = true)
    (valid : validateExchangeContext x = .ok ())
    (ids : checkTransferorIds x = .ok ())
    (domestic : (x.foreignParty || x.international.isSome) = false)
    (partition : separateOperatingPurchases x = .ok (sales,remaining))
    (assessed : assessPurchaseAndIssuance x otherOwner = .ok (.operatingAssetPurchase rows companion)) :
    captureLeg (assessIssuance remaining otherOwner) = .ok companion := by
  cases h : assessOperatingPurchasePostings x sales with
  | error r =>
    simp [assessPurchaseAndIssuance, split, valid, ids, domestic, partition, h,
      Except.bind, Except.pure, bind, pure] at assessed
  | ok purchases =>
    cases result : captureLeg (assessIssuance remaining otherOwner) with
    | error r =>
      simp [assessPurchaseAndIssuance, split, valid, ids, domestic, partition, h, result,
        Except.bind, Except.pure, bind, pure] at assessed
    | ok outcome =>
      simp [assessPurchaseAndIssuance, split, valid, ids, domestic, partition, h, result,
        Except.bind, Except.pure, bind, pure] at assessed
      rw [assessed.2]

/-- Two valid domestic operating-purchase exchanges that partition to the same
remaining contribution produce identical companion determinations, regardless
of `controlledContingentRatable` or buyer-cost differences on the sold parcel. -/
theorem assessPurchaseAndIssuance_companion_eq_of_remaining
    (x₁ x₂ remaining : Exchange) (sales₁ sales₂ : List Transferor)
    (otherOwner : Option Nat) (rows₁ rows₂ : List TaxableSettlement) (comp₁ comp₂ : FormationResult)
    (split₁ : x₁.parties.any (fun p => p.operatingPurchaseDebt.any (·.purchasedLots.isSome)) = true)
    (split₂ : x₂.parties.any (fun p => p.operatingPurchaseDebt.any (·.purchasedLots.isSome)) = true)
    (valid₁ : validateExchangeContext x₁ = .ok ()) (valid₂ : validateExchangeContext x₂ = .ok ())
    (ids₁ : checkTransferorIds x₁ = .ok ()) (ids₂ : checkTransferorIds x₂ = .ok ())
    (dom₁ : (x₁.foreignParty || x₁.international.isSome) = false)
    (dom₂ : (x₂.foreignParty || x₂.international.isSome) = false)
    (part₁ : separateOperatingPurchases x₁ = .ok (sales₁,remaining))
    (part₂ : separateOperatingPurchases x₂ = .ok (sales₂,remaining))
    (eval₁ : assessPurchaseAndIssuance x₁ otherOwner = .ok (.operatingAssetPurchase rows₁ comp₁))
    (eval₂ : assessPurchaseAndIssuance x₂ otherOwner = .ok (.operatingAssetPurchase rows₂ comp₂)) :
    comp₁ = comp₂ := by
  have h₁ := assessPurchaseAndIssuance_companion x₁ remaining sales₁ otherOwner rows₁ comp₁ split₁ valid₁ ids₁ dom₁ part₁ eval₁
  have h₂ := assessPurchaseAndIssuance_companion x₂ remaining sales₂ otherOwner rows₂ comp₂ split₂ valid₂ ids₂ dom₂ part₂ eval₂
  rw [h₁] at h₂
  cases h₂
  rfl


private def assessAfterSurrender (x : Exchange)
    (unsettledForeignOwner : Option Nat := none) : Except FormationReview FormationResult := do
  let losses ← abandonmentRows x
  if losses.isEmpty then return ← assessPurchaseAndIssuance x unsettledForeignOwner
  checkTransferorIds x
  let other ← captureLeg (assessPurchaseAndIssuance (withoutAbandonments x losses))
  return .abandonedProperty losses other

/-- In the same-issuer case, only the retained old shares and actual subsequent
issues are outstanding. Founder-to-founder deliveries follow the original issue. -/
private def checkSurrenderClosing (x : Exchange) (s : ShareSurrender) (issued : List Holding) :
    Except FormationReview Unit := do
  let bad := review .invalid "surrenderClosing" "§351(a), §368(c), Commissioner v. Fink"
    "reconcile the original common shares, intervening surrenders and actual new issues to the formation cap table"
  let table ← if x.founderTransfers.isEmpty then pure x.holdings else founderIssueHoldings x
  let key := fun (h : Holding) => (h.owner,h.stockClass)
  if !(table.map key).Nodup || !(issued.map key).Nodup || issued.any (fun h => h.shares == 0 ||
      !table.any (fun k => key k == key h && k.votesPerShare == h.votesPerShare && h.shares ≤ k.shares)) then throw bad
  let old := table.filterMap fun h =>
    let newCount := (issued.find? (fun k => key k == key h)).elim 0 (·.shares)
    if h.shares == newCount then none else some {h with shares := h.shares-newCount}
  if old.any (fun h => h.stockClass != s.issue || h.votesPerShare == 0 ||
        !x.holdings.any (fun k => key k == key h && h.shares ≤ k.shares)) ||
      s.holders.any (fun h => ((old.filter (·.owner == h.owner)).map (·.shares)).sum != h.remaining) ||
      ((old.filter (fun k => !s.holders.any (·.owner == k.owner))).map (·.shares)).sum != s.outsideShares then throw bad
  -- The explicit issue register precedes the founder payments. The property
  -- blocks on the public input are reported after those payments.
  let finalIssues := x.holdings.filterMap fun h =>
    let prior := (old.find? (fun k => key k == key h)).elim 0 Holding.shares
    if h.shares > prior then some {h with shares := h.shares-prior} else none
  for p in x.parties do
    let received := finalIssues.filter (·.owner == p.id)
    if p.issuedClasses.any (fun c => ((received.filter (·.stockClass == c.stockClass)).map (·.shares)).sum < c.shares) ||
        (p.stockValue > 0 && received.isEmpty && x.soleOwnerContribution.isNone) then throw bad
  if s.holders.any (fun h => h.retained.any (·.exchangeLot.isSome)) then throw bad

/-- Before transfer, increase each identified historical lot basis exactly once.
The source exchange uses the basis of those lots before the surrender. -/
def applySurrenderBasis (x : Exchange) (issuer issue : Nat) (rows : List SurrenderPosting)
    (denominator : Nat := 1) : Except FormationReview Exchange := do
  let bad := review .invalid "surrenderExchangeLot" "§§263(a), 351, 358, 362"
    "match each retained parcel to one subsequent exchange lot of the same owner, issuer, issue, date and original basis"
  if denominator == 0 then throw bad
  let mut people := x.parties
  let mut seen := []
  let mut incomplete := false
  for r in rows do
    let linked := r.retained.filterMap (·.exchangeLot)
    let p := x.parties.find? (·.id == r.owner)
    if p.any (fun t => t.lots.any (fun l => l.exposure.identity == .security issuer issue &&
        l.acquired ≤ r.date && !linked.contains l.id)) then throw bad
    for b in r.retained do
      let some id := b.exchangeLot | continue
      let some holder := p | throw bad
      let some l := holder.lots.find? (·.id == id) | throw bad
      let closing := (x.stockSaleSeries.bind fun ss => do
        let sale ← ss.sales.find? (fun a => a.owner == r.owner && a.lot == id)
        return (← ss.snapshot sale.owner).date).getD x.date
      if seen.contains id || l.acquired != b.acquired || l.exposure.identity != .security issuer issue ||
          l.basis*denominator != b.priorBasis || r.date ≥ closing ||
          holder.zeroValueFacts.any (fun fs => fs.any (fun f => f.lot == id && (f.priorLoss.any (·.date ≥ r.date) ||
            match f.title with
            | .conveyed | .exchangedForStock .. | .exchangedForStockAsPackage .. => false
            | .extinguished d | .abandoned d .. => d ≤ r.date))) then throw bad
      seen := id :: seen
      let some added := b.addedBasis | do
        incomplete := true
        continue
      if added % denominator != 0 then throw bad
      people := people.map fun t => if t.id != r.owner then t else
        {t with lots := t.lots.map fun a => if a.id == id then {a with basis := a.basis + added/denominator} else a}
  if incomplete then throw (review .missing "retainedParcelBasis" "§§165, 263(a), Commissioner v. Fink"
    "determine the treatment of the prior surrender or attribute its known total basis to the particular shares subsequently exchanged")
  return {x with parties := people, priorShareSurrender := none, surrenderIssuerNewShares := none}

private def assessHistoricalSurrender (x : Exchange)
    (unsettledForeignOwner : Option Nat := none) : Except FormationReview FormationResult := do
  let some s := x.priorShareSurrender | do
    if x.surrenderIssuerNewShares.isSome then throw (review .invalid "surrenderClosingContext" "§351(a)"
      "the opening share register requires an identified stock surrender to the issuer")
    return ← assessAfterSurrender x unsettledForeignOwner
  match validateExchangeContext x with
  | .error r => if r.kind == .scope || r.kind == .invalid then throw r
  | .ok _ => pure ()
  checkTransferorIds x
  let rows ← s.post x.date
  if let some issued := x.surrenderIssuerNewShares then checkSurrenderClosing x s issued
  let companion ← captureLeg (do assessAfterSurrender (← applySurrenderBasis x s.issuer s.issue rows))
  return .shareSurrender s.issuer s.issue rows companion

private def triangularExchangeIntegration := review .missing "triangularExchangeIntegration" "§351(a)"
  "establish whether the later parent stock issue is separately negotiated and priced"

private def assessForwardTriangular (x : Exchange) (m : ForwardTriangularMerger) :
    Except FormationReview FormationResult := do
  let transferred := (m.targetLots.map (·.value)).sum
  let boot := m.bootValue.getD 0
  let debt := m.assumedLiabilities.getD 0
  let invalid := review .invalid "triangularMergerTrace" "§368(a)(1)(A), (a)(2)(D), (c)"
    "identify the distinct target, survivor and stock issuer, their earlier closing, and the traced parent voting-stock consideration"
  if !([m.target,m.survivor,m.parent] : List Nat).Nodup || !calendarDate m.date ||
      m.date / 10000 != 2025 || m.date >= x.date || m.targetLots.isEmpty ||
      !(m.targetLots.map (·.id)).Nodup || m.targetLots.any (fun l =>
        l.value == 0 || !calendarDate l.acquired || l.acquired > m.date ||
        x.parties.any (fun p => p.lots.any (·.id == l.id))) ||
      m.parentSharesIssued == 0 || m.parentVotesPerShare == 0 ||
      transferred != m.parentStockValue + boot + debt ||
      (m.parentBasisInSurvivorBefore.isSome && boot > 0 && m.bootProvidedByParent.isNone) ||
      transferred > m.targetGrossAssetValue ||
      m.parentHoldingsInSurvivor.isEmpty ||
      !(m.parentHoldingsInSurvivor.map (fun h => (h.owner,h.stockClass))).Nodup ||
      m.parentHoldingsInSurvivor.any (fun h => h.owner == m.target || h.shares == 0 ||
        m.parentHoldingsInSurvivor.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)) ||
      x.reorganizationPlan || x.assetPlan.isSome || x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome || x.foreignParty ||
      x.international.isSome || x.foreignAssetTransfer.isSome then throw invalid
  if m.independentlyNegotiated != some true then
    throw triangularExchangeIntegration
  let issue := if m.domesticParties == some false || m.statutorySuccession == some false ||
      m.hypotheticalParentMerger == some false || m.substantiallyAllTargetProperties == some false ||
      !controls [m.parent] m.parentHoldingsInSurvivor then
    some (review .scope "triangularMergerRouteUnavailable" "§368(a)(1)(A), (a)(2)(D), (c)"
      "the supplied jurisdiction, merger prerequisites or ownership prevent the covered domestic forward merger route")
  else if m.domesticParties.isNone || m.statutorySuccession.isNone || m.hypotheticalParentMerger.isNone ||
      (transferred != m.targetGrossAssetValue && m.substantiallyAllTargetProperties != some true) then
    some (review .missing "triangularMergerRequirements" "§368(a)(1)(A), (a)(2)(D), (c)"
      "establish domestic organization, statutory succession, hypothetical parent merger qualification and the extent of property transferred")
  else none
  let parentBasisAfter : Option Nat := if issue.isSome then none else
    m.parentBasisInSurvivorBefore.map fun b =>
      b + ((m.targetLots.map (·.basis)).sum - debt - (if m.bootProvidedByParent == some false then boot else 0))
  let domestic ← captureLeg (assessHistoricalSurrender {x with forwardTriangularMerger := none})
  return .forwardTriangular m.target m.survivor m.parent (m.targetLots.map (·.id)) issue domestic parentBasisAfter

private def assessReverseTriangular (x : Exchange) (m : ReverseTriangularMerger) :
    Except FormationReview FormationResult := do
  let transferred := (m.targetLots.map (·.value)).sum
  let boot := m.bootValue.getD 0
  let debt := m.assumedLiabilities.getD 0
  let invalid := review .invalid "reverseTriangularTrace" "§368(a)(1)(A), (a)(2)(E), (c)"
    "identify the distinct surviving target, merged subsidiary and parent, their earlier closing, retained assets, voting stock and post-merger target registers"
  let tAfter := m.targetHoldingsAfter
  let acq := m.targetSharesAcquiredForVotingStock
  if !([m.target,m.mergedSubsidiary,m.parent] : List Nat).Nodup || !calendarDate m.date ||
      m.date / 10000 != 2025 || m.date >= x.date || m.targetLots.isEmpty ||
      !(m.targetLots.map (·.id)).Nodup || m.targetLots.any (fun l =>
        l.value == 0 || !calendarDate l.acquired || l.acquired > m.date ||
        x.parties.any (fun p => p.lots.any (·.id == l.id))) ||
      transferred > m.targetGrossAssetValue ||
      m.parentSharesIssued == 0 || m.parentVotesPerShare == 0 || m.parentStockValue == 0 ||
      m.parentStockValue + boot > m.targetGrossAssetValue ||
      (m.parentBasisInSubsidiaryBefore.isSome && boot > 0 && m.bootProvidedByParent.isNone) ||
      (m.useShareholderCarryoverBasis == some true && (boot > 0 || m.targetShareholderAggregateBasis.isNone || m.parentBasisInSubsidiaryBefore.isNone)) ||
      tAfter.isEmpty || !(tAfter.map (fun h => (h.owner,h.stockClass))).Nodup ||
      tAfter.any (fun h => h.owner == m.mergedSubsidiary || h.owner == m.target || h.shares == 0 ||
        tAfter.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)) ||
      acq.isEmpty || !(acq.map (fun h => (h.owner,h.stockClass))).Nodup ||
      acq.any (fun a => a.owner != m.parent || a.shares == 0 ||
        !tAfter.any (fun h => h.owner == m.parent && h.stockClass == a.stockClass &&
          h.votesPerShare == a.votesPerShare && a.shares ≤ h.shares)) ||
      x.reorganizationPlan || x.assetPlan.isSome || x.forwardTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome ||
      x.foreignParty || x.international.isSome || x.foreignAssetTransfer.isSome then throw invalid
  if m.independentlyNegotiated != some true then
    throw triangularExchangeIntegration
  let totalVotes := (tAfter.map fun h => h.shares * h.votesPerShare).sum
  let acqVotes := (acq.map fun h => h.shares * h.votesPerShare).sum
  let nonvotingClasses := ((tAfter.filter (·.votesPerShare == 0)).map (·.stockClass)).eraseDups
  let acquiredControlForVotingStock := totalVotes > 0 && 5 * acqVotes ≥ 4 * totalVotes &&
    nonvotingClasses.all fun cls =>
      let tot := ((tAfter.filter (·.stockClass == cls)).map (·.shares)).sum
      let got := ((acq.filter (·.stockClass == cls)).map (·.shares)).sum
      5 * got ≥ 4 * tot
  let issue := if m.domesticParties == some false || m.statutorySuccession == some false ||
      m.substantiallyAllTargetProperties == some false ||
      m.substantiallyAllSubsidiaryProperties == some false ||
      !controls [m.parent] tAfter || !acquiredControlForVotingStock then
    some (review .scope "reverseTriangularRouteUnavailable" "§368(a)(1)(A), (a)(2)(E), (c)"
      "the supplied jurisdiction, statutory prerequisites, substantially-all findings or voting-stock control acquisition prevent the covered domestic reverse triangular merger route")
  else if m.domesticParties.isNone || m.statutorySuccession.isNone ||
      m.substantiallyAllSubsidiaryProperties.isNone ||
      (transferred != m.targetGrossAssetValue && m.substantiallyAllTargetProperties != some true) then
    some (review .missing "reverseTriangularRequirements" "§368(a)(1)(A), (a)(2)(E), (c)"
      "establish domestic organization, statutory succession and substantially-all retention of target and merged-subsidiary properties")
  else none
  let parentBasisAfter : Option Nat := if issue.isSome then none else
    m.parentBasisInSubsidiaryBefore.map fun b =>
      if m.useShareholderCarryoverBasis == some true then
        b + m.targetShareholderAggregateBasis.getD 0
      else
        b + ((m.targetLots.map (·.basis)).sum - debt - (if m.bootProvidedByParent == some false then boot else 0))
  let domestic ← captureLeg (assessHistoricalSurrender {x with reverseTriangularMerger := none})
  return .reverseTriangular m.target m.mergedSubsidiary m.parent (m.targetLots.map (·.id)) issue domestic parentBasisAfter

private def assessTypeB (x : Exchange) (b : TypeBReorganization) :
    Except FormationReview FormationResult := do
  let invalid := review .invalid "typeBTrace" "§368(a)(1)(B), (c)"
    "identify distinct target and acquirer, valid closing dates, voting stock issued, surrendered target blocks and reconciled pre/post target registers"
  let integration := review .missing "typeBExchangeIntegration" "§351(a)"
    "establish whether the later acquirer stock issue is separately negotiated and priced"
  let unavailable := review .scope "typeBRouteUnavailable" "§368(a)(1)(B), (c)"
    "boot consideration, jurisdiction, plan requirements or lack of §368(c) target control after the exchange rule out the covered domestic Type B route"
  let missingReq := review .missing "typeBRequirements" "§368(a)(1)(B), (c)"
    "establish domestic organization and solely-for-voting-stock Type B plan requirements"
  let standalone := x.parties.isEmpty && x.cashUnderwritings.isEmpty && x.holdings.isEmpty
  let boot := b.bootValue.getD 0
  let before := b.targetHoldingsBefore
  let after := b.targetHoldingsAfter
  let validTable (rows : List Holding) : Bool :=
    !rows.isEmpty && (rows.map fun h => (h.owner, h.stockClass)).Nodup &&
    rows.all fun h => h.owner != b.target && h.shares > 0 &&
      rows.all fun k => k.stockClass != h.stockClass || k.votesPerShare == h.votesPerShare
  let parentInvalid : Bool :=
    b.parent.isSome != b.parentHoldingsInAcquirer.isSome ||
    (b.parent.isNone && b.parentBasisInAcquirerBefore.isSome) ||
    match b.parent, b.parentHoldingsInAcquirer with
    | some pId, some pHold =>
      let validParentTable := pId != b.target && pId != b.acquirer &&
        !b.shareholders.any (·.owner == pId) && !pHold.isEmpty &&
        (pHold.map fun h => (h.owner, h.stockClass)).Nodup &&
        pHold.all (fun h => h.owner != b.acquirer && h.owner != b.target && h.shares > 0 &&
          pHold.all fun k => k.stockClass != h.stockClass || k.votesPerShare == h.votesPerShare)
      !validParentTable
    | _, _ => false
  let sharesOf (rows : List Holding) (owner cls : Nat) : Nat :=
    ((rows.filter fun h => h.owner == owner && h.stockClass == cls).map (·.shares)).sum
  let classShares (rows : List Holding) (cls : Nat) : Nat :=
    ((rows.filter (·.stockClass == cls)).map (·.shares)).sum
  let allBlocks := b.shareholders.flatMap (·.blocks)
  let surrenderedBy (owner cls : Nat) : Nat :=
    ((((b.shareholders.filter (·.owner == owner)).flatMap (·.blocks)).filter
      (·.stockClass == cls)).map (·.shares)).sum
  let totalSurrenderedIn (cls : Nat) : Nat :=
    ((allBlocks.filter (·.stockClass == cls)).map (·.shares)).sum
  let totalValue := (allBlocks.map (·.value)).sum
  let allClasses := ((before ++ after).map (·.stockClass)).eraseDups
  let allPairs := ((before ++ after).map fun h => (h.owner, h.stockClass)).eraseDups
  let classesMatch := allClasses.all fun cls =>
    classShares before cls == classShares after cls &&
    before.all fun h => after.all fun k =>
      h.stockClass != cls || k.stockClass != cls || h.votesPerShare == k.votesPerShare
  let registerConserved := classesMatch && allPairs.all fun (owner, cls) =>
    if owner == b.acquirer then
      sharesOf after owner cls == sharesOf before owner cls + totalSurrenderedIn cls
    else
      sharesOf after owner cls + surrenderedBy owner cls == sharesOf before owner cls
  let holderPricingOk := if boot == 0 then
    b.shareholders.all fun h =>
      ((h.blocks.map (·.value)).sum) * b.acquirerSharesIssued ==
        b.acquirerStockValue * h.acquirerSharesReceived
    else true
  if b.target == b.acquirer || !calendarDate b.date || b.date / 10000 != 2025 ||
      !calendarDate x.date || x.date / 10000 != 2025 ||
      (!standalone && b.date >= x.date) ||
      x.reorganizationPlan || x.assetPlan.isSome || x.forwardTriangularMerger.isSome ||
      x.reverseTriangularMerger.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome || x.foreignParty || x.international.isSome ||
      x.foreignAssetTransfer.isSome || x.bankruptcyStockForDebt ||
      x.courtPayments.isSome || x.courtG.isSome ||
      (standalone && (!x.distributions.isEmpty || !x.founderTransfers.isEmpty ||
        x.relatedAcquisition.isSome || x.stockSaleSeries.isSome ||
        x.priorShareSurrender.isSome || x.bindingOldShareSale.isSome ||
        x.bindingNewShareSale.isSome || x.inKindRedemption.isSome ||
        x.stockConduitRedemption.isSome || x.soleOwnerContribution.isSome ||
        x.soleOwnerFixedSenior.isSome)) ||
      b.acquirerSharesIssued == 0 || b.acquirerVotesPerShare == 0 ||
      b.acquirerStockValue == 0 || b.shareholders.isEmpty ||
      !validTable before || !validTable after || !registerConserved || parentInvalid ||
      !(b.shareholders.map (·.owner)).Nodup ||
      b.shareholders.any (fun h => h.owner == b.target || h.owner == b.acquirer ||
        h.acquirerSharesReceived == 0 || h.blocks.isEmpty) ||
      (b.shareholders.map (·.acquirerSharesReceived)).sum != b.acquirerSharesIssued ||
      !(allBlocks.map (·.block)).Nodup ||
      allBlocks.any (fun blk => blk.shares == 0 || blk.value == 0 ||
        !calendarDate blk.acquired || blk.acquired > b.date) ||
      b.shareholders.any (fun h => h.blocks.any fun blk =>
        !before.any fun row => row.owner == h.owner && row.stockClass == blk.stockClass &&
          row.votesPerShare == blk.votesPerShare) ||
      b.shareholders.any (fun h => (h.blocks.map (·.stockClass)).eraseDups.any fun cls =>
        surrenderedBy h.owner cls > sharesOf before h.owner cls) ||
      totalValue != b.acquirerStockValue + boot || !holderPricingOk then
    throw invalid
  if !standalone && b.independentlyNegotiated != some true then
    throw integration
  let hasControl := controls [b.acquirer] after
  let parentHasControl := match b.parent, b.parentHoldingsInAcquirer with
    | some pId, some pHold => controls [pId] pHold
    | _, _ => true
  let issue := if boot > 0 || b.domesticParties == some false ||
      b.solelyVotingPlanRequirements == some false || !hasControl || !parentHasControl then
    some unavailable
  else if b.domesticParties.isNone || b.solelyVotingPlanRequirements.isNone then
    some missingReq
  else none
  let posting : Option TypeBPosting := if issue.isSome then none else
    let holders := b.shareholders.map fun h =>
      let bps := h.blocks.map fun blk =>
        (⟨blk.block, (blk.value : Int) - blk.basis, 0, blk.value, blk.basis, blk.basis,
          if blk.tackable then blk.acquired else b.date, blk.acquired⟩ : TypeBBlockPosting)
      (⟨h.owner, h.acquirerSharesReceived, h.acquirerStockClass,
        (bps.map (·.acquirerStockValue)).sum, 0,
        (bps.map (·.replacementBasis)).sum, bps⟩ : TypeBHolderPosting)
    let acqVotes := ((after.filter (·.owner == b.acquirer)).map fun h =>
      h.shares * h.votesPerShare).sum
    let totVotes := (after.map fun h => h.shares * h.votesPerShare).sum
    let acqBasis := (holders.map (·.aggregateStockBasis)).sum
    some ⟨b.target, b.acquirer, b.date, 0, holders,
      acqBasis, acqVotes, totVotes,
      b.parent, b.parentBasisInAcquirerBefore.map (· + acqBasis)⟩
  let companion ← if standalone then pure none
    else some <$> captureLeg (assessHistoricalSurrender {x with typeBReorganization := none})
  return .typeBReorganization b.target b.acquirer posting issue companion

private def assessTypeE (x : Exchange) (e : TypeERecapitalization) :
    Except FormationReview FormationResult := do
  let invalid := review .invalid "typeETrace" "§368(a)(1)(E), §354(a)(2), §356"
    "identify the issuer, valid closing dates, surrendered stock or security blocks, principal amounts and matching consideration values"
  let integration := review .missing "typeEExchangeIntegration" "§351(a)"
    "establish whether the later stock issue is separately negotiated and priced apart from the earlier recapitalization"
  let unavailable := review .scope "typeERouteUnavailable" "§368(a)(1)(E), §354(a)(2), §356(d)–(e)"
    "jurisdiction or plan requirements rule out the covered domestic Type E recapitalization route"
  let missingReq := review .missing "typeERequirements" "§368(a)(1)(E)"
    "establish domestic issuer organization and Type E recapitalization plan requirements"
  let standalone := x.parties.isEmpty && x.cashUnderwritings.isEmpty && x.holdings.isEmpty
  let allBlocks := e.holders.flatMap (·.blocks)
  if !calendarDate e.date || e.date / 10000 != 2025 ||
      !calendarDate x.date || x.date / 10000 != 2025 ||
      (!standalone && e.date >= x.date) ||
      x.reorganizationPlan || x.assetPlan.isSome || x.forwardTriangularMerger.isSome ||
      x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome ||
      x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome ||
      x.foreignParty || x.international.isSome || x.foreignAssetTransfer.isSome ||
      x.bankruptcyStockForDebt || x.courtPayments.isSome || x.courtG.isSome ||
      (standalone && (!x.distributions.isEmpty || !x.founderTransfers.isEmpty ||
        x.relatedAcquisition.isSome || x.stockSaleSeries.isSome ||
        x.priorShareSurrender.isSome || x.bindingOldShareSale.isSome ||
        x.bindingNewShareSale.isSome || x.inKindRedemption.isSome ||
        x.stockConduitRedemption.isSome || x.soleOwnerContribution.isSome ||
        x.soleOwnerFixedSenior.isSome)) ||
      e.holders.isEmpty || !(e.holders.map (·.owner)).Nodup ||
      e.holders.any (fun h => h.owner == e.issuer || h.blocks.isEmpty ||
        h.newSecurityValue.isSome != h.newSecurityPrincipal.isSome ||
        h.newSecurityValue == some 0 || h.newSecurityPrincipal == some 0 ||
        (h.accruedInterestAttributable.getD 0 > 0 && !h.blocks.any (·.isSecurity)) ||
        (h.blocks.map (·.value)).sum == h.accruedInterestAttributable.getD 0 ||
        (h.blocks.map (·.value)).sum != h.stockValue + h.newSecurityValue.getD 0 +
          h.cash.getD 0 + h.nonqualifiedPreferred.getD 0 +
          h.acquirerWarrants.getD 0 + h.accruedInterestAttributable.getD 0) ||
      !(allBlocks.map (·.block)).Nodup ||
      allBlocks.any (fun blk => blk.value == 0 || !calendarDate blk.acquired ||
        blk.acquired > e.date || blk.isSecurity != blk.principalAmount.isSome ||
        blk.principalAmount == some 0 ||
        (blk.isSecurity && blk.isNonqualifiedPreferred == some true)) then
    throw invalid
  if !standalone && e.independentlyNegotiated != some true then
    throw integration
  let issue := if e.domesticIssuer == some false ||
      e.recapitalizationPlanRequirements == some false then
    some unavailable
  else if e.domesticIssuer.isNone || e.recapitalizationPlanRequirements.isNone then
    some missingReq
  else none
  let posting : Option TypeEPosting ← if issue.isSome then pure none else do
    let shareholders ← e.holders.mapM fun h => do
      let surrenderedPrincipal :=
        ((h.blocks.filter (·.isSecurity)).filterMap (·.principalAmount)).sum
      let newSecVal := h.newSecurityValue.getD 0
      let newSecPrin := h.newSecurityPrincipal.getD 0
      let excessPrincipalBoot ← if newSecPrin > surrenderedPrincipal then
          allocate newSecVal (newSecPrin - surrenderedPrincipal) newSecPrin
        else pure 0
      let qualifyingSecVal := newSecVal - excessPrincipalBoot
      let ai := h.accruedInterestAttributable.getD 0
      let w := h.acquirerWarrants.getD 0
      let surrenderedNqpVal := ((h.blocks.filter (·.isNonqualifiedPreferred == some true)).map (·.value)).sum
      let nqp := h.nonqualifiedPreferred.getD 0
      let nqpNonrecog := min nqp surrenderedNqpVal
      let nqpBoot := nqp - nqpNonrecog
      let qualifyingValue := h.stockValue + qualifyingSecVal + nqpNonrecog + w
      let cash := h.cash.getD 0
      let totalBoot := cash + nqpBoot + excessPrincipalBoot
      let totalValue := (h.blocks.map (·.value)).sum
      let nonInterestValue := totalValue - ai
      let bootOnly := (h.stockValue + qualifyingSecVal + nqpNonrecog == 0) && !(w > 0 && surrenderedPrincipal > 0)
      let blkRows ← h.blocks.mapM fun blk => do
        let blkAi ← if ai == 0 then pure 0 else allocate ai blk.value totalValue
        let blkNonAi := blk.value - blkAi
        let blkBoot ← allocate totalBoot blkNonAi nonInterestValue
        let blkRealized : Int := (blkNonAi : Int) - blk.basis
        let blkQualifying := blkNonAi - blkBoot
        let blkWarrant ← if w == 0 || qualifyingValue == 0 then pure 0
          else allocate w blkQualifying qualifyingValue
        let blkRec := bootGain blkNonAi blk.basis blkBoot
        let blkReplBasis := blk.basis + blkRec - blkBoot
        let blkWarrantBasis ← if blkWarrant == 0 || bootOnly then pure none
          else some <$> allocate blkReplBasis blkWarrant blkQualifying
        return (blk, blkBoot, blkRealized, blkQualifying, blkRec, blkReplBasis, blkWarrant, blkWarrantBasis)
      if bootOnly then
        let pending := blkRows.map fun (blk, blkBoot, blkRealized, blkQualifying, _, _, blkWarrant, _) =>
          (⟨blk.block, blkQualifying, blkBoot, blk.basis, blkRealized,
            if blkWarrant > 0 then some blkWarrant else none⟩ : TypeEPendingBlock)
        return (⟨h.owner, h.stockValue, qualifyingSecVal, excessPrincipalBoot, cash,
          if nqp > 0 then some nqp else none, totalBoot, [], pending,
          none, none, none, none, none,
          if w > 0 then some w else none,
          if ai > 0 then some ai else none,
          if ai > 0 then some ai else none,
          if nqpNonrecog > 0 then some nqpNonrecog else none⟩ : TypeEHolderPosting)
      else
        let posted := blkRows.map fun (blk, blkBoot, blkRealized, blkQualifying, blkRec, blkReplBasis, blkWarrant, blkWarrantBasis) =>
          (⟨blk.block, blkRealized, blkQualifying, blkBoot, blkRec,
            blkReplBasis, blkBoot,
            if blk.tackable then blk.acquired else e.date,
            if blkWarrant > 0 then some blkWarrant else none,
            blkWarrantBasis⟩ : TypeEBlockPosting)
        let sumRec := (posted.map (·.recognized)).sum
        let div := mergerDividend sumRec h.dividendEffect h.ratableEP
        let sumRepl := (posted.map (·.replacementBasis)).sum
        let sumBootBasis := (posted.map (·.bootBasis)).sum
        return (⟨h.owner, h.stockValue, qualifyingSecVal, excessPrincipalBoot, cash,
          if nqp > 0 then some nqp else none, totalBoot, posted, [],
          some sumRec, div, div.map (sumRec - ·), some sumRepl, some sumBootBasis,
          if w > 0 then some w else none,
          if ai > 0 then some ai else none,
          if ai > 0 then some ai else none,
          if nqpNonrecog > 0 then some nqpNonrecog else none⟩ : TypeEHolderPosting)
    let totalBoot := (shareholders.map (·.boot)).sum
    let totalRecognized := if shareholders.all (·.recognized.isSome) then
        some ((shareholders.filterMap (·.recognized)).sum)
      else none
    pure (some ⟨e.issuer, e.date, 0, shareholders, totalBoot, totalRecognized⟩)
  let companion ← if standalone then pure none
    else some <$> captureLeg (assessHistoricalSurrender {x with typeERecapitalization := none})
  return .typeERecapitalization e.issuer posting issue companion

private def assessTypeF (x : Exchange) (f : TypeFReorganization) :
    Except FormationReview FormationResult := do
  let invalid := review .invalid "typeFTrace" "§368(a)(1)(F), Reg. §1.368-2(m)"
    "identify distinct transferor and resulting corporations, valid closing dates, target lots, pre/post share registers and matching consideration values"
  let integration := review .missing "typeFExchangeIntegration" "§351(a)"
    "establish whether the later stock issue is separately negotiated and priced apart from the earlier Type F reorganization"
  let unavailable := review .scope "typeFRouteUnavailable" "§368(a)(1)(F), Reg. §1.368-2(m)"
    "boot consideration, shifted ownership proportions, jurisdiction or failed Reg. §1.368-2(m) requirements rule out the covered domestic Type F route"
  let missingReq := review .missing "typeFRequirements" "§368(a)(1)(F), Reg. §1.368-2(m)"
    "establish domestic organization, no prior acquirer attributes, liquidation, single acquiring corporation and single acquired corporation"
  let standalone := x.parties.isEmpty && x.cashUnderwritings.isEmpty && x.holdings.isEmpty
  let boot := f.bootValue.getD 0
  let before := f.targetHoldingsBefore
  let after := f.acquirerHoldingsAfter
  let nomOk : Bool := match f.nominalFacilitatingShare with
    | none => true
    | some nom => nom.shares == 1 && nom.owner != f.target && nom.owner != f.acquirer &&
        !before.any (·.owner == nom.owner) && after.contains nom
  let effectiveAfter := match f.nominalFacilitatingShare with
    | none => after
    | some nom => after.filter (· != nom)
  let distsOk : Bool := match f.separateDistributions with
    | none => true
    | some dists => !dists.isEmpty && (dists.map (·.owner)).Nodup &&
        dists.all (fun d => d.cash > 0 && f.shareholders.any (·.owner == d.owner))
  let validTable (rows : List Holding) : Bool :=
    !rows.isEmpty && (rows.map fun h => (h.owner, h.stockClass)).Nodup &&
    rows.all fun h => h.owner != f.target && h.owner != f.acquirer && h.shares > 0 &&
      rows.all fun k => k.stockClass != h.stockClass || k.votesPerShare == h.votesPerShare
  let sharesOf (rows : List Holding) (owner cls : Nat) : Nat :=
    ((rows.filter fun h => h.owner == owner && h.stockClass == cls).map (·.shares)).sum
  let totalBefore := (before.map (·.shares)).sum
  let totalAfter := (effectiveAfter.map (·.shares)).sum
  let allPairs := ((before ++ effectiveAfter).map fun h => (h.owner, h.stockClass)).eraseDups
  let samePairs := before.length == effectiveAfter.length && allPairs.all fun (owner, cls) =>
    before.any (fun h => h.owner == owner && h.stockClass == cls) &&
    effectiveAfter.any (fun h => h.owner == owner && h.stockClass == cls)
  let sameVotes := allPairs.all fun (_, cls) =>
    before.all fun h => effectiveAfter.all fun k =>
      h.stockClass != cls || k.stockClass != cls || h.votesPerShare == k.votesPerShare
  let sameProportions := totalBefore > 0 && totalAfter > 0 && allPairs.all fun (owner, cls) =>
    sharesOf before owner cls * totalAfter == sharesOf effectiveAfter owner cls * totalBefore
  let identicalOwnership := samePairs && sameVotes && sameProportions
  let allBlocks := f.shareholders.flatMap (·.blocks)
  let beforeOwners := (before.map (·.owner)).eraseDups
  let surrenderedBy (owner cls : Nat) : Nat :=
    ((((f.shareholders.filter (·.owner == owner)).flatMap (·.blocks)).filter
      (·.stockClass == cls)).map (·.shares)).sum
  let pricingOk := if boot == 0 && identicalOwnership then
    f.shareholders.all fun h =>
      ((h.blocks.map (·.value)).sum) * f.acquirerSharesIssued ==
        f.acquirerStockValue * h.acquirerSharesReceived
    else true
  if f.target == f.acquirer || !calendarDate f.date || f.date / 10000 != 2025 ||
      !calendarDate x.date || x.date / 10000 != 2025 ||
      (!standalone && f.date >= x.date) ||
      x.reorganizationPlan || x.assetPlan.isSome || x.forwardTriangularMerger.isSome ||
      x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome ||
      x.typeERecapitalization.isSome || x.triangularTypeCMerger.isSome ||
      x.foreignParty || x.international.isSome || x.foreignAssetTransfer.isSome ||
      x.bankruptcyStockForDebt || x.courtPayments.isSome || x.courtG.isSome ||
      (standalone && (!x.distributions.isEmpty || !x.founderTransfers.isEmpty ||
        x.relatedAcquisition.isSome || x.stockSaleSeries.isSome ||
        x.priorShareSurrender.isSome || x.bindingOldShareSale.isSome ||
        x.bindingNewShareSale.isSome || x.inKindRedemption.isSome ||
        x.stockConduitRedemption.isSome || x.soleOwnerContribution.isSome ||
        x.soleOwnerFixedSenior.isSome)) ||
      f.targetLots.isEmpty || !(f.targetLots.map (·.id)).Nodup ||
      f.targetLots.any (fun l => l.value == 0 || !calendarDate l.acquired ||
        l.acquired > f.date || (l.exposure == .money && l.basis != l.value) ||
        x.parties.any (fun p => p.lots.any (·.id == l.id))) ||
      !validTable before || !validTable after ||
      f.acquirerSharesIssued == 0 || f.acquirerStockValue == 0 ||
      f.shareholders.isEmpty || !(f.shareholders.map (·.owner)).Nodup ||
      f.shareholders.length != beforeOwners.length ||
      !beforeOwners.all (fun o => f.shareholders.any (·.owner == o)) ||
      f.shareholders.any (fun h => h.blocks.isEmpty ||
        h.acquirerSharesReceived != ((effectiveAfter.filter (·.owner == h.owner)).map (·.shares)).sum ||
        (h.acquirerSharesReceived == 0 && boot == 0)) ||
      (f.shareholders.map (·.acquirerSharesReceived)).sum != f.acquirerSharesIssued ||
      !(allBlocks.map (·.block)).Nodup ||
      allBlocks.any (fun blk => blk.shares == 0 || blk.value == 0 ||
        !calendarDate blk.acquired || blk.acquired > f.date) ||
      f.shareholders.any (fun h => h.blocks.any fun blk =>
        !before.any fun row => row.owner == h.owner && row.stockClass == blk.stockClass &&
          row.votesPerShare == blk.votesPerShare) ||
      f.shareholders.any (fun h =>
        ((before.filter (·.owner == h.owner)).map (·.stockClass)).eraseDups.any fun cls =>
          surrenderedBy h.owner cls != sharesOf before h.owner cls) ||
      (f.targetLots.map (·.value)).sum != f.acquirerStockValue + boot ||
      (allBlocks.map (·.value)).sum != f.acquirerStockValue + boot ||
      !pricingOk || !nomOk || !distsOk then
    throw invalid
  if !standalone && f.independentlyNegotiated != some true then
    throw integration
  let issue := if boot > 0 || !identicalOwnership ||
      f.domesticParties == some false || f.noPriorAcquirerAttributes == some false ||
      f.targetLiquidates == some false || f.singleAcquiringCorporation == some false ||
      f.singleAcquiredCorporation == some false then
    some unavailable
  else if f.domesticParties.isNone || f.noPriorAcquirerAttributes.isNone ||
      f.targetLiquidates.isNone || f.singleAcquiringCorporation.isNone ||
      f.singleAcquiredCorporation.isNone then
    some missingReq
  else none
  let posting : Option TypeFPosting := if issue.isSome then none else
    let acquiredAssets := f.targetLots.map fun l =>
      (⟨l.id, l.basis, l.acquired⟩ : TypeFAssetBasis)
    let shareholders := f.shareholders.map fun h =>
      let bps := h.blocks.map fun blk =>
        (⟨blk.block, (blk.value : Int) - blk.basis, 0, blk.value, blk.basis,
          if blk.tackable then blk.acquired else f.date⟩ : TypeFBlockPosting)
      (⟨h.owner, h.acquirerSharesReceived, (bps.map (·.acquirerStockValue)).sum, 0,
        (bps.map (·.replacementBasis)).sum, bps⟩ : TypeFHolderPosting)
    some ⟨f.target, f.acquirer, f.date, false, 0, acquiredAssets, shareholders,
      f.separateDistributions, f.separateDistributions.map (fun ds => (ds.map (·.cash)).sum)⟩
  let companion ← if standalone then pure none
    else some <$> captureLeg (assessHistoricalSurrender {x with typeFReorganization := none})
  return .typeFReorganization f.target f.acquirer posting issue companion

private def assessTriangularTypeC (x : Exchange) (m : TriangularTypeCMerger) :
    Except FormationReview FormationResult := do
  let invalid := review .invalid "triangularTypeCTrace" "§368(a)(1)(C), (a)(2)(B), (a)(2)(C), (a)(2)(G), (c)"
    "identify distinct target, acquiring subsidiary and parent, valid closing dates, parent voting stock, target assets, boot, assumed liabilities and subsidiary share register"
  let integration := review .missing "triangularTypeCExchangeIntegration" "§351(a)"
    "establish whether the later parent stock issue is separately negotiated and priced"
  let unavailable := review .scope "triangularTypeCRouteUnavailable" "§368(a)(1)(C), (a)(2)(B), (a)(2)(C), (a)(2)(G), (c)"
    "the supplied jurisdiction, boot limit, subsidiary stock prohibition, complete distribution, substantially-all finding or §368(c) subsidiary control prevent the covered domestic triangular Type C route"
  let missingReq := review .missing "triangularTypeCRequirements" "§368(a)(1)(C), (a)(2)(B), (a)(2)(C), (a)(2)(G), (c)"
    "establish domestic organization, complete target distribution, absence of subsidiary stock consideration and the extent of property transferred"
  let standalone := x.parties.isEmpty && x.cashUnderwritings.isEmpty && x.holdings.isEmpty
  let boot := m.bootValue.getD 0
  let debt := m.assumedLiabilities.getD 0
  let transferred := (m.targetLots.map (·.value)).sum
  let subs := m.parentHoldingsInSubsidiary
  let shInvalid : Bool := match m.shareholders with
    | none => false
    | some shs =>
      let allShBlocks := shs.flatMap (·.blocks)
      shs.isEmpty || !(shs.map (·.owner)).Nodup ||
      shs.any (fun h => h.owner == m.target || h.owner == m.acquiringSubsidiary ||
        h.owner == m.parent || h.blocks.isEmpty) ||
      !(allShBlocks.map (·.block)).Nodup ||
      allShBlocks.any (fun blk => blk.value == 0 || !calendarDate blk.acquired || blk.acquired > m.date) ||
      (shs.map (·.parentSharesReceived)).sum != m.parentSharesIssued ||
      (shs.map (fun h => h.cash.getD 0 + h.nonqualifiedPreferred.getD 0)).sum != boot ||
      (allShBlocks.map (·.value)).sum != m.parentStockValue + boot ||
      shs.any (fun h =>
        let hVal := (h.blocks.map (·.value)).sum
        let hBoot := h.cash.getD 0 + h.nonqualifiedPreferred.getD 0
        hBoot > hVal ||
        ((hVal == hBoot) != (h.parentSharesReceived == 0)) ||
        (hVal - hBoot) * m.parentSharesIssued != m.parentStockValue * h.parentSharesReceived)
  if !([m.target, m.acquiringSubsidiary, m.parent] : List Nat).Nodup ||
      !calendarDate m.date || m.date / 10000 != 2025 ||
      !calendarDate x.date || x.date / 10000 != 2025 ||
      (!standalone && m.date >= x.date) ||
      m.targetLots.isEmpty || !(m.targetLots.map (·.id)).Nodup ||
      m.targetLots.any (fun l => l.value == 0 || !calendarDate l.acquired ||
        l.acquired > m.date || (l.exposure == .money && l.basis != l.value) ||
        x.parties.any (fun p => p.lots.any (·.id == l.id))) ||
      m.parentSharesIssued == 0 || m.parentVotesPerShare == 0 || m.parentStockValue == 0 ||
      transferred != m.parentStockValue + boot + debt || transferred > m.targetGrossAssetValue ||
      (m.parentBasisInSubsidiaryBefore.isSome && boot > 0 && m.bootProvidedByParent.isNone) ||
      shInvalid ||
      subs.isEmpty || !(subs.map (fun h => (h.owner, h.stockClass))).Nodup ||
      subs.any (fun h => h.owner == m.target || h.owner == m.acquiringSubsidiary || h.shares == 0 ||
        subs.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)) ||
      x.reorganizationPlan || x.assetPlan.isSome || x.forwardTriangularMerger.isSome ||
      x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome ||
      x.typeERecapitalization.isSome || x.typeFReorganization.isSome ||
      x.foreignParty || x.international.isSome || x.foreignAssetTransfer.isSome ||
      x.bankruptcyStockForDebt || x.courtPayments.isSome || x.courtG.isSome ||
      (standalone && (!x.distributions.isEmpty || !x.founderTransfers.isEmpty ||
        x.relatedAcquisition.isSome || x.stockSaleSeries.isSome ||
        x.priorShareSurrender.isSome || x.bindingOldShareSale.isSome ||
        x.bindingNewShareSale.isSome || x.inKindRedemption.isSome ||
        x.stockConduitRedemption.isSome || x.soleOwnerContribution.isSome ||
        x.soleOwnerFixedSenior.isSome)) then
    throw invalid
  if !standalone && m.independentlyNegotiated != some true then
    throw integration
  let considerationOk := votingConsiderationC m.parentStockValue boot m.targetGrossAssetValue
  let issue := if m.domesticParties == some false ||
      m.completeTargetDistribution == some false ||
      m.noSubsidiaryStockIssued == some false ||
      m.substantiallyAllTargetProperties == some false ||
      !controls [m.parent] subs ||
      !considerationOk then
    some unavailable
  else if m.domesticParties.isNone || m.completeTargetDistribution.isNone ||
      m.noSubsidiaryStockIssued.isNone ||
      (transferred != m.targetGrossAssetValue && m.substantiallyAllTargetProperties != some true) then
    some missingReq
  else none
  let posting : Option TriangularTypeCPosting ← if issue.isSome then pure none else do
    let parentVotes := ((subs.filter (·.owner == m.parent)).map fun h =>
      h.shares * h.votesPerShare).sum
    let totalVotes := (subs.map fun h => h.shares * h.votesPerShare).sum
    let assets := m.targetLots.map fun l => (⟨l.id, l.basis⟩ : MergerAssetBasis)
    let parentBasisAfter := m.parentBasisInSubsidiaryBefore.map fun b =>
      b + ((m.targetLots.map (·.basis)).sum - debt - (if m.bootProvidedByParent == some false then boot else 0))
    let shPostings ← match m.shareholders with
      | none => pure none
      | some shs => some <$> shs.mapM fun h => do
          let cash := h.cash.getD 0
          let nqp := h.nonqualifiedPreferred.getD 0
          let hBoot := cash + nqp
          let hVal := (h.blocks.map (·.value)).sum
          let hStock := hVal - hBoot
          let bootOnly := hStock == 0
          let rows ← h.blocks.mapM fun blk => do
            let blkBoot ← allocate hBoot blk.value hVal
            let blkRealized : Int := (blk.value : Int) - blk.basis
            let blkStock := blk.value - blkBoot
            let blkRec := bootGain blk.value blk.basis blkBoot
            return (blk, blkBoot, blkRealized, blkStock, blkRec)
          if bootOnly then
            let pending := rows.map fun (blk, blkBoot, blkRealized, blkStock, _) =>
              (⟨blk.block, blkStock, blkBoot, blk.basis, blkRealized⟩ : TriangularTypeCPendingBlock)
            return (⟨h.owner, h.parentSharesReceived, hStock, cash,
              if nqp > 0 then some nqp else none, hBoot, [], pending,
              none, none, none, none, none⟩ : TriangularTypeCHolderPosting)
          else
            let posted := rows.map fun (blk, blkBoot, blkRealized, blkStock, blkRec) =>
              (⟨blk.block, blkRealized, blkStock, blkBoot, blkRec,
                blk.basis + blkRec - blkBoot, blkBoot,
                if blk.tackable then blk.acquired else m.date⟩ : TriangularTypeCBlockPosting)
            let sumRec := (posted.map (·.recognized)).sum
            let div := mergerDividend sumRec h.dividendEffect h.ratableEP
            let sumRepl := (posted.map (·.replacementBasis)).sum
            let sumBootBasis := (posted.map (·.bootBasis)).sum
            return (⟨h.owner, h.parentSharesReceived, hStock, cash,
              if nqp > 0 then some nqp else none, hBoot, posted, [],
              some sumRec, div, div.map (sumRec - ·), some sumRepl, some sumBootBasis⟩ : TriangularTypeCHolderPosting)
    pure (some ⟨m.target, m.acquiringSubsidiary, m.parent, m.date, 0,
      m.parentStockValue, boot, debt, assets, parentVotes, totalVotes,
      parentBasisAfter, shPostings⟩)
  let companion ← if standalone then pure none
    else some <$> captureLeg (assessHistoricalSurrender {x with triangularTypeCMerger := none})
  return .triangularTypeC m.target m.acquiringSubsidiary m.parent posting issue companion

/-- Keep the assessed domestic issuance when a subsequent founder transfer
has an unresolved payment or basis. Project only independent companion legs. -/
private def projectForeignCompanion (owner : Nat) (foundersIndependent : Bool)
    (outcome : FormationResult) : Except FormationReview FormationResult := do
  match outcome with
  | .qualified _ | .taxable .. | .mixed .. => pure (companionPostings owner outcome)
  | .qualifiedGainPending pending companion =>
    let otherPending := pending.filter (·.owner != owner)
    let other ← projectForeignCompanion owner foundersIndependent companion
    pure (if otherPending.isEmpty then other else .qualifiedGainPending otherPending other)
  | .qualifiedPending formation transfers =>
    if !foundersIndependent then throw foreignInteraction
    pure (.qualifiedPending (formation.filter (·.owner != owner)) transfers)
  | .pendingFounderFormation qualified taxable transfers =>
    if !foundersIndependent then throw foreignInteraction
    pure (.pendingFounderFormation (qualified.filter (·.owner != owner))
      (taxable.filter (·.owner != owner)) transfers)
  | .pendingIndependentAward index payer employee parcel issue compensation original =>
    if !foundersIndependent || payer == owner || employee == owner then throw foreignInteraction
    pure (.pendingIndependentAward index payer employee parcel issue compensation
      (← projectForeignCompanion owner foundersIndependent original))
  | .pendingNoteSources formation payments =>
    if !foundersIndependent then throw foreignInteraction
    pure (.pendingNoteSources (← projectForeignCompanion owner foundersIndependent formation) payments)
  | .pendingDebtAllocation formation payments issue =>
    if !foundersIndependent then throw foreignInteraction
    pure (.pendingDebtAllocation (← projectForeignCompanion owner foundersIndependent formation) payments issue)
  | .operatingAssetPurchase sales issuance =>
    let other ← match issuance with
      | .undeterminedLeg _ => pure issuance
      | _ => projectForeignCompanion owner foundersIndependent issuance
    pure (.operatingAssetPurchase (sales.filter (·.owner != owner)) other)
  | .shareSurrender issuer issue rows companion =>
    if rows.any (·.owner == owner) then throw foreignInteraction
    pure (.shareSurrender issuer issue rows (← projectForeignCompanion owner foundersIndependent companion))
  | .abandonedProperty rows companion =>
    if rows.any (·.owner == owner) then throw foreignInteraction
    pure (.abandonedProperty rows (← projectForeignCompanion owner foundersIndependent companion))
  | .principalUnderwriting issuance resales =>
    if resales.any (fun r => r.underwriter == owner || r.purchaser == owner) then throw foreignInteraction
    pure (.principalUnderwriting (← projectForeignCompanion owner foundersIndependent issuance) resales)
  | _ => throw foreignInteraction

private def assessSeparateForeignAsset (x : Exchange) (f : SeparateForeignAssetTransfer) :
    Except FormationReview FormationResult := do
  validateExchangeContext x
  checkTransferorIds x
  let invalid := review .invalid "foreignRecipientTrace" "§351(a), §367"
    "identify the foreign recipient, the separate domestic issuer and any unresolved domestic parcel and stock issue"
  if !([f.owner,f.recipient,f.domesticIssuer] : List Nat).Nodup ||
      f.lot.value == 0 || !calendarDate f.lot.acquired || f.lot.acquired > x.date ||
      x.parties.any (fun p => p.lots.any (·.id == f.lot.id)) ||
      x.foreignParty || x.international.isSome then throw invalid
  let domestic := {x with foreignAssetTransfer := none}
  let some lot := f.domesticCandidateLot | do
    if x.parties.any (·.id == f.owner) then throw invalid
    let r ← captureLeg (assessHistoricalSurrender domestic)
    return .separateForeignAsset f.owner f.recipient f.lot.id r none
  let some candidate := x.parties.find? (·.id == f.owner) | throw invalid
  let [parcel] := candidate.lots | throw invalid
  if parcel.id != lot || candidate.issuedClasses.isEmpty || candidate.nominalForQualification ||
      candidate.stockValue == 0 || candidate.stockValue != parcel.value ||
      x.parties.length < 2 || x.integration != .independent then throw invalid
  -- Validate the stock-for-property completion before excluding any unsettled
  -- foreign-owner tax posting from either domestic scenario.
  -- Keep an unsupported taxable loss scoped to the candidate while evaluating
  -- the first scenario; its posting will be discarded, but its stock still counts.
  let full ← assessHistoricalSurrender domestic (unsettledForeignOwner := some f.owner)
  -- Independent transfers between the domestic founders still have their own
  -- basis and compensation findings when the foreign candidate's posting is removed.
  let foundersIndependent := x.founderTransfers.all fun transfer =>
    transfer.payer != f.owner && transfer.recipient != f.owner
  let admitted ← projectForeignCompanion f.owner foundersIndependent full
  let excluded ← captureLeg (assessHistoricalSurrender {domestic with parties := x.parties.filter (·.id != f.owner)})
  return .separateForeignAsset f.owner f.recipient f.lot.id excluded (some admitted)

/-- The employee’s separately priced issue, at its own date and ownership snapshot. -/
def AwardPropertySubscription.exchange (s : AwardPropertySubscription) (owner : Nat)
    (audit : Option Bool) : Exchange :=
  let party : Transferor := {
    id := owner, stockValue := s.stock.value,
    lots := [s.parcel], issuedClasses := [s.stock]}
  {
    date := s.closing, parties := [party], holdings := s.holdings,
    auditSection351 := audit,
    existingAssets := s.operatingAssets, investment := {existingPoolDiversifies := s.existingPoolDiversifies}}

private def assessAwardSubscription (x : Exchange) (s : AwardPropertySubscription) :
    Except FormationReview FormationResult := do
  let invalid := review .invalid "awardSubscriptionTrace" "§351(a),(d)(1), §83"
    "identify the employee award, a different parcel and its separately priced common shares, and the operating issuer at the property closing"
  let some t := x.founderTransfers[s.awardIndex]? | throw invalid
  let some facts := t.serviceFacts | throw invalid
  if facts.restrictedIssuerAward.isNone then throw invalid
  if !s.separatelyContracted || facts.serviceRecipient != .issuer || t.purpose != .compensation ||
      !calendarDate s.closing || s.closing < x.date || s.closing/10000 != 2025 ||
      x.foreignParty || x.international.isSome || x.forwardTriangularMerger.isSome || x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome || x.foreignAssetTransfer.isSome ||
      x.integration != .independent ||
      x.founderTransfers.any (fun transfer => (transfer.serviceFacts.bind (·.restrictedIssuerAward)).any
        (fun award => award.priceProperties.any (·.asset == s.parcel.id))) ||
      x.parties.any (fun p => p.lots.any (·.id == s.parcel.id)) ||
      s.stock.shares == 0 || s.stock.value != s.parcel.value || s.parcel.value == 0 ||
      s.operatingAssets.isEmpty || !s.operatingAssets.all (fun p => match p.exposure with
        | .operating _ => p.value > 0 | _ => false) ||
      !s.holdings.any (fun h => h.owner == t.recipient && h.stockClass == s.stock.stockClass &&
        h.votesPerShare > 0 && h.shares ≥ s.stock.shares) then throw invalid
  let propertyExchange := s.exchange t.recipient x.auditSection351
  let original ← captureLeg (assessHistoricalSurrender {x with awardPropertySubscription := none})
  let property ← captureLeg (assessIndividualFormation propertyExchange)
  return .awardAndPropertyIssue s.awardIndex t.recipient s original property

private def cashDebtLedger := review .invalid "cashDebtPurchaseLedger" "§§1001, 1012, 1271"
  "reconcile the cash sale, dated existing debt lot, buyer, obligor and closing findings"

private def cashDebtTerms := review .missing "cashDebtPurchaseTerms" "§§1001, 1012, 1271, 108(e)(4)"
  "establish the domestic dollar debt, independent taxable parties, buyer and obligor, continuing debt and cash price exclusive of interest"

private def cashDebtOutside := review .scope "cashDebtPurchaseScope" "§§1001, 1012, 1271, 108(e)(4)"
  "determine the interest allocation, retirement, agency or related-obligor treatment outside the covered cash debt purchase"

private def cashDebtPortfolio := review .missing "cashDebtPurchasePortfolio" "§351(e), Reg. §1.351-1(c)"
  "establish whether the formation corporation acquired and retained the debt as an asset at the property closing"

/-- Compare the feasible post-closing portfolios while leaving the physical cap
table and actual stock consideration unchanged. The existing-pool finding
cannot be used in a hypothetical branch in which that pool is absent. -/
private def cashAcquisitionCompanion (x : Exchange) (receipt : Position) (retained : Option Bool) :
    Except FormationReview (FormationResult × Option FormationResult) := do
  let evaluate := fun holds => if x.parties.isEmpty && x.cashUnderwritings.isEmpty then
      pure (.otherTreatment "§351(a): no separate stock exchange")
    else do
      let assets := if holds then x.existingAssets ++ [receipt] else x.existingAssets
      let investment := if !holds && retained.isNone && assets.isEmpty then
        {x.investment with existingPoolDiversifies := none} else x.investment
      captureLeg (assessHistoricalSurrender {x with existingAssets := assets, investment})
  let selected ← evaluate (retained.getD true)
  if retained.isSome then return (selected,none)
  let without ← evaluate false
  return (selected,if selected == without then none else some without)

private def assessCashDebtPurchase (x : Exchange) : Except FormationReview (Option FormationResult) := do
  let some (others,seller,lot) := cashFinancialSeller x (fun e => match e with
      | .instrument .debt .. => true | _ => false)
    | if x.cashDebtPurchase.isSome then throw cashDebtLedger else return none
  let .instrument .debt obligor _ _ := lot.exposure | throw cashDebtLedger
  -- A record here cannot replace a linked historical, court or debt-for-stock ledger.
  if x.priorShareSurrender.isSome || x.awardPropertySubscription.isSome ||
      x.inKindRedemption.isSome || x.stockConduitRedemption.isSome ||
      !seller.couponSecurities.isEmpty || seller.continuingCouponPayments.isSome then
    if x.cashDebtPurchase.isSome then throw cashDebtLedger else return none
  let normalized ← if x.cashUnderwritings.isEmpty then pure x else underwritingIssuance x
  let .stocklessReferral .. ← formProportionate normalized | throw cashDebtLedger
  let terms := x.cashDebtPurchase
  if terms.any (fun f =>
      f.seller != seller.id || f.lot != lot.id || f.obligor != obligor ||
      f.buyer == f.seller || f.seller == f.obligor ||
      f.closing != x.date || !calendarDate f.issuedOn || f.issuedOn > lot.acquired ||
      lot.acquired >= f.closing || f.closingReference.trimAscii.isEmpty ||
      (f.buyer == obligor && (f.buyerUnrelatedToObligor == some true ||
        (f.continuesOutstanding == some true && f.buyerForOwnAccount == some true)))) then throw cashDebtLedger
  let retires := terms.any (fun f => f.continuesOutstanding == some false ||
    (f.buyer == obligor && f.buyerForOwnAccount == some true))
  let excluded := retires || terms.any (fun f =>
    f.buyerIsFormationCorporation == some false && f.buyerForOwnAccount == some true)
  let separateSale := terms.any (fun f => f.buyer != obligor && f.continuesOutstanding == some true &&
    f.buyerForOwnAccount == some true && f.buyerUnrelatedToObligor == some true)
  let included := separateSale && terms.any (fun f => f.buyerIsFormationCorporation == some true)
  let unrelated := terms.any (fun f => f.independentTaxableParties == some true)
  let clean := terms.any (fun f => f.excludesInterestAndArrears == some true)
  let covered := separateSale && unrelated && clean && terms.any (·.domesticDollarDebt == some true) && lot.value ≥ lot.basis
  let sale := if covered then terms.map (fun f =>
    let gain := lot.value - lot.basis
    let discount := if gain == 0 then some 0 else f.remainingMarketDiscount.map (min gain)
    ({buyer := f.buyer, obligor, closing := x.date, recognizedGain := gain, buyerBasis := seller.cash,
      marketDiscountOrdinary := discount,
      marketDiscountReview := if discount.isSome then none else
        some (review .missing "cashDebtMarketDiscount" "§§1276, 1278"
          "establish accrued market discount after prior inclusions and principal payments through this sale")} : CashDebtPurchasePosting))
    else none
  let outside := retires || lot.value < lot.basis || terms.any (fun f =>
    f.domesticDollarDebt == some false || f.independentTaxableParties == some false ||
    f.buyerUnrelatedToObligor == some false ||
    f.buyerForOwnAccount == some false || f.excludesInterestAndArrears == some false)
  let issue := if covered then none else some (if outside then cashDebtOutside else cashDebtTerms)
  let remaining := {x with parties := others, cashDebtPurchase := none}
  let receipt : Position := ⟨terms.elim seller.id (·.buyer),lot.exposure,lot.value⟩
  let retained := if excluded then some false else if included then some true else none
  let (selected,alternative) ← cashAcquisitionCompanion remaining receipt retained
  return some (.cashDebtInstrumentPurchase seller.id lot.id obligor sale issue
    (alternative.map fun _ => cashDebtPortfolio) selected alternative)

private def cashNoncorporatePurchaseLedger :=
  review .invalid "cashNoncorporatePurchaseLedger" "§351(a), §368(c)"
    "reconcile a dated separate cash acquisition of the identified domestic noncorporate interest with no actual or constructive stock"

private def cashNoncorporateDisposition :=
  review .scope "cashNoncorporateDisposition" "§§1001, 741, 751, 752"
    "determine the seller's entity classification, liability relief, ordinary allocations and resulting tax outside this §351 assessment"

private def cashNoncorporatePortfolio :=
  review .missing "cashNoncorporatePortfolio" "§351(e), Reg. §1.351-1(c)"
    "establish whether each purchased interest remained an asset of the formation corporation at the property closing"

private def traceCashNoncorporatePurchase (x : Exchange) (e : CashNoncorporateInterestPurchase) :
    Except FormationReview (List Transferor × Position) := do
  let some (others,seller,lot) := cashFinancialSeller x (fun exposure => match exposure with
    | .interest entity _ (.otherEntity _) => entity == e.entity
    | _ => false) | throw cashNoncorporatePurchaseLedger
  if x.cashDebtPurchase.isSome || x.priorShareSurrender.isSome ||
      x.awardPropertySubscription.isSome || x.inKindRedemption.isSome || x.stockConduitRedemption.isSome ||
      !seller.couponSecurities.isEmpty || seller.continuingCouponPayments.isSome ||
      e.seller != seller.id || e.lot != lot.id || e.seller == e.entity ||
      e.buyer == seller.id || e.buyer == e.entity || e.closing != x.date ||
      e.closingReference.trimAscii.isEmpty || !e.domesticNoncorporateInterest ||
      !e.separateCashOnlyNoStock || !e.buyerForOwnAccount then throw cashNoncorporatePurchaseLedger
  return (others,⟨e.buyer,lot.exposure,lot.value⟩)

private def assessCashNoncorporatePurchase (x : Exchange) (e : CashNoncorporateInterestPurchase) :
    Except FormationReview FormationResult := do
  let (others,receipt) ← traceCashNoncorporatePurchase x e
  -- Validate the whole original consideration ledger before removing the seller.
  let _ ← formProportionate x
  let remaining := {x with
    parties := others
    cashNoncorporateInterestPurchase := none
    cashNoncorporateInterestPurchases := none}
  let (selected,alternative) ← cashAcquisitionCompanion remaining receipt e.retainedByFormation
  return .cashNoncorporateInterestPurchase e cashNoncorporateDisposition
    (alternative.map fun _ => cashNoncorporatePortfolio) selected alternative

private def assessCashNoncorporatePurchases (x : Exchange) (terms : List CashNoncorporateInterestPurchase) :
    Except FormationReview FormationResult := do
  let sellers := terms.map (·.seller)
  let retainedBuyers := (terms.filterMap fun e =>
    if e.retainedByFormation == some true then some e.buyer else none).eraseDups
  let evident (e : CashNoncorporateInterestPurchase) : Option Position := do
    let seller ← x.parties.find? (fun (party : Transferor) => party.id == e.seller)
    let lot ← seller.lots.find? (fun (property : Lot) => property.id == e.lot)
    let .interest entity _ (.otherEntity _) := lot.exposure | none
    let onlyLot := seller.lots.length == 1
    if entity != e.entity || e.seller == entity ||
        e.buyer == e.seller || e.buyer == entity || e.closing != x.date ||
        !calendarDate lot.acquired || lot.acquired > e.closing ||
        e.closingReference.trimAscii.isEmpty || !e.domesticNoncorporateInterest ||
        !e.separateCashOnlyNoStock || !e.buyerForOwnAccount || lot.value == 0 || seller.cash < lot.value ||
        (onlyLot && (seller.cash != lot.value || seller.stockValue > 0 || !seller.issuedClasses.isEmpty)) then none
    else some (⟨e.buyer,lot.exposure,lot.value⟩ : Position)
  let terms := terms.mergeSort (fun left right => left.seller ≤ right.seller)
  let receipts := terms.mapM fun e => (evident e).map fun position => (e.retainedByFormation,position)
  if terms.isEmpty || !sellers.Nodup || x.cashNoncorporateInterestPurchase.isSome ||
      retainedBuyers.length > 1 || receipts.isNone then throw cashNoncorporatePurchaseLedger
  let receipts := receipts.getD []
  let supportedContext := terms.all (fun e =>
    let localSale := {x with parties := x.parties.filter fun p => p.id == e.seller || !sellers.contains p.id}
    (cashFinancialSeller localSale (fun exposure => match exposure with
      | .interest entity _ (.otherEntity _) => entity == e.entity
      | _ => false)).isSome) &&
    x.priorShareSurrender.isNone && x.awardPropertySubscription.isNone &&
    x.inKindRedemption.isNone && x.stockConduitRedemption.isNone && x.cashDebtPurchase.isNone &&
    x.parties.all (fun p => !sellers.contains p.id || (p.couponSecurities.isEmpty && p.continuingCouponPayments.isNone))
  let attach := fun first => terms.foldr
    (fun e next => .cashNoncorporateInterestPurchase e cashNoncorporateDisposition none next none) first
  if !supportedContext then
    return attach (.undeterminedLeg {stocklessExchangeDisposition with message :=
      "resolve how the documented cash purchases interact with the other regime before assessing the issuer's portfolio"})
  if let [single] := terms then return ← assessCashNoncorporatePurchase x single
  let _ ← formProportionate x
  let others := x.parties.filter fun p => !sellers.contains p.id
  let retained := receipts.filterMap fun (retained,receipt) => if retained == some true then some receipt else none
  let remaining := {x with
    parties := others
    existingAssets := x.existingAssets ++ retained
    cashNoncorporateInterestPurchases := none}
  let remaining ← if remaining.cashUnderwritings.isEmpty then pure remaining else underwritingIssuance remaining
  let possible := receipts.filterMap fun (retained,receipt) => if retained.isNone then some receipt else none
  let participants := contributingOwners remaining.parties
  let contributions := remaining.parties.flatMap fun p => if participants.contains p.id then
    p.lots.map fun l => (⟨p.id,l.exposure,l.value⟩ : Position) else []
  -- Cash asset sellers here convey exclusively operating property. Omitting
  -- their assets can only raise the maximum investment percentage. RICs,
  -- REITs, and later portfolio plans need the full evaluator.
  let portfolioBound := !x.investment.ricOrReit && x.investment.plannedCompany.isNone &&
    !x.investment.laterDiversification &&
    (match investmentAssetTest (remaining.existingAssets ++ contributions ++
      possible.map (fun p => {p with exposure := .unknownInvestment})) x.investment with
    | .ok (some false) => true
    | _ => false)
  let assess := fun (added : List Position) =>
    let existingAssets := remaining.existingAssets ++ added
    let investment := if !possible.isEmpty && existingAssets.isEmpty then
      {remaining.investment with existingPoolDiversifies := none} else remaining.investment
    captureLeg (assessHistoricalSurrender {remaining with existingAssets,investment})
  let table ← if remaining.parties.isEmpty then pure [] else checkedFormationHoldings remaining
  let pendingPortfolio := FormationResult.undeterminedLeg cashNoncorporatePortfolio
  let companion ← if remaining.parties.isEmpty then pure (.otherTreatment "§351(a): no separate stock exchange")
    else if possible.isEmpty || !controls participants table || portfolioBound then assess []
    else if possible.length ≤ 4 then do
      -- A small portfolio can be decided by comparison of every feasible
      -- retained subset through assessment, including the RIC and plan tests.
      let subsets := possible.foldr (fun receipt rest => rest ++ rest.map (receipt :: ·)) [[]]
      let portfolios := subsets.filter fun added =>
        (((retained ++ added).map (·.owner)).eraseDups).length ≤ 1
      let baseline ← assess []
      let same ← portfolios.allM fun added => if added.isEmpty then pure true else do
        let alternative ← assess added
        pure (baseline == alternative)
      pure (if same then baseline else pendingPortfolio)
    else pure pendingPortfolio
  -- The deepest companion uses the common retained portfolio.
  return attach companion

private def successiveScopeMessage :=
  "determine the steps as a whole with other regimes, nonstock consideration, or a later transfer outside section 351"

private def successiveScope := review .gap "successiveIssueInteraction" "§351(a), §368(c), Rev. Rul. 2003-51"
  successiveScopeMessage

private def badSuccessiveIssue := review .invalid "successiveIssueRecord" "§351(a), §368(c), Rev. Rul. 2003-51"
  "reconcile actual control snapshots, successor share lots, and the dated stock-for-property issues"

private def missingSuccessiveIssue := review .missing "successiveIssueRecordMissing" "§351(a), §368(c), Rev. Rul. 2003-51"
  "identify all original share blocks tendered, including distinct historical and current stock lots"

private structure SuccessiveOpeningLot where
  owner : Nat
  stockClass : Nat
  sourceContract : Option FounderOriginalContract
  shares : Nat
  basis : Nat
  acquired : Nat

/-- Reconstruct the independently reported successor issue using the
source costs derived at the original issue. -/
def successiveExchange (issue : SuccessiveIssue) (carried : List SuccessiveCarryForward)
    (audit : Option Bool) : Exchange :=
  let parties := issue.parties.map fun p =>
    let lots := p.lots.map fun l =>
      let matched := carried.find? (fun b => b.owner == p.id && b.lot == l.id)
      matched.elim l (fun b => {l with basis := b.basis, acquired := b.acquired})
    {p with lots}
  {
    date := issue.secondDate
    parties := parties
    holdings := issue.holdings
    investment := issue.investment
    existingAssets := issue.existingAssets.getD []
    postLookThrough := issue.postLookThrough
    reporting := issue.reporting
    auditSection351 := audit
  }

/-- Target control uses the original issuer's share register, including
any block already held by the successor. It is a different stock population
from the successor's own §351 control test. The tender record is validated
before either register is reported as a fact. -/
def successiveTargetControl (x : Exchange) (issue : SuccessiveIssue) : Bool :=
  let retained := x.holdings.filter fun h => !issue.stockDeliveries.any (fun d =>
    d.owner == h.owner && d.stockClass == h.stockClass)
  let acquired := issue.stockDeliveries.filterMap fun d =>
    (x.holdings.find? (fun h => h.owner == d.owner && h.stockClass == d.stockClass)).map fun h =>
      {h with owner := issue.secondIssuer, shares := d.shares}
  controls [issue.secondIssuer] (retained ++ acquired)

private def assessSuccessiveIssue (x : Exchange) (s : SuccessiveIssue) :
    Except FormationReview FormationResult := do
  let possibleSuccessive := x.integration == .qualifiedSuccessive || x.integration == .unresolved
  if !possibleSuccessive || s.firstIssuer == s.secondIssuer ||
      s.sequenceReference.trimAscii.isEmpty || !calendarDate s.secondDate || x.date > s.secondDate ||
      x.parties.any (fun p => p.id == s.firstIssuer || p.id == s.secondIssuer) ||
      s.parties.any (fun p => p.id == s.firstIssuer || p.id == s.secondIssuer) ||
      x.cashUnderwritings.any (fun u => u.purchaser == s.firstIssuer || u.purchaser == s.secondIssuer) then
    throw badSuccessiveIssue
  validateExchangeContext {x with integration := .qualifiedSuccessive}
  if x.foreignParty || x.international.isSome || x.relatedAcquisition.isSome ||
      x.stockSaleSeries.isSome || x.cashUnderwritings.any (fun u => u.principalResale.isSome || (!u.agent && !u.transitory)) ||
      !x.founderTransfers.isEmpty ||
      x.forwardTriangularMerger.isSome || x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome || x.foreignAssetTransfer.isSome || x.reorganizationPlan ||
      x.bankruptcyStockForDebt || !x.distributions.isEmpty || x.qualified355ControlTable.isSome ||
      x.awardPropertySubscription.isSome || x.priorShareSurrender.isSome || x.inKindRedemption.isSome ||
      x.stockConduitRedemption.isSome || x.cashDebtPurchase.isSome || x.cashNoncorporateInterestPurchase.isSome ||
      x.cashNoncorporateInterestPurchases.isSome || x.bindingOldShareSale.isSome || x.bindingNewShareSale.isSome then throw successiveScope
  let cleanFirst := fun (p : Transferor) =>
    p.stockValue > 0 && p.nonqualifiedPreferred+p.services+p.accruedInterest+
      p.nonsecurityClaim == 0 && p.purchaseNote.isNone && (p.earnouts.getD []).isEmpty &&
      p.issuerDebtFacts.isNone && p.issuerPurchaseRights.isNone &&
      p.preferredIssues.isEmpty && !(p.nominalForQualification) && !p.lots.isEmpty
  let cleanSecond := fun (p : Transferor) =>
    let deliversFirst := s.stockDeliveries.any (·.owner == p.id)
    let hasPreferred := p.nonqualifiedPreferred > 0 || !p.preferredIssues.isEmpty
    (p.stockValue > 0 || (!deliversFirst && hasPreferred)) &&
    p.accruedInterest + p.nonsecurityClaim == 0 &&
    p.purchaseNote.isNone && (p.earnouts.getD []).isEmpty &&
    (p.restrictedServiceAwards.getD []).isEmpty &&
    p.preferredIssues.all (·.bindingContractShares.isNone) &&
    p.issuerDebtFacts.isNone && p.issuerPurchaseRights.isNone &&
    !(p.nominalForQualification) && !p.lots.isEmpty
  if !(x.parties.all cleanFirst && s.parties.all cleanSecond) then throw successiveScope
  if x.parties.any (·.issuedClasses.isEmpty) ||
      !x.parties.all (fun p => s.stockDeliveries.any (·.owner == p.id)) ||
      !s.parties.any (fun p => !x.parties.any (·.id == p.id) &&
        !x.cashUnderwritings.any (·.purchaser == p.id)) then throw missingSuccessiveIssue
  let baseFirst := {x with integration := .independent, successiveIssue := none}
  let firstInput ← if x.cashUnderwritings.isEmpty then pure baseFirst else underwritingIssuance baseFirst
  let firstRegister ← checkedFormationHoldings firstInput
  let owners := firstInput.parties.map (·.id)
  let firstControl := controls owners firstRegister
  let firstIssueRows := firstInput.parties.flatMap fun p =>
    p.issuedClasses.map fun c => (p.id,c.stockClass,c.shares)
  let foundingShares := firstRegister.filter (fun h => owners.contains h.owner)
  if !bindingRegisterMatches (firstIssueRows.map (fun (o,c,n) =>
      ⟨o,c,n,(foundingShares.find? (fun h => h.owner == o && h.stockClass == c)).elim 0 (·.votesPerShare)⟩))
      foundingShares then throw missingSuccessiveIssue
  let first ← formProportionate firstInput (directContractSplit := true)
  let (qs,ts) := founderIssuanceRows first
  if qs.isEmpty && ts.isEmpty then throw successiveScope
  let mut expected : List SuccessiveOpeningLot := []
  for p in firstInput.parties do
    if !x.parties.any (·.id == p.id) && !s.stockDeliveries.any (·.owner == p.id) then continue
    let q := qs.find? (·.owner == p.id)
    let t := ts.find? (·.owner == p.id)
    let qParts := q.elim [] (·.contractStockBlocks)
    let tParts := t.elim [] (·.contractStockBlocks)
    let historicalQualified := q.any (fun row =>
      row.lots.any (fun b => p.investmentContractLots.any (·.contains b.lot)))
    let qualifiedAcquired ← if let some row := q then
      match (row.lots.map (·.stockAcquired)).eraseDups with
      | [date] => pure date
      | _ => throw missingSuccessiveIssue
      else pure x.date
    let sources ← if q.isNone && t.isSome && p.investmentContract.any (·.protects) &&
        p.investmentContractLots.any (fun ids => !ids.isEmpty && ids.length < p.lots.length) then do
      let (historical,current) ← splitContractParty p x.date
      pure [(historical.2,true,x.date),(current.2,false,x.date)]
      else pure [(qParts,historicalQualified,qualifiedAcquired),(tParts,!historicalQualified,x.date)]
    for c in p.issuedClasses do
      if sources.all (fun (pieces,_,_) => pieces.isEmpty) then
        let basis ← if let some row := q then do
          let some (_,_,basis) := row.stockClasses.find? (fun (id,_,_) => id == c.stockClass)
            | throw missingSuccessiveIssue
          pure basis
        else pure c.value
        expected := expected ++ [⟨p.id,c.stockClass,none,c.shares,basis,qualifiedAcquired⟩]
      else
        for (pieces,historical,date) in sources do
          if let some piece := pieces.find? (·.stockClass == c.stockClass) then
            if piece.shareDenominator != 1 then throw missingSuccessiveIssue
            let origin := if historical then FounderOriginalContract.historical else .current
            expected := expected ++ [⟨p.id,c.stockClass,some origin,piece.shareNumerator,piece.basis,date⟩]
  let stockKey := fun (d : SuccessiveStockDelivery) => (d.owner,d.stockClass,d.sourceContract)
  let matchBlock := fun (d : SuccessiveStockDelivery) (b : SuccessiveOpeningLot) =>
    stockKey d == (b.owner,b.stockClass,b.sourceContract) && d.shares == b.shares
  let deliveredKeys := s.stockDeliveries.map stockKey
  if deliveredKeys.eraseDups.length != deliveredKeys.length ||
      !(s.stockDeliveries.map (·.lot)).Nodup ||
      s.stockDeliveries.any (fun d => !expected.any (matchBlock d)) then throw badSuccessiveIssue
  if expected.length != s.stockDeliveries.length then throw missingSuccessiveIssue
  let awaitLots := fun (p : Transferor) =>
    p.lots.filter (fun l => match l.exposure with
      | .security issuer _ => issuer == s.firstIssuer
      | _ => false)
  for p in s.parties do
    if (awaitLots p).any (fun l => !s.stockDeliveries.any (fun d => d.owner == p.id && d.lot == l.id)) then
      throw badSuccessiveIssue
  if s.stockDeliveries.any (fun d => !s.parties.any (fun p => p.id == d.owner &&
        (awaitLots p).any (fun l => l.id == d.lot && l.exposure == .security s.firstIssuer d.stockClass && l.basis == 0))) then
    throw badSuccessiveIssue
  let delivered ← s.stockDeliveries.mapM fun d => do
    let some b := expected.find? (matchBlock d) | throw badSuccessiveIssue
    let some l := (s.parties.find? (·.id == d.owner)).bind (fun p =>
      p.lots.find? (·.id == d.lot)) | throw badSuccessiveIssue
    if l.acquired != x.date then throw badSuccessiveIssue
    return (d,l,b)
  if delivered.any (fun (d,l,_) => delivered.any (fun (other,k,_) =>
      d.stockClass == other.stockClass && l.value*other.shares != k.value*d.shares)) then
    throw badSuccessiveIssue
  let carried := delivered.map fun (d,_,b) => (⟨d.owner,d.lot,b.basis,b.acquired⟩ : SuccessiveCarryForward)
  let successor := successiveExchange s carried x.auditSection351
  -- A missing successor fact does not erase the original separate-step
  -- calculation. The integrated treatment and the successor filing still
  -- depend on that fact. Inconsistent successor evidence remains invalid.
  let second ← captureLeg (do formProportionate (← preparePreferred successor))
  let secondControl := match second with
    | .qualified rows => s.parties.all (fun p => rows.any (·.owner == p.id))
    | .mixed qs ts =>
      !qs.isEmpty &&
      s.parties.all (fun p => qs.any (·.owner == p.id) || ts.any (·.owner == p.id)) &&
      s.stockDeliveries.all (fun d => qs.any (·.owner == d.owner))
    | _ => false
  if !firstControl || qs.isEmpty || !secondControl then
    let successorContributorsControl := controls (s.parties.map (·.id)) s.holdings
    let why := if !firstControl then
      "the original contributors fail the first issuer’s recorded control test. Identify whether the binding plan delivers their property directly to the successor, the consideration and parcel allocations for any direct or downstream disposition, and the assets and shares the original issuer actually retains"
      else if !successorContributorsControl && successiveTargetControl x s then
        "the successor contributors fail §351 control but the successor acquires control of the original issuer. Establish the historic target business or significant business assets and their continuation, whether the plan acquired any target shares for consideration other than qualifying voting stock under §368(a)(1)(B), and whether the binding plan required a liquidation or direct or downstream asset delivery before applying §354 or Rev. Rul. 70-140"
      else if !successorContributorsControl then
        "the successor contributors and the disclosed target stock acquisition both fail their separate control tests. Identify other planned target shares or asset transfers, allocation and any applicable reorganization before selecting the whole transaction treatment"
      else if let .undeterminedLeg why := second then
        "determine the successor’s qualification before applying the successive-transfer rule: " ++ why.message
      else successiveScopeMessage
    return .successiveIssue carried (some {successiveScope with message := why}) first second
  return .successiveIssue carried none first second

private def invalidContractClosingRegister := review .invalid "contractClosingRegister" "§351(a), §368(c)"
  "reconcile the independent closing dates, opening owners and additions from the actual class allotments"

private def matchesContractIssue (before after : List Holding) (parties : List Transferor) : Bool :=
  let key := fun (h : Holding) => (h.owner,h.stockClass)
  let issues := parties.flatMap fun p =>
    p.propertyIssueClasses.map fun c => ((p.id,c.stockClass),c.shares)
  (before.map key).Nodup && (after.map key).Nodup &&
    before.all (fun h => h.shares > 0 && after.any fun a => key h == key a && h.votesPerShare == a.votesPerShare) &&
    issues.all (fun (k,_) => after.any (fun h => key h == k)) &&
    after.all fun h =>
      let old := (before.find? (fun prior => key prior == key h)).elim 0 (·.shares)
      let issued := (issues.filterMap fun (k,n) => if k == key h then some n else none).sum
      h.shares > 0 && h.shares == old + issued &&
        !after.any (fun k => k.stockClass == h.stockClass && k.votesPerShare != h.votesPerShare)

/-- With no interim share movements, subtract the opening shares and any
already identified allotment from the actual post-issue class count. A
sole remaining class takes the separately known issue value. Multiple
classes still need a price breakdown, but their physical counts reconcile
the register before that price question is reported. -/
private def inferContractCompanionIssue (before after : List Holding)
    (p : Transferor) : Transferor × Bool :=
  if p.stockValue == 0 || !p.issuedClasses.isEmpty then (p,false)
  else
    let candidates := after.filterMap fun h =>
      if h.owner != p.id then none else
        let prior := (before.find? (fun k => k.owner == p.id && k.stockClass == h.stockClass)).elim 0 (·.shares)
        let traced := (p.propertyIssueClasses.find? (·.stockClass == h.stockClass)).elim 0 (·.shares)
        let remaining := h.shares-prior-traced
        if remaining == 0 then none else some (⟨h.stockClass,remaining,0⟩ : IssuedClass)
    match candidates with
    | [one] =>
      if p.preferredIssues.isEmpty && p.nonqualifiedPreferred == 0 && p.issuerDebtFacts.isNone &&
          p.restrictedServiceAwards.all List.isEmpty then
        ({p with issuedClasses := [{one with value := p.stockValue}]},false)
      else ({p with issuedClasses := candidates},true)
    | _ => ({p with issuedClasses := candidates},true)

/-- With no alternate portfolio, omitted operating parcels can only
increase the denominator. Do not infer an asset percentage from a supplied
potential owner whose stock or cash is partitioned by a different regime. -/
private def earlierPortfolioImmaterial (earlier : Transferor) (later : Exchange) : Bool :=
  let f := later.investment
  let noAlternate := later.postLookThrough.isNone && f.subsidiaryStructure.isNone &&
    f.plannedCompany.isNone && !f.ricOrReit
  let ordinary := later.parties.all fun p =>
    p.stockValue > 0 && !p.nominalForQualification && p.issuerDebtFacts.isNone &&
      p.issuerPurchaseRights.isNone && p.operatingPurchaseDebt.isNone && p.propertyBarters.isNone &&
      p.investmentContractLots.isNone && p.investmentContractPrice.isNone && p.preferredIssues.isEmpty
  let factsConsistent := f.existingPoolDiversifies.isNone || !later.existingAssets.isEmpty
  if !noAlternate || !ordinary || !factsConsistent then false
  else if !later.existingAssets.isEmpty && f.existingPoolDiversifies == some false &&
      !f.laterDiversification then true
  else
    let onlyOperating := earlier.lots.all fun l =>
      match l.exposure with | .operating _ => true | _ => false
    let known := later.existingAssets ++ later.parties.flatMap fun p =>
      p.lots.map (fun l => (⟨p.id,l.exposure,l.value⟩ : Position))
    let below := fun historical => match investmentAssetTest known f historical with
      | .ok (some false) => true
      | _ => false
    let oldLaw := later.parties.any (fun p => p.investmentContract.any (·.protects))
    let currentLaw := later.parties.any (fun p => !p.investmentContract.any (·.protects))
    onlyOperating && (!oldLaw || below true) && (!currentLaw || below false)

/-- The two closing prices need not imply one per-share valuation. With one
valued class, its actual whole quantities come from the registers and each
arm's residual consideration supplies its value at that date. -/
private def splitDatedZeroContract (p : Transferor) (historicalFirst : Bool) (date : Nat)
    (opening firstHoldings : List Holding) : Except FormationReview (Transferor × Transferor) := do
  let some terms := p.investmentContractPrice | throw contractPriceMissing
  let [issued] := p.issuedClasses | throw worthlessLotIssue
  let covered := p.investmentContractLots.getD []
  if p.zeroStockExchanges.any (fun exchange =>
      exchange.lots.any (fun lot => covered.contains lot != covered.contains exchange.anchor)) then
    throw zeroContractStockAllocation
  let held := fun (register : List Holding) =>
    (register.find? (fun h => h.owner == p.id && h.stockClass == issued.stockClass)).elim 0 (·.shares)
  let early := held firstHoldings - held opening
  let historical := if historicalFirst then early else issued.shares-early
  if early == 0 || early >= issued.shares ||
      terms.classShares.any (· != [(issued.stockClass,historical)]) then
    throw invalidContractClosingRegister
  let pricing := {p with investmentContractPrice := some {terms with classShares := none}}
  validateContractPrice pricing
  let ((first,_),(second,_)) ← splitContractParty pricing date
  if first.stockValue == 0 || second.stockValue == 0 then throw worthlessLotIssue
  let traced := fun (arm : Transferor) (shares : Nat) =>
    {arm with
      issuedClasses := [⟨issued.stockClass,shares,arm.stockValue⟩]
      zeroValueFacts := p.zeroValueFacts.map (·.filter fun f => arm.lots.any (·.id == f.lot))}
  return (traced first historical,traced second (issued.shares-historical))

/-- Both output and filing paths use the same actual transaction ledger. -/
def separateContractExchanges (x : Exchange) (e : SeparateContractClosings) :
    Except FormationReview
      (Except FormationReview Exchange × Except FormationReview Exchange × List (Nat × List (Nat × Nat))) := do
  validateExchangeContext x
  if e.independentClosingsReference.trimAscii.isEmpty || !calendarDate e.firstDate || e.firstDate >= x.date then
    throw invalidContractClosingRegister
  validateExchangeContext {x with date := e.firstDate, agreementDate := none}
  if x.integration != .independent || x.foreignParty || x.international.isSome ||
      x.relatedAcquisition.isSome || x.stockSaleSeries.isSome || x.assetPlan.isSome ||
      x.reorganizationPlan || x.forwardTriangularMerger.isSome || x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome || x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome || x.foreignAssetTransfer.isSome ||
      x.bankruptcyStockForDebt || x.bankruptcyStockUsed.isSome || x.courtPayments.isSome ||
      x.courtG.isSome || x.courtTaxYears.isSome || x.courtRetainedConsideration.isSome ||
      x.distributions.length > 0 || x.qualified355ControlTable.isSome || x.distributor355.isSome ||
      x.ordinary355ControlTable.isSome || x.ordinaryGiftHistories.isSome || x.recordHoldingsForAwards.isSome ||
      x.awardPropertySubscription.isSome || x.founderTransfers.length > 0 || x.cashUnderwritings.length > 0 ||
      x.successiveIssue.isSome || x.priorShareSurrender.isSome || x.surrenderIssuerNewShares.isSome ||
      x.preferredTransition.isSome || x.soleOwnerContribution.isSome || x.soleOwnerFixedSenior.isSome ||
      x.inKindRedemption.isSome || x.stockConduitRedemption.isSome ||
      x.bindingOldShareSale.isSome || x.bindingNewShareSale.isSome || x.cashDebtPurchase.isSome ||
      x.cashNoncorporateInterestPurchase.isSome || x.cashNoncorporateInterestPurchases.isSome ||
      x.parties.any (fun q => q.id != e.owner &&
        q.services + q.nonsecurityClaim + q.accruedInterest > 0) then
    throw worthlessLotIssue
  let registers := e.openingHoldings.bind fun opening =>
    e.firstHoldings.map fun first => (opening,first)
  let some (opening,firstHoldings) := registers | throw (
    review .missing "contractClosingControl" "§351(a), §368(c)"
      "supply the actual legal ownership registers immediately before and after the first independently dated issue")
  checkTransferorIds x
  let some p := x.parties.find? (·.id == e.owner) | throw invalidContractClosingRegister
  if !p.zeroContractPriceScope then throw worthlessLotIssue
  if p.investmentContractPrice.any (fun c =>
      c.oneCoordinatedClosing == some true ||
        c.firstAcquiredStock.any (fun a => (a.first == .historical) != e.historicalFirst)) then
    throw invalidContractClosingRegister
  validateZeroShareTrace p x.holdings true true true
  let (historical,current) ← splitDatedZeroContract p e.historicalFirst x.date opening firstHoldings
  let forClosing := fun (q : Transferor) (old : Bool) =>
    {q with
      investmentContract := if old then q.investmentContract else none
      investmentContractLots := none
      investmentContractPrice := none
      pooledZeroValuePrice := some ⟨(q.lots.filter (·.value > 0)).map (·.id),
        e.independentClosingsReference⟩}
  let early := if e.historicalFirst then forClosing historical true else forClosing current false
  let late := if e.historicalFirst then forClosing current false else forClosing historical true
  let first : Exchange := {x with
    date := e.firstDate, agreementDate := none, parties := [early], holdings := firstHoldings,
    investment := e.firstInvestment.getD {}, existingAssets := e.firstExistingAssets.getD [],
    postLookThrough := e.firstPostLookThrough, reporting := none, separateContractClosings := none}
  let laterIssues := x.parties.map fun q =>
    if q.id == p.id then (late,false) else inferContractCompanionIssue first.holdings x.holdings q
  let second : Exchange := {x with
    parties := laterIssues.map Prod.fst, separateContractClosings := none, reporting := none}
  if early.lots.any (fun l => !calendarDate l.acquired || l.acquired > first.date) ||
      !matchesContractIssue opening first.holdings first.parties ||
      laterIssues.any (fun (q,unpriced) => unpriced && q.issuedClasses.isEmpty) ||
      !matchesContractIssue first.holdings second.holdings second.parties then
    throw invalidContractClosingRegister
  let earlyView := if (e.firstExistingAssets.isNone || e.firstInvestment.isNone) &&
      controls [early.id] first.holdings then
    .error (review .missing "firstContractClosingPortfolio" "§351(e)(1), Reg. §1.351-1(c)"
      "establish the earlier investment facts and the other assets present immediately after the first issuance")
    else .ok first
  if e.earlierLotValuesAtSecond.any (fun retained =>
      !(retained.map Prod.fst).Nodup || retained.length != early.lots.length ||
        !retained.all (fun (id,_) => early.lots.any (·.id == id))) then
    throw invalidContractClosingRegister
  let pendingClasses := laterIssues.filterMap fun (q,unpriced) =>
    if unpriced then some (q.id,q.issuedClasses.map fun c => (c.stockClass,c.shares)) else none
  if !pendingClasses.isEmpty then
    return (earlyView,.error (review .missing "contractClosingShares" "§351(a), §368(c)"
      "identify the later shares issued for the companion’s property and reconcile their issue-date value by class"),pendingClasses)
  let some retained := e.earlierLotValuesAtSecond | do
    if !controls (second.parties.map (·.id)) second.holdings ||
        earlierPortfolioImmaterial early second then return (earlyView,.ok second,[])
    return (earlyView,.error (review .missing "contractClosingPortfolio" "§351(e)(1), Reg. §1.351-1(c)"
      "identify the earlier parcels retained or disposed of and value each retained parcel at the later closing"),[])
  let earlierPositions := early.lots.filterMap fun lot => do
    let value ← (retained.lookup lot.id).join
    return (⟨e.owner,lot.exposure,value⟩ : Position)
  return (earlyView,.ok {second with existingAssets := x.existingAssets ++ earlierPositions},[])

private def assessFormationAtKnownValues (x : Exchange) : Except FormationReview FormationResult := do
  if let some e := x.separateContractClosings then
    let (first,second,_) ← separateContractExchanges x e
    let assess := fun view => do
      match assessPoolAlternatives view (assessHistoricalSurrender view) with
      | .ok result => pure result
      | .error issue =>
        if issue.scaleFactor == 1 && (issue.kind == .missing || issue.kind == .gap) then
          pure (.undeterminedLeg issue)
        else throw issue
    let evaluate := fun closing => match closing with
      | .error issue => pure (.undeterminedLeg issue)
      | .ok view => assess view
    return .separateContractClosings (← evaluate first) (← evaluate second)
  if let some s := x.successiveIssue then return ← assessSuccessiveIssue x s
  if let some terms := x.cashNoncorporateInterestPurchases then return ← assessCashNoncorporatePurchases x terms
  if let some e := x.cashNoncorporateInterestPurchase then return ← assessCashNoncorporatePurchase x e
  if let some r ← assessCashDebtPurchase x then return r
  if let some s := x.awardPropertySubscription then return ← assessAwardSubscription x s
  if let some m := x.forwardTriangularMerger then return ← assessForwardTriangular x m
  if let some m := x.reverseTriangularMerger then return ← assessReverseTriangular x m
  if let some b := x.typeBReorganization then return ← assessTypeB x b
  if let some e := x.typeERecapitalization then return ← assessTypeE x e
  if let some f := x.typeFReorganization then return ← assessTypeF x f
  if let some m := x.triangularTypeCMerger then return ← assessTriangularTypeC x m
  if let some f := x.foreignAssetTransfer then return ← assessSeparateForeignAsset x f
  assessHistoricalSurrender x

/-- The separately paid closing is an economic sale posting at this stage
only when its taxpayer-specific tax character has been established. Net cash
and the documented basis and expenses survive any other characterization. -/
def BindingOldShareSale.disposition (s : BindingOldShareSale) :
    BindingOldShareDisposition × Option FormationReview := Id.run do
  let basis := s.taxFacts.bind (·.soldBlockBasis)
  let sellerCosts := s.taxFacts.bind (·.sellerCosts)
  let buyerCosts := s.taxFacts.bind (·.buyerCosts)
  let net := sellerCosts.map (fun n => (s.cashPaidToSeller : Int)-n)
  let treatment := s.taxFacts.bind (·.separateTaxableSale)
  let ordinary := treatment == some true
  let realized := if ordinary then (do return (← net) - (← basis)) else none
  let recognized := realized.bind fun n => if n ≥ 0 then some n else
    (s.taxFacts.bind (·.capitalLossAllowed)).map fun allowed => if allowed then n else 0
  let cost := if ordinary then buyerCosts.map (s.cashPaidToSeller+·) else none
  let saleIssue := if treatment == some false then some
    (review .missing "bindingOldShareAlternativeTreatment" "§§301, 302, 304, 1001, 1012"
      "identify the purchaser's capacity and the governing redemption, related purchase or nonrecognition provision for the established nonordinary sale")
    else if recognized.isSome && cost.isSome then none else some
    (review .missing "bindingOldShareTaxFacts" "§1001, §1012"
      "establish independent taxable sale treatment, the identified sold-block basis, closing costs and any required loss finding")
  return (⟨s.seller,s.buyer,s.stockClass,s.shares,s.settledOn,s.cashPaidToSeller,basis,sellerCosts,
    buyerCosts,net,realized,recognized,cost⟩,saleIssue)

/-- Without the reorganization's original issue and distribution register,
only the separately settled cash purchase can be assessed. Its opening
source block can be checked without treating the final holdings as an issue register. -/
private def bindingPurchaseBeforeUntracedPlan (x : Exchange) (s : BindingOldShareSale) :
    Except FormationReview FormationResult := do
  validateExchangeContext x
  let _ ← checkedFormationHoldings x
  let invalid := review .invalid "bindingOldShareOpeningBlock" "§1001, §1012"
    "reconcile the direct old-share sale date, payment, buyer, seller and opening source block without using the untraced plan's final ownership"
  if x.integration != .bindingSale || s.seller == s.buyer || s.shares == 0 ||
      s.cashPaidToSeller == 0 || s.settledOn != x.date ||
      !x.parties.any (fun p => p.id == s.seller) || x.parties.any (fun p => p.id == s.buyer) ||
      !(s.preIssueHoldings.map bindingHoldingKey).Nodup ||
      s.preIssueHoldings.any (fun h => h.shares == 0 || s.preIssueHoldings.any (fun other =>
        h.stockClass == other.stockClass && h.votesPerShare != other.votesPerShare)) ||
      !s.preIssueHoldings.any (fun h => h.owner == s.seller && h.stockClass == s.stockClass && s.shares ≤ h.shares) then
    throw invalid
  let (sale,saleIssue) := s.disposition
  let planIssue := review .missing "bindingReorganizationIssue" "§351(a),(c), §368"
    "identify the reorganization form and separately trace its original share issue and surviving or distributed blocks before testing control"
  return .stockPurchaseWithFormation (.bindingOldShareDisposition sale saleIssue) (.undeterminedLeg planIssue)

def assessFormation (x : Exchange) : Except FormationReview FormationResult := do
  if x.separateContractClosings.isSome then return ← assessFormationAtKnownValues x
  if x.parties.any (fun p => p.propertyBarters.any (fun terms => terms.any (fun contract => contract.independentPrice.isSome)) &&
      !reconcilesBarterIndependentPrice p) then throw barterTrace
  let bindingDeferred := x.successiveIssue.isSome || x.cashDebtPurchase.isSome ||
    x.cashNoncorporateInterestPurchase.isSome || x.cashNoncorporateInterestPurchases.isSome ||
    x.awardPropertySubscription.isSome || x.forwardTriangularMerger.isSome ||
    x.reverseTriangularMerger.isSome || x.typeBReorganization.isSome ||
    x.typeERecapitalization.isSome || x.typeFReorganization.isSome || x.triangularTypeCMerger.isSome ||
    x.foreignAssetTransfer.isSome || x.priorShareSurrender.isSome ||
    x.surrenderIssuerNewShares.isSome || x.inKindRedemption.isSome ||
    x.stockConduitRedemption.isSome || x.soleOwnerContribution.isSome ||
    x.soleOwnerFixedSenior.isSome || x.stockSaleSeries.isSome ||
    x.relatedAcquisition.isSome || x.reorganizationPlan || x.assetPlan.isSome
  if let some s := x.bindingOldShareSale then
    if x.bindingNewShareSale.isSome then
      throw (review .invalid "multipleBindingShareSales" "§351(a), §368(c)"
        "submit one separately documented old or new block for this binding sale")
    if x.reorganizationPlan && x.assetPlan.isNone && x.forwardTriangularMerger.isNone &&
        x.reverseTriangularMerger.isNone && x.typeBReorganization.isNone &&
        x.typeERecapitalization.isNone && x.typeFReorganization.isNone && x.triangularTypeCMerger.isNone &&
        x.distributions.isEmpty && x.qualified355ControlTable.isNone &&
        x.ordinary355ControlTable.isNone && x.distributor355.isNone &&
        !x.bankruptcyStockForDebt && x.courtPayments.isNone && x.courtG.isNone &&
        !x.foreignParty && x.international.isNone && x.foreignAssetTransfer.isNone &&
        x.relatedAcquisition.isNone && x.stockSaleSeries.isNone then
      return ← bindingPurchaseBeforeUntracedPlan x s
    if let some dists := x.assetPlan.bind (mergerBindingRegister x s) then
      let table ← controlTable {x with distributions := dists}
      validateBindingShareSale {x with holdings := table, reorganizationPlan := false, assetPlan := none} s
    else if !bindingDeferred then
      if !x.founderTransfers.isEmpty then
        if x.parties.any (fun p => p.nonqualifiedPreferred > 0 && p.preferredIssues.isEmpty) then
          throw bindingOldShareIssueTraceIssue
      else if !x.cashUnderwritings.isEmpty then
        let direct ← underwritingIssuance x
        validateBindingShareSale {direct with cashUnderwritings := []} s
      else validateBindingShareSale x s
  if let some s := x.bindingNewShareSale then
    if !bindingDeferred then
      if !x.founderTransfers.isEmpty then
        if x.parties.any (fun p => p.nonqualifiedPreferred > 0 && p.preferredIssues.isEmpty) then
          throw bindingOldShareIssueTraceIssue
      else if !x.cashUnderwritings.isEmpty then
        let direct ← underwritingIssuance x
        validateBindingShareSale {direct with cashUnderwritings := []} s.sale (some s)
      else validateBindingShareSale x s.sale (some s)
  let ranges := x.parties.flatMap fun p => (p.earnouts.getD []).filterMap fun e =>
    e.rightValueLower.map fun lower => (p,e,lower)
  if ranges.isEmpty then return ← assessPoolAlternatives x (assessFormationAtKnownValues x)
  let bad := review .invalid "earnoutValueRange" "§351(b)"
    "identify one contingent right and a lower closing FMV, with the remaining price in a single qualifying stock issue"
  let [(p,e,lower)] := ranges | throw bad
  let some upper := e.rightValue | throw bad
  -- On a partial binding contract the named parcel receives all of this
  -- right. The residual common stock on that parcel absorbs the FMV change.
  let partialContract := p.investmentContract.any (·.protects) &&
    p.investmentContractLots.any (fun ids => !ids.isEmpty && ids.length < p.lots.length) &&
    p.investmentContractPrice.all (fun c => c.classValues.isNone && c.classShares.isNone)
  let singleParcel := p.lots.length == 1 && p.investmentContract.isNone
  if lower > upper || p.stockValue == 0 || p.otherBoot != upper ||
      !(singleParcel || partialContract) || (p.earnouts.getD []).length != 1 || p.issuedClasses.length > 1 ||
      p.purchaseNote.isSome || p.issuerPurchaseRights.isSome || !p.preferredIssues.isEmpty ||
      p.nonqualifiedPreferred > 0 || x.foreignParty || x.international.isSome ||
      x.integration != .independent || !x.founderTransfers.isEmpty ||
      x.cashUnderwritings.any (fun u => u.principalResale.isSome || !(u.agent || u.transitory) ||
        u.purchaser == p.id || u.underwriter == p.id ||
        x.distributions.any (fun d => d.corporateTransferor == u.purchaser || d.shareholder == u.purchaser ||
          d.corporateTransferor == u.underwriter || d.shareholder == u.underwriter)) ||
      p.operatingPurchaseDebt.isSome ||
      x.relatedAcquisition.isSome || x.stockSaleSeries.isSome then throw bad
  let evaluate := fun amount : Nat => assessFormationAtKnownValues {x with
    parties := x.parties.map fun t => if t.id != p.id then t else
      let additionalStock := upper-amount
      {t with
        otherBoot := amount
        stockValue := t.stockValue+additionalStock
        issuedClasses := t.issuedClasses.map fun c => {c with value := c.value+additionalStock}
        earnouts := some [{e with rightValue := some amount, rightValueLower := none}]}}
  let atLower ← evaluate lower
  if lower == upper then return atLower
  return .contingentRightValueRange p.id e.lot lower upper atLower (← evaluate upper)

/-- Compatibility entry point with whole-unit postings and text errors. -/
def form (x : Exchange) : Except String FormationResult :=
  (assessFormation x).mapError (·.message)


end Legal.USTax.Corporate
