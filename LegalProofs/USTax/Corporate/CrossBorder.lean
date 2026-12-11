import LegalProofs.USTax.Corporate.BranchLoss
import LegalProofs.USTax.Corporate.IntangibleReturn

namespace Legal.USTax.Corporate

structure DomesticTarget367 where
  usReceived : Control304
  controlGroup : Control304
  activeBusinessTest : Bool
  reportingMet : Bool
  deriving Repr, BEq

structure StockTransfer367 where
  investorAfter : Control304
  effectiveFiveYearAgreement : Bool
  /-- Present for a US target, absent for a foreign target. -/
  domesticTarget : Option DomesticTarget367 := none
  deriving Repr, BEq

def StockTransfer367.exempt (s : StockTransfer367) : Bool :=
  let belowFive := fun (f : Fraction304) => 20*f.owned < f.outstanding
  let half := fun (c : Control304) => 2*c.votes.owned ≤ c.votes.outstanding && 2*c.value.owned ≤ c.value.outstanding
  ((belowFive s.investorAfter.votes && belowFive s.investorAfter.value) || s.effectiveFiveYearAgreement) &&
    s.domesticTarget.all (fun t => half t.usReceived && half t.controlGroup && t.activeBusinessTest && t.reportingMet)

def StockTransfer367.reliesOnAgreement (s : StockTransfer367) : Bool :=
  s.exempt && !({s with effectiveFiveYearAgreement := false} : StockTransfer367).exempt

/-- The first event under the original calendar-year transferor's GRA is a
complete, directly taxable sale of the transferred target shares. The record
establishes that no exception, prior reduction or substituted agreement applies. -/
structure CompleteGRASale where
  date : Nat
  electEventYear : Bool
  afterInitialTransferOnSameDay : Option Bool := none
  deriving Repr, BEq

structure GRASalePosting where
  dispositionDate : Nat
  expirationYear : Nat
  gainRecognized : Nat
  recognitionYear : Option Nat
  amendInitialReturn : Bool
  describeInInitialAgreement : Bool
  basisAdjustmentDate : Option Nat
  acquirerStockBasisIncrease : Nat
  transferredStockBasisIncrease : Nat
  deriving Repr, BEq

/-- Reg. §1.367(a)-8(c)(1), (c)(4), (j)(1). The §1001 gain of the later
seller and the transferor's GRA income are separate computations. -/
def CompleteGRASale.post (s : CompleteGRASale) (initialDate deferred : Nat) : GRASalePosting :=
  let initialYear := initialDate / 10000
  let eventYear := s.date / 10000
  let expires := initialYear + 5
  let gain := if eventYear ≤ expires then deferred else 0
  ⟨s.date, expires, gain,
    (if gain == 0 then none else some (if s.electEventYear then eventYear else initialYear)),
    gain > 0 && !s.electEventYear && eventYear != initialYear, eventYear == initialYear,
    (if gain == 0 then none else some initialDate), gain, gain⟩

theorem CompleteGRASale.post_basis (s : CompleteGRASale) (initialDate deferred : Nat) :
    (s.post initialDate deferred).acquirerStockBasisIncrease = (s.post initialDate deferred).gainRecognized ∧
    (s.post initialDate deferred).transferredStockBasisIncrease = (s.post initialDate deferred).gainRecognized :=
  ⟨rfl,rfl⟩

inductive ForeignAssetRule where
  | noOutboundTransfer
  | tangible
  | inventory
  | stock (facts : StockTransfer367)
  | intangible (annualCharges : List RoyaltyYear)
  /-- Original outbound transfer and subsequent disposition of the same IP. -/
  | intangibleHistory (priorCharges : List RoyaltyYear) (disposition : SubsequentIPDisposition)
  /-- Current contribution of previously exported IP by its foreign owner. -/
  | returningIntangible (outbound : PriorIPTransfer) (facts : IPReturnFacts)
  | special
  deriving Repr, BEq

/-- Established §514(b) property. The first and last adjusted bases are for the
period held during the tax year. The debt is the 12-month disposition maximum. -/
structure DispositionDebt514 where
  highestAcquisitionDebt : Nat
  firstDayBasis : Nat
  lastDayBasis : Nat
  appliesToActualSale : Option Bool := none
  deriving Repr, BEq

def DispositionDebt514.totalWeight (d : DispositionDebt514) := d.firstDayBasis + d.lastDayBasis

def DispositionDebt514.taxableWeight (d : DispositionDebt514) :=
  min (2*d.highestAcquisitionDebt) d.totalWeight

structure InternationalLot where
  lot : Nat
  subjectBefore : Bool
  subjectAfter : Bool
  rule : ForeignAssetRule
  /-- If the exchange is taxable, US jurisdiction over this actual seller disposition. -/
  actualSaleSubject : Option Bool := none
  /-- When present, subjectBefore means the *entire* hypothetical sale is taxable.
  subjectAfter records a uniform determination for the transferee. -/
  debtFinancedBefore : Option DispositionDebt514 := none
  completeGRASale : Option CompleteGRASale := none
  deriving Repr, BEq

/-- Exact proportional allocation of the tentative importation portion. -/
def InternationalLot.importWeight (l : InternationalLot) : Nat × Nat :=
  if !l.subjectAfter then (0,1) else match l.debtFinancedBefore with
  | none => (if l.subjectBefore then 0 else 1, 1)
  | some d => (d.totalWeight - d.taxableWeight, d.totalWeight)

structure ImportationAmounts where
  transferorBasis : Nat
  corporateBasis : Nat
  marketValue : Nat
  deriving Repr, BEq

/-- Original transferor values and pre-limit corporate basis use the same
portion of the parcel. Retain the execution order of the three allocations. -/
def allocateImportationAmounts (basis corporateBasis value weight total : Nat) :
    Except FormationReview ImportationAmounts := do
  return ⟨← allocateAmount basis weight total, ← allocateAmount corporateBasis weight total,
    ← allocateAmount value weight total⟩

theorem allocateImportationAmounts_projections (basis corporateBasis value weight total : Nat)
    (portion : ImportationAmounts)
    (h : allocateImportationAmounts basis corporateBasis value weight total = .ok portion) :
    allocateAmount value weight total = .ok portion.marketValue ∧
      allocateAmount basis weight total = .ok portion.transferorBasis := by
  unfold allocateImportationAmounts at h
  cases hBasis : allocateAmount basis weight total <;>
    cases hCorporate : allocateAmount corporateBasis weight total <;>
    cases hValue : allocateAmount value weight total <;>
    simp_all [bind, Except.bind, pure, Except.pure]
  cases h
  exact ⟨rfl, rfl⟩

def ImportationAmounts.resetBasis (portion : ImportationAmounts) (wholeBasis : Nat) :=
  wholeBasis - portion.corporateBasis + portion.marketValue

theorem ImportationAmounts.reset_preserves_remaining (p : ImportationAmounts) (basis : Nat)
    (h : p.corporateBasis ≤ basis) :
    p.resetBasis basis + p.corporateBasis = basis + p.marketValue := by
  unfold ImportationAmounts.resetBasis
  omega

structure InternationalOwner where
  owner : Nat
  usPerson : Bool
  lots : List InternationalLot
  /-- Established Reg. §1.362-4(c)(2) exception for certain wholly foreign transfers. -/
  outsideLossException : Bool
  deriving Repr, BEq

/-- Notice 2012-15 §4 approach. The §304(b)(5)(A) qualifying pool is supplied
as acquiringAvailableEP. Test only the acquirer dividend under Reg. §1.304-7. -/
structure Notice304Facts where
  neitherTaxedNorCfcEP : Nat
  agreementCoversRedemption : Option Bool := none
  /-- Applicable §1248 E&P amount for characterization of recognized gain. -/
  earnings1248 : Nat
  deriving Repr, BEq

structure InternationalExchange where
  foreignAcquirer : Bool
  owners : List InternationalOwner
  /-- An additional international rule affects these postings, e.g. a §367(b)
  inclusion, §91 branch loss, FIRPTA override, indirect transfer or repatriation. -/
  additionalRegime : Bool
  notice304 : Option Notice304Facts := none
  branchTransfers : Option (List BranchTransfer) := none
  deriving Repr, BEq

/-- Total current gain on one outbound lot, including recognition already
required under §351(b) or §357. Losses on other items do not enter this test. -/
def outboundRecognition (already value basis : Nat) := max already (value-basis)

def ForeignAssetRule.currentGain : ForeignAssetRule → Bool
  | .tangible | .inventory => true
  | .stock s => !s.exempt
  | _ => false

def InternationalExchange.scale (s : InternationalExchange) (k : Nat) : InternationalExchange :=
  {s with
    branchTransfers := s.branchTransfers.map fun bs => bs.map (·.scale k)
    notice304 := s.notice304.map fun a => {a with neitherTaxedNorCfcEP := k*a.neitherTaxedNorCfcEP, earnings1248 := k*a.earnings1248}
    owners := s.owners.map fun p => {p with lots := p.lots.map fun l =>
    let l : InternationalLot := {l with debtFinancedBefore := l.debtFinancedBefore.map fun d => {d with
      highestAcquisitionDebt := k*d.highestAcquisitionDebt, firstDayBasis := k*d.firstDayBasis,
      lastDayBasis := k*d.lastDayBasis}}
    match l.rule with
    | .intangible ys => {l with rule := .intangible (ys.map fun y => {y with
        revenue := k*y.revenue, unrelatedRoyalty := k*y.unrelatedRoyalty})}
    | .intangibleHistory ys e => {l with rule := .intangibleHistory (ys.map (·.scale k)) (e.scale k)}
    | .returningIntangible prior facts =>
      let opening := {prior with formerBasis := k*prior.formerBasis}
      {l with rule := .returningIntangible opening (facts.scale k)}
    | _ => l}}

structure InternationalPosting where
  lot : Nat
  additionalGain367a : Nat
  inventoryOrdinaryGain : Option Nat
  importationProperty : Bool
  importationAmounts : ImportationAmounts
  resetToMarket : Bool
  contingentGraGain : Option Nat
  subjectTo367d : Bool
  deemedRoyalties : Option (List RoyaltyPosting)
  ipDisposition : Option IPReturnPosting := none
  graSale : Option GRASalePosting := none
  graSaleReview : Option FormationReview := none
  deriving Repr, BEq

/-- Known components of an outbound posting when general §367(d) basis at
the original exchange remains unresolved. The transferor's former IP basis
and the later foreign book basis are separate from either closing basis. -/
structure OutboundIPLotPosting where
  lot : Nat
  formerBasis : Nat
  value : Nat
  recognizedAtExchange : Nat
  subjectTo367d : Bool
  annualRoyalties : Option (List RoyaltyPosting)
  subsequentDisposition : Option IPReturnPosting
  deriving Repr, BEq

structure PendingOutboundBasis where
  owner : Nat
  lots : List OutboundIPLotPosting
  basisIssue : FormationReview
  deriving Repr, BEq

structure InternationalSalePosting where
  lot : Nat
  actualSaleSubject : Option Bool
  gainBeforeJurisdiction : Option Int
  taxableUSGain : Option Int
  corporateCostBasis : Option Nat
  ipDisposition : Option IPReturnPosting := none
  deriving Repr, BEq

/-- Apply the strict group-wide comparison to the qualifying importation lots. -/
def importationLoss (rows : List (Nat × Nat)) : Bool :=
  (rows.map Prod.fst).sum > (rows.map Prod.snd).sum

end Legal.USTax.Corporate
