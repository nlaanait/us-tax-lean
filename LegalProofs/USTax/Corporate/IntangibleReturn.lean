import LegalProofs.USTax.Corporate.AssumedExpense

/-! Previously exported intangible property. The foreign corporation's gain
and the U.S. transferor's hypothetical gain use different pretransfer bases. -/
namespace Legal.USTax.Corporate

structure RoyaltyYear where
  year : Nat
  /-- Revenue base for the actual period of use under the established §482 method. -/
  revenue : Nat
  rateBp : Nat
  unrelatedRoyalty : Nat
  deriving Repr, BEq

structure RoyaltyPosting where
  year : Nat
  armLengthCharge : Nat
  ordinaryIncome : Nat
  epReduction : Nat
  deriving Repr, BEq

def RoyaltyYear.scale (y : RoyaltyYear) (k : Nat) : RoyaltyYear :=
  {y with revenue := k*y.revenue, unrelatedRoyalty := k*y.unrelatedRoyalty}

def RoyaltyYear.post (y : RoyaltyYear) : Except FormationReview RoyaltyPosting := do
  let gross ← allocateAmount y.revenue y.rateBp 10000
  let net := gross-y.unrelatedRoyalty
  return ⟨y.year,gross,net,net⟩

def royaltyPostings (ys : List RoyaltyYear) := ys.mapM RoyaltyYear.post

inductive IPPersonKind where
  | domesticIndividual | domesticCorporation | taxExempt | ric | reit | disc | sCorporation
  | otherDomestic | foreignPerson
  deriving Repr, BEq

structure IPRecipient where
  id : Nat
  kind : IPPersonKind
  /-- Relationship to the relevant original or successor U.S. transferor
  under the modified §267 test and the temporary regulation. -/
  related : Bool
  deriving Repr, BEq

structure IPSuccessor where
  /-- The identified related US person received the entire interest in the
  transferee corporation under §1.367(d)-1T(e)(1). -/
  id : Nat
  date : Nat
  deriving Repr, BEq

structure IPReportingRelief where
  provided : Bool
  promptNoticeAndExplanation : Bool
  timelyAmendedReturns : Bool
  examinationCopiesIfApplicable : Bool
  deriving Repr, BEq

def IPReportingRelief.effective (r : IPReportingRelief) :=
  r.provided || (r.promptNoticeAndExplanation && r.timelyAmendedReturns && r.examinationCopiesIfApplicable)

structure PriorIPTransfer where
  originalUSOwner : Nat
  transferredOn : Nat
  formerBasis : Nat
  deriving Repr, BEq

structure IPDisclosurePerson where
  id : Nat
  name : String
  address : String
  taxId : String
  relationship : String
  deriving Repr, BEq

/-- Document references identify the copies to attach. Empty or missing
references leave the corresponding attachment outstanding. -/
structure IPDisclosureRecords where
  transferDescription : String
  widerTransactionAndOnwardTransfers : String
  intangibleDescription : String
  originalForm926Copy : Option String := none
  originalAttachments : List String
  allIdentifyingAttachmentsIncluded : Bool
  persons : List IPDisclosurePerson
  otherPrescribedInformation : List String
  allOtherPrescribedInformationIncluded : Bool
  deriving Repr, BEq

inductive IPDispositionTerms where
  | liquidation332
  | taxableDistribution
  | taxableExchange
  /-- A qualifying property exchange for stock and this much ordinary boot. -/
  | stockAndBoot (boot : Nat)
  deriving Repr, BEq

structure IPDispositionStatement where
  provision : String
  filer : Nat
  taxYear : Nat
  dispositionDate : Nat
  originalTransferDate : Nat
  formerAdjustedBasis : Nat
  foreignAdjustedBasis : Nat
  fairMarketValue : Nat
  dispositionTerms : IPDispositionTerms
  transferredBasisProperty : Bool
  foreignRecognizedGain : Nat
  usRecognizedGain : Nat
  records : IPDisclosureRecords
  missingItems : List String
  personsNeedingIdentification : List Nat
  deriving Repr, BEq

structure IPReturnFacts where
  foreignOwner : Nat
  recipient : IPRecipient
  /-- Final recipient in a related series, when there is an onward transfer. -/
  ultimate : Option IPRecipient := none
  /-- Other recipients between the initial and final recipient in that series. -/
  intermediates : Option (List IPRecipient) := none
  fullStockSuccessor : Option IPSuccessor := none
  withinUsefulLife : Bool
  reporting : Option IPReportingRelief := none
  /-- The actual §482 revenue for the portion of the inclusion year during
  which the foreign corporation held the property. -/
  foreignUseCharge : Option RoyaltyYear := none
  /-- The positive E&P arising from this disposition, before the adjustment.
  E&P can use a different adjusted basis from gross taxable income. -/
  dispositionEP : Option Nat := none
  /-- Complete calendar-year revenue/offset records if the annual inclusions
  continue. The disposition year, when supplied, covers the entire year. -/
  continuingYears : Option (List RoyaltyYear) := none
  disclosureRecords : Option IPDisclosureRecords := none
  deriving Repr, BEq

def IPReturnFacts.scale (f : IPReturnFacts) (k : Nat) : IPReturnFacts :=
  {f with
    foreignUseCharge := f.foreignUseCharge.map (·.scale k), dispositionEP := f.dispositionEP.map (k*·),
    continuingYears := f.continuingYears.map (fun ys => ys.map (·.scale k))}

structure SubsequentIPDisposition where
  date : Nat
  value : Nat
  foreignBasis : Nat
  terms : IPDispositionTerms
  facts : IPReturnFacts
  deriving Repr, BEq

def SubsequentIPDisposition.scale (e : SubsequentIPDisposition) (k : Nat) : SubsequentIPDisposition :=
  {e with
    value := k*e.value, foreignBasis := k*e.foreignBasis, facts := e.facts.scale k,
    terms := match e.terms with | .stockAndBoot boot => .stockAndBoot (k*boot) | other => other}

inductive IPReturnRoute where
  | qualifiedDomestic | relatedContinuation | unrelatedDisposition | afterUsefulLife
  deriving Repr, BEq

structure IPReturnPosting where
  date : Nat
  originalUSOwner : Nat
  usIncluder : Nat
  foreignOwner : Nat
  recipient : Nat
  ultimateRecipient : Nat
  route : IPReturnRoute
  foreignDispositionGain : Nat
  usDispositionGain : Nat
  grossIncomeReduction : Nat
  grossDispositionIncomeAfterReduction : Nat
  epReduction : Option Nat
  dispositionEPAfterReduction : Option Nat
  maximumDispositionReceivable : Nat
  /-- Only the special domestic basis rule, before other applicable limits. -/
  domesticBasisBeforeLimits : Option Nat
  endsWithFinalPayment : Option Bool
  finalPaymentIfRequired : Option RoyaltyPosting
  continuingPaymentsRequired : Option Bool
  annualPaymentsIfContinued : Option (List RoyaltyPosting)
  disclosure : Option IPDispositionStatement
  deriving Repr, BEq

def IPRecipient.qualified (p : IPRecipient) (original current : Nat) :=
  p.kind != .foreignPerson && (p.id == original ||
    ((p.id == current || p.related) &&
      (p.kind == .domesticIndividual || p.kind == .domesticCorporation)))

def IPReturnFacts.route (f : IPReturnFacts) (original : Nat) : IPReturnRoute :=
  let current := (f.fullStockSuccessor.map (·.id)).getD original
  if !f.withinUsefulLife then .afterUsefulLife
  else if f.recipient.qualified original current && f.ultimate.all (·.qualified original current) then .qualifiedDomestic
  else if f.recipient.related || f.recipient.id == original || f.recipient.id == current then .relatedContinuation
  else .unrelatedDisposition

def IPReturnFacts.validate (f : IPReturnFacts) (prior : PriorIPTransfer) (date : Nat) :
    Except FormationReview Unit := do
  let invalid := review .invalid "ipDispositionHistory" "Reg. §1.367(d)-1(f)(4),(j)(2)"
    "reconcile transfer dates, the foreign owner, the U.S. transferor or successor, and the period of foreign use"
  if !calendarDate prior.transferredOn || !calendarDate date || date < 20241010 ||
      prior.transferredOn > date || f.foreignOwner == prior.originalUSOwner || f.recipient.id == f.foreignOwner ||
      f.fullStockSuccessor.any (fun s => !calendarDate s.date || s.date < prior.transferredOn || s.date > date ||
        s.id == prior.originalUSOwner || s.id == f.foreignOwner) then throw invalid
  let current := (f.fullStockSuccessor.map (·.id)).getD prior.originalUSOwner
  let persons := f.recipient :: ((f.intermediates.getD []) ++ f.ultimate.toList)
  let continuing := f.continuingYears.getD []
  if persons.any (fun p => ((p.id == prior.originalUSOwner || p.id == current) && p.kind == .foreignPerson) ||
      (p.id == f.foreignOwner && p.kind != .foreignPerson)) ||
      persons.any (fun p => persons.any (fun q => p.id == q.id && p != q)) ||
      (!(f.intermediates.getD []).isEmpty && f.ultimate.isNone) ||
      !(continuing.map (·.year)).Nodup || continuing.any (fun y => !f.withinUsefulLife || y.year < date/10000) ||
      f.foreignUseCharge.any (fun y => !f.withinUsefulLife || y.year != date/10000) then throw invalid

private def IPDisclosureRecords.statement (r : IPDisclosureRecords) (expected : List Nat)
    (filer date originalDate former foreignBasis value : Nat) (terms : IPDispositionTerms) (carryover : Bool) (actual us : Nat) :
    IPDispositionStatement := Id.run do
  let blank := fun (s : String) => s.trimAscii.isEmpty
  let persons := expected.eraseDups.filter fun id =>
    let rows :=  r.persons.filter (·.id == id)
    match rows with
    | [p] => [p.name,p.address,p.taxId,p.relationship].any blank
    | _ => true
  let issues := [
    (blank r.transferDescription || blank r.widerTransactionAndOnwardTransfers, "(B) transfer, wider transaction and onward dispositions"),
    (blank r.intangibleDescription, "(C) intangible property description"),
    (r.originalForm926Copy.all blank || !r.allIdentifyingAttachmentsIncluded ||
      r.originalAttachments.any blank, "(D) original Form 926 and identifying attachments"),
    (!persons.isEmpty || r.persons.any (fun p => !expected.contains p.id), "(E) recipients and relationships"),
    (!r.allOtherPrescribedInformationIncluded || r.otherPrescribedInformation.any blank, "(F) other prescribed information")]
  return ⟨"Reg. §1.367(d)-1(f)(4)(i)(B) applies to the subsequent transfer",filer,date/10000,date,originalDate,
    former,foreignBasis,value,terms,carryover,actual,us,r,(issues.filter Prod.fst).map Prod.snd,persons⟩

def domesticIPBasis (former foreignBasis usGain foreignGain : Nat) :=
  min former foreignBasis + max usGain foreignGain

/-- Holding the two aggregate computations fixed bounds the patent basis
before any separate limitation. These premises follow if each patent's
attribution is a member of a nonnegative allocation of its aggregate gain. -/
theorem domesticIPBasis_bounds (former foreignBasis usGain foreignGain usTotal foreignTotal : Nat)
    (usBound : usGain ≤ usTotal) (foreignBound : foreignGain ≤ foreignTotal) :
    min former foreignBasis ≤ domesticIPBasis former foreignBasis usGain foreignGain ∧
      domesticIPBasis former foreignBasis usGain foreignGain ≤
        min former foreignBasis + max usTotal foreignTotal := by
  have upper : max usGain foreignGain ≤ max usTotal foreignTotal :=
    Nat.max_le.mpr ⟨Nat.le_trans usBound (Nat.le_max_left ..),
      Nat.le_trans foreignBound (Nat.le_max_right ..)⟩
  unfold domesticIPBasis
  omega

/-- One returned patent, ordinary assumed debt and otherwise solely stock.
Before other basis limits the special basis equals the larger of the debt and
the lower of the two historical bases. This includes both §357(c) boundaries. -/
theorem domesticIPBasis_oneDebt (former foreignBasis debt : Nat) :
    domesticIPBasis former foreignBasis (debt-former) (debt-foreignBasis) =
      max debt (min former foreignBasis) := by
  unfold domesticIPBasis
  omega

def IPDispositionTerms.transferredBasis : IPDispositionTerms → Bool
  | .liquidation332 | .stockAndBoot _ => true
  | _ => false

def IPDispositionTerms.gain (terms : IPDispositionTerms) (value basis : Nat) : Nat :=
  match terms with
  | .liquidation332 => 0
  | .stockAndBoot boot => min (value-basis) boot
  | _ => value-basis

/-- Both gains are for the same disposition. The hypothetical uses the U.S.
transferor's former basis. The actual uses the foreign corporation's basis. -/
private def IPReturnFacts.dispositionAmounts (f : IPReturnFacts) (prior : PriorIPTransfer) (date value foreignBasis : Nat)
    (terms : IPDispositionTerms) (actualGain hypotheticalGain : Nat) : IPReturnPosting :=
  let carryover := terms.transferredBasis
  let route := f.route prior.originalUSOwner
  let usGain := match route with
    | .qualifiedDomestic => if carryover then hypotheticalGain else value-prior.formerBasis
    | .unrelatedDisposition => value-prior.formerBasis
    | _ => 0
  let domesticBasis := if route != .qualifiedDomestic then none else some (if carryover then
    domesticIPBasis prior.formerBasis foreignBasis usGain actualGain else value)
  let ends := match route with
    | .qualifiedDomestic => f.reporting.map (·.effective)
    | .unrelatedDisposition => some true
    | _ => some false
  let continues := if route == .afterUsefulLife then some false else ends.map (!·)
  let includer := (f.fullStockSuccessor.map (·.id)).getD prior.originalUSOwner
  let disclosed := if route != .qualifiedDomestic then none else f.disclosureRecords.map fun r =>
    let owners := f.recipient.id :: ((f.intermediates.getD []).map (·.id) ++ (f.ultimate.map (·.id)).toList)
    r.statement owners includer date prior.transferredOn prior.formerBasis foreignBasis value terms carryover actualGain usGain
  { date, originalUSOwner := prior.originalUSOwner, usIncluder := includer,
    foreignOwner := f.foreignOwner, recipient := f.recipient.id, ultimateRecipient := (f.ultimate.getD f.recipient).id,
    route, foreignDispositionGain := actualGain, usDispositionGain := usGain, grossIncomeReduction := min actualGain usGain,
    grossDispositionIncomeAfterReduction := actualGain-usGain, dispositionEPAfterReduction := f.dispositionEP.map (· - usGain),
    epReduction := if usGain == 0 then some 0 else f.dispositionEP.map (min usGain),
    maximumDispositionReceivable := usGain, domesticBasisBeforeLimits := domesticBasis,
    endsWithFinalPayment := ends, finalPaymentIfRequired := none, continuingPaymentsRequired := continues,
    annualPaymentsIfContinued := none, disclosure := disclosed }

private def attachIPPayments (r : IPReturnPosting)
    (finalCharge : Except FormationReview (Option RoyaltyPosting))
    (annualCharges : Except FormationReview (Option (List RoyaltyPosting))) :
    Except FormationReview IPReturnPosting := do
  return {r with finalPaymentIfRequired := ← finalCharge, annualPaymentsIfContinued := ← annualCharges}

def IPReturnFacts.post (f : IPReturnFacts) (prior : PriorIPTransfer) (date value foreignBasis : Nat)
    (terms : IPDispositionTerms) (actualGain hypotheticalGain : Nat) : Except FormationReview IPReturnPosting :=
  let r := f.dispositionAmounts prior date value foreignBasis terms actualGain hypotheticalGain
  attachIPPayments r
    (if r.endsWithFinalPayment == some false then .ok none else f.foreignUseCharge.mapM RoyaltyYear.post)
    (if r.continuingPaymentsRequired == some false then .ok none else f.continuingYears.mapM royaltyPostings)

private theorem attachIPPayments_preserves {r observed : IPReturnPosting} {a b}
    (h : attachIPPayments r a b = .ok observed) :
    (observed.usDispositionGain, observed.domesticBasisBeforeLimits) = (r.usDispositionGain, r.domesticBasisBeforeLimits) := by
  cases a <;> cases b <;> simp [attachIPPayments, Bind.bind, Except.bind, Pure.pure, Except.pure] at h <;> subst_vars <;> rfl

def SubsequentIPDisposition.post (e : SubsequentIPDisposition) (prior : PriorIPTransfer) :=
  e.facts.post prior e.date e.value e.foreignBasis e.terms
    (e.terms.gain e.value e.foreignBasis) (e.terms.gain e.value prior.formerBasis)

/-- Once the parties, bases and price are established, the disposition gains
and special basis agree for every completion of the reporting facts. -/
theorem qualifiedIP_disposition_amounts_independent (f : IPReturnFacts) (prior : PriorIPTransfer)
    (date value foreignBasis actual hypothetical : Nat) (terms : IPDispositionTerms)
    (r₁ r₂ : Option IPReportingRelief) (p₁ p₂ : IPReturnPosting)
    (h₁ : ({f with reporting := r₁}.post prior date value foreignBasis terms actual hypothetical) = .ok p₁)
    (h₂ : ({f with reporting := r₂}.post prior date value foreignBasis terms actual hypothetical) = .ok p₂) :
    p₁.usDispositionGain = p₂.usDispositionGain ∧ p₁.domesticBasisBeforeLimits = p₂.domesticBasisBeforeLimits := by
  have h := (attachIPPayments_preserves h₁).trans (attachIPPayments_preserves h₂).symm
  exact Prod.mk.inj h

theorem domesticIPBasis_eq (former foreignBasis usGain foreignGain low high : Nat)
    (h₁ : low ≤ former ∧ low ≤ foreignBasis ∧ (low = former ∨ low = foreignBasis))
    (h₂ : usGain ≤ high ∧ foreignGain ≤ high ∧ (usGain = high ∨ foreignGain = high)) :
    domesticIPBasis former foreignBasis usGain foreignGain = low+high := by
  unfold domesticIPBasis
  omega

end Legal.USTax.Corporate
