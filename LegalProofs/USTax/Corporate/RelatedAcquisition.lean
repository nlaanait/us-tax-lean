import LegalProofs.USTax.Corporate.Installment
import LegalProofs.USTax.Corporate.Investment

/-! §351(h)(5) and §304. Ownership inputs are measured after applying the
attribution rules for the particular statutory test. Ratios need not have the
same denominators. They are dimensionless and do not change with monetary units. -/
namespace Legal.USTax.Corporate

structure Fraction304 where
  owned : Nat
  outstanding : Nat
  deriving Repr, BEq

def Fraction304.valid (f : Fraction304) := f.outstanding > 0 && f.owned ≤ f.outstanding

structure Control304 where
  votes : Fraction304
  value : Fraction304
  deriving Repr, BEq

def Control304.controls (c : Control304) :=
  2 * c.votes.owned ≥ c.votes.outstanding || 2 * c.value.owned ≥ c.value.outstanding

def Control304.valid (c : Control304) := c.votes.valid && c.value.valid

inductive AcquisitionRoute where
  | ordinary | brotherSister | subsidiary
  deriving Repr, BEq

/-- The group consists of the related sellers. Include buyer stock issued to the
group under §304(c)(2); the issuer's control of the buyer has first priority. -/
def acquisitionRoute (issuerInBuyer sellersInIssuer sellersInBuyer : Control304) : AcquisitionRoute :=
  if issuerInBuyer.controls then .subsidiary
  else if sellersInIssuer.controls && sellersInBuyer.controls then .brotherSister
  else .ordinary

structure AcquisitionDebt where
  amount : Nat
  /-- Includes extensions, renewals and refinancing traced to the acquisition debt. -/
  incurredToAcquireStock : Bool
  priorSellerStockAttributedExceptOptions : Bool
  priorSellerTerminatedInBoth : Bool
  deriving Repr, BEq

def AcquisitionDebt.excepted (d : AcquisitionDebt) :=
  d.incurredToAcquireStock && (!d.priorSellerStockAttributedExceptOptions || d.priorSellerTerminatedInBoth)

structure BankFormation304 where
  acquiredBankControlOn : Nat
  acquiredUnderPlan : Bool
  bankControlTransferred : Bool
  formedStatutoryBankHoldingCompany : Bool
  propertyRecipientsInHoldingCompany : Control304
  sellerInHoldingCompany : Fraction304
  /-- Value of securities included in nonstock consideration. -/
  securities : Nat
  deriving Repr, BEq

def BankFormation304.exceptionApplies (b : BankFormation304) (date : Nat) : Bool :=
  b.acquiredUnderPlan && b.bankControlTransferred && b.formedStatutoryBankHoldingCompany &&
  b.acquiredBankControlOn ≤ date && date ≤ b.acquiredBankControlOn + 20000 &&
  !b.propertyRecipientsInHoldingCompany.controls && 10*b.sellerInHoldingCompany.owned < b.sellerInHoldingCompany.outstanding

/-- An individual claiming a family attribution waiver. The after-sale stock
test still applies all non-family attribution. Both ten-year periods are
measured from the distribution under §302(c)(2). -/
structure FamilyWaiver302 where
  onlyFamilyStockAfter : Bool
  noInterestExceptCreditor : Bool
  agreementFiled : Bool
  /-- Excludes stock acquired by bequest or inheritance. -/
  prohibitedReacquisition : Option Bool
  boughtRedeemedStockFromAttributedPerson : Bool
  transferredStockToAttributedHolder : Bool
  transferredStockRedeemedInSameTransaction : Bool
  taxAvoidancePrincipalPurpose : Option Bool
  deriving Repr, BEq

/-- A covered related transfer matters only when tax avoidance was a principal purpose. -/
def waiverDecision302 (barred coveredTransfer : Bool) (reacquired avoidance : Option Bool) : Option Bool :=
  if barred || reacquired == some true || (coveredTransfer && avoidance == some true) then some false
  else if reacquired.isNone || (coveredTransfer && avoidance.isNone) then none
  else some true

def FamilyWaiver302.qualifies (f : FamilyWaiver302) : Option Bool :=
  let covered := f.boughtRedeemedStockFromAttributedPerson ||
    (f.transferredStockToAttributedHolder && !f.transferredStockRedeemedInSameTransaction)
  waiverDecision302 (!f.onlyFamilyStockAfter || !f.noInterestExceptCreditor || !f.agreementFiled)
    covered f.prohibitedReacquisition f.taxAvoidancePrincipalPurpose

inductive WaiverEntityKind where
  | partnership | estate | trust | corporation
  deriving Repr, BEq

/-- The same issuer stock passes through the intermediary under §318(a)(1)
and then, to the extent shown, to the distributee under §318(a)(3). -/
structure FamilyAttribution302 where
  sourceOwner : Nat
  intermediary : Nat
  familyShares : Nat
  sharesAttributedToEntity : Nat
  deriving Repr, BEq

structure RelatedWaiver302 where
  person : Nat
  noInterestExceptCreditor : Bool
  agreementFiled : Bool
  jointlyAndSeverallyLiable : Option Bool
  prohibitedReacquisition : Option Bool
  /-- §302(c)(2)(B)(ii), with the entity or any related person substituted on
  both sides. The same-transaction exception is applied to the identified stock. -/
  transferredStockToAttributedHolder : Bool
  transferredStockRedeemedInSameTransaction : Bool
  taxAvoidancePrincipalPurpose : Option Bool
  deriving Repr, BEq

def RelatedWaiver302.qualifies (r : RelatedWaiver302) : Option Bool :=
  let covered := r.transferredStockToAttributedHolder && !r.transferredStockRedeemedInSameTransaction
  let decision := waiverDecision302 (!r.noInterestExceptCreditor || !r.agreementFiled ||
    r.jointlyAndSeverallyLiable == some false) covered r.prohibitedReacquisition r.taxAvoidancePrincipalPurpose
  if decision == some true && r.jointlyAndSeverallyLiable.isNone then none else decision

structure EntityWaiver302 where
  kind : WaiverEntityKind
  entityConditions : FamilyWaiver302
  attribution : List FamilyAttribution302
  completeAttribution : Bool
  agreements : List RelatedWaiver302
  deriving Repr, BEq

def EntityWaiver302.relatedPeople (w : EntityWaiver302) :=
  ((w.attribution.filter (·.sharesAttributedToEntity > 0)).map (·.intermediary)).eraseDups

def EntityWaiver302.valid (w : EntityWaiver302) (owner : Nat) :=
  (w.attribution.map (fun t => (t.sourceOwner,t.intermediary))).Nodup &&
  w.attribution.all (fun t => t.familyShares > 0 && t.sharesAttributedToEntity ≤ t.familyShares &&
    t.sourceOwner != t.intermediary && owner != t.intermediary && owner != t.sourceOwner) &&
  (w.agreements.map (·.person)).Nodup && w.agreements.all (fun r => w.relatedPeople.contains r.person)

def EntityWaiver302.decisions (w : EntityWaiver302) : List (Option Bool) :=
  let people := w.relatedPeople.map fun id => (w.agreements.find? (·.person == id)).bind (·.qualifies)
  w.entityConditions.qualifies :: people

def EntityWaiver302.qualifies (w : EntityWaiver302) : Option Bool :=
  if w.decisions.contains (some false) then some false
  else if !w.completeAttribution || w.decisions.contains none then none else some true

structure RedemptionFacts304 where
  /-- Seller ownership of issuing corporation, using §304(b)(1)'s special §318 rules. -/
  votesBefore : Fraction304
  votesAfter : Fraction304
  commonBefore : Fraction304
  commonAfter : Fraction304
  ownsAnyIssuerStockAfter : Bool
  disqualifyingSeries : Bool
  /-- Other exchange grounds, e.g. meaningful reduction, applicable waiver or §303.
  A negative finding is needed only if the mechanical tests do not decide. -/
  otherExchangeGround : Option Bool := none
  familyWaiver : Option FamilyWaiver302 := none
  entityWaiver : Option EntityWaiver302 := none
  deriving Repr, BEq

def RedemptionFacts304.exchangeTreatment (r : RedemptionFacts304) : Option Bool :=
  let reduced (a b : Fraction304) := 5*b.owned*a.outstanding < 4*a.owned*b.outstanding
  if !r.ownsAnyIssuerStockAfter ||
     (!r.disqualifyingSeries && 2*r.votesAfter.owned < r.votesAfter.outstanding &&
       reduced r.votesBefore r.votesAfter && reduced r.commonBefore r.commonAfter)
  then some true else
    let waived := if let some w := r.entityWaiver then w.qualifies
      else r.familyWaiver.elim (some false) FamilyWaiver302.qualifies
    if waived == some true || r.otherExchangeGround == some true then some true
    else if waived == some false then r.otherExchangeGround else none

structure OwnershipLink304 where
  holder : Nat
  corporation : Nat
  stake : Control304
  deriving Repr, BEq

/-- Transitive control under §304(c)(1). Stakes on each edge are measured after
the applicable §304(c)(3) attribution. Paths cannot create control from a cycle. -/
def reachesCorporation (edges : List OwnershipLink304) (target : Nat) (frontier : List Nat) : Nat → Bool
  | 0 => frontier.contains target
  | n+1 =>
    if frontier.contains target then true else
    let newlyControlled := edges.filterMap fun e =>
      if frontier.contains e.holder && e.stake.controls && !frontier.contains e.corporation then some e.corporation else none
    !newlyControlled.isEmpty && reachesCorporation edges target (frontier ++ newlyControlled.eraseDups) n

/-- Stocks of a single class with equal per-share basis inside each block.
Money values and basis immediately precede the deemed redemption. -/
structure RedemptionBlock304 where
  id : Nat
  value : Nat
  basis : Nat
  redeemedValue : Nat
  deriving Repr, BEq

/-- The §301 distribution is received with respect to the redeemed shares.
The uniform case establishes equal per-share adjusted basis throughout the issue. -/
inductive RedemptionSchedule304 where
  | uniformIssue
  | identified (blocks : List RedemptionBlock304)
  deriving Repr, BEq

structure BlockRecovery304 where
  id : Nat
  proceeds : Nat
  dividend : Nat
  redeemedBasis : Nat
  recovered : Nat
  gain : Nat
  deriving Repr, BEq

structure IssuerSaleSlice304 where
  id : Nat
  proceeds : Nat
  sellerBasis : Nat
  realized : Int
  deriving Repr, BEq

/-- §301(c)(2)–(3), for a distribution in respect of shares of uniform basis. -/
def recover301 (nondividend basis : Nat) : Nat × Nat :=
  (min nondividend basis, nondividend - basis)

/-- Surrendered common-stock block. On the brother-sister route this is the
deemed acquirer stock after §362(e)(2). Each block has uniform basis per share.
included and deduction are the amounts actually includible and allowable under §1059(b). -/
structure CorporateDividendBlock where
  id : Nat
  proceeds : Nat
  basis : Option Nat
  included : Option Nat
  deduction : Option Nat
  deriving Repr, BEq

/-- A domestic, separate-company corporate seller on a common-stock purchase
that would be a sale absent §304. The basis adjustment begins on the ex-dividend date. -/
structure CommonStockDividend1059 where
  exDividendDate : Nat
  blocks : List CorporateDividendBlock
  deriving Repr, BEq

structure DividendBasis1059 where
  id : Nat
  grossDividend : Nat
  taxablePortion : Option Nat
  nontaxedPortion : Option Nat
  basisReduction : Option Nat
  extraordinaryGain : Option Nat
  returnedBasis : Option Nat
  nondividendGain : Option Nat
  unrecoveredBasis : Option Nat
  openingBasisBounds : MoneyBounds
  nondividendAmount : Nat
  nontaxedBounds : MoneyBounds
  unrecoveredBounds : MoneyBounds
  deriving Repr, BEq

def nontaxedRange1059 (dividend : Nat) (included deduction : Option Nat) : MoneyBounds :=
  ⟨dividend-included.getD dividend+deduction.getD 0,
   dividend-included.getD (deduction.getD 0)+deduction.getD (included.getD 0)⟩

def commonDividendBlock (b : CorporateDividendBlock) (basis : MoneyBounds) (dividend : Nat) :
    Except FormationReview DividendBasis1059 := do
  if b.included.any (· > dividend) || b.deduction.any (· > b.included.getD dividend) then
    throw (review .invalid "corporateDividendAmount" "§1059(b)" "gross inclusion cannot exceed the block dividend and the allowed deduction cannot exceed the inclusion")
  let ⟨lo,hi⟩ := nontaxedRange1059 dividend b.included b.deduction
  let exact := fun (l h : Nat) => if l == h then some l else none
  let free := exact lo hi
  let residual := b.proceeds-dividend
  let least := basis.lower-hi
  let greatest := basis.upper-lo
  let returned := exact (min residual least) (min residual greatest)
  return ⟨b.id,dividend,free.map (dividend-·),free,
    exact (min basis.lower lo) (min basis.upper hi),exact (lo-basis.upper) (hi-basis.lower),
    returned,returned.map (residual-·),exact (least-residual) (greatest-residual),
    basis,residual,⟨lo,hi⟩,⟨least-residual,greatest-residual⟩⟩

def CommonStockDividend1059.post (f : CommonStockDividend1059) (price : Nat) (basis excess : Option Nat)
    (issue : Option (List BlockRecovery304) := none) :
    Except FormationReview (Option (List DividendBasis1059)) := do
  let bad := review .invalid "corporateDividendBlocks" "§1059(e)(1)(A)(iii), §301(c)" "identify each redeemed block once and reconcile the proceeds, redeemed basis and deduction records"
  let ids := f.blocks.map (·.id)
  if !ids.Nodup || ids.isEmpty || (f.blocks.map (·.proceeds)).sum != price ||
      issue.any (fun rows => rows.length != ids.length) then throw bad
  let blocks ← f.blocks.mapM fun b => do
    if b.proceeds == 0 || b.included.any (· > b.proceeds) || b.deduction.any (· > b.included.getD b.proceeds)
      then throw bad
    if let some rows := issue then
      let some r := rows.find? (·.id == b.id) | throw bad
      if r.proceeds != b.proceeds || b.basis.any (· != r.redeemedBasis) then throw bad
      return {b with basis := some r.redeemedBasis}
    return b
  let known := (blocks.filterMap (·.basis)).sum
  let missing := (blocks.filter (·.basis.isNone)).length
  if basis.any (fun total => known > total || (missing == 0 && known != total)) then throw bad
  let some n := excess | return none
  let some total := basis | return none
  return some (← blocks.mapM fun b => do
    let remainder := total-known
    let range : MoneyBounds := ⟨b.basis.getD (if missing == 1 then remainder else 0),b.basis.getD remainder⟩
    commonDividendBlock b range (← allocateAmount (price-n) b.proceeds price))

/-- For unidentified bases only their total is fixed. To minimize surviving
basis, spread it across the blocks up to each one's maximum charge. To maximize
it, concentrate it in a block with the smallest possible charge. -/
def afterCorporateDividend (opening redeemed : Nat) (rows : List DividendBasis1059) : MoneyBounds :=
  let (known,unknown) := rows.partition fun b => b.openingBasisBounds.lower == b.openingBasisBounds.upper
  let balance := redeemed-(known.map (·.openingBasisBounds.lower)).sum
  let capacity := (unknown.map fun b => b.nondividendAmount+b.nontaxedBounds.upper).sum
  let smallest := (unknown.map fun b => b.nondividendAmount+b.nontaxedBounds.lower).min?.getD 0
  let surviving := opening-redeemed
  ⟨surviving + (known.map (·.unrecoveredBounds.lower)).sum + (balance-capacity),
   surviving + (known.map (·.unrecoveredBounds.upper)).sum + (balance-smallest)⟩

/-- Reg. §1.304-4(b). For a potential acquiring source, the control is the
candidate's control of the buyer, and the nexus is its creation, organization
or funding of the buyer. For an issuing source the issuer must control the
candidate and have acquired its stock in connection with the sale. -/
structure DividendSource304 where
  corporation : Nat
  control : Control304
  foreignCorporation : Bool
  connectedStep : Option Bool := none
  principalAvoidancePurpose : Option Bool := none
  /-- Date of the candidate control observation if it concerns an earlier step. -/
  controlMeasuredOn : Option Nat := none
  availableEP : Option Nat := none
  /-- Eligible §304(b)(5)(B) numerator for this candidate as a foreign acquirer. -/
  neitherTaxedNorCfcEP : Option Nat := none
  deriving Repr, BEq

structure SourceChoice304 where
  corporation : Nat
  availableEP : Option Nat
  untaxed : Option Nat
  foreignCorporation : Bool := false
  deriving Repr, BEq

def dividendSources304 (actual : SourceChoice304) (trace : Option DividendSource304) : List SourceChoice304 :=
  match trace with
  | none => [actual]
  | some t =>
    let substitute : SourceChoice304 := ⟨t.corporation,t.availableEP,t.neitherTaxedNorCfcEP,t.foreignCorporation⟩
    if !t.control.controls || t.connectedStep == some false || t.principalAvoidancePurpose == some false then [actual]
    else if t.connectedStep == some true && t.principalAvoidancePurpose == some true then [substitute]
    else [actual,substitute]

structure DividendProjection304 where
  acquiringSource : Nat
  issuingSource : Nat
  acquiringDividend : Option Nat
  issuingDividend : Option Nat
  excess : Option Nat
  maximumExcess : Nat
  acquirerPoolExcluded : Option Bool
  deriving Repr, BEq

def dividendProjection304 (price : Nat) (first second : SourceChoice304) (excluded : Option Bool) :
    DividendProjection304 := Id.run do
  let firstEP := if excluded == some true then some 0 else first.availableEP
  let acquiring := firstEP.map (min price)
  let issuing := if second.availableEP == some 0 then some 0 else acquiring.bind fun a =>
    if a == price then some 0 else second.availableEP.map (min (price-a))
  let bound := price-firstEP.getD 0-second.availableEP.getD 0
  let excess := if bound == 0 then some 0 else do return price-(← acquiring)-(← issuing)
  return ⟨first.corporation,second.corporation,acquiring,issuing,excess,bound,excluded⟩

/-- The prioritized amounts and the balance account for the entire price. -/
theorem dividendProjection304_conserves (price a b i j : Nat) :
    let p := dividendProjection304 price ⟨i,some a,none,false⟩ ⟨j,some b,none,false⟩ none
    ∃ x y z, p.acquiringDividend = some x ∧ p.issuingDividend = some y ∧
      p.excess = some z ∧ x+y+z = price := by
  by_cases h : price ≤ a
  · have z : price-a = 0 := by omega
    by_cases hb : b = 0 <;> simp [dividendProjection304,Nat.min_eq_left h,z,hb]
  · have ha : a ≤ price := by omega
    by_cases h' : price-a ≤ b
    · have hz : price-a-b = 0 := by omega
      have hb : b ≠ 0 := by omega
      simp [dividendProjection304,Nat.min_eq_right ha,Nat.min_eq_left h',hz,hb,
        show a ≠ price by omega]
      omega
    · have hz : price-a-b ≠ 0 := by omega
      have hb : b ≤ price-a := by omega
      by_cases bz : b = 0 <;>
        simp [dividendProjection304,Nat.min_eq_right ha,Nat.min_eq_right hb,hz,bz,
          show a ≠ price by omega,show price-a ≠ 0 by omega] <;> omega

/-- Once the two domestic roles use one established legal account, the
second role cannot distribute its earnings and profits another time. -/
def reconciledDividendProjection304 (price : Nat) (first second : SourceChoice304)
    (excluded : Option Bool) : DividendProjection304 :=
  dividendProjection304 price first
    (if first.corporation == second.corporation then {second with availableEP := some 0} else second) excluded

theorem reconciledDividendProjection304_once (price account corporation : Nat) :
    let p := reconciledDividendProjection304 price ⟨corporation,some account,none,false⟩
      ⟨corporation,some account,none,false⟩ none
    p.acquiringDividend = some (min price account) ∧ p.issuingDividend = some 0 ∧
      p.excess = some (price-account) := by
  by_cases h : price ≤ account
  · have zero : price-account = 0 := by omega
    simp [reconciledDividendProjection304, dividendProjection304, Nat.min_eq_left h, zero]
  · have small : account ≤ price := by omega
    have nonzero : price-account ≠ 0 := by omega
    simp [reconciledDividendProjection304, dividendProjection304, Nat.min_eq_right small, nonzero]

def commonProjection304 [BEq α] (rows : List DividendProjection304)
    (get : DividendProjection304 → Option α) : Option α := do
  let first ← rows.head?
  let v ← get first
  if rows.all (fun r => get r == some v) then some v else none

/-- A definite summary exists exactly when every admissible source calculation
agrees on a known value. This applies to earnings, excess and exclusion flags. -/
theorem commonProjection304_iff [BEq α] [LawfulBEq α] (rows : List DividendProjection304)
    (get : DividendProjection304 → Option α) (v : α) :
    commonProjection304 rows get = some v ↔ rows ≠ [] ∧ ∀ r ∈ rows, get r = some v := by
  cases rows with
  | nil => simp [commonProjection304]
  | cons first rest =>
    cases hv : get first with
    | none => simp [commonProjection304,hv]
    | some w =>
      by_cases h : ∀ r ∈ rest, get r = some w
      · have test : rest.all (fun r => get r == some w) = true := List.all_eq_true.mpr (fun r hr => by simp [h r hr])
        simp [commonProjection304,hv,test]
        rintro rfl
        exact h
      · have test : rest.all (fun r => get r == some w) = false := by
          cases ht : rest.all (fun r => get r == some w) with
          | false => rfl
          | true => exact False.elim (h (fun r hr => by simpa using List.all_eq_true.mp ht r hr))
        simp [commonProjection304,hv,test]
        rintro rfl
        apply Classical.byContradiction
        intro noWitness
        apply h
        intro r hr
        apply Classical.byContradiction
        exact fun differs => noWitness ⟨r,hr,differs⟩

/-- For each completion of the two factual findings, the trace contains
exactly the sources that the completed regulation can select. -/
theorem dividendSources304_exact (actual : SourceChoice304) (t : DividendSource304) (id : Nat) :
    id ∈ (dividendSources304 actual (some t)).map (·.corporation) ↔
      ∃ (connected avoidance : Bool),
        (t.connectedStep = none ∨ t.connectedStep = some connected) ∧
        (t.principalAvoidancePurpose = none ∨ t.principalAvoidancePurpose = some avoidance) ∧
        id = (if t.control.controls && connected && avoidance then t.corporation else actual.corporation) := by
  cases hc : t.control.controls <;>
    cases hn : t.connectedStep with
    | none =>
      cases ha : t.principalAvoidancePurpose with
      | none => simp [dividendSources304,hc,hn,ha,Bool.exists_bool,or_comm]
      | some a => cases a <;> simp [dividendSources304,hc,hn,ha,Bool.exists_bool,or_comm]
    | some n =>
      cases ha : t.principalAvoidancePurpose with
      | none => cases n <;> simp [dividendSources304,hc,hn,ha,Bool.exists_bool,or_comm]
      | some a => cases n <;> cases a <;> simp [dividendSources304,hc,hn,ha,or_comm]

/-- One identified block in a complete ownership table. Credited sellers may
overlap through attribution. Votes and relative values use common units within
each table, and uncredited outstanding stock is included in the denominator. -/
structure ControlBlock304 where
  id : Nat
  votes : Nat
  value : Nat
  creditedSellers : List Nat
  deriving Repr, BEq

def blockControl304 (blocks : List ControlBlock304) (sellers : List Nat) : Control304 :=
  let credited := blocks.filter fun b => b.creditedSellers.any sellers.contains
  ⟨⟨(credited.map (·.votes)).sum,(blocks.map (·.votes)).sum⟩,
   ⟨(credited.map (·.value)).sum,(blocks.map (·.value)).sum⟩⟩

def validControlBlocks304 (owners : List Nat) (blocks : List ControlBlock304) : Bool :=
  (blocks.map (·.id)).Nodup && (blockControl304 blocks owners).valid &&
    blocks.all (fun b => b.votes+b.value > 0 && b.creditedSellers.Nodup &&
      b.creditedSellers.all owners.contains)

/-- §1.304-5(b). The listed transferors exchange the same issuer's stock in
one transaction. Each proprietary-interest finding is distinct from the
ownership attributed to that person for the control calculation. -/
structure ProprietaryGroup304 where
  stockTransfers : List (Nat × Nat)
  proprietaryOwners : List Nat
  issuerBefore : List ControlBlock304
  acquirerAfter : List ControlBlock304
  deriving Repr, BEq

def ProprietaryGroup304.controlsFor (g : ProprietaryGroup304) (seller : Nat) : Bool :=
  g.proprietaryOwners.contains seller &&
    (blockControl304 g.issuerBefore g.proprietaryOwners).controls &&
    (blockControl304 g.acquirerAfter g.proprietaryOwners).controls

/-- Shareholder-paid bill identified as facilitating the independent exchange,
with a reference for the service, payer and invoice. -/
structure JointNoteFacilitativeCost where
  amount : Nat
  recordReference : String
  /-- The documented fee belongs entirely to disposal of this retained lot
  if the independent companion is taxable. -/
  taxableDispositionLot : Option Nat := none
  deriving Repr, BEq

/-- Organization costs within the recorded target cost pool paid directly
by the new shareholder to organize the acquirer. The evidence supports a
shareholder capital cost, without reimbursement or an acquirer obligation. -/
structure JointNoteOrganizationCost where
  amount : Nat
  recordReference : String
  deriving Repr, BEq

/-- A bona fide contract records cash allocated to each block. The
independent-price finding excludes a gift, capital contribution, support,
compensation and a constructive distribution as causes of a price difference.
That finding does not displace a statutory section 304 deemed redemption. -/
structure StandaloneTargetBlockPrices where
  cashByLot : List (Nat × Nat)
  bonaFideCashOnly : Bool
  recordReference : String
  deriving Repr, BEq

/-- A contemporaneous domestic reconciliation of a legal corporation that
appears in both dividend roles under the antiavoidance analysis. -/
structure SharedDividendAccount where
  corporation : Nat
  recordReference : String
  deriving Repr, BEq

structure RelatedAcquisition where
  /-- Additional identified blocks sold by this same seller for one cash price,
  in a standalone purchase or purchase series. The named lot is the first block. -/
  additionalTargetLots : Option (List Nat) := none
  /-- Contract cash assigned to each block of a standalone purchase.
  This cash price need not equal the block's independently recorded FMV. -/
  standaloneTargetBlockPrices : Option StandaloneTargetBlockPrices := none
  owner : Nat
  lot : Nat
  issuer : Nat
  acquirer : Nat
  issuerInAcquirer : Control304
  sellersInIssuer : Control304
  sellersInAcquirer : Control304
  debts : List AcquisitionDebt
  /-- Established price of a separate, cash-only purchase of this lot, within a
  larger transaction. Other consideration belongs to the companion transfers. -/
  separateCashPrice : Option Nat := none
  /-- Total separately contracted stock price, including traced at-par note principal. -/
  separateNotePrice : Option Nat := none
  /-- One undivided shares-and-cash price, allocated by relative FMV to every lot.
  A separate stock purchase or a special allocation does not meet this premise. -/
  ratableCashExchange : Option Bool := none
  /-- Identifies an individual holder for the dividend-redemption basis adjustment.
  Corporate holders can require a distinct §1059 computation. -/
  individualSeller : Option Bool := none
  /-- Joint §362(e)(2)(C) election for the deemed contribution of the sold stock.
  A separately documented purchase may have a different election from its companion. -/
  reduceDeemedStock : Option Bool := none
  /-- Optional additional controlled-company links; the seller/group uses owner as its node. -/
  indirectOwnership : Option (List OwnershipLink304) := none
  /-- Basis available for §301(c)(2) after appropriate stock-block adjustments.
  For a pure brother-sister cash sale, supply the pool before adding the surrendered basis. -/
  distributionStockBasis : Option Nat := none
  /-- A documented share-by-share application of §301 to an individual’s joint
  stock-and-cash exchange. The basis of a retained share is not a redeemed basis. -/
  redemptionSchedule : Option RedemptionSchedule304 := none
  /-- Basis of the individual’s directly retained parent shares, excluding the lot sold. -/
  retainedParentBasis : Option Nat := none
  /-- Capitalized acquisition costs for a separate-company §1012 purchase of parent
  stock. Zero affirmatively records an ordinary cost purchase without additional costs. -/
  subsidiaryStockAcquisitionCosts : Option Nat := none
  corporateDividend : Option CommonStockDividend1059 := none
  /-- For §302(a), the issuing-company stock actually sold. Value and basis refer
  to the contributed issuer lot, and redeemedValue identifies the part sold for cash. -/
  issuerSaleSchedule : Option RedemptionSchedule304 := none
  /-- Documented selling costs charged to the stock actually sold for the
  combination of cash and the purchaser note, within the target's total costs. -/
  jointNoteRedemptionSellingCosts : Option Nat := none
  jointNoteShareholderOrganizationCost : Option JointNoteOrganizationCost := none
  jointNoteShareholderFacilitativeCost : Option JointNoteFacilitativeCost := none
  /-- Each tangible asset distributed as consideration names its destination
  transferred lot. An absent trace leaves the mixed joint price open. -/
  jointNoteDistributedAssetLots : Option (List (Nat × Nat)) := none
  bankFormation : Option BankFormation304 := none
  redemption : Option RedemptionFacts304 := none
  proprietaryGroup : Option ProprietaryGroup304 := none
  potentialAcquiringSource : Option DividendSource304 := none
  sharedDividendAccount : Option SharedDividendAccount := none
  potentialIssuingSource : Option DividendSource304 := none
  /-- Earnings of the actual purchaser available after §316 and prior distributions. -/
  acquiringAvailableEP : Option Nat := none
  issuingAvailableEP : Option Nat := none
  deriving Repr, BEq

def Fraction304.sameRatio (a b : Fraction304) : Bool :=
  a.valid && b.valid && a.owned*b.outstanding == b.owned*a.outstanding

def Control304.sameRatio (a b : Control304) : Bool :=
  a.votes.sameRatio b.votes && a.value.sameRatio b.value

/-- Ownership immediately before one cash purchase. The cap table describes
physical acquirer shares; the two attributed block tables apply to §304(c). -/
structure SaleSnapshot304 where
  owner : Nat
  date : Nat
  issuerBlocks : List ControlBlock304
  acquirerBlocks : List ControlBlock304
  holdings : List Holding
  deriving Repr, BEq

structure SaleYear304 where
  year : Nat
  acquiringBudget : Nat
  issuingBudget : Nat
  deriving Repr, BEq

/-- An actual corporate tax year (including a short year or 52–53 week
year), with earnings available under the stated §316 findings. -/
structure EarningsPeriod304 where
  firstDate : Nat
  lastDate : Nat
  availableEP : Nat
  deriving Repr, BEq

structure SourcePeriods304 where
  acquiring : List EarningsPeriod304
  issuing : List EarningsPeriod304
  deriving Repr, BEq

def EarningsPeriod304.contains (p : EarningsPeriod304) (d : Nat) : Bool :=
  p.firstDate ≤ d && d ≤ p.lastDate

private def dateOrdinal304 (d : Nat) : Nat :=
  let y := d/10000
  let prior := y-1
  365*prior + prior/4 - prior/100 + prior/400 +
    ((List.range (d/100%100-1)).map (fun m => Legal.daysIn y (m+1))).sum + d%100

def validEarningsPeriods304 (dates : List Nat) (pools : List EarningsPeriod304) (budget : Nat) : Bool :=
  (pools.map (·.availableEP)).sum == budget &&
  pools.all (fun p => calendarDate p.firstDate && calendarDate p.lastDate && p.firstDate ≤ p.lastDate &&
    dateOrdinal304 p.lastDate < dateOrdinal304 p.firstDate + 371 && dates.any p.contains) &&
  pools.Pairwise (fun l r => l.lastDate < r.firstDate ∨ r.lastDate < l.firstDate) &&
  dates.all (fun d => pools.any (·.contains d))

/-- An unresolved §302 classification or a prior source can leave only an
upper bound on the amount available to this corporation's E&P pool. -/
structure DividendDemand304 where
  owner : Nat
  date : Nat
  upper : Nat
  exact : Bool
  deriving Repr, BEq

def periodAllowances304 (periods : List EarningsPeriod304) (demands : List DividendDemand304) :
    Except FormationReview (List (Nat × Option Nat)) := do
  let groups ← periods.mapM fun p => do
    let rows := demands.filter (p.contains ·.date)
    let total := (rows.map (·.upper)).sum
    let exact := rows.all (fun r => r.exact || r.upper == 0)
    rows.mapM fun r => do
      let allowance ← if r.upper == 0 || p.availableEP == 0 then pure (some 0)
        else if total ≤ p.availableEP then pure (some r.upper)
        else if exact then some <$> allocateAmount p.availableEP r.upper total
        else pure none
      return (r.owner,allowance)
  return groups.flatten

def DividendDemand304.afterFirst (r : DividendDemand304) (first : Option Nat) : DividendDemand304 :=
  match first with
  | some n => {r with upper := r.upper - n, exact := r.exact || r.upper ≤ n}
  | none => {r with exact := r.upper == 0}

/-- Ownership before the first purchase is recorded in the series block tables
and after the last purchase in the final tables. Each corporation uses its own
tax periods. The paired calendar-year schedule is the legacy representation. -/
structure SaleTimeline304 where
  snapshots : List SaleSnapshot304
  finalIssuer : List ControlBlock304
  finalAcquirer : List ControlBlock304
  years : List SaleYear304
  /-- Independent actual periods replace the paired calendar-year budgets. -/
  sourcePeriods : Option SourcePeriods304 := none
  /-- The independent actual issue occurred on the exchange date. These sellers
  closed after the issue, including specifically ordered closings on that date.
  With an explicit list, all other dated sellers closed before the issue. -/
  salesAfterIndependentIssue : Option (List Nat) := none
  deriving Repr, BEq

/-- The actual stock-only contributions and the named §301 sellers' deemed
contributions formed one issuance before redemption. A recorded schedule can
include fractional shares or several qualifying classes per seller. -/
inductive JointSeriesIssue304 where
  | atIssuePrice (stockClass : Nat)
  | recorded (shareDenominator : Nat) (blocks : List (Holding × Nat))
  deriving Repr, BEq

/-- For an observed issue of `shares` for `price`, return a common
subdivision of one actual share and the number of subdivisions bought by cash. -/
def deemedShareUnits304 (price shares cash : Nat) : Nat × Nat :=
  let common := Nat.gcd price shares
  (price/common,cash*(shares/common))

theorem deemedShareUnits304_exact (price shares cash : Nat) (hp : 0 < price) :
    let (units,issued) := deemedShareUnits304 price shares cash
    0 < units ∧ issued*price = cash*units*shares := by
  dsimp [deemedShareUnits304]
  let g := Nat.gcd price shares
  have dp := Nat.gcd_dvd_left price shares
  have ds := Nat.gcd_dvd_right price shares
  refine ⟨Nat.div_pos (Nat.gcd_le_left _ hp) (Nat.gcd_pos_of_pos_left _ hp), ?_⟩
  change cash*(shares/g)*price = cash*(price/g)*shares
  calc
    _ = cash*(shares/g)*((price/g)*g) := by rw [Nat.div_mul_cancel dp]
    _ = cash*(price/g)*((shares/g)*g) := by ac_rfl
    _ = _ := by rw [Nat.div_mul_cancel ds]

def JointSeriesIssue304.scale (k : Nat) : JointSeriesIssue304 → JointSeriesIssue304
  | .atIssuePrice c => .atIssuePrice c
  | .recorded d bs => .recorded d (bs.map fun (h,v) => (h,k*v))

/-- Same-day cash purchases of one issuer by one buyer. Each row contains a
seller's own §302 facts and any §316 E&P available for that distribution.
The two budgets are ceilings on total dividends available to these purchases
after other distributions and §312 adjustments, measured separately by source. -/
structure StockSaleSeries304 where
  sales : List RelatedAcquisition
  relatedSales : Option Bool
  issuerBlocks : List ControlBlock304
  acquirerBlocks : List ControlBlock304
  acquiringDividendBudget : Nat
  issuingDividendBudget : Nat
  /-- These are the only distributions chargeable to either current-year E&P
  pool, with no accumulated E&P. Compute the two dividend allocations directly. -/
  currentYearOnly : Option Bool := none
  /-- Deemed share issuances occurred in one exchange at one ownership snapshot.
  Same-day sale of the actual issuer stock alone does not establish this. -/
  simultaneousDeemedIssue : Option Bool := none
  /-- The cash purchases closed before the other founders’ independent property
  exchange. Purchased stock then enters the acquirer's existing asset pool. -/
  purchasesBeforeCompanion : Option Bool := none
  /-- Seller-attributed ownership blocks in each intermediate corporation. -/
  intermediaryBlocks : Option (List (Nat × List ControlBlock304)) := none
  /-- The same corporate-to-corporate ownership findings apply to every sale. -/
  corporateLinks : Option (List OwnershipLink304) := none
  timeline : Option SaleTimeline304 := none
  /-- All named parties transfer one target-stock lot in the same exchange.
  Cash sellers are identified by sales. The others receive only buyer stock.
  These owners retain or acquire proprietary interests under §1.304-5(b). -/
  proprietaryOwners : Option (List Nat) := none
  jointFormationIssue : Option JointSeriesIssue304 := none
  deriving Repr, BEq

def StockSaleSeries304.snapshot (s : StockSaleSeries304) (owner : Nat) : Option SaleSnapshot304 :=
  s.timeline.bind fun t => t.snapshots.find? (·.owner == owner)

def StockSaleSeries304.sellsAfterIssue (s : StockSaleSeries304) (owner : Nat) : Bool :=
  s.timeline.any fun t => t.salesAfterIndependentIssue.any (·.contains owner)

/-- Only parcels already acquired enter the independently dated issue's asset pool. -/
def StockSaleSeries304.parcelsAtIssue (s : StockSaleSeries304) (parcels : List (Nat × α)) :=
  parcels.filter (fun p => !s.sellsAfterIssue p.1)

theorem StockSaleSeries304.mem_parcelsAtIssue (s : StockSaleSeries304) (parcels : List (Nat × α))
    (r : Nat × α) : r ∈ s.parcelsAtIssue parcels ↔ r ∈ parcels ∧ s.sellsAfterIssue r.1 = false := by
  simp [parcelsAtIssue]

def StockSaleSeries304.salesInYear (s : StockSaleSeries304) (year : Nat) :=
  s.sales.filter fun a => (s.snapshot a.owner).any (fun row => row.date/10000 == year)

theorem StockSaleSeries304.mem_salesInYear (s : StockSaleSeries304) (year : Nat) (a : RelatedAcquisition) :
    a ∈ s.salesInYear year ↔ a ∈ s.sales ∧ (s.snapshot a.owner).any (fun row => row.date/10000 == year) = true := by
  simp [salesInYear]

/-- Even when control is measured jointly, no sale can consume current E&P
from two distinct calendar years. -/
theorem StockSaleSeries304.yearPools_disjoint (s : StockSaleSeries304) (left right : Nat)
    (different : left ≠ right) (a : RelatedAcquisition) (inLeft : a ∈ s.salesInYear left) :
    a ∉ s.salesInYear right := by
  intro inRight
  have hl := ((s.mem_salesInYear left a).mp inLeft).2
  have hr := ((s.mem_salesInYear right a).mp inRight).2
  cases h : s.snapshot a.owner with
  | none => simp [h] at hl
  | some row =>
    simp [h] at hl hr
    exact different (hl.symm.trans hr)

def StockSaleSeries304.validTable (s : StockSaleSeries304) (blocks : List ControlBlock304) : Bool :=
  validControlBlocks304 (s.sales.map (·.owner)) blocks

/-- The starting node represents one seller or the whole related group. Credit
each actual intermediary block once, even if two sellers share attribution. -/
def StockSaleSeries304.controlLinks (s : StockSaleSeries304) (start : Nat) (owners : List Nat) :
    List OwnershipLink304 :=
  (s.corporateLinks.getD []) ++ (s.intermediaryBlocks.getD []).map fun (corp, blocks) =>
    ⟨start,corp,blockControl304 blocks owners⟩

def RelatedAcquisition.sellerRoute (a : RelatedAcquisition) : AcquisitionRoute :=
  let direct := acquisitionRoute a.issuerInAcquirer a.sellersInIssuer a.sellersInAcquirer
  let links := a.indirectOwnership.getD []
  if direct == .subsidiary || links.isEmpty then direct else
  let edges := [⟨a.owner,a.issuer,a.sellersInIssuer⟩, ⟨a.owner,a.acquirer,a.sellersInAcquirer⟩,
                ⟨a.issuer,a.acquirer,a.issuerInAcquirer⟩] ++ links
  let controlsFrom := fun owner target => reachesCorporation edges target [owner] edges.length
  if controlsFrom a.issuer a.acquirer then .subsidiary
  else if controlsFrom a.owner a.issuer && controlsFrom a.owner a.acquirer then .brotherSister
  else .ordinary

def RelatedAcquisition.route (a : RelatedAcquisition) : AcquisitionRoute :=
  match a.sellerRoute with
  | .ordinary => if a.proprietaryGroup.any (·.controlsFor a.owner) then .brotherSister else .ordinary
  | other => other

theorem proprietary_group_priority_iff (a : RelatedAcquisition) :
    (a.route = .subsidiary ↔ a.sellerRoute = .subsidiary) ∧
    (a.route = .brotherSister ↔ a.sellerRoute = .brotherSister ∨
      (a.sellerRoute = .ordinary ∧ a.proprietaryGroup.any (·.controlsFor a.owner) = true)) ∧
    (a.route = .ordinary ↔ a.sellerRoute = .ordinary ∧
      a.proprietaryGroup.any (·.controlsFor a.owner) = false) := by
  cases h : a.sellerRoute <;> cases g : a.proprietaryGroup.any (·.controlsFor a.owner) <;> simp [RelatedAcquisition.route,h,g]

structure Priority304 where
  route : AcquisitionRoute
  redemptionProperty : Nat
  acquisitionDebtOutside304 : Nat
  bankSecuritiesOutside304 : Nat
  deriving Repr, BEq

def priority304 (route : AcquisitionRoute) (property debt protectedDebt protectedSecurities : Nat) : Priority304 :=
  ⟨route, property - protectedSecurities + (debt - protectedDebt), protectedDebt, protectedSecurities⟩

theorem priority304_conserves (route : AcquisitionRoute) (property debt protectedDebt securities : Nat)
    (hd : protectedDebt ≤ debt) (hs : securities ≤ property) :
    let p := priority304 route property debt protectedDebt securities
    p.redemptionProperty + p.acquisitionDebtOutside304 + p.bankSecuritiesOutside304 = property + debt := by
  simp [priority304]
  omega

structure ForeignRedemptionPosting where
  authority : String
  gain367a : Nat
  gainTreatedAsDividend1248 : Nat
  deferredUnderAgreement : Nat
  acquirerPoolExcluded : Option Bool
  /-- Open authority for the selected 2025 transition interpretation. -/
  independentAuthorityReview : FormationReview
  deriving Repr, BEq

structure ParentBasisRange where
  lower : Nat
  upper : Nat
  deriving Repr, BEq

/-- Only unrecovered surrendered basis carries to directly retained parent shares.
The range also admits exchange treatment when the §302 finding is unresolved. -/
def parentBasisRange (retained sold maxRecovery : Nat) (treatment : Option Bool)
    (recovered : Option Nat) : ParentBasisRange :=
  let opening := retained+sold
  let low := opening - min sold (recovered.getD maxRecovery)
  let high := opening - min sold (recovered.getD 0)
  match treatment with
  | some true => ⟨retained,retained⟩
  | some false => ⟨low,high⟩
  | none => ⟨retained,high⟩

/-- Filing categories of the actual §351 settlement on the deemed issuance.
The ensuing redemption is a distinct step. -/
structure DeemedLotCategories where
  imported : Bool
  duplicated : Bool
  recognized : Bool
  deriving Repr, BEq

/-- Basis left in a fully redeemed homogeneous block after §301(c)(2). -/
def residualDeemedBasis (basis maxExcess : Nat) (known : Option Nat) : MoneyBounds :=
  ⟨basis-known.getD maxExcess,basis-known.getD 0⟩

theorem residualDeemedBasis_sound (basis maxExcess actual : Nat) (known : Option Nat)
    (within : actual ≤ maxExcess) (reported : known = none ∨ known = some actual) :
    let r := residualDeemedBasis basis maxExcess known
    r.lower ≤ basis-min basis actual ∧ basis-min basis actual ≤ r.upper := by
  rcases reported with h|h <;> simp [h,residualDeemedBasis] <;> omega

/-- The seller owned the redeemed shares only during the §304(a)(1)
deemed issuance. Any unrecovered basis needs an independently supported
destination after redemption. The original holding table lists actual owners. -/
structure ConstructiveBasis304 where
  deemedStockBasis : Nat
  residualBasis : MoneyBounds
  allocationIssue : Option FormationReview
  deriving Repr, BEq

/-- Source-share realization and exchange recognition, before return-level
netting. Buyer cost is left open when the aggregate purchase-cost schedule
does not establish its allocation to individual target blocks. -/
structure TargetPurchaseAmount304 where
  lot : Nat
  proceeds : Nat
  sellerBasis : Nat
  realized : Int
  recognized : Option Int
  buyerBasis : Option Nat
  lossReview : Option FormationReview
  originalFMV : Option Nat := none
  deriving Repr, BEq

/-- A target block transferred in the deemed §351 issuance under §304(a)(1).
The acquiring corporation's basis applies after any §362(e)(2) adjustment. -/
structure DeemedTargetBlock304 where
  lot : Nat
  value : Nat
  sellerBasis : Nat
  corporateBasis : Nat
  lossDuplication : Bool
  deriving Repr, BEq

/-- Necessary monetary bounds when consideration includes a traced cash
slice and note plus property with no documented parcel assignment. -/
structure JointNotePriceBounds where
  owner : Nat
  lot : Nat
  cash : Nat
  purchaserNote : Nat
  otherPropertyLower : Nat
  otherPropertyUpper : Nat
  issuerStockLower : Nat
  issuerStockUpper : Nat
  deriving Repr, BEq

/-- Independently traced price components of the same target parcel. -/
structure JointTargetPrice304 where
  cash : Nat
  purchaserNote : Nat
  issuerStock : Nat
  otherProperty : Option Nat := none
  deriving Repr, BEq

structure JointRedemptionProperty where
  asset : Nat
  recipientBasis : Nat
  recognized311 : Nat
  deriving Repr, BEq

structure RelatedPosting where
  jointTargetPrice : Option JointTargetPrice304 := none
  jointCompanionPrices : Option (List (Nat × JointTargetPrice304)) := none
  jointNoteDistributedAssetLots : Option (List (Nat × Nat)) := none
  redemptionPropertyGain311 : Option Nat := none
  redemptionPropertyAssets : Option (List JointRedemptionProperty) := none
  shareholderOrganizationBasis : Option Nat := none
  deemedTargetBlocks : Option (List DeemedTargetBlock304) := none
  targetPurchaseAmounts : Option (List TargetPurchaseAmount304) := none
  targetBasisReview : Option FormationReview := none
  purchasedTargetLotIds : Option (List Nat) := none
  /-- Actual purchased target blocks for a multi-block cash exchange. -/
  purchasedTargetBlocks : Option (List IssuerSaleSlice304) := none
  dividendSources : Option (List DividendProjection304) := none
  dividendSourceReview : Option FormationReview := none
  deemedLotCategories : Option DeemedLotCategories := none
  owner : Nat
  lot : Nat
  redeemedCorporation : Nat
  priority : Priority304
  exchangeTreatment : Option Bool
  acquiringDividend : Option Nat
  issuingDividend : Option Nat
  excessOverEP : Option Nat
  returnedBasis : Option Nat
  gainAboveBasis : Option Nat
  /-- Single cash purchase for §302(a)/§303 exchange treatment. -/
  sellerRealizedGain : Option Int
  /-- Brother-sister purchase with §301 character on a pure cash sale. -/
  acquiredLotBasis : Option Nat
  /-- Remaining deemed basis added to directly held stock after distribution recovery. -/
  sellerBasisAddedToAcquirerStock : Option Nat
  /-- Residual deemed basis interval when directly retained acquirer shares supply a competing basis pool. -/
  directDeemedBasisBounds : Option MoneyBounds := none
  constructiveOwnershipBasis : Option ConstructiveBasis304 := none
  redemptionNote : Option InstallmentPosting := none
  remainingParentBasis : Option Nat := none
  remainingParentBasisBounds : Option ParentBasisRange := none
  sellerBasisOfStockSold : Option Nat := none
  stockPurchaseDate : Option Nat := none
  issuerStockSales : Option (List IssuerSaleSlice304) := none
  beforeRedemptionBasis : Option Nat := none
  blockRecovery : Option (List BlockRecovery304) := none
  corporateDividendBlocks : Option (List DividendBasis1059) := none
  basisAdjustmentDate1059 : Option Nat := none
  international : Option ForeignRedemptionPosting := none
  deriving Repr, BEq

end Legal.USTax.Corporate
