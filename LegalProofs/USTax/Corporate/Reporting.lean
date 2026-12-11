import LegalProofs.USTax.Corporate.Investment

namespace Legal.USTax.Corporate

/-- The two qualifying US listing venues in §1.351-3(d)(2). -/
inductive ListingVenue where
  | registeredExchange | associationQuotation | neither
  deriving Repr, BEq

structure ReportClass where
  stockClass : Nat
  valuePerShare : Nat
  venue : ListingVenue
  deriving Repr

structure ReportTaxpayer where
  name : String
  taxId : Option String := none
  /-- A return identifier can be shared on a consolidated return. -/
  ownReturn : Option Nat
  /-- Present for a §957 CFC. Each entry identifies a §951(b) shareholder return. -/
  cfcShareholderReturns : Option (List Nat) := none
  deriving Repr, BEq

def ReportTaxpayer.returns (p : ReportTaxpayer) :=
  (p.ownReturn.toList ++ p.cfcShareholderReturns.getD []).eraseDups

inductive MixedListingRule where
  | publicThreshold | privateThreshold
  deriving Repr, BEq

structure ReportOwner where
  owner : Nat
  taxpayer : ReportTaxpayer
  mixedListingRule : Option MixedListingRule := none
  deriving Repr

structure ReportRuling where
  date : Nat
  controlNumber : String
  deriving Repr, BEq

/-- Snapshot for the §304(a)(1) deemed issuance. If the issue precedes the
actual companion transfer, supply its physical opening table. Otherwise the
physical table after the actual transfers is the opening table for this issue. -/
structure Deemed304StatementFacts where
  beforeCompanion : Option (List Holding) := none
  issued : List Holding
  classes : List ReportClass
  valueDenominator : Nat
  mixedListingRule : Option MixedListingRule := none
  rulings : List ReportRuling
  completeAttachmentsOn : List Nat
  grandfatheredAgreement : Bool
  deriving Repr

structure SaleReturns304 where
  acquirer : ReportTaxpayer
  transferors : List ReportOwner
  deriving Repr

/-- One completed cash-purchase closing in a same-day §304 series. The
listed sellers close together. Their deemed redemptions precede the next
closing; only physical holdings persist between these exchanges. -/
structure SaleClosing304 where
  sellers : List Nat
  statement : Option Deemed304StatementFacts := none
  returnRecords : Option SaleReturns304 := none
  deriving Repr

/-- Return, valuation and attachment facts at one actual issuance. -/
structure IssueStatementFacts where
  acquirer : ReportTaxpayer
  transferors : List ReportOwner
  classes : List ReportClass
  rulings : List ReportRuling
  /-- Return-specific finding that actually attached (a) statements for this exchange
  contain *all* information required by (b), including assets of insignificant owners. -/
  completeAttachmentsOn : List Nat
  grandfatheredAgreement : Bool
  deriving Repr

/-- Return records for the independent price of one identified founder award.
The index is its zero-based position in the chronological founder transfers. -/
structure AwardPriceClosingFacts where
  transferIndex : Nat
  records : IssueStatementFacts
  deriving Repr

structure ReportingFacts extends IssueStatementFacts where
  /-- The separate employee subscription, or the award price when there is no subscription. -/
  awardProperty : Option IssueStatementFacts := none
  /-- The award price records when both an award price and a subscription are present. -/
  awardPriceProperty : Option IssueStatementFacts := none
  awardPriceClosings : Option (List AwardPriceClosingFacts) := none
  deemed304 : Option Deemed304StatementFacts := none
  /-- Finding that the actual shares and this deemed common block were issued in
  one §351 exchange immediately before redemption. All statement facts refer
  to that exchange. A separately documented purchase uses deemed304 instead. -/
  simultaneous304Issue : Option Holding := none
  saleClosings304 : Option (List SaleClosing304) := none
  deriving Repr

def reportThreshold (pct votes totalVotes value totalValue : Nat) : Bool :=
  (totalVotes > 0 && 100*votes ≥ pct*totalVotes) || (totalValue > 0 && 100*value ≥ pct*totalValue)

/-- On a mixed-listing holding use the common answer at 1% and 5%, when determined.
The company-wide vote and value denominators include every class. -/
def significantOwner (owner : Nat) (holdings : List Holding) (classes : List ReportClass)
    (mixed : Option MixedListingRule := none) : Option Bool := Id.run do
  let held := holdings.filter (·.owner == owner)
  if held.isEmpty then return some false
  let info := fun (h : Holding) => classes.find? (·.stockClass == h.stockClass)
  if !holdings.all (fun h => (info h).isSome) then return none
  let votes := fun (hs : List Holding) => (hs.map fun h => h.shares*h.votesPerShare).sum
  let worth := fun (hs : List Holding) => (hs.map fun h => h.shares*(info h).elim 0 ReportClass.valuePerShare).sum
  let meets := fun n => reportThreshold n (votes held) (votes holdings) (worth held) (worth holdings)
  if held.all (fun h => (info h).any (·.venue != .neither)) then return some (meets 5)
  if held.all (fun h => (info h).any (·.venue == .neither)) then return some (meets 1)
  if let some rule := mixed then return some (meets (if rule == .publicThreshold then 5 else 1))
  return if meets 1 == meets 5 then some (meets 1) else none

structure ReportAmount where
  marketValue : Nat := 0
  adjustedBasis : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Add the full parcel to the recognized category if its deferred gain
counts as recognition on the transfer. Otherwise add only the portion not
already classified as importation or loss duplication to the residual category. -/
structure ReportRecognitionChoice where
  recognizedIfIncluded : ReportAmount := {}
  otherIfExcluded : ReportAmount := {}
  deriving Repr, BEq, Inhabited

structure ReportRecognitionAlternatives where
  deferredInstallment : ReportRecognitionChoice := {}
  deemedRoyalties : ReportRecognitionChoice := {}
  installmentOrRoyalties : ReportRecognitionChoice := {}
  deriving Repr, BEq, Inhabited

structure ReportTotals where
  importation : ReportAmount := {}
  lossDuplication : ReportAmount := {}
  recognized : ReportAmount := {}
  other : ReportAmount := {}
  recognitionAlternatives : ReportRecognitionAlternatives := {}
  deriving Repr, BEq, Inhabited

def ReportAmount.add (a b : ReportAmount) : ReportAmount :=
  ⟨a.marketValue+b.marketValue,a.adjustedBasis+b.adjustedBasis⟩

def ReportRecognitionChoice.add (a b : ReportRecognitionChoice) : ReportRecognitionChoice :=
  ⟨a.recognizedIfIncluded.add b.recognizedIfIncluded,a.otherIfExcluded.add b.otherIfExcluded⟩

def ReportRecognitionAlternatives.add (a b : ReportRecognitionAlternatives) : ReportRecognitionAlternatives :=
  ⟨a.deferredInstallment.add b.deferredInstallment,a.deemedRoyalties.add b.deemedRoyalties,
    a.installmentOrRoyalties.add b.installmentOrRoyalties⟩

def ReportTotals.add (a b : ReportTotals) : ReportTotals :=
  ⟨a.importation.add b.importation,a.lossDuplication.add b.lossDuplication,
   a.recognized.add b.recognized,a.other.add b.other,a.recognitionAlternatives.add b.recognitionAlternatives⟩

def reportLot (amount : ReportAmount) (imported duplicated recognized : Bool) : ReportTotals :=
  ⟨if imported then amount else {},if duplicated then amount else {},if recognized then amount else {},
   if imported || duplicated || recognized then {} else amount,{}⟩

/-- Preserve established categories and identify exactly what the recognition
reading changes. For a parcel subject to both rules, include recognized value
once if either reading favors inclusion. -/
def ReportTotals.withRecognitionAlternatives (totals : ReportTotals) (amount : ReportAmount)
    (installment royalties : Bool) : ReportTotals :=
  let change : ReportRecognitionChoice := ⟨amount,totals.other⟩
  if installment && royalties then
    {totals with other := {}, recognitionAlternatives := {installmentOrRoyalties := change}}
  else if installment then
    {totals with other := {}, recognitionAlternatives := {deferredInstallment := change}}
  else if royalties then
    {totals with other := {}, recognitionAlternatives := {deemedRoyalties := change}}
  else totals

theorem report_overlap (a : ReportAmount) : (reportLot a false true true).lossDuplication = a ∧
    (reportLot a false true true).recognized = a ∧ (reportLot a false true true).other = {} := by exact ⟨rfl,rfl,rfl⟩

end Legal.USTax.Corporate
