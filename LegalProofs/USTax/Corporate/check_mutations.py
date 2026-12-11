"""Verify that independent Lean regressions reject plausible errors in the production rules."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile


def mutation_source(root, name, old):
    path = root / "LegalProofs/USTax/Corporate" / f"{name}.lean"
    original = path.read_text()
    count = original.count(old)
    if count != 1:
        raise ValueError(f"expected one mutation site in {name}, found {count} for {old!r}")
    return original


def check(lean, root, name, old, new, probe):
    relative = Path("LegalProofs/USTax/Corporate")
    original = mutation_source(root, name, old)
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        compiled = root / ".lake/build/lib/lean"
        # Lean resolves a package in its first search root. Overlay that package's
        # object files, keeping the real checkout and its compiled modules untouched.
        for src in (compiled / "LegalProofs").rglob("*"):
            if src.is_file():
                dst = work / src.relative_to(compiled)
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.symlink_to(src)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(root / ".lake/build/lib/lean")]))
        test = work / "Check.lean"
        test.write_text(probe)

        def run(*args):
            return subprocess.run([lean, *args], cwd=work, env=env, capture_output=True, text=True)

        baseline = run(test)
        if baseline.returncode:
            raise RuntimeError(baseline.stdout + baseline.stderr)
        target = relative / f"{name}.lean"
        for obj in (work / relative).glob(name + ".*"):
            if obj.is_symlink():
                obj.unlink()
        (work / target).write_text(original.replace(old, new))
        compile_result = run("-o", target.with_suffix(".olean"), target)
        if compile_result.returncode:
            raise RuntimeError(compile_result.stdout + compile_result.stderr)
        result = run(test)
        if result.returncode == 0 or "did not evaluate to `true`" not in (result.stdout + result.stderr):
            raise RuntimeError(f"mutation in {name} did not fail the expected guard\n{result.stdout}{result.stderr}")
        return f"{name} mutation rejected by regression"


def mutation_cases():
    yield ("Formation", "u => (!u.agent && !u.transitory) ||",
           "u => !u.agent ||", """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.courtTransitorySubscriberBoundary
""")
    yield ("Formation", "    let mut assets := []\n    let mut internationalSales := []",
           "    if let some issue := corporateBootRealizedReview then throw issue\n"
           "    let mut assets := []\n    let mut internationalSales := []",
           """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.taxableBootBasisIsolated
""")
    yield ("Formation", "((reviewCourtLosses || unsettledForeignOwner == some p.id) && expenses.isNone)",
           "((false || unsettledForeignOwner == some p.id) && expenses.isNone)",
           """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.court355SeparateLoss
""")
    yield ("Formation", "ordinary355ControlTable := some ordinary}",
           "ordinary355ControlTable := some special}",
           """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.court355MixedAmounts
""")
    yield ("Investment", "(after.map (·.value)).sum,without[1]!,interim[1]!",
           "(after.map (·.value)).sum,without[1]!,without[1]!",
           """import LegalProofs.USTax.Corporate.Investment
open Legal.USTax.Corporate
def positions : List Position := [⟨1,.money,79⟩,⟨1,.operating 4,19⟩,
  ⟨2,.interest 8 0 (.otherEntity (some false)),2⟩]
def facts : InvestmentFacts := {underlyingEntities := some [⟨8,[⟨.money,60⟩,⟨.operating 4,40⟩]⟩]}
def ratable : List Position := [⟨2,.interest 8 0 (.otherEntity (some false)),2⟩]
#guard match noncorporatePoolAlternatives positions facts ratable with
  | .ok (some result) => result.withoutPartial == 79 && result.interimPartial == (401 : Rat)/5
  | _ => false
""")
    yield ("Formation", "if tangibleBoot p == 0 || outsidePlan.lookup p.id == some true then none else",
           "if tangibleBoot p == 0 || outsidePlan.lookup p.id != some false then none else",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate Legal.USTax.Corporate.FormationTests
#guard match assessFormation (directCompanionOrdinaryBoot none) with
  | .ok (.directReorganization _ (some (.qualified [posting]))) =>
    posting.corporateBootGain.isNone && posting.lots.map (·.recognized) == [20]
  | _ => false
""")
    yield ("Formation", "periodAllowances304 periods.issuing residual",
           "periodAllowances304 periods.issuing demands", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard fiscalSourceDividends == some [(5000,0),(0,6000)]
""")
    yield ("FounderService", "fun barred => if barred then 0 else loss",
           "fun _ => loss", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard twoAwardPriceParcels true == some (5000,1000,400,0)
""")
    yield ("FounderService", "a.amountPaidToPayingFounder + (a.priceProperties.map FounderPriceProperty.marketValue).sum",
           "a.amountPaidToPayingFounder", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard founderPriceInKind 250 750 200 == some (5000,7500,1000,550,750)
""")
    yield ("Formation", "for flags in [(false,false),(false,true),(true,false),(true,true)]",
           "for flags in [(false,false),(true,true)]", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard zeroOwner355Cases 10 == some [(false,false),(false,true),(true,false),(true,true)]
""")
    yield ("Formation", "let high ← if controls known table == controls (possible ++ known) table",
           "let high ← if controls known x.holdings == controls (possible ++ known) x.holdings",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard corporateDistributionZeroCompanion 77 2 == some [60,0]
""")
    yield ("Formation", "private def ordinarySubscriptionAsset : Exposure → Bool\n  | .operating _ | .money => true",
           "private def ordinarySubscriptionAsset : Exposure → Bool\n  | .operating _ | .money => false", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard mixedTargetRoute true == some .brotherSister
""")
    yield ("FounderService", ").post closing a.totalPrice",
           ").post closing 0", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard paidFounderCash 1000 == some (4000,7500,5000,some 1000)
""")
    yield ("Formation", "stockDebt - (otherBasis + prior.formerBasis)", "stockDebt - (otherBasis + lot.basis)",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard patentDebtGains 10 80 40 == some (0,30,40,40)
""")
    yield ("Formation", "residual.flatten ++ awards ++ transferred.map", "residual.flatten ++ transferred.map",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard (courtOpeningHoldings (FormationTests.awardAfterCashSeries true)).toOption ==
  some [⟨0,0,49,1⟩,⟨1,0,1,1⟩,⟨2,0,50,1⟩]
""")
    yield ("Formation","formProportionate actual incoming eligible","formProportionate actual incoming []",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard jointSeriesGain 67 == some 0
""")
    yield ("FounderService","some (.ofAward parent employer value current f.subsidiaryLots)",
           "some (.ofAward parent employer 0 current f.subsidiaryLots)",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard employerAwardAmounts == some (400,250,100,100,some 100,0)
""")
    yield ("Formation", "if posting.any (!·.employeeOwnsAtClosing) then 0 else t.shares",
           "t.shares", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard (postings (restrictedFounder false)).any fun ps =>
  (ps.find? (·.owner == 1)).any (·.stockClasses == [(0,20,1500)])
""")
    yield ("Formation", "if nonqualified false then oldValue else issue.value",
           "if covered > 0 then 0 else if nonqualified false then oldValue else issue.value",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard contractPreferredValue true == some 1
#guard contractPreferredValue false == some 0
""")
    yield ("Formation", "issuedClasses := p.issuedClasses ++ p.preferredIssues.map (·.toIssuedClass)",
           "issuedClasses := p.issuedClasses", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard (courtOpeningHoldings (FormationTests.preferenceAfterCashSeries true)).toOption ==
  some [⟨0,0,49,1⟩,⟨1,0,1,1⟩,⟨2,0,50,1⟩]
""")
    service_probe = """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard FormationTests.corporateFounderAmounts == some (0,4000,some 6000,6000,7500)
"""
    yield ("Formation", "payerRealizedGain := if corporateService then 0",
           "payerRealizedGain := if corporateService then founderStockRealization proceeds gainBasis lossBasis", service_probe)
    yield ("Formation", "return (g+n,l+n)", "return (g,l)", service_probe)
    yield ("Formation", "let companions := x.parties.filterMap s.companionParty",
           "let companions := x.parties.filter (fun p => !ids.contains p.id)",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation (FormationTests.equipmentAfterCashSeries 155) with
  | .ok (.stockPurchaseWithFormation _ (.qualified [q])) => q.owner == 0 && q.aggregateStockBasis == 40000
  | _ => false
""")
    security_probe = """import LegalProofs.USTax.Corporate.CourtAttributes
open Legal.USTax.Corporate
def ledger : CourtTaxYear := {
  debtor := 0, electedBasisFirst := 0, eligibleDepreciableBasis := 0,
  attributes := [], additionalDischarges := [],
  ordinaryBasisRegister := some {
    adjustedBasisAndMoneyAfterDischarge := 100, liabilitiesAfterDischarge := 70,
    property := [⟨12,.securedReal,60,some 1⟩,⟨13,.otherBusinessOrInvestment,40,none⟩],
    passiveLoss := 0, passiveCredit := 0, foreignCredits := [],
    securityHistory := some [⟨12,1,20250630,true,[⟨20240630,true,0,some true⟩]⟩]}}
#guard match ledger.post 2025 [(1,30)] (some 20250630) with
  | .ok a => (a.laterAttributes.bind (·.property)).bind (fun rows => rows.head?.map (·.remaining)) == some 42
  | _ => false
"""
    yield ("CourtAttributes","courtHistoryStates (priorCourtAnniversary h.dischargeDate)",
           "courtHistoryStates (priorCourtAnniversary h.dischargeDate + 1)",security_probe)
    partner_probe = """import LegalProofs.USTax.Corporate.CourtAttributes
open Legal.USTax.Corporate
def ledger : CourtTaxYear := {
  debtor := 0, electedBasisFirst := 0, eligibleDepreciableBasis := 0,
  attributes := [], additionalDischarges := [(9,30)],
  ordinaryBasisRegister := some {
    adjustedBasisAndMoneyAfterDischarge := 100, liabilitiesAfterDischarge := 70,
    property := [⟨12,.otherBusinessOrInvestment,60,none⟩,⟨13,.otherBusinessOrInvestment,40,none⟩],
    passiveLoss := 0, passiveCredit := 0, foreignCredits := [], partnershipDischarges := some [(12,9)]}}
#guard match ledger.post 2025 [(1,0)] (some 20250630) with
  | .ok a => (a.laterAttributes.bind (·.property)).bind (fun rows => rows.head?.map (·.remaining)) == some 30
  | _ => false
"""
    yield ("CourtAttributes","((w ++ attributed).eraseDups)","(w.eraseDups)",partner_probe)
    surrender_probe = """import LegalProofs.USTax.Corporate.ShareSurrender
open Legal.USTax.Corporate
def holder : SurrenderHolder := {
  owner := 0, date := 20250401, protectInvestment := true,
  surrendered := [⟨1,10,20240101,50⟩], retained := [⟨⟨2,51,20200101,120⟩,some 7,none⟩]}
def surrender (outside : Nat) : ShareSurrender := ⟨9,0,outside,false,[holder]⟩
#guard match (surrender 49).post 20250501 with
  | .ok [h] => h.currentLoss == some 0 && h.retainedTotalBasis == some 170 &&
      h.retained.head?.bind (·.addedBasis) == some 50
  | _ => false
#guard match (surrender 51).post 20250501 with
  | .ok [h] => h.currentLoss.isNone && h.retainedTotalBasis.isNone
  | _ => false
"""
    yield ("ShareSurrender","2*voting > outstanding","2*voting ≥ outstanding",surrender_probe)
    yield ("ShareSurrender","some (initial+basis)","some initial",surrender_probe)
    loss_probe = """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def asset : Lot := ⟨1,.security 7 1,0,50,true,20240615⟩
def close := abandonmentPost 1 asset 20250601
#guard (close .investmentStock).longTermCapitalLoss == 50
#guard (close (.domesticCorporateStock ⟨⟨⟨80,100⟩,⟨80,100⟩⟩,⟨90,100⟩⟩)).ordinaryLoss == 0
"""
    yield ("Formation","if yearEnd > l.acquired+10000","if d > l.acquired+10000",loss_probe)
    yield ("Formation","10*a.operatingReceipts.owned > 9*", "10*a.operatingReceipts.owned ≥ 9*",loss_probe)
    barter_probe = """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def t : BarterFacts := {
  surrenderedLot := 1, receivedLot := 8, surrenderedKind := .usLand, receivedKind := .usLand,
  transferor := {relinquished := some true,replacement := some true},
  corporation := {relinquished := some true,replacement := some false}, unrelated := some true}
def x : Exchange := {
  date := 20250630
  parties := [{id := 0, stockValue := 0, otherBoot := 60, cash := 40, lots := [⟨1,.operating 1,100,10,true,20200101⟩],
               propertyBarters := some [t], distributedAssets := some [⟨8,60,20⟩]},
              {id := 1,stockValue := 400,lots := [⟨2,.operating 2,400,120,true,20200101⟩]}]
  holdings := [⟨1,0,80,1⟩,⟨2,0,20,1⟩]}
#guard match form x with
  | .ok (.propertyBarters [r] [] (some (.qualified [b]))) =>
    r.transferor.recognized == some 40 && r.transferor.replacementBasis == some 10 &&
    r.corporation.recognized == some 40 && r.corporation.replacementBasis == some 100 && b.aggregateStockBasis == 120
  | _ => false
"""
    yield ("Formation", "(f.eligible f.corporation) f.corporation.lossAllowed",
           "(f.eligible f.transferor) f.corporation.lossAllowed", barter_probe)
    yield ("Formation", "barterSide l.basis v.value (toCorporation-ownerReceipts) (ownerReceipts-toCorporation)",
           "barterSide l.basis v.value (ownerReceipts-toCorporation) (toCorporation-ownerReceipts)", barter_probe)
    cash_purchase_probe = """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def buyer : Transferor := {
  id := 0, stockValue := 0, otherBoot := 5, lots := [⟨1,.money,5,5,false,20250101⟩],
  distributedAssets := some [⟨8,5,3⟩],
  propertyBarters := some [{surrenderedLot := 1,receivedLot := 8,surrenderedKind := .usMoney,receivedKind := .equipment}]}
def x : Exchange := {
  date := 20250630, parties := [buyer,{ id := 1,stockValue := 395,lots := [⟨2,.operating 2,395,115,true,20200101⟩]}],
  holdings := [⟨0,0,1,1⟩,⟨1,0,79,1⟩,⟨2,0,20,1⟩]}
#guard match form x with
  | .ok (.propertyBarters [r] [] (some (.taxable _ [b]))) =>
    r.cashToCorporation == 5 && r.corporation.recognized == some 2 && b.assetResults == [(2,280,395)]
  | _ => false
"""
    yield ("Formation", "if cashPurchase then l.value else toCorporation",
           "if cashPurchase then 0 else toCorporation", cash_purchase_probe)
    source_probe = """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard (FormationTests.sourced304 (some true)).map (fun r => (r.redeemedCorporation,r.acquiringDividend,r.issuingDividend)) ==
  some (5,some 50000,some 0)
"""
    yield ("Formation", "notice.isSome⟩\n    (a.potentialAcquiringSource.map currentSource)", "notice.isSome⟩ none", source_probe)
    proprietary_probe = """import LegalProofs.USTax.Corporate.RelatedAcquisition
open Legal.USTax.Corporate
def g : ProprietaryGroup304 := {
  stockTransfers := [(0,10),(1,11)], proprietaryOwners := [0],
  issuerBefore := [⟨0,60,60,[0]⟩,⟨1,40,40,[1]⟩],acquirerAfter := [⟨0,100,100,[0]⟩]}
#guard !g.controlsFor 1
#guard g.controlsFor 0
"""
    yield ("RelatedAcquisition", "g.proprietaryOwners.contains seller &&",
           "(seller == seller) &&", proprietary_probe)
    series_group_probe = """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard FormationTests.proprietarySeriesRoute true == some .brotherSister
#guard FormationTests.proprietarySeriesRoute false == some .ordinary
"""
    yield ("Formation", "let chosen := {chosen with proprietaryGroup := group, additionalTargetLots := none}",
           "let chosen := {chosen with proprietaryGroup := none, additionalTargetLots := none}", series_group_probe)
    yield ("Formation", "if p.lots.length > 1 && ((cashSeller && !bundle) ||",
           "if p.lots.length > 1 && (true ||", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard splitTargetBases == some [3,5]
""")
    senior_probe = """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def x : Exchange := {
  date := 20250801
  parties := [{id := 0, stockValue := 0, lots := [⟨7,.money,20,20,false,20250801⟩]}]
  holdings := [⟨0,0,1,1⟩,⟨0,1,1,0⟩]
  soleOwnerContribution := some {
    owner := 0,stockClass := 0,solventBefore := true,
    priorBlocks := some [⟨11,1,10,6,20220101⟩]}
  soleOwnerFixedSenior := some {
    stockClass := 1, priorityPerShare := 100, netLiquidationBefore := 60, netLiquidationAfter := 80,
    onlyFixedLiquidationPreference := true, commonIssueLeavesClassRightsUnchanged := true,
    priorBlocks := [⟨12,1,60,75,20210101⟩], commonComponentByLot := some [(7,4)]}}
#guard match form x with
  | .ok (.fixedSeniorAddition _ c) => c.afterTransfer.preferred == 80 &&
    c.common.any (fun bs => bs.any fun b =>
      b.closingBasis == 26 && b.addedPeriods == some [⟨7,4,20250801⟩])
  | _ => false
"""
    yield ("Formation", "postFixedSenior f.stockClass h.shares f.priorBlocks senior exchange",
           "postFixedSenior f.stockClass h.shares f.priorBlocks senior {exchange with aggregateStockBasis := "
           "min exchange.aggregateStockBasis (senior.netLiquidationAfter.toNat - senior.priorityPerShare*(senior.priorBlocks.map (·.shares)).sum)}",
           senior_probe)
    yield ("Formation", "allocate value old.shares commonShares",
           "allocate q.aggregateStockBasis old.shares commonShares", senior_probe)
    redemption_probe = """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def facts : InKindRedemption := {
  contributor := 0, departing := 1, acquirer := 10, sourceIssuer := 20, sourceIssue := 2,
  contributedLot := 7, redeemedBlock := 32, stockClass := 0, redeemedShares := 1, redeemedBasis := 50,
  redemptionDate := 20251231, propertyValueAtRedemption := 120, character := .unresolved,
  attributedSharesAfter := 0, qualifies355 := false, personalPurchaseObligation := false, equalizingCash := 0}
def tx : Exchange := {
  date := 20250630,
  parties := [{
    id := 0, stockValue := 120, issuedClasses := [⟨0,1,120⟩],
    lots := [⟨7,.security 20 2,120,20,true,20200101⟩]}],
  holdings := [⟨0,0,5,1⟩,⟨1,0,1,1⟩], inKindRedemption := some facts}
#guard match form tx with
  | .ok (.inKindRedemption .unresolved (some a) (some b) ..) =>
    a.contributorRecognized == some 100 && a.corporateGain == some 0 &&
    b.contributorRecognized == some 0 && b.corporateGain == some 100
  | _ => false
"""
    yield ("Formation", "direct.afterSeparateIssue basis stockBasis acquired",
           "direct.afterSeparateIssue l.value stockBasis acquired", redemption_probe)
    yield ("Formation", "let keepDirect := r.character == .unresolved && directReview.isNone",
           "let keepDirect := r.character == .shareholderExchange && directReview.isNone", redemption_probe)
    yield ("IssuerSecurity", "s.principal == .outstanding && s.purchasedArrears > 0",
           "s.principal == .outstanding && s.purchasedArrears > s.openingBasis",
           """import LegalProofs.USTax.Corporate.IssuerSecurity
open Legal.USTax.Corporate
def bond : DatedIssuerSecurity := {
  instrument := 7, issuer := 9, purchasedOn := 20250101, holdingPeriodStart := 20250102
  openingBasis := 100, principal := .outstanding, accruals := [⟨20250101,40⟩,⟨20250601,60⟩]}
#guard bond.unresolvedPurchasedClaim && ({bond with openingBasis := 30}).unresolvedPurchasedClaim
""")
    yield ("IssuerSecurity", "if recap then BondTreatment.section354", "if recap && qualifies351 then BondTreatment.section354",
           """import LegalProofs.USTax.Corporate.IssuerSecurity
open Legal.USTax.Corporate
def bond : DatedIssuerSecurity := {
  instrument := 7, issuer := 9, purchasedOn := 20250101, holdingPeriodStart := 20250102
  openingBasis := 40, principal := .surrendered 80 100 true, accruals := []}
#guard (bond.post false (some 0)).recognizedOnProperty == some 0
""")
    yield ("Formation", "p.nonqualifiedPreferred + p.closingServiceIncome + p.nonsecurityClaim", "p.nonqualifiedPreferred + p.services + p.nonsecurityClaim",
           """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def award : ServiceAward83 := ⟨83,60,true,some (.vest 20260630 90),0,4⟩
def x : Exchange := {
  date := 20250630
  parties := [{
    id := 0, lots := [⟨0,.operating 0,100,40,true,20200101⟩],
    stockValue := 100, services := 60, restrictedServiceAwards := some [{award with validElection := false}]}]
  holdings := [⟨0,0,79,1⟩,⟨1,0,21,1⟩]}
#guard match form x with
  | .ok (.taxable _ [p]) => p.stockCost == 100
  | _ => false
""")
    yield ("Investment", "5 * votes group < 4 * votes table",
          "5 * votes group ≤ 4 * votes table", """import LegalProofs.USTax.Corporate.Investment
open Legal.USTax.Corporate
#guard controls [0] [⟨0,0,80,1⟩,⟨1,0,20,1⟩]
""")
    yield ("Formation", "let cash := if redeemedLot == some l.id then 0 else t.cash",
          "let cash : Nat := 0", """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def x : Exchange := {
  date := 20250630,
  parties := [{id := 0, lots := [⟨0,.operating 0,100,40,true,20200101⟩], stockValue := 80, cash := 20}],
  holdings := [⟨0,0,80,1⟩]}
#guard (match form x with
  | .ok (.qualified [p]) => p.lots.map (·.recognized)
  | _ => []) == [20]
""")
    yield ("Formation", "else if proceeds < lossBasis then (proceeds : Int) - lossBasis else 0",
          "else (proceeds : Int) - gainBasis", """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
#guard founderStockRealization 3000 4500 3000 == 0
""")
    yield ("Formation", "cash := seller.cash-price, otherBoot", "cash := seller.cash, otherBoot",
          """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def stake (n : Nat) : Control304 := ⟨⟨n,100⟩,⟨n,100⟩⟩
def twoContracts : Exchange := {
  date := 20250630
  parties := [{id := 1, lots := [⟨0,.security 8 0,50,10,true,20200101⟩,
                                 ⟨1,.operating 9,100,40,true,20200101⟩], stockValue := 80, cash := 70}]
  holdings := [⟨1,0,80,1⟩,⟨2,0,20,1⟩]
  relatedAcquisition := some {
    owner := 1, lot := 0, issuer := 8, acquirer := 9
    issuerInAcquirer := stake 0, sellersInIssuer := stake 60, sellersInAcquirer := stake 80,
    debts := [], separateCashPrice := some 50}}
#guard (match form twoContracts with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.qualified [q])) =>
    r.priority.redemptionProperty == 50 && q.lots.map (·.recognized) == [20]
  | _ => false)
""")
    yield ("Formation", "let contributor := if principal then u.underwriter else u.purchaser",
          "let contributor := u.purchaser", """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def issue : Exchange := {
  date := 20250630
  parties := [{id := 0, lots := [⟨0,.operating 0,78,40,true,20200101⟩], stockValue := 78}]
  holdings := [⟨0,0,78,1⟩,⟨9,0,22,1⟩]
  cashUnderwritings := [⟨1,9,1,30,0,22,false,false,some ⟨22,20250801,0,none,none⟩⟩]}
#guard (match form issue with
  | .ok (.principalUnderwriting (.qualified [_,b]) [r]) => b.owner == 9 && r.realized == some 8
  | _ => false)
""")
    yield ("Formation", "let cut ← allocate excessBasis (r.corporateBasis - l.value) losses",
          "let cut ← allocate excessBasis (if l.value == 0 then 0 else r.corporateBasis - l.value) losses",
          """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def exchange : Exchange := {
  date := 20250630, parties := [{
    id := 0, stockValue := 100,
    lots := [⟨0,.operating 0,100,80,true,20200101⟩,⟨1,.operating 1,0,50,true,20200101⟩],
    zeroValueFacts := some [⟨1,.conveyed,none⟩]}], holdings := [⟨0,0,100,1⟩]}
#guard match form exchange with
  | .ok (.qualified [s]) => s.lots.map (·.corporateBasis) == [80,20]
  | _ => false
""")
    yield ("Formation", "if n == 0 || c.title11Discharge then some 0",
          "if n == 0 then some 0", """import LegalProofs.USTax.Corporate.Formation
open Legal.USTax.Corporate
def debtor : Transferor := {id := 1, stockValue := 100, lots := []}
def pay : CourtPayment := {
  debtor := 1, creditor := 2, claimId := 4, stockClass := 0, shares := 20,
  assets := [⟨0,20,8⟩], claim := some ⟨50,35,false,true,none,none⟩}
#guard (courtPost debtor pay (some false)).taxableDischarge == some 0
""")
    yield ("Investment", "2*s.votes.owned ≥ s.votes.total",
          "2*s.votes.owned > s.votes.total", """import LegalProofs.USTax.Corporate.Investment
open Legal.USTax.Corporate
def f : InvestmentFacts := {subsidiaryStructure := some {
  root := 1, companies := [⟨2,[⟨.operating 0,100⟩]⟩],
  stakes := [⟨1,2,⟨50,100⟩,⟨40,100⟩,⟨40,100⟩⟩]}}
def positions : List Position := [⟨0,.security 2 0,82⟩,⟨1,.operating 1,18⟩]
#guard (assessInvestmentCompany positions positions f).toOption == some false
""")
    yield ("Formation", "if redeemedLot == some l.id then 0 else t.cash",
          "t.cash", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match form FormationTests.ratableCash304 with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.qualified [s])) =>
    r.acquiringDividend == some 10 && s.lots.map (·.recognized) == [0,5]
  | _ => false
""")

    yield ("RelatedAcquisition", "(min nondividend basis, nondividend - basis)",
          "(nondividend, 0)", """import LegalProofs.USTax.Corporate.RelatedAcquisition
open Legal.USTax.Corporate
#guard recover301 5 0 == (0,5) && recover301 5 10 == (5,0)
""")

    yield ("FounderDebt", "(aip,0,aip-price,ex)", "(aip,aip-price,0,ex)", """import LegalProofs.USTax.Corporate.FounderDebt
open Legal.USTax.Corporate
def note : FounderNote := {
  claimId := 12, retirement := .recourse 3100 (some 200), shareValue := 2500, interestPaid := 0, priorInterestIncome := 0}
#guard match assessFounderNote note with
  | .ok r => r.propertyProceeds == 2500 && r.taxableCancellation == some 400
  | _ => false
""")

    yield ("AssumedExpense", "s.tradeOrBusiness && x.expresslyAssumed && x.businessExpense",
          "s.tradeOrBusiness && x.businessExpense", """import LegalProofs.USTax.Corporate.AssumedExpense
open Legal.USTax.Corporate
def expense : AssumedExpense := {
  id := 0, price := 20, expense := 20, previouslyDeducted := 0, sellerPrice := .closing,
  sellerMethod := .accrual (.dated 20250101) .afterReport, buyerMethod := .cashPayment,
  payment := .afterReport, expresslyAssumed := false, businessExpense := true}
#guard match postAssumedExpense ⟨20251231,true,false,.relativeValues,[expense]⟩ 20250630 expense with
  | .ok r => r.closing.sellerDeduction == ⟨0,0⟩
  | _ => false
""")

    yield ("Installment", "(price - min qualifying adjusted, qualifying - adjusted)",
          "(price - qualifying, 0)", """import LegalProofs.USTax.Corporate.Installment
open Legal.USTax.Corporate
def parcel : FinancedLot := ⟨0,3000,6000,0,600,0,.eligible,[],none⟩
#guard match taxableInstallment parcel 20250630 9000 4400 with
  | .ok r => r.closingGain == 1000 && r.contractPrice == 4000
  | _ => false
""")

    yield ("Formation", "then components-excessBasis else components",
          "then min components t.stockValue else components", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.importedExchange with
  | .ok (.qualified [a,_]) => a.aggregateStockBasis == 70
  | _ => false
""")

    yield ("Formation", "pure (issued.filterMap (·.recognized311)).sum",
          "pure ((issued.map DistributedAssetPosting.corporateRealized).sum.toNat)", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation (FormationTests.caseOf [FormationTests.twoBootAssets]) with
  | .ok (.qualified [s]) => s.corporateBootGain == some 8
  | _ => false
""")

    yield ("Formation", "t.lots.map (fun l => (⟨l.id,l.basis⟩ : MergerAssetBasis))",
          "t.lots.map (fun l => (⟨l.id,min l.value l.basis⟩ : MergerAssetBasis))", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.mergerWithContributor with
  | .ok (.directReorganization r _) => r.acquiredAssets == [⟨1,250⟩]
  | _ => false
""")

    yield ("AssetMerger", 'else if f.targetGroupAfter.controls then some "D"',
          'else if f.targetGroupAfter.controls then some "C"', """import LegalProofs.USTax.Corporate.AssetMerger
open Legal.USTax.Corporate
def facts : AcquisitiveTransfer := ⟨some true,some true,⟨⟨49,100⟩,⟨50,100⟩⟩,true⟩
#guard acquisitiveType facts 80 20 100 == some "D"
""")

    yield ("ContingentSale", "postEarnoutFlows e saleYear basis (value-right-e.qualifyingDebt)",
          "postEarnoutFlows e saleYear (basis+1) (value-right-e.qualifyingDebt)", """import LegalProofs.USTax.Corporate.ContingentSale
open Legal.USTax.Corporate
def farm : Earnout := {
  lot := 0, rightValue := some 6000, qualifyingDebt := 0, sellingCosts := 0, recapture := 0,
  terms := .fixedTerm 2025 [1,1,1,1,1], ended := false,
  years := [⟨2025,900,0,none⟩,⟨2026,1500,0,none⟩]}
#guard (postEarnout farm 2025 6000 5000).toOption.map (fun p => p.years.map (·.gain)) == some [0,400]
""")

    yield ("RelatedAcquisition", "reacquired == some true ||",
          "false ||", """import LegalProofs.USTax.Corporate.RelatedAcquisition
open Legal.USTax.Corporate
def waiver : FamilyWaiver302 := ⟨true,true,true,some true,false,false,false,none⟩
#guard waiver.qualifies == some false
""")

    yield ("Formation", 'installmentTimeline n x.date n.principal 0 0 0 0 "redemptionDistribution301"',
          'installmentTimeline n x.date n.principal n.principal 0 0 0 "redemptionDistribution301"',
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.noteRedemption with
  | .ok (.relatedRedemption r) => r.redemptionNote.any (fun n => n.issueNoteBasis == 30000)
  | _ => false
""")

    yield ("Formation", "let delivered := pay.creditorBoot issued", "let delivered := pay.cashPaid",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.courtWithProperty with
  | .ok (.courtPlan (some true) [c] _) => c.creditorRecognized == some 10 && c.creditorStockBasis == some 100
  | _ => false
""")

    yield ("ContingentSale", "value - qualifying - face - contingent + collected",
          "value - qualifying - face + collected", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.conditionalEquipment with
  | .ok (.taxable _ [p]) => p.assetResults == [(0,24,80)]
  | _ => false
""")

    yield ("Formation", "formProportionate companion positions (fixed ++ possible)",
          "formProportionate companion positions fixed", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation (FormationTests.zeroFounderControl 79) with
  | .ok (.pendingZeroOwners [1] _ (.taxable _ [_]) (some (.qualified [_]))) => true
  | _ => false
""")

    yield ("Formation", "else pure (seller.cash + (seller.otherBoot - rightsValue seller))",
          "else pure (seller.cash + seller.otherBoot)", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation (FormationTests.rightsForStock 10 20) with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) _) => r.priority.redemptionProperty == 10
  | _ => false
""")

    yield ("Reporting", "100*votes ≥ pct*totalVotes", "100*votes > pct*totalVotes",
          """import LegalProofs.USTax.Corporate.Reporting
open Legal.USTax.Corporate
#guard reportThreshold 5 5 100 1 100
""")

    yield ("Formation", "let common ← allocate (cash + t.otherBoot + t.nonqualifiedPreferred - financing) l.value totalValue",
           "let common ← if redeemedLot == some l.id then pure 0 else allocate (cash + t.otherBoot + t.nonqualifiedPreferred - financing) l.value totalValue",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.individualRightsDividend with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) (.qualified [p])) =>
      r.acquiringDividend == some 10 && p.lots.map (·.recognized) == [20]
  | _ => false
""")

    yield ("Formation", "(fun rows => (rows.map (·.recovered)).sum)\n  let recovered := if parentSchedule",
          "(fun _ => min maximumExcess lot.basis)\n  let recovered := if parentSchedule",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.subsidiaryRecovery with
  | .ok (.relatedRedemption p) => p.returnedBasis == some 8000 && p.gainAboveBasis == some 27000
  | _ => false
""")

    yield ("RelatedAcquisition", "r.jointlyAndSeverallyLiable == some false",
          "false", """import LegalProofs.USTax.Corporate.RelatedAcquisition
open Legal.USTax.Corporate
#guard (RelatedWaiver302.mk 17 true true (some false) (some false) false false none).qualifies == some false
""")

    yield ("RelatedAcquisition", "exact (lo-basis.upper) (hi-basis.lower)", "some 0",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.corporateExtraordinary with
  | .ok (.relatedRedemption r) => r.corporateDividendBlocks.any (fun rs => rs.any (fun b => b.extraordinaryGain == some 15000))
  | _ => false
""")

    yield ("Formation", "r.earliestExercise < issueDate + 200000", "r.earliestExercise ≤ issueDate + 200000",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard FormationTests.blocks (FormationTests.datedPreferred 20450630) == some [(0,40,40)]
""")

    yield ("Formation", "(!p.lots.isEmpty && (p.stockValue > 0 || p.nonqualifiedPreferred > 0))",
          "(!p.lots.isEmpty && p.stockValue > 0)", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation (FormationTests.preferredOnlySecond 4) with
  | .ok (.mixed [a] [_]) => a.aggregateStockBasis == 30
  | _ => false
""")

    yield ("FormationReporting", "aggregate := aggregate.add q.aggregate", "aggregate := q.aggregate",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard FormationTests.historicalStatement.any (fun s => s.grandfatheredProperty == some ⟨190,160⟩)
""")

    yield ("FormationReporting", "let table := before ++ d.issued", "let table := before",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard (FormationTests.deemedFiling 19).any (fun r => r.transferorStatements.length == 1)
""")

    yield ("Installment", '(l.recapture+currentLiabilityGain) "proposed351_1984"',
          'currentLiabilityGain "proposed351_1984"',
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.smithNote with
  | .ok (.qualified [s]) => s.installment.any (fun p => p.closingGain == 4000)
  | _ => false
""")

    yield ("FormationReporting", "⟨r.priority.redemptionProperty,basis⟩", "⟨r.priority.redemptionProperty,0⟩",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard FormationTests.blockSaleFiling.any (fun p => p.other == ⟨40,6⟩)
""")

    yield ("FormationReporting", "⟨payment.debtor,a.lot,⟨a.value,a.basis⟩⟩", "⟨payment.creditor,a.lot,⟨a.value,a.basis⟩⟩",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard (splitStatement (courtExchange 24 10) ordinaryRecords).any (fun p => p.other == ⟨96,45⟩)
""")

    yield ("Formation", "groupControls id && !cashOwners.contains id &&", "groupControls id &&",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation (FormationTests.equipmentSeller 80) with
  | .ok (.mixed [q] [s]) => q.owner == 0 && s.owner == 1 && s.cashSaleLosses.any (·.deductibleLoss.isNone)
  | _ => false
""")

    yield ("Formation", "(i.similarToPrior && separationOnly i.events)", "(separationOnly i.events)",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard blocks (replacementPreferred false) == some [(20,40,60)]
""")

    yield ("Formation", "lots, purchaseNote := retainedNote,",
          "lots, purchaseNote := p.purchaseNote,",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation (FormationTests.courtRetainedNote 21) with
  | .ok (.courtPlan _ _ (.taxable _ [r])) => r.installment.map (·.lot) == [3]
  | _ => false
""")

    for old, new in [
        ("let delivered := pay.creditorBoot issued", "let delivered := pay.creditorBoot issued + pay.warrantValue"),
        ("let cuts := if possibleG then allCuts else stockCuts", "let cuts := allCuts"),
    ]:
        yield ("Formation", old, new,
              """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.courtWarrantOutcome
""")

    yield ("Formation", "let issuerBoot := rightsValue seller + seller.nonqualifiedPreferred",
          "let issuerBoot := rightsValue seller",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation (FormationTests.relatedPreferredPrice 10) with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption r) _) => r.priority.redemptionProperty == 10
  | _ => false
""")

    yield ("Formation", "let known := fixed ++ contributingOwners rest", "let known := fixed ++ rest.map (·.id)",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.zeroWithCashSeller with
  | .ok (.pendingZeroOwners _ _ _ (some (.mixed _ _))) => true
  | _ => false
""")

    yield ("Formation", "(p.purchaseNote.isSome && !(domesticNote || inboundNote))", "p.purchaseNote.isSome",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.domesticAndInboundNote with
  | .ok (.qualified [d,f]) => d.installment.length == 1 && f.lots.map (·.corporateBasis) == [25]
  | _ => false
""")

    yield ("Formation", "c.importationAmounts.resetBasis r.corporateBasis",
          "c.importationAmounts.marketValue", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation (FormationTests.exemptParcel true) with
  | .ok (.qualified [q]) => q.lots.map (·.corporateBasis) == [160] && q.aggregateStockBasis == 190
  | _ => false
""")

    yield ("Formation", "  undoFounderTransfers x transfers\n", "  return x.holdings\n",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match founderIssueHoldings (FormationTests.fatherAndSon .compensation) with
  | .ok hs => (hs.find? (·.owner == 0)).map Holding.shares == some 80
  | _ => false
""")

    yield ("Formation", "| .mixed qs taxable => (qs,taxable)", "| .mixed _ _ => ([],[])",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.mixedRatable304 with
  | .ok (.stockPurchaseWithFormation (.relatedRedemption p) (.mixed [q] [t])) =>
    p.acquiringDividend == some 10 && q.aggregateStockBasis == 90 && t.assetResults == [(2,6,10)]
  | _ => false
""")

    yield ("Formation", "b.basis+increase,periods", "increase,periods",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.soleOwnerProperty with
  | .ok (.soleOwnerAddition _ (some [b])) => b.finalBasis == 31
  | _ => false
""")

    yield ("Formation", "if s.relatedSales == some true then grouped else individual",
          "if s.relatedSales == some true then individual else grouped",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.pairedStockSale with
  | .ok (.stockSaleSeries [(_, .redemption a), (_, .redemption b)]) =>
    a.acquiringDividend == some 3000 && b.sellerRealizedGain == some 12000
  | _ => false
""")

    yield ("Formation", "allocate firstPool price total", "pure (min firstPool price)",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.pairedDividends304 with
  | .ok (.stockSaleSeries [(_, .redemption a), (_, .redemption b)]) =>
    a.acquiringDividend == some 200 && b.acquiringDividend == some 800
  | _ => false
""")

    yield ("Formation", "p.totalPrice + p.warrantValue + p.collateralValue", "p.totalPrice + p.warrantValue",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.creditorAndEquityG with
  | .ok (.courtPlan (some true) [c] (.directReorganization m none)) =>
    c.creditorRecognized == some 18 && c.grossDischarge == some 10 && m.reorganizationType == "G"
  | _ => false
""")

    yield ("Formation", "transferred.map fun (_,dst,cls,n) => (dst,cls,n)",
          "transferred.map fun (src,_,cls,n) => (src,cls,n)",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard (courtOpeningHoldings FormationTests.cashSalesBeforeCourt).toOption == some FormationTests.pairedStockSale.holdings
""")

    yield ("Formation", "let basis := (pieces.map Prod.snd).sum",
          "let basis := (pieces.head?.map Prod.snd).getD 0",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.courtSuccessorYear with
  | .ok (.courtAttributeReductions _ [y] []) => y.successorBases == [⟨0,9,40,-4,0,36,some 26⟩]
  | _ => false
""")

    yield ("CourtAttributes", "then 3 else 1", "then 1 else 1",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
#guard match assessFormation FormationTests.title11CreditYear with
  | .ok (.courtAttributeReductions _ [y] []) => y.remainingForBasisAndLaterAttributes == 4
  | _ => false
""")

    yield ("CourtAttributes",
          "courtOrdinaryBasisLimit r.adjustedBasisAndMoneyAfterDischarge elected r.liabilitiesAfterDischarge",
          "courtOrdinaryBasisLimit r.adjustedBasisAndMoneyAfterDischarge 0 r.liabilitiesAfterDischarge",
          """import LegalProofs.USTax.Corporate.CourtAttributes
open Legal.USTax.Corporate
def register : CourtBasisRegister := {
  adjustedBasisAndMoneyAfterDischarge := 100, liabilitiesAfterDischarge := 70,
  property := [⟨1,.otherBusinessOrInvestment,90,none⟩], passiveLoss := 0, passiveCredit := 0, foreignCredits := []}
def year : CourtTaxYear := {
  debtor := 1, attributes := [], electedBasisFirst := 10, eligibleDepreciableBasis := 100,
  additionalDischarges := [], ordinaryBasisRegister := some register}
#guard match year.post 2025 [(2,100)] with
  | .ok r => r.laterAttributes.any (fun a => a.basisReduction == 20 && a.permanentlyExcludedExcess == 70)
  | _ => false
""")

    yield ("Formation", "(.stockAndBoot lotBoot) gain hypotheticalGain",
          "(.stockAndBoot lotBoot) gain gain", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard returnAmounts 90 10 == some (50,10,60,10)
""")

    yield ("IntangibleReturn",
          "domesticIPBasis prior.formerBasis foreignBasis usGain actualGain else value",
          "domesticIPBasis foreignBasis foreignBasis usGain actualGain else value",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard returnAmounts 10 90 == some (10,50,60,50)
""")

    yield ("BranchLoss", "let separate := residualAmount lotGain overlap",
          "let separate := lotGain", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard branchAmounts 15 == some (45,20,50)
""")
    yield ("BranchLoss",
          "let legacy := if ceiling == 0 then some 0 else b.legacyRecapture",
          "let legacy := some 0",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard branchAmounts 15 == some (45,20,50)
""")

    yield ("Formation", "sellerBasisAddedToAcquirerStock := if noDirectShares then some 0",
          "sellerBasisAddedToAcquirerStock := if noDirectShares then shareholderBasis",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard (posting304 (coylePurchase 19800)).bind (·.sellerBasisAddedToAcquirerStock) == some 0
""")
    yield ("Formation", "return ⟨basis-maximumRecovery,basis-recoveredFromDeemedLower⟩",
           "return ⟨basis-maximumRecovery,basis⟩",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard (posting304 (coyleDirectPartial (some 0))).bind (·.sellerBasisAddedToAcquirerStock) == some 2100
""")
    yield ("Formation", "if knownIndividual then basis else basis-priority.redemptionProperty",
           "basis",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard (posting304 (coyleDirectDividend none)).any (fun r =>
  r.sellerBasisAddedToAcquirerStock.isNone && r.directDeemedBasisBounds.any (· == ⟨0,9900⟩))
""")
    yield ("Investment", "if a.exposure == .money then continue",
          "if a.exposure == .money then total := total + a.value; continue", """import LegalProofs.USTax.Corporate.Investment
open Legal.USTax.Corporate
def assets : List Position := [⟨0,.money,100⟩,⟨1,.security 7 0,81⟩,⟨2,.operating 3,19⟩]
def market : HistoricalSecurity := {exposure := .security 7 0, nonconvertibleDebt := false, marketableStockOrSecurity := true, heldForInvestment := true}
#guard (investmentAssetTest assets {historicalSecurities := some [market]} true).toOption == some (some true)
""")
    yield ("Formation",
          "part other otherStock (p.cash-cash)", "part other otherStock cash",
          """import LegalProofs.USTax.Corporate.ExactFormation
open Legal.USTax.Corporate
-- Assigning the wrong cash to the taxable arm must be observable in the
-- qualified arm in the reverse (historical taxable, contemporary qualified) case.
def debtLot : Exposure := .instrument .debt 7 0 .ordinaryCustomerSale
def x : Exchange := {
  date := 20250630, holdings := [⟨0,0,1,1⟩]
  parties := [{
    id := 0,stockValue := 194,cash := 6,investmentContractLots := some [0],
    investmentContract := some ⟨19970608,true,true,true,true⟩, investmentContractPrice := some {cash := some 2},
    lots := [⟨0,.security 6 0,81,60,true,20200101⟩,⟨1,.operating 3,19,10,true,20200101⟩,
      ⟨2,debtLot,100,90,true,20200101⟩]}]
  investment := {laterDiversification := true,historicalSecurities := some [
    ⟨.security 6 0,false,true,true,none⟩,⟨debtLot,true,false,false,none⟩]}}
#guard match assessExact x with
  | .ok exact => match exact.result with
    | .mixed [q] _ => q.aggregateStockBasis == 100 * exact.denominator
    | _ => false
  | _ => false
""")
    yield ("CourtAttributes", "c.budget.minimum,c.real,c.real+c.personal,c.budget.maximum",
          "c.budget.minimum,c.real+c.personal,c.budget.maximum", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard courtInteriorMaximum == some (275*91)
""")

    yield ("Formation", "let groupLinks := s.controlLinks a.owner ids",
          "let groupLinks := s.controlLinks a.owner [a.owner]", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard indirectSeriesRoutes == [.brotherSister,.brotherSister]
""")

    yield ("CourtAttributes", "b.securedClaim == some id || liens.contains (b.lot,id)",
          "b.securedClaim == some id", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard commonBuildingRemaining == some 10
""")

    yield ("FormationReporting", "closingParticipants304 c.sellers rows",
          "rows", """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard separateClosingPrices == some [5000,20000]
""")

    yield ("Formation",
          "if stockDebt > ipReturnDebtLimit otherBasis lot.basis prior.formerBasis",
          "if stockDebt > otherBasis + lot.basis",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard machineDebtBoundary
""")

    yield ("Formation", "h.unitsPerDollar - h.earlierPresentGifts", "h.unitsPerDollar",
          """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate.FormationTests
#guard fatherGiftAboveExclusion 17000 == some ⟨4000,4000⟩
""")

    yield ("Formation", "settleYear (s.salesInYear y.year) y", "settleYear s.sales y",
           """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.datedSaleDividends == some [(1000,0),(0,2000)]
""")

    yield ("Formation", "| some v => pure v\n        | none => allocate equity l.value value",
           "| some _ => allocate equity l.value value\n        | none => allocate equity l.value value",
           """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.soleOwnerTracedDebt == some [55,25]
""")

    yield ("Formation", "lots := kept, cash := p.cash-cash, otherBoot := p.otherBoot-saleBoot, debt := p.debt-debt,",
           "lots := kept, cash := p.cash, otherBoot := p.otherBoot-saleBoot, debt := p.debt-debt,",
           """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.separateParcelResults 80 20 == some [(1,70,100),(0,0,40)]
""")

    yield ("Formation", "lots := kept, cash := p.cash-cash, otherBoot := p.otherBoot-saleBoot, debt := p.debt-debt,",
           "lots := kept, cash := p.cash-cash, otherBoot := p.otherBoot, debt := p.debt-debt,",
           """import LegalProofs.USTax.Corporate.FormationTests
open Legal.USTax.Corporate
def withSaleNote : Exchange :=
  let x := FormationTests.separatelyBoughtParcel 80 100
  let note : FinancedLot := ⟨1,20,0,0,0,0,.eligible,[⟨20270630,20,0⟩],none⟩
  {x with parties := x.parties.map fun p => {p with
    cash := 80, otherBoot := 20,
    purchaseNote := some ⟨20270630,true,[FinancedLot.unfinanced 0,note],none⟩}}
#guard match assessFormation withSaleNote with
  | .ok (.operatingAssetPurchase [sale] (.qualified [formed])) =>
    sale.installment.map (·.lot) == [1] && formed.installment.isEmpty &&
      formed.exchangeGain.any (·.total == 0)
  | _ => false
""")

    yield ("Formation", "let boot := (coveredBoot.map (·.value)).sum + coveredRights.value",
           "let boot := (coveredBoot.map (·.value)).sum",
           """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.contractWarrantResult 1 == some (1,21,1,0,19)
""")

    yield ("Formation", "let purchased := (s.parcelsAtIssue parcels).map", "let purchased := parcels.map",
           """import LegalProofs.USTax.Corporate.FormationTests
#guard Legal.USTax.Corporate.FormationTests.interleavedEquipmentGain true == some 0
""")


def validate_mutation_sites(root):
    cases = list(mutation_cases())
    for name, old, _, _ in cases:
        mutation_source(root, name, old)
    return cases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", help="the lean executable from the project toolchain")
    parser.add_argument("--jobs",type=int,default=1,help="number of independent Lean mutation workspaces to run concurrently")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    root = Path(__file__).resolve().parents[3]
    cases = validate_mutation_sites(root)

    def run_case(case):
        try:
            return check(args.lean, root, *case)
        except (RuntimeError, ValueError) as exc:
            name, old, new, _ = case
            raise RuntimeError(f"{name}: replacing {old!r} with {new!r} failed the mutation check") from exc

    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for result in workers.map(run_case,cases):
            print(result)
