"""Replay public V1 fixtures with reordered registers and different filing facts."""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
from pathlib import Path
import subprocess


# Only records identified by owner, lot, class or contract may be sorted.
# Chronological schedules and linked transfer or payment sequences stay ordered.
UNORDERED = {
    "postings", "qualifiedPostings", "taxablePostings", "pendingPostings",
    "cashSales", "qualifiedIssuance", "taxableIssuance", "formationPostings", "preRedemptionPostings", "acquiredAssets", "shareholders", "assetResults", "assetLossReviews", "lots", "preInstallmentRealized", "holdings", "countedOwners",
    "fixedOwners", "possibleOwners", "propertyLots", "bootPropertyLots", "noteFinancedLots", "contingentRightLots", "ordinaryOwners",
    "internationalLots", "priorBlocksAfter", "addedPeriods",
    "claimRecordRequests", "issuedPropertyClasses", "stockClasses", "zeroValueClasses", "unpricedShareAllotments", "classes", "purchases", "barters", "claims", "securities", "bonds", "relatedContingentClosings", "relatedContingentCashComponents", "relatedSaleYearCash",
    "targetHolders", "blockPostings", "priorEligibleBlocks", "priorBlockPostings", "separateDistributions", "section332Members",
}
MONEY = {
    "recognized", "realized", "aggregateStockBasis", "corporateBasis", "basis", "section351b", "section357c", "total", "section357bDeemedMoney",
    "recognizedGain", "buyerBasis", "marketDiscountOrdinary", "corporateBootRealized", "corporateBootGain", "bootPropertyBasis", "stockCost", "targetExchangeGain", "targetDistributionGain", "acquirerOwnShareGain", "replacementBasis",
    "remainingBasisLower", "remainingBasisUpper", "shareholderBasis", "acquirerRealized", "surrenderedBasis", "recognized356",
    "dividend", "boot", "creditorRecognized", "grossDischarge", "creditorRealized",
    "issuerGrossCancellation", "recognizedOnProperty", "realizedOnProperty",
    "issuerTaxableCancellation", "currentInterest", "currentInterestIncome",
    "excludedInterestStock", "purchasedArrears", "interestStockValue", "propertyStockValue", "cash",
    "otherBoot", "nonqualifiedPreferred", "debt", "deductibleDebt", "serviceStockValue",
    "excludedIssuerClaimStockValue", "excludedInterestStockValue", "issuerSecurityPropertyStockValue",
    "equalizingCash", "liabilityAssumed", "stockValue", "amount", "lowerRightValue",
    "totalAssetValue", "upperRightValue", "propertyStockBasis", "remainingBondBasis", "value", "principalStock",
    "recognizedLower", "recognizedUpper", "stockBasisLower", "stockBasisUpper",
    "requiredSum", "minimumBasisPerClass", "maximumBasisPerClass",
    "unincludedAccrued", "ordinaryInterestRecognized", "deferredToStock", "rightFMV", "sellerPropertyBasis",
    "sellerRightBasis", "sellingCosts", "ordinaryGain1239", "knownClosingCashGain1239", "closingCashGainLower", "closingCashGainUpper", "buyerPropertyBasis",
    "closingCash", "postClosingPrincipal", "sellerBasisWithCosts", "saleYearPrincipalGainLower", "saleYearPrincipalGainUpper",
    "principal", "cumulativePrincipal", "principalGainLower", "principalGainUpper",
    "cumulativePrincipalGainLower", "cumulativePrincipalGainUpper", "stockFMV", "claimAdjustedBasis", "remainingBondAdjustedBasis", "realizedGain",
    "newStockBasis", "residualGain", "unrecognizedMarketDiscount", "deferredMarketDiscountToStock",
    "additionalGain367a", "inventoryOrdinaryGain", "contingentGraGain",
    "gainRecognized", "acquirerStockBasisIncrease", "transferredStockBasisIncrease",
    "disposedMarketValue", "transferredBlockMarketValue", "remainingAgreementGain",
    "section1248Dividend", "otherRecognizedGain",
    "outstandingPlusRecognized", "recognizedGainLower", "recognizedGainUpper",
    "basisIncreaseLower", "basisIncreaseUpper",
    "stockBasisIncrease", "aggregateStockBasisIncrease", "basisIncrease", "finalBasis", "addedEquityValue",
    "openingBasis", "basisRecovered", "remainingUnincludedDiscount", "totalRecognized", "otherRecognizedGain", "stockBasis",
    "actualStockBasis", "deemedStockValue", "deemedStockBasis", "replacementSecurityBasis",
    "bootValue", "acquirerStockValue", "acquiredTargetBasis", "acquirerCarryoverBasis",
    "issuerGain", "totalBoot", "qualifyingSecurityValue", "excessPrincipalBoot", "aggregateReplacementBasis", "aggregateBootBasis", "qualifyingValue", "bootBasis", "exchangeGain", "assumedLiabilities", "parentStockValue", "acquirerWarrants", "warrantValue", "warrantBasis", "priorBasis", "addedDeemedBasis", "deemedTransferredValue", "deemedTransferredBasis", "recapitalizedToReceivedStockBasis", "finalReceivedStockBasis", "finalReplacementSecurityBasis", "totalFinalStockBasis", "parentBasisAfter", "parentBasisInAcquirerAfter", "parentBasisInSubsidiaryAfter", "deferredIntercompanyGain", "targetDeductibleDebtDeduction", "otherPropertyDistributed", "otherPropertyBasis", "totalSeparateDistribution", "accruedInterestIncome", "accruedInterestBasis", "nonqualifiedPreferredNonrecognition", "initialWarrantBasis", "finalWarrantBasis",
}
MONEY_RATIOS = {"withoutPartialInvestmentValue", "interimPartialInvestmentValue"}
# The typed projection is the fallback when a filing changes monetary units.
FIELDS = UNORDERED | MONEY | MONEY_RATIOS | {
    "status", "owner", "lot", "year", "code", "kind", "route", "authority", "typeG", "character",
    "directSection351Exchange", "qualifies1031", "stockClass", "shares", "votesPerShare",
    "controlBounds", "passesWithoutPossible", "passesWithPossible", "section351c2", "passes", "section357bApplies", "issuerSecurity", "treatment", "debtor",
    "creditor", "departing", "instrument", "recipient", "target", "survivor", "mergedSubsidiary", "parent", "finding", "holder", "bond", "obligation",
    "claimStock", "earnedInterestStock", "claimAcquiredOn", "claimHoldingPeriodStart",
    "companion", "companions", "ifNoneQualify", "ifAllEligibleQualify", "remainingExchange",
    "ifHolderCounts", "ifHolderDoesNotCount", "ifControlPasses", "ifControlFails", "baseControl", "ifNoDomesticPropertyExchange",
    "ifDomesticPropertyExchange", "ifNoPartialLookThrough", "ifInterimLookThrough", "entity", "atLower", "atUpper", "separateFormation",
    "shareholderExchange", "foreignTransfer", "creditorPayments", "section351Trace", "control",
    "initialDeemedStockBasis",
    "determinedCompanion", "ifSeparateCashSaleAssetsExcluded", "ifSeparateCashSaleAssetsIncluded",
    "withTarget", "withoutTarget", "formation", "ifDebtIncluded", "ifDebtExcluded", "ifInterestIncluded", "ifInterestExcluded", "section351", "sale", "seller", "buyer",
    "obligor", "closing", "portfolioReview", "marketDiscountReview", "founderServices", "basisReview",
    "knownFounderTransfers", "merger", "reorganizationType", "acquirer", "blocks", "block",
    "pendingBlocks", "sharesReceived", "property", "sourceCorporation", "distributor", "distributorPosting", "ifOrdinaryFails", "ifOrdinaryPasses",
    "corporateBootRealizedReview", "settlementReview", "transferor", "corporation", "issuerDebt", "security", "marketDiscount", "stockDeferralAuthority", "surrender",
    "returnedBlock", "exchangedBlocks", "constructiveDividends", "review",
    "relatedContingentCollectionYears", "recordsNeeded", "taxableDisposition", "characterReview", "asOf",
    "purchasedArrearsRetirement", "partialPrincipalFor1276", "residualCapitalAsset",
    "claimSettlement", "qualifies351",
    "graSale", "graSaleReview", "dispositionDate", "expirationYear", "recognitionYear", "amendInitialReturn",
    "partialProgress", "disposedShares", "transferredShares",
    "graPartialSaleBounds", "recognitionYearIfPositive", "basisAdjustmentDateIfPositive",
    "describeInInitialAgreement", "basisAdjustmentDate", "stockBasisAllocationReview", "prior", "acquired",
    "commonPeriodStart", "periodReview", "contingentSaleReviews", "liabilityByLot", "zeroValueClassBasisReview", "zeroValueClassBasisBounds",
    "posting", "date", "acquirerSharesReceived", "acquirerStockClass", "stockAcquired", "assetAcquired", "acquirerControlVotesOwned", "acquirerControlVotesTotal",
    "issuer", "taxYearCloses", "acquiringSubsidiary", "parentControlVotesOwned", "parentControlVotesTotal", "deemedStockRecapitalization", "noDeemedTransferToOtherParty", "reference", "receivedStockEconomicallyEligible", "finalDeemedStockBasis", "deemedTransferToOtherParty", "parentSharesReceived", "section332Parent", "nominalFacilitatingShare",
}


def formation_view(value, denominator=1, field=""):
    """Project the promised tax results and compare amounts in input units."""
    if isinstance(value, dict):
        units = value.get("amountDenominator", denominator)
        if field in MONEY_RATIOS:
            return Fraction(value["numerator"], units * value["denominator"])
        return {key: formation_view(value[key], units, key) for key in sorted(value) if key in FIELDS}
    if isinstance(value, list):
        if field == "liabilityByLot":
            return sorted((lot, Fraction(amount, denominator)) for lot, amount in value)
        rows = [formation_view(child, denominator) for child in value]
        return sorted(rows, key=repr) if field in UNORDERED else rows
    if type(value) is int and field in MONEY:
        return Fraction(value, denominator)
    return value


def economic_view(outcome, *, normalize_units=False):
    """Compare every economic field. Unknown fields must match literally."""
    def normalize(value, field, units):
        if isinstance(value, dict):
            if normalize_units and field in MONEY_RATIOS:
                ratio = Fraction(value["numerator"], units * value["denominator"])
                return {**value, "numerator": ratio.numerator, "denominator": ratio.denominator}
            return {key: normalize(child, key, units) for key, child in value.items()}
        if isinstance(value, list):
            if normalize_units and field == "liabilityByLot":
                rows = [[lot, money(amount, units)] for lot, amount in value]
            else:
                rows = [normalize(child, "", units) for child in value]
            if field in UNORDERED or field == "liabilityByLot":
                rows.sort(key=json_order_key)
            return rows
        if normalize_units and type(value) is int and field in MONEY:
            return money(value, units)
        return value

    def money(amount, units):
        value = Fraction(amount, units)
        return (value.numerator, value.denominator)

    units = outcome.get("amountDenominator", 1)
    return {key: normalize(value, key, units) for key, value in outcome.items()
            if key != "reporting" and not (normalize_units and key == "amountDenominator")}


def json_order_key(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def compare_formation(before, after):
    rescale = before.get("amountDenominator") != after.get("amountDenominator")
    a = economic_view(before, normalize_units=rescale)
    b = economic_view(after, normalize_units=rescale)
    return json_order_key(a) == json_order_key(b), a, b


def check_economic_comparison():
    before = dict(amountDenominator=1, reporting={"mode": "missing"},
                  stockPurchase={"posting": {"futureGainField": 70, "reporting": {"gain": 3}}},
                  postings=[{"owner": 1, "recognized": 7}, {"owner": 2}], futureTimeline=[2025, 2026])
    rescaled = before | dict(amountDenominator=2, postings=[{"owner": 1, "recognized": 14}, {"owner": 2}])
    if not compare_formation(before, rescaled)[0]:
        raise AssertionError("Equivalent economic amounts must agree across denominators")
    after = before | dict(reporting={"mode": "filed"}, postings=before["postings"][::-1])
    if not compare_formation(before, after)[0]:
        raise AssertionError("Independent economic records and unrelated top-level filing should compare equal")
    for changed in ({"futureGainField": 71, "reporting": {"gain": 3}},
                    {"futureGainField": 70, "reporting": {"gain": 4}},
                    {"futureGainField": True, "reporting": {"gain": 3}},
                    {}):
        alternate = after | dict(stockPurchase={"posting": changed})
        if compare_formation(before, alternate)[0] or compare_formation(
                before, rescaled | dict(stockPurchase=alternate["stockPurchase"]))[0]:
            raise AssertionError("Economic comparison discarded an unrecognized nested result")
    bounds = {"fixedOwners": [0, 1], "possibleOwners": [2, 3]}
    permuted = {"fixedOwners": [1, 0], "possibleOwners": [3, 2]}
    changed = {"fixedOwners": [0, 2], "possibleOwners": [1, 3]}
    base_control = before | {"controlBounds": bounds}
    if not compare_formation(base_control, before | {"controlBounds": permuted})[0]:
        raise AssertionError("The ordering of IDs within a control group changed the determination")
    if compare_formation(base_control, before | {"controlBounds": changed})[0]:
        raise AssertionError("A different fixed or possible owner must change the control evidence")
    if compare_formation(before, after | dict(futureTimeline=[2026, 2025]))[0]:
        raise AssertionError("Economic comparison reordered an unrecognized list")


def capture_fixtures(executable):
    import check_cli
    from check_v1_controlled_contingent import check_controlled_contingent
    from check_v1_compound import check_v1_compound
    from check_v1_gain import check_exchange_gain
    from check_v1_transfers import check_v1_transfers

    fixtures = {}
    cli_json = check_cli.cli_json
    for suite in (check_exchange_gain, check_v1_compound, check_v1_transfers, check_controlled_contingent,
                  check_cli.check_founder_blocks, check_cli.check_assumed_expenses):
        def capture(command, **kwargs):
            output = cli_json(command, **kwargs)
            if "input" in kwargs:
                data = json.loads(kwargs["input"])
                if suite is check_cli.check_founder_blocks and not data.get("foreignAssetTransfer"):
                    return output
                if suite is check_cli.check_assumed_expenses and not (data.get("cashDebtPurchase") or
                        data.get("cashNoncorporateInterestPurchase") or data.get("cashNoncorporateInterestPurchases")
                        or output.get("status") == "pendingStocklessDisposition"):
                    return output
                fixtures.setdefault((suite.__name__, json.dumps(data, sort_keys=True)), (data, output))
            return output

        check_cli.cli_json = capture
        try:
            suite(executable)
        finally:
            check_cli.cli_json = cli_json
    return fixtures


def filing_record(transaction, missing_return=False):
    owners = sorted({party["id"] for party in transaction["parties"]})
    classes = sorted({holding["stockClass"] for holding in transaction["holdings"]})
    return dict(
        acquirer=dict(name="Audit acquirer", ownReturn=100),
        transferors=[dict(owner=owner, taxpayer=dict(name=f"Owner {owner}",
                         ownReturn=None if missing_return and index == 0 else 200 + owner))
                     for index, owner in enumerate(owners)],
        classes=[dict(stockClass=stock_class, valuePerShare=1, venue="neither")
                 for stock_class in classes],
        rulings=[], completeAttachmentsOn=[], grandfatheredAgreement=False,
    )


def variants(exchange, outcome, original_filings):
    orders = {}
    parties = exchange["parties"]
    holdings = exchange["holdings"]
    purchases = exchange.get("cashNoncorporateInterestPurchases") or []
    if outcome.get("kind") != "invalid":
        if (len({party["id"] for party in parties}) == len(parties) > 1
                and exchange.get("integration") in (None, "independent")
                and not any(exchange.get(key) for key in
                            ("founderTransfers", "stockSaleSeries", "cashUnderwritings"))):
            orders["parties"] = dict(parties=parties[::-1])
        holding_keys = {(row["owner"], row["stockClass"]) for row in holdings}
        if len(holding_keys) == len(holdings) > 1:
            orders["holdings"] = dict(holdings=holdings[::-1])
            if len(holdings) > 2:
                orders["rotatedHoldings"] = dict(holdings=holdings[1:] + holdings[:1])
        if "parties" in orders and "holdings" in orders:
            orders["both"] = orders["parties"] | orders["holdings"]
        if len({record["seller"] for record in purchases}) == len(purchases) > 1:
            orders["cashPurchaseRegister"] = {"cashNoncorporateInterestPurchases": purchases[::-1]}
            orders["formationAndPurchases"] = (
                orders.get("parties", {}) | orders.get("holdings", {}) | orders["cashPurchaseRegister"])

    yield "baseline", exchange
    for name, change in orders.items():
        yield name, exchange | change
    yield "filing", exchange | {"reporting": filing_record(exchange)}
    missing = {"reporting": filing_record(exchange, missing_return=True)}
    yield "missingReturn", exchange | missing
    if orders:
        yield "filingAndOrder", exchange | next(reversed(orders.values())) | missing
    if purchases and outcome.get("kind") != "invalid":
        pure_sellers = {r["seller"] for r in purchases if any(
            p["id"] == r["seller"] and p["stockValue"] == 0 and len(p["lots"]) == 1
            and p["lots"][0]["id"] == r["lot"]
            for p in parties)}
        sparse = filing_record(exchange)
        sparse["transferors"] = [r for r in sparse["transferors"] if r["owner"] not in pure_sellers]
        yield "sparseCashPurchaseFiling", exchange | {"reporting": sparse}
        if "formationAndPurchases" in orders:
            yield "sparseFilingAndCashRegister", exchange | orders["formationAndPurchases"] | {"reporting": sparse}
    for index, filing in enumerate(original_filings):
        yield f"originalFiling-{index}", exchange | {"reporting": filing}


def check_v1_stability(executable: Path) -> None:
    check_economic_comparison()
    fixtures = capture_fixtures(executable)
    formations = {}
    for (suite, _), (data, outcome) in fixtures.items():
        exchange = {key: value for key, value in data.items() if key != "reporting"}
        key = (suite, json.dumps(exchange, sort_keys=True))
        _, _, filings = formations.setdefault(key, (exchange, outcome, []))
        filing = data.get("reporting")
        if filing is not None and filing not in filings:
            filings.append(filing)

    cases = [(index, suite, name, transaction)
             for index, ((suite, _), (exchange, outcome, filings)) in enumerate(formations.items())
             for name, transaction in variants(exchange, outcome, filings)]

    def execute(case):
        index, suite, name, transaction = case
        result = subprocess.run([executable, "--v1"], input=json.dumps(transaction),
                                text=True, capture_output=True)
        if result.returncode:
            raise AssertionError(f"{suite} case {index} {name}: CLI exited "
                                 f"{result.returncode}: {result.stderr}")
        return json.loads(result.stdout)

    baselines = {}
    counts = Counter()
    filing_results = Counter()
    denominator_changes = 0
    with ThreadPoolExecutor(max_workers=5) as pool:
        for (index, suite, name, transaction), result in zip(cases, pool.map(execute, cases)):
            counts[name.split("-")[0]] += 1
            if name == "baseline":
                baselines[index] = result
                continue
            baseline = baselines[index]
            changed_units = result.get("amountDenominator") != baseline.get("amountDenominator")
            if changed_units and (name in ("filing", "missingReturn", "sparseCashPurchaseFiling")
                                  or name.startswith("originalFiling-")):
                raise AssertionError(f"{suite} case {index} {name} changed the economic denominator on filing alone")
            denominator_changes += changed_units
            if "reporting" in transaction:
                filing = result.get("reporting")
                if filing:
                    filing_results[filing.get("code", "filed")] += 1
            equivalent, before, projected = compare_formation(baseline, result)
            if not equivalent:
                raise AssertionError(f"{suite} case {index} {name} changed the V1 results\n"
                                     f"baseline: {before!r}\nreplay:   {projected!r}\n"
                                     f"input: {json.dumps(transaction, sort_keys=True)}")
    print(f"V1 stability passed {len(cases)} executions from {len(fixtures)} distinct suite inputs "
          f"and {len(formations)} baselines")
    print(f"Variants: {dict(sorted(counts.items()))}")
    print(f"Filing outcomes: {dict(sorted(filing_results.items()))}; "
          f"denominator changes: {denominator_changes}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    check_v1_stability(parser.parse_args().executable.resolve())
