"""Check the dated §351 plan against the review sites of the public Lean evaluator."""

import argparse
import hashlib
import json
import platform
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

from check_mutations import validate_mutation_sites
from check_cli import PUBLIC_SUITES, observed_input_pairs, observed_referrals, observed_result_forms, observed_reviews


def find_lake(project, override=None):
    if override is not None:
        return str(Path(override).resolve()) if "/" in override else override
    version = (project / "lean-toolchain").read_text().strip().split(":v")[-1]
    machine = platform.machine().replace("arm64", "aarch64")
    platform_name = f"lean-{version}-{platform.system().lower()}_{machine}"
    directories = [project]
    if project.name == "us-tax-lean" and project.parent.name == "dredd":
        directories.append(project.parent)
    if (project.name == "lean-proofs" and project.parent.name == "global-law" and
            project.parent.parent.name == "dredd"):
        directories.append(project.parent.parent)
    for directory in directories:
        local = directory / ".toolchains" / platform_name / "bin/lake"
        if local.is_file():
            return str(local)
    return "lake"


def source_fingerprint(project):
    """Identify the Lean source, package configuration and public verification code."""
    files = [project / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                         "LegalProofs.lean", "TaxCode.lean")]
    files.extend((project / "LegalProofs").rglob("*.lean"))
    files.extend((project / "TaxCode").rglob("*.lean"))
    files.extend((project / "LegalProofs/USTax/Corporate").glob("*.py"))
    digest = hashlib.sha256()
    for path in sorted(files, key=lambda p: p.relative_to(project).as_posix()):
        digest.update(path.relative_to(project).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return len(files), digest.hexdigest()


def lean_token_spans(module, source):
    # Keep strings atomic and skip nested Lean comments. An example in a doc
    # comment must never count toward the inventory of executable paths.
    lexer = re.compile(r'--[^\n]*|/-|"(?:\\.|[^"\\])*"|\w+|[^\s]', re.DOTALL)
    comment_delimiter = re.compile(r'/-|-/', re.DOTALL)
    i = depth = 0
    while i < len(source):
        match = (comment_delimiter if depth else lexer).search(source, i)
        if match is None:
            break
        token = match[0]
        i = match.end()
        if token == "/-":
            depth += 1
        elif depth:
            depth -= 1
        elif not token.startswith("--"):
            yield token, match.start(), match.end()
    if depth:
        raise SystemExit(f"unterminated block comment in {module}")


def lean_tokens(module, source):
    return [token for token, _, _ in lean_token_spans(module, source)]


def review_sites(module, tokens, kinds):
    """Read literal review metadata across lines. Reject calls the inventory cannot classify."""
    declaration = None
    for i, token in enumerate(tokens):
        if token == "def" and i + 1 < len(tokens):
            declaration = tokens[i + 1]
        if token == "throw" and i + 1 < len(tokens) and tokens[i+1].startswith('"'):
            # readExchange checks the economic payload and returns Except String Exchange.
            # All substantive evaluator exceptions still require a typed review.
            if module.stem != "Main" or declaration != "readExchange":
                raise SystemExit(f"unclassified text exception in {module}")
        if token != "review" or (i and tokens[i-1] == "def"):
            continue
        fields = tokens[i+1:i+5]
        if (len(fields) != 4 or fields[0] != "." or fields[1] not in kinds
                or not re.fullmatch(r'"\w+"', fields[2]) or not re.fullmatch(r'"[^"\\]+"', fields[3])):
            raise SystemExit(f"unclassified review call in {module}: {' '.join(fields)}")
        yield fields[1], fields[2][1:-1], fields[3][1:-1]


def review_references(sources):
    """Locate literal constructions and the consuming uses of named reviews."""
    globals_by_name = {}
    sites = []
    global_candidates = []
    for module, tokens in sources:
        declaration = module.stem
        local_bindings = {}
        for i, token in enumerate(tokens):
            if token in {"def", "theorem", "structure", "inductive"} and i+1 < len(tokens):
                j = i+1
                parts = [module.stem, tokens[j]]
                while tokens[j+1:j+2] == ["."] and j+2 < len(tokens) and tokens[j+2].isidentifier():
                    parts.append(tokens[j+2])
                    j += 2
                declaration = ".".join(parts)
                local_bindings = {}
            if tokens[i:i+2] == ["review", "."]:
                code = tokens[i+3].strip('"')
                if tokens[i-2:i] == [":", "="] and tokens[i-4] in ("def", "let"):
                    bindings = local_bindings if tokens[i-4] == "let" else globals_by_name
                    key = tokens[i-3]
                    if key in bindings:
                        raise SystemExit(f"ambiguous review binding {key} in {declaration}")
                    bindings[key] = code
                else:
                    sites.append((module, i, code, declaration, True))
            elif i and tokens[i-1] not in ("def", "let", "."):
                # A code lookup classifies a review supplied by another site.
                if tokens[i+1:i+3] == [".", "code"]:
                    continue
                if token in local_bindings:
                    sites.append((module, i, local_bindings[token], declaration, False))
                else:
                    global_candidates.append((module, i, token, declaration))
    for module, i, token, declaration in global_candidates:
        if token in globals_by_name:
            sites.append((module, i, globals_by_name[token], declaration, False))
    return sorted(sites)


def review_use_sites(sources):
    return Counter((code, decl) for _, _, code, decl, _ in review_references(sources))


def referral_sites(sources):
    """Count public otherTreatment exits, excluding matches that consume one."""
    sites = Counter()
    for module, tokens in sources:
        decl = module.stem
        for i, token in enumerate(tokens):
            if token in {"def", "theorem", "structure", "inductive"} and i+1 < len(tokens):
                decl = f"{module.stem}.{tokens[i+1]}"
            if token != "otherTreatment" or tokens[i-1:i] != ["."]:
                continue
            if tokens[i-2:i-1] in (["|"], ["let"]) and tokens[i+2:i+4] in (["=", ">"], [":", "="]):
                continue
            if tokens[i-2:i-1] == ["let"] and tokens[i+1:i+3] == ["_", "←"]:
                continue
            if i+1 >= len(tokens) or not tokens[i+1].startswith('"'):
                raise SystemExit(f"unclassified otherTreatment in {decl}")
            sites[decl, tokens[i+1][1:-1]] += 1
    return sites


def evaluator_sources(entry: Path):
    """Follow checked-in Lean imports from the public executable."""
    package = entry.parents[3]
    pending = [entry]
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        source = module.read_text()
        yield module, source
        for imports in re.findall(r"^import ([^\n]+)", source, re.M):
            for name in imports.split("--", 1)[0].split():
                dependency = package.joinpath(*name.split(".")).with_suffix(".lean")
                if dependency.is_file():
                    pending.append(dependency)


def clause_suites(plan, expected):
    """Every statutory decision has a public suite for its admitted facts."""
    registered = {suite.__name__: suite for suite in PUBLIC_SUITES}
    if len(registered) != len(PUBLIC_SUITES):
        raise SystemExit("duplicate public regression suite")
    assigned = {}
    for line in plan.splitlines():
        clause = re.search(r"<!-- clause (.*?) -->", line)
        if not clause:
            continue
        cells = [cell.strip() for cell in line.strip("|").split("|")]
        if len(cells) != 5:
            raise SystemExit(f"clause {clause[1]} needs a public regression suite or an authority disposition")
        names = [
            name.strip().strip("`") for name in cells[4].split(",")]
        if len(set(names)) != len(names) or not set(names) <= registered.keys():
            raise SystemExit(f"invalid regression suite for {clause[1]}: {names}")
        for leaf in clause[1].split():
            if leaf in assigned:
                raise SystemExit(f"duplicate regression disposition for {leaf}")
            assigned[leaf] = names
    if set(assigned) != expected:
        raise SystemExit("clause oracle inventory does not match statutory inventory")
    orphaned = registered.keys() - {name for names in assigned.values() for name in names}
    if orphaned:
        raise SystemExit(f"public suites without a statutory link: {sorted(orphaned)}")
    return assigned


def authority_reviews(plan):
    """Keep release signoff independent of a clause's example coverage."""
    delegated = {"e.1.B.vii", "e.1.B.viii", "e.1.final"}
    rows = {}
    for line in plan.splitlines():
        if not line.endswith("<!-- authority-disposition -->"):
            continue
        cells = [c.strip() for c in line.removesuffix("<!-- authority-disposition -->").strip().strip("|").split("|")]
        if len(cells) != 3:
            raise SystemExit("each authority disposition needs an ID, status and dated evidence")
        clause, status, evidence = cells
        if clause in rows or clause not in delegated or status not in {"open", "reviewed"} or "](https://" not in evidence:
            raise SystemExit(f"invalid authority disposition for {clause}")
        rows[clause] = status
    if rows.keys() != delegated:
        raise SystemExit(f"missing authority dispositions: {sorted(delegated - rows.keys())}")
    return rows


def independent_authority_questions(plan):
    """Read the G7 index without treating the index as a disposition."""
    _, heading, section = plan.partition("### G7 independent authority review index")
    table = section.partition("\n### ")[0]
    titles = re.findall(r"^\| \*\*([^*]+)\*\* .+? \| .+? \|$", table, re.M)
    if not heading or not titles or len(titles) != len(set(titles)):
        raise SystemExit("G7 independent authority review index is missing or has duplicate questions")
    return [title.removesuffix(".") for title in titles]


def result_witnesses(plan, formation):
    """Each constructor must have a distinct JSON witness and a runnable suite."""
    tokens = lean_tokens(formation, formation.read_text())
    header = ["inductive", "FormationResult", "where"]
    starts = [i for i in range(len(tokens)) if tokens[i:i+3] == header]
    if len(starts) != 1:
        raise SystemExit("expected one FormationResult definition")
    start, = starts
    constructors = {tokens[i+1] for i in range(start+3, tokens.index("deriving", start)) if tokens[i] == "|"}
    registered = {suite.__name__ for suite in PUBLIC_SUITES}
    by_suite = {}
    documented = set()
    selectors = set()
    for line in plan.splitlines():
        if "<!-- result-form -->" not in line:
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) != 4 or not all(re.fullmatch(r"`[\w.]+`", cell) for cell in cells[:3]):
            raise SystemExit("each public result needs a Lean constructor, JSON witness, suite and disposition")
        name, selector, suite = (cell.strip("`") for cell in cells[:3])
        if name in documented or selector in selectors or suite not in registered:
            raise SystemExit(f"duplicate or invalid public result witness for {name}: {selector}, {suite}")
        documented.add(name)
        selectors.add(selector)
        by_suite.setdefault(suite, set()).add(selector)
    if constructors != documented:
        raise SystemExit(f"undocumented or obsolete FormationResult constructors: {sorted(constructors ^ documented)}")
    return by_suite


def input_distinctions(plan, clauses):
    """Track source-derived fact pairs even before the JSON format can express them."""
    known = set("""bindingOldShareQuantity standaloneTargetControl304 court355OrdinaryDilution pooledPositivePrice poolInterestEconomics mergerCompanionBootOutsidePlan mixedNoncorporatePool surrenderMarketDiscount acquiredClaimCharacter awardPropertyStatement distinctFiscalSources304 distributedZeroOwnerControl zeroOwner355Views separateAwardPriceLots noncashFounderPrice proprietaryInvestmentPool proprietaryTargetOrEquipment multiLotProprietaryOwner paidFounderServiceShares grandfatheredPreferred preferredAfterCashSales founderRestrictedElection interleavedProprietaryIssue separateProprietaryIssue issueTiming304 returningPatentControl restrictedServiceElection
        accrualHoldingPeriod creditorWarrantG integratedRedemption multipleSaleDates
        seniorShareValue issuedPreferredCapital operatingBarterRealty operatingPurchaseParcel grandfatheredWarrant cashBuyerOrSubscriber deemedAcquiringDividendSource deemedIssuingDividendSource proprietarySellerGroup annualGiftHistory abandonedOrConveyed directAffiliateAbandonment retainedShareSurrender surrenderIssuerControl changedCourtSecurity partnershipCourtDebt cashSellerLaterEquipment founderServiceRecipient awardAfterCashSales debtOnReturnedPatent cashSeriesProprietaryGroup subsidiaryServiceRecipient jointRedemptionClass""".split())
    table = {}
    pending = set()
    by_suite = {}
    for line in plan.splitlines():
        if "<!-- input-pair -->" not in line:
            continue
        cells = [c.strip() for c in line.removesuffix(" <!-- input-pair -->").strip("|").split("|")]
        if len(cells) != 5:
            raise SystemExit("each input distinction needs an ID, clause, factual contrast, suite and expected pair")
        key, clause, contrast, suite, expected = cells
        if key in table or clause not in clauses or not contrast or "](https://" not in contrast:
            raise SystemExit(f"invalid or duplicate input distinction: {key}")
        table[key] = clause
        if suite == "Open" and expected == "Pending":
            pending.add(key)
        else:
            suite = suite.strip("`")
            if suite not in clauses[clause]:
                raise SystemExit(f"{key} needs a public suite linked to {clause}")
            try:
                pair = json.loads(expected.strip("`"))
            except ValueError as e:
                raise SystemExit(f"{key} requires a JSON pair of expected outputs") from e
            if not isinstance(pair,list) or len(pair) != 2 or pair[0] == pair[1]:
                raise SystemExit(f"{key} needs two distinguishable outcomes")
            by_suite.setdefault(suite,{})[key] = pair
    if known - table.keys():
        raise SystemExit(f"missing source-derived input distinctions: {sorted(known - table.keys())}")
    return pending, by_suite


def gap_witnesses(plan, gaps):
    """The release work list must give each substantive gap a public counterexample."""
    header = "| Live gap | Public gap witness | V1 effect | Next acceptance fixture |"
    if plan.count(header) != 1:
        raise SystemExit("missing or duplicated outstanding-transaction table")
    section = plan.split(header)[1].lstrip("\n").split("\n\n", 1)[0]
    registered = {s.__name__ for s in PUBLIC_SUITES}
    by_suite = {}
    effect = {}
    for line in section.splitlines()[1:]:
        cells = [s.strip() for s in line.strip("|").split("|")]
        if len(cells) != 4 or cells[2] not in {"determination", "isolation", "downstream"} or not cells[3] or not all(re.fullmatch(r"`\w+`", s) for s in cells[:2]):
            raise SystemExit(f"invalid substantive gap witness: {line}")
        code, suite = (s.strip("`") for s in cells[:2])
        if code in effect or suite not in registered:
            raise SystemExit(f"duplicate gap or unknown public suite: {code}, {suite}")
        effect[code] = cells[2]
        by_suite.setdefault(suite, set()).add(code)
    if set(effect) != gaps:
        raise SystemExit(f"gap witness inventory drift: {sorted(set(effect) ^ gaps)}")
    return by_suite, effect


def run_public_suite(suite, executable, witnesses, input_pairs, gap_suites, referral_suites):
    observed_result_forms.clear()
    observed_input_pairs.clear()
    observed_reviews.clear()
    observed_referrals.clear()
    suite(executable)
    absent_referrals = referral_suites.get(suite.__name__, set()) - observed_referrals
    if absent_referrals:
        raise SystemExit(f"{suite.__name__} did not reproduce the statutory referrals: {sorted(absent_referrals)}")
    gap_codes = {code for code, kind, _ in observed_reviews if kind == "gap"}
    missing_gaps = gap_suites.get(suite.__name__, set()) - gap_codes
    if missing_gaps:
        raise SystemExit(f"{suite.__name__} did not produce its public gap witnesses: {sorted(missing_gaps)}")
    expected = input_pairs.get(suite.__name__, {})
    if observed_input_pairs != expected:
        raise SystemExit(f"{suite.__name__} input distinctions: expected {expected}, observed {observed_input_pairs}")
    absent = witnesses.get(suite.__name__, set()) - observed_result_forms
    if absent:
        raise SystemExit(f"{suite.__name__} did not exercise its documented public outcomes: {sorted(absent)}")

    return observed_reviews.copy()


def report_review_coverage(observations, inventory, selected):
    expected = {(code, kind, authority) for code, (kind, authority) in inventory.items()}
    if observations - expected:
        raise SystemExit(f"public review metadata differs from the inventory: {sorted(observations - expected)}")
    seen = {code for code, _, _ in observations}
    print(f"Public CLI emitted {len(seen & selected)}/{len(selected)} selected diagnostic codes")
    for kind in sorted({inventory[code][0] for code in selected}):
        codes = {code for code in selected if inventory[code][0] == kind}
        missing = sorted(codes - seen)
        print(f"  {kind} {len(codes)-len(missing)}/{len(codes)}"
              + (f"; unobserved: {', '.join(missing)}" if missing else ""))


def check_diagnostic_witnesses(expected, observations):
    """The Markdown audit records the full public corpus, including embedded reviews."""
    seen = {code for code, _, _ in observations}
    if seen != expected:
        raise SystemExit(f"diagnostic witness drift: lost {sorted(expected - seen)}, "
                         f"newly observed {sorted(seen - expected)}")
    print(f"Public outcomes reproduced all {len(expected)} recorded diagnostic witnesses")


def audit_public_sites(root, lake, binary, witnesses, input_pairs, gap_suites, referral_suites,
                      inventory, expected_diagnostics, plan):
    from check_review_witnesses import check_witnesses, witness_run

    observations = set()
    with witness_run(root.resolve(), lake) as (labels, seen):
        for suite in PUBLIC_SUITES:
            observations.update(run_public_suite(suite, binary, witnesses, input_pairs, gap_suites, referral_suites))
        check_witnesses(plan, labels, seen)
    report_review_coverage(observations, inventory, set(inventory))
    check_diagnostic_witnesses(expected_diagnostics, observations)


def verify_implementation(root, lake, witnesses, input_pairs, gap_suites, referral_suites, inventory, expected_diagnostics, mutation_jobs, plan):
    project = root.resolve().parents[2]
    checked = set()
    for entry in ("Main.lean", "FormationTests.lean", "LifecycleTests.lean"):
        for module, source in evaluator_sources(root / entry):
            if module in checked:
                continue
            checked.add(module)
            if {"sorry", "admit"}.intersection(lean_tokens(module, source)):
                raise SystemExit(f"unfinished Lean proof in {module}")
    subprocess.run([lake, "build", "+LegalProofs.USTax", "corp351", "CorporateTaxTests"],
                   cwd=project, check=True)
    subprocess.run([lake, "env", "lean", str(root.resolve() / "ProofAudit.lean")], cwd=project, check=True)
    binary = project / ".lake/build/bin/corp351"
    audit_public_sites(root, lake, binary, witnesses, input_pairs, gap_suites, referral_suites,
                      inventory, expected_diagnostics, plan)
    subprocess.run([lake, "env", sys.executable, str(root.resolve() / "check_mutations.py"), "lean", "--jobs", str(mutation_jobs)],
                   cwd=project, check=True)
    print(f"Lean build, {len(PUBLIC_SUITES)} public suites and mutation regressions passed")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("--release", action="store_true", help="require all legal gates and verify the implementation before passing")
    parser.add_argument("--verify", action="store_true", help="build Lean, run every public suite, then run the mutation checks even while legal gates are open")
    parser.add_argument("--verify-v1", action="store_true", help="build and check the domestic V1 public regressions and three public executable mutations")
    parser.add_argument("--release-v1", action="store_true", help="require signed-off domestic V1 gates and run the V1 public verification")
    parser.add_argument("--lake", help="Lake program for the pinned Lean toolchain")
    parser.add_argument("--test-clause", action="append", default=[], metavar="ID", help="run the inventory's public suites for this decision or all decisions")
    parser.add_argument("--executable", type=Path, help="corp351 binary for --test-clause")
    parser.add_argument("--mutation-jobs",type=int,default=1,help="concurrent isolated mutation checks during verification")
    args = parser.parse_args()
    if args.mutation_jobs < 1:
        parser.error("--mutation-jobs must be positive")
    if bool(args.test_clause) != bool(args.executable):
        parser.error("--test-clause and --executable are used together")
    root = Path(__file__).parent
    project = root.resolve().parents[2]
    file_count, fingerprint = source_fingerprint(project)
    print(f"Source SHA-256 {fingerprint} ({file_count} files)")
    args.lake = find_lake(project, args.lake)
    plan = args.plan.read_text()
    # Independent transcription of the statutory leaves. Multiple propositions
    # in (a) and the delegation following (e)(1)(B) have their own entries.
    expected = set("""a.persons a.consideration a.control b.1.A b.1.B b.2 c.1 c.2
        d.1 d.2 d.3 e.1.exclusion e.1.A e.1.B.i e.1.B.ii e.1.B.iii e.1.B.iv e.1.B.v e.1.B.vi
        e.1.B.vii e.1.B.viii e.1.final e.2 f.1 f.2 g.1.A g.1.B.i g.1.B.ii
        g.2.A.i g.2.A.ii g.2.A.iii g.2.A.iv g.2.B g.2.C.i.I g.2.C.i.II
        g.2.C.ii.I g.2.C.ii.II g.3.A g.3.B g.4 h.1 h.2 h.3 h.4 h.5""".split())
    leaves = [leaf for row in re.findall(r"<!-- clause (.*?) -->", plan) for leaf in row.split()]
    if set(leaves) != expected or len(leaves) != len(expected):
        raise SystemExit(f"statutory inventory drift: {sorted(set(leaves) ^ expected)}")
    print(f"{len(expected)} statutory clauses and decision elements accounted for")
    dispositions = plan.partition("### V1 disposition of the 45 inventory decisions")[2].partition("\n### ")[0]
    scoped = [leaf for ids in re.findall(r"^\| `([A-Za-z0-9. ]+)` \|", dispositions, re.M) for leaf in ids.split()]
    if set(scoped) != expected or len(scoped) != len(expected):
        raise SystemExit("each statutory inventory decision needs exactly one V1 disposition")
    suites = clause_suites(plan, expected)
    mutations = validate_mutation_sites(root.resolve().parents[2])
    print(f"{len(mutations)} production mutation sites matched")
    pending_pairs, input_pairs = input_distinctions(plan, suites)
    print(f"{sum(map(len,input_pairs.values()))} input distinctions have paired output oracles; {len(pending_pairs)} open")
    witnesses = result_witnesses(plan, root / "Formation.lean")
    print(f"{sum(map(len, witnesses.values()))} public result constructors have distinct witnesses and named suites")
    delegated_reviews = authority_reviews(plan)
    authority_open = sorted(clause for clause, status in delegated_reviews.items() if status == "open")
    delegated_status = (f"Delegated investment-company authority: {len(authority_open)} of "
                        f"{len(delegated_reviews)} §351(e)(1) decisions open")
    if authority_open:
        delegated_status += f" ({', '.join(authority_open)})"
    full_review = "See G7 and the plan's family-specific authority notes for full-scope legal sign-off"
    print(f"{len(suites)} decisions link to {len(PUBLIC_SUITES)} public suites")
    print(f"{delegated_status}. {full_review}.")
    kinds = "invalid|missing|gap|scope|invariant"
    rows = re.findall(rf"^\| `(\w+)` \| ({kinds}|retired) \| ([^|]+?) \|", plan, re.M)
    documented = {code: (kind, authority) for code, kind, authority in rows if kind != "retired"}
    linked = {}
    expected_diagnostics = set()
    for line in plan.splitlines():
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) < 2 or cells[1] not in kinds.split("|"):
            continue
        code = cells[0].strip("`")
        if len(cells) != 5:
            raise SystemExit(f"diagnostic {code} needs a clause inventory column")
        links = [leaf.strip() for leaf in cells[4].split(",")]
        if len(links) != len(set(links)) or not set(links) <= expected:
            raise SystemExit(f"invalid clause links for {code}: {links}")
        linked[code] = links
        if "Public output unobserved." not in cells[3]:
            expected_diagnostics.add(code)
    if set(linked) != set(documented):
        raise SystemExit("each live diagnostic needs a checked statutory clause link")
    if len({code for code, _, _ in rows}) != len(rows):
        raise SystemExit("duplicate diagnostic code in the inventory")
    actual = {}
    sources = [(module, lean_tokens(module, source)) for module, source in evaluator_sources(root / "Main.lean")]
    for module, tokens in sources:
        for kind, code, authority in review_sites(module, tokens, kinds.split("|")):
            if code in actual:
                raise SystemExit(f"duplicate diagnostic code in Lean: {code}")
            actual[code] = kind, authority
    if documented != actual:
        raise SystemExit(f"review inventory drift: {sorted(actual.items() ^ documented.items())}")
    print(f"{len(actual)} Lean diagnostics match the inventory and link to statutory decisions")
    all_uses = review_use_sites(sources)
    documented_sites = Counter()
    for line in plan.splitlines():
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) != 5 or cells[1] not in kinds.split("|"):
            continue
        code = cells[0].strip("`")
        for decl, count in re.findall(r"`([\w.]+)` ×(\d+)", cells[3]):
            key = (code, decl)
            if key in documented_sites or int(count) < 1:
                raise SystemExit(f"duplicate or empty site count for {key}")
            documented_sites[key] = int(count)
    if all_uses != documented_sites or set(actual) != {code for code, _ in all_uses}:
        raise SystemExit(f"review-use drift: new or increased {dict(all_uses-documented_sites)}, "
                         f"removed or reduced {dict(documented_sites-all_uses)}")
    print(f"{sum(all_uses.values())} diagnostic references match the consuming declarations")
    uses = Counter({key: n for key, n in all_uses.items()
                    if actual[key[0]][0] == "gap" and key[0] != "fractionalAllocation"})
    gap_suites, v1_effect = gap_witnesses(plan, {code for code, _ in uses})
    print(f"{sum(map(len, gap_suites.values()))} substantive gaps have named public counterexample suites")
    effects = Counter(v1_effect.values())
    print(f"V1 gap families: {effects['determination']} determination, {effects['isolation']} isolation, "
          f"{effects['downstream']} downstream")
    recorded = Counter()
    for code, decl, count in re.findall(r"<!-- gap-uses (\w+) ([\w.]+) (\d+) -->", plan):
        if (code, decl) in recorded or int(count) < 1:
            raise SystemExit(f"duplicate or empty gap-use row for {code} in {decl}")
        recorded[code, decl] = int(count)
    if recorded != uses:
        raise SystemExit(f"gap-use drift: new or increased {dict(uses-recorded)}, removed or reduced {dict(recorded-uses)}")
    print(f"{sum(uses.values())} substantive gap references accounted for across {len(uses)} diagnostic/declaration pairs")
    # An uncomputed treatment can also be returned as an ordinary result,
    # without constructing a review. Require a disposition for each such exit.
    referrals = referral_sites(sources)
    recorded_referrals = Counter()
    open_referrals = []
    referral_suites = {}
    registered = {suite.__name__ for suite in PUBLIC_SUITES}
    for decl, state, reason, clauses, suite in re.findall(
            r"^\| `([\w.]+)` \| (unresolved|empty exchange) \| `([^`]+)` \| ([^|]+?) \| `(\w+)` \|$",plan,re.M):
        if suite not in registered:
            raise SystemExit(f"unknown public referral suite {suite}")
        referral_suites.setdefault(suite,set()).add(reason)
        if not set(clauses.split(", ")) <= expected:
            raise SystemExit(f"invalid statutory links for otherTreatment in {decl}")
        recorded_referrals[decl, reason] += 1
        if state == "unresolved":
            open_referrals.append(reason)
    if referrals != recorded_referrals:
        raise SystemExit(f"otherTreatment drift: added {dict(referrals-recorded_referrals)}, "
                         f"removed {dict(recorded_referrals-referrals)}")
    print(f"{sum(referrals.values())} otherTreatment exits have named public witnesses, {len(open_referrals)} unresolved")
    if args.verify and args.test_clause:
        parser.error("--verify already runs every clause suite")
    if args.test_clause:
        for leaf in args.test_clause:
            if leaf != "all" and leaf not in suites:
                parser.error(f"unknown statutory decision {leaf}")
        selected = suites.keys() if "all" in args.test_clause else args.test_clause
        requested = {name for leaf in selected for name in suites[leaf]}
        observations = set()
        for suite in PUBLIC_SUITES:
            if suite.__name__ in requested:
                observations.update(run_public_suite(suite, args.executable.resolve(), witnesses, input_pairs, gap_suites, referral_suites))
        selected_codes = {code for code, leaves in linked.items() if set(selected).intersection(leaves)}
        report_review_coverage(observations, actual, selected_codes)
        pending = sorted(set(selected).intersection(authority_open))
        if pending:
            print(f"Independent authority review remains open for {', '.join(pending)}")
        if not requested:
            raise SystemExit("no executable regression for the selected decisions")
    if args.release_v1:
        gates = re.findall(r"^\| (V1-[A-Z]+) \| (open|passed) \| ([^|\n]+) \|$", plan, re.M)
        required = ["V1-AUTHORITY", "V1-PROOF", "V1-REVIEW", "V1-SITES"]
        if sorted(key for key, _, _ in gates) != required:
            raise SystemExit("V1 release checklist is missing or duplicates a required gate")
        outstanding = [f"{key}: {evidence}" for key, status, evidence in gates if status == "open"]
        for key, status, evidence in gates:
            if key == "V1-REVIEW" and status == "passed":
                approved = re.findall(r"(?<![a-fA-F0-9])[a-fA-F0-9]{64}(?![a-fA-F0-9])", evidence)
                if [digest.lower() for digest in approved] != [fingerprint]:
                    outstanding.append("V1-REVIEW: record the one source SHA-256 approved by the independent reviewer; "
                                       f"the current revision is {fingerprint}")
        if authority_open:
            outstanding.append("Pending delegated authority dispositions: " + ", ".join(authority_open))
        if open_referrals:
            outstanding.append("Unresolved public referrals: " + ", ".join(sorted(open_referrals)))
        if pending_pairs:
            outstanding.append("Unresolved public input distinctions: " + ", ".join(sorted(pending_pairs)))
        for effect in ("determination", "isolation"):
            open_codes = sorted(code for code, value in v1_effect.items() if value == effect)
            if open_codes:
                outstanding.append(f"Open V1 {effect} families: " + ", ".join(open_codes))
        if outstanding:
            raise SystemExit("Domestic V1 release blocked\n" + "\n".join(outstanding))
    if args.verify_v1 or args.release_v1:
        from check_v1_stability import check_v1_stability

        subprocess.run([args.lake, "build", "corp351", "+LegalProofs.USTax", "CorporateTaxTests",
                        "LegalProofs.USTax.Corporate.ProofAudit"], cwd=project, check=True)
        executable = project / ".lake/build/bin/corp351"
        if args.release_v1:
            audit_public_sites(root, args.lake, executable, witnesses, input_pairs, gap_suites,
                               referral_suites, actual, expected_diagnostics, plan)
        else:
            observations = set()
            for suite in PUBLIC_SUITES:
                observations.update(run_public_suite(suite, executable, witnesses, input_pairs, gap_suites, referral_suites))
            check_diagnostic_witnesses(expected_diagnostics, observations)
        check_v1_stability(executable)
        subprocess.run([sys.executable, str(root.resolve() / "check_v1_release_mutations.py"), "--lake", args.lake], check=True)
        print(f"Domestic V1 verification passed {len(PUBLIC_SUITES)} public suites and three public mutations")
    if args.verify:
        verify_implementation(root, args.lake, witnesses, input_pairs, gap_suites, referral_suites, actual, expected_diagnostics, args.mutation_jobs, plan)
    if args.release:
        gaps = sorted(code for code, (kind, _) in actual.items() if kind == "gap" and code != "fractionalAllocation")
        all_gates = re.findall(r"^\| (G\d+) \| (?:open|passed) \|", plan, re.M)
        if sorted(all_gates) != [f"G{i}" for i in range(1, 9)]:
            raise SystemExit("release checklist missing or duplicated")
        gates = re.findall(r"^\| (G\d+) \| open \|", plan, re.M)
        if "G7" in gates:
            questions = independent_authority_questions(plan)
            print(f"G7 independent authority review remains open for {len(questions)} questions")
            for title in questions:
                print(f"  - {title}")
        if gaps or gates or open_referrals or authority_open or pending_pairs:
            raise SystemExit(f"release blocked; implementation gaps: {', '.join(gaps)}; open gates: {', '.join(gates)}; "
                             f"open input distinctions: {', '.join(sorted(pending_pairs)) or 'none'}; "
                             f"unresolved otherTreatment exits: {len(open_referrals)}. "
                             f"{delegated_status}. {full_review}.")
        if not args.verify:
            verify_implementation(root, args.lake, witnesses, input_pairs, gap_suites, referral_suites, actual, expected_diagnostics, args.mutation_jobs, plan)



if __name__ == "__main__":
    main()
