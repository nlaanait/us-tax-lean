"""Replay the public §351 corpus and identify each diagnostic's consuming Lean expression."""

import argparse
from collections import Counter, defaultdict
from contextlib import contextmanager
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check_cli
from check_inventory import evaluator_sources, find_lake, lean_token_spans, review_references


TAG = " [corp351-witness "
KINDS = {"invalid", "missing", "scope", "invariant", "gap"}
SITE_COUNT = re.compile(r"`([\w.]+)` ×(\d+)(?: \[([\d,–-]+|none)\])?")
MARKERS = """
/-- Only the isolated replay binary annotates the human-readable reason.
Kernel reduction and the ordinary executable retain the original review. -/
private def attachWitness (site : String) (r : FormationReview) : FormationReview :=
  {r with message := r.message ++ " [corp351-witness " ++ site ++ "]"}

@[implemented_by attachWitness] def witnessAt (_site : String) (r : FormationReview) : FormationReview := r

def witnessReview (site : String) (kind : ReviewKind) (code authority message : String) : FormationReview :=
  witnessAt site (review kind code authority message)
"""


def review_locations(sources):
    spans = {m: list(lean_token_spans(m, source)) for m, source in sources.items()}
    stream = [(m, [token for token, _, _ in tokens]) for m, tokens in spans.items()]
    counts = Counter()
    for module, index, code, decl, literal in review_references(stream):
        counts[code, decl] += 1
        ordinal = counts[code, decl]
        label = f"{decl}/{code}#{ordinal}"
        tokens = spans[module]
        token, start, end = tokens[index]
        if not literal and tokens[index-1][0] == "{" and tokens[index+1][0] == "with":
            # Annotate the updated review, since overriding its message can erase an inner tag.
            start = tokens[index-1][1]
            depth = 1
            for part, _, end in tokens[index+2:]:
                depth += int(part == "{") - int(part == "}")
                if depth == 0:
                    break
            token = sources[module][start:end]
        yield label, (code, decl, ordinal), module, start, end, token, literal


def instrument(root, work):
    project = root.parents[2]
    for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        shutil.copy2(project / name, work / name)
    sources = dict(evaluator_sources(root / "Main.lean"))
    labels = {}
    edits = defaultdict(list)
    for label, key, module, start, end, token, literal in review_locations(sources):
        labels[label] = key
        expr = f'(witnessReview "{label}")' if literal else f'(witnessAt "{label}" {token})'
        edits[module].append((start, end, expr))
    for module, source in sources.items():
        for start, end, expression in reversed(edits[module]):
            source = source[:start] + expression + source[end:]
        if module == root / "Review.lean":
            start = source.index("/-- Smallest positive unit multiplier")
            source = source[:start] + MARKERS + "\n" + source[start:]
        dest = work / module.relative_to(project)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(source)
    return labels


def strip_witnesses(value, labels, seen):
    if isinstance(value, list):
        for item in value:
            strip_witnesses(item, labels, seen)
    elif isinstance(value, dict):
        code = value.get("code")
        diagnostic = all(isinstance(value.get(k), str) for k in ("code", "authority", "kind"))
        if diagnostic and not any(isinstance(value.get(k), str) and TAG in value[k] for k in ("reason", "message")):
            raise ValueError(f"public review without a source tag: {value}")
        for field, text in value.items():
            if field in ("reason", "message") and isinstance(text, str) and TAG in text:
                reason, _, tagged = text.rpartition(TAG)
                label = tagged.removesuffix("]")
                if label not in labels or labels[label][0] != code or TAG in reason:
                    raise ValueError(f"unmatched public witness {label} for {code}")
                seen.add(label)
                value[field] = reason
            else:
                strip_witnesses(text, labels, seen)


@contextmanager
def compare_cli(work, labels):
    original = check_cli.cli_json
    binary = work / ".lake/build/bin/corp351"
    seen = set()
    transactions = 0

    def compare(command, **kwargs):
        nonlocal transactions
        expected = original(command, **kwargs)
        if not check_cli.is_assessment(command):
            return expected
        actual = json.loads(subprocess.check_output([binary, *command[1:]], **kwargs))
        strip_witnesses(actual, labels, seen)
        if actual != expected:
            raise ValueError(f"instrumented result differs from production for {kwargs.get('input')}")
        transactions += 1
        return expected

    check_cli.cli_json = compare
    try:
        yield seen
    finally:
        check_cli.cli_json = original
    print(f"{transactions} public assessments matched production; {len(seen)}/{len(labels)} review sites emitted")


@contextmanager
def witness_run(root, lake):
    with tempfile.TemporaryDirectory(prefix="corp351-witnesses-") as directory:
        work = Path(directory)
        labels = instrument(root, work)
        subprocess.run([lake, "build", "corp351"], cwd=work, check=True)
        with compare_cli(work, labels) as seen:
            yield labels, seen


def documented(plan, labels):
    """For a singleton use, the ordinary diagnostic witness already fixes the site."""
    by_decl = defaultdict(set)
    by_code = Counter(code for code, _, _ in labels.values())
    for line in plan.splitlines():
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) != 5 or cells[1] not in KINDS:
            continue
        code = cells[0].strip("`")
        observed = "Public output unobserved." not in cells[3]
        for decl, count, evidence in SITE_COUNT.findall(cells[3]):
            if by_code[code] == 1 or not observed:
                if evidence:
                    raise ValueError(f"redundant or contradictory witness list for {decl}/{code}")
                if observed:
                    by_decl[code, decl].add(1)
                continue
            if not evidence:
                raise ValueError(f"missing site outcomes for {code}, {decl}")
            if evidence == "none":
                continue
            for item in evidence.split(","):
                ends = re.split("[-–]", item)
                first, last = int(ends[0]), int(ends[-1])
                if not 1 <= first <= last <= int(count):
                    raise ValueError(f"invalid witness range {item} for {decl}/{code}")
                sites = range(first, last + 1)
                if not by_decl[code, decl].isdisjoint(sites):
                    raise ValueError(f"duplicate witness in {decl}/{code}: {item}")
                by_decl[code, decl].update(sites)
    return {label for label, (code, decl, n) in labels.items() if n in by_decl[code, decl]}


def check_witnesses(plan, labels, seen):
    expected = documented(plan, labels)
    if seen != expected:
        raise SystemExit(f"review-site drift: lost {sorted(expected-seen)}, newly observed {sorted(seen-expected)}")


def annotate(plan, labels, seen):
    """Prepare a proposed update for review without changing the working inventory."""
    counts = Counter(code for code, _, _ in labels.values())
    by_decl = defaultdict(list)
    for label in seen:
        code, decl, n = labels[label]
        by_decl[code, decl].append(n)
    out = []
    for line in plan.splitlines(keepends=True):
        cells = line.split("|")
        if len(cells) == 7 and cells[2].strip() in KINDS:
            code = cells[1].strip(" `")
            if counts[code] > 1 and "Public output unobserved." not in cells[4]:
                def replace(match):
                    decl, count = match.group(1, 2)
                    ns = sorted(by_decl[code, decl])
                    return f"`{decl}` ×{count} [" + (",".join(map(str, ns)) or "none") + "]"
                cells[4] = SITE_COUNT.sub(replace, cells[4])
                line = "|".join(cells)
        out.append(line)
    return "".join(out)


def list_unseen(root, plan, clause):
    sources = dict(evaluator_sources(root / "Main.lean"))
    sites = list(review_locations(sources))
    labels = {label: key for label, key, *_ in sites}
    seen = documented(plan, labels)
    selected = set()
    for line in plan.splitlines():
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) == 5 and cells[1] in KINDS:
            if clause == "all" or clause in [leaf.strip() for leaf in cells[4].split(",")]:
                selected.add(cells[0].strip("`"))
    clauses = {leaf for row in re.findall(r"<!-- clause (.*?) -->", plan) for leaf in row.split()}
    if clause != "all" and clause not in clauses:
        raise SystemExit(f"unknown statutory decision {clause}")
    missing = [(label, path, start) for label, (code, _, _), path, start, *_ in sites
               if code in selected and label not in seen]
    filing_sites = 0
    for label, path, start in missing:
        line = sources[path].count("\n", 0, start) + 1
        detail = ""
        if path.name == "FormationReporting.lean":
            filing_sites += 1
            detail = " [return attachment; publicFormationResponse_filing_independent]"
        print(f"{path.relative_to(root.parents[2])}:{line} {label}{detail}")
    print(f"{len(missing)} sites without a public witness, including {filing_sites} in the return attachment")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("--lake", help="Lake program for the pinned Lean toolchain")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--unseen", metavar="CLAUSE", help="list unwitnessed source locations from the inventory for one clause or all")
    mode.add_argument("--proposed-plan", type=Path, help="write a separate annotated copy for comparison")
    args = parser.parse_args()
    plan = args.plan.read_text()
    if args.proposed_plan and args.proposed_plan.resolve() == args.plan.resolve():
        parser.error("write the proposed coverage to a separate file")
    root = Path(__file__).resolve().parent
    if args.unseen:
        list_unseen(root, plan, args.unseen)
        return
    project = root.parents[2]
    lake = find_lake(project, args.lake)
    subprocess.run([lake, "build", "corp351"], cwd=project, check=True)
    with witness_run(root, lake) as (labels, seen):
        for suite in check_cli.PUBLIC_SUITES:
            suite(project / ".lake/build/bin/corp351")
    if args.proposed_plan:
        args.proposed_plan.write_text(annotate(plan, labels, seen))
    else:
        check_witnesses(plan, labels, seen)


if __name__ == "__main__":
    main()
