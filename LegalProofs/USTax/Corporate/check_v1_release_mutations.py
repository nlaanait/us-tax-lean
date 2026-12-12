"""Build three isolated source mutations and test them through the public JSON CLI."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_inventory import evaluator_sources, find_lake


def evaluate(binary, txn):
    return json.loads(subprocess.check_output([binary], input=json.dumps(txn), text=True))


def public_cases(binary):
    base = json.loads(subprocess.check_output([binary, "--example"]))
    seller, = base["parties"]
    seller.update(stockValue=100, cash=0)
    seller["lots"][0].update(value=100, basis=30)
    base["holdings"] = [dict(owner=i, stockClass=0, shares=n, votesPerShare=1)
                        for i, n in [(0, 80), (1, 20)]]
    split = deepcopy(base)
    party, = split["parties"]
    sale = dict(party["lots"][0], id=1, value=40, basis=10)
    party["lots"].append(sale)
    schedule = [dict(lot=i, principal=face, qualifyingDebt=0, otherDebt=0, sellingCosts=0,
                     recapture=0, method="eligible",
                     receipts=[dict(date=20270630, principal=face, interestIncome=0)] if face else [])
                for i, face in [(0, 0), (1, 20)]]
    party.update(cash=20, otherBoot=20, purchaseNote=dict(due=20270630, useProposed351=True, lots=schedule),
                 operatingPurchaseDebt=dict(recourseAssumed=0, nonrecourseSubjectTo=0, purchasedLots=[1]))
    bad_filing = dict(base, reporting=dict(
        acquirer=dict(name="Buyer", ownReturn=7),
        transferors=[dict(owner=0, taxpayer=dict(name="Seller", ownReturn=None))],
        classes=[dict(stockClass=0, valuePerShare=1, venue="neither")], rulings=[],
        completeAttachmentsOn=[], grandfatheredAgreement=False))
    return base, split, bad_filing


def qualifies(result):
    return result.get("status") == "qualified" and result["postings"][0]["exchangeGain"]["total"] == 0


def split_once(result):
    if result.get("status") != "operatingAssetPurchase" or not qualifies(result["companion"]):
        return False
    purchase, = result["purchases"]
    retained, = result["companion"]["postings"]
    return [row["lot"] for row in purchase["installment"]] == [1] and retained["installment"] == []


def filing_isolated(result):
    return qualifies(result) and result.get("reporting", {}).get("code") == "reportIdentity"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", help="Lake program for the pinned Lean toolchain")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    project = root.parents[2]
    lake = find_lake(project, args.lake)
    binary = project / ".lake/build/bin/corp351"
    base, split, missing = public_cases(binary)
    old_filing = "    let output := response.toJson"
    broken_filing = '''    let output := match response.filing with
      | some f => if (f.getObjVal? "code").isOk then f else response.toJson
      | none => response.toJson'''
    cases = [
        ("control at 80%", "Investment", "5 * votes group < 4 * votes table",
         "5 * votes group ≤ 4 * votes table", base, qualifies),
        ("note allocated twice", "Formation", "otherBoot := p.otherBoot-saleBoot, debt := p.debt-debt",
         "otherBoot := p.otherBoot, debt := p.debt-debt", split, split_once),
        ("filing suppresses tax determination", "Main", old_filing, broken_filing, missing, filing_isolated),
    ]
    for label, _, _, _, txn, passes in cases:
        baseline = evaluate(binary, txn)
        if not passes(baseline):
            raise AssertionError(f"{label}: baseline failed: {baseline}")
    sources = dict(evaluator_sources(root / "Main.lean"))
    with tempfile.TemporaryDirectory(prefix="corp351-v1-mutations-") as temp:
        work = Path(temp)
        for name in ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]:
            shutil.copy2(project / name, work / name)
        # Build the mutation executables without optimizing generated C,
        # replacing any package-level setting so the TOML key stays unique.
        manifest = work / "lakefile.toml"
        package = re.sub(r"^moreLeancArgs\s*=.*\n", "", manifest.read_text(), flags=re.M)
        manifest.write_text('moreLeancArgs = ["-O0"]\n' + package)
        for path, contents in sources.items():
            dest = work / path.relative_to(project)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(contents)
        for label, module, old, new, txn, passes in cases:
            path = root / (module + ".lean")
            dest = work / path.relative_to(project)
            original = sources[path]
            if original.count(old) != 1:
                raise AssertionError(f"{label}: source location changed")
            dest.write_text(original.replace(old, new))
            subprocess.run([lake, "build", "corp351"], cwd=work, check=True)
            outcome = evaluate(work / ".lake/build/bin/corp351", txn)
            if passes(outcome):
                raise AssertionError(f"{label}: public test accepted the mutation")
            print(f"Public regression rejected {label}", flush=True)
            dest.write_text(original)


if __name__ == "__main__":
    main()
