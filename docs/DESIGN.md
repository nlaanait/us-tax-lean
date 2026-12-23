# Design Document: `us-tax-lean` & Upstream Integration into `global-law`

## 1. Objective

The goal of `us-tax-lean` is to complete a rigorous, executable Lean 4 formalization of a focused area of US federal tax law—starting with **Internal Revenue Code § 351** (corporate formations, control under § 368(c), boot recognition, assumed liabilities under § 357, basis under §§ 358 and 362, investment-company exclusions, court-ordered plans, nonqualified preferred stock, and cross-provision interactions with §§ 304, 355/356, 367, 453, 83, 91, and 1059)—and then **contribute the completed work back to [`lexifina/global-law`](https://github.com/lexifina/global-law)** alongside a proposed submodule refactoring.

Every rule is backed by:
- **Zero-`sorry` Lean 4 proofs** verified against standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) via [`ProofAudit.lean`](../LegalProofs/USTax/Corporate/ProofAudit.lean).
- **An executable JSON evaluator (`corp351`)** compiled directly from the Lean formalization.
- **Automated differential, mutation, and inventory audits** ensuring that every statutory clause, diagnostic code, and counterexample stays synchronized with the specification in [`351-lean-complete-implementation-plan.md`](351-lean-complete-implementation-plan.md).

---

## 2. Why Develop Standalone First

`lexifina/global-law` already separates each jurisdiction's statutory text into dedicated submodules (`lexifina/<country>-law`), recognizing that different legal corpora should not share one monolithic git history. However, `lean-proofs/` inside `global-law` currently remains bundled in the monorepo alongside multi-country code, generated assets, and large binary/HTML artifacts.

In practice, developing a deep Lean formalization directly inside that monorepo causes avoidable friction:
- Even with `--filter=blob:none` partial clones, pushing a single ~2.3 MB Lean feature commit enumerates ~55k objects and transfers >230 MiB.
- CI, Lake builds, and git history for US federal tax law are coupled to unrelated jurisdictions (French tax, comparative multi-country systems, etc.).
- Reviewing a focused contribution like IRC § 351 is harder when mixed into a massive repository tree.

Extracting `LegalProofs/USTax` and its minimal internal dependencies (`TaxCode`, `LegalProofs/Basic.lean`, `LegalProofs/Calendar.lean`) into `us-tax-lean` yields an ~10 MB repository with zero external Lake dependencies, fast clones/pushes, clean history, and dedicated CI.

---

## 3. Upstream Contribution & Proposed `global-law` Submodule Refactoring

`us-tax-lean` is deliberately structured so that upstreaming back into `lexifina/global-law` requires zero namespace surgery:

| Design Choice | Rationale for Upstream Compatibility |
|---|---|
| **Unchanged Lean namespaces** (`LegalProofs.USTax.*`, `TaxCode.*`) | Allows `global-law` to consume this package directly without rewriting any `import` paths. |
| **Distinct Lake package name** (`name = "us_tax_lean"` in `lakefile.toml`) | Prevents a package-name collision if `global-law`'s `LegalProofs` package mounts `us-tax-lean` as a Lake path dependency (`[[lean_lib]]` names remain `LegalProofs` and `TaxCode`). |
| **Zero external Lake dependencies** (`lake-manifest.json` has `"packages": []`, pinned `leanprover/lean4:v4.35.0`) | Eliminates version conflicts and keeps builds reproducible offline and in CI. |
| **MIT + NO CLAUDE License (`MITNC-1.0`)** (`LICENSE`) | Permissive MIT-style terms (`LicenseRef-MITNC-1.0`) for `us-tax-lean`; upstream files extracted from `lexifina/global-law` (`b0b1acddd6f`) retain their CC0 1.0 Universal attribution (any future upstream contribution to `lexifina/global-law` would be contributed under its CC0 1.0 terms). |

### Proposed `global-law` Refactoring Pattern

Mirror the existing `lexifina/<country>-law` statutory-text submodule layout for Lean formalizations—splitting `lean-proofs/` into jurisdiction-scoped repositories (e.g., `us-tax-lean`, `fr-tax-lean`) mounted as git submodules / Lake dependencies inside `global-law`. That keeps `global-law` as the curated global index while giving each jurisdiction fast dev/CI loops, independent release cadences, and a much smoother contributor experience.

---

## 4. Current Status & Roadmap

- **Verified baseline:** 9,308 compiled corporate theorem declarations checked with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); 45 IRC § 351 statutory clauses accounted for across 546 Lean diagnostics (1,095 consuming references), 119 production mutation sites, 75 paired input distinctions (`0` open), 61 public result constructors, and 27 public CLI regression suites.
- **Remaining work before V1 release:** Close the remaining cross-provision edge-case implementation gaps (28 substantive gap codes across 74 diagnostic/declaration pairs and 187 references: 19 determination, 0 isolation, 9 downstream; Waves 18–25 closed the settled domestic corporate-reorganization and bankruptcy-plan work in `#7`) and release gates (`G4`–`G8`) tracked in [`351-lean-complete-implementation-plan.md`](351-lean-complete-implementation-plan.md), then propose the upstream PR + submodule RFC to `lexifina/global-law`.
