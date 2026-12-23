# `us-tax-lean`

[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0-red.svg)](LICENSE)

Lean 4 formalization and executable verification suite for US federal tax law—focused on completing the formalization of **IRC § 351 (corporate formations and related provisions)** before contributing it back to [`lexifina/global-law`](https://github.com/lexifina/global-law) under a proposed jurisdiction-submodule architecture.

See [**Design Document (`docs/DESIGN.md`)**](docs/DESIGN.md) for our project objective, standalone extraction rationale, and upstream `global-law` submodule refactoring proposal, and [**§ 351 Implementation & Completeness Plan (`docs/351-lean-complete-implementation-plan.md`)**](docs/351-lean-complete-implementation-plan.md) for the clause-by-clause statutory inventory and release checklist.

## Quickstart

Requires Lean `v4.35.0` (pinned in [`lean-toolchain`](lean-toolchain); zero external Lake/Mathlib dependencies) and Python 3.

```sh
# 1. Build the US tax library, corp351 CLI evaluator, and Lean test modules
lake build +LegalProofs.USTax corp351 CorporateTaxTests

# 2. Verify all corporate theorems depend only on standard Lean axioms
lake env lean LegalProofs/USTax/Corporate/ProofAudit.lean

# 3. Check statutory inventory, diagnostics, and mutation site alignment
python3 LegalProofs/USTax/Corporate/check_inventory.py docs/351-lean-complete-implementation-plan.md

# 4. Run the full corp351 JSON CLI regression suite
python3 LegalProofs/USTax/Corporate/check_cli.py .lake/build/bin/corp351
```

## Repository Layout

- `LegalProofs/USTax/Corporate/` — IRC § 351 formalization (`Formation.lean`, `FormationSpec.lean`, `ExactFormation.lean`, etc.), `corp351` CLI (`Main.lean`), `ProofAudit.lean`, and Python verification/mutation suites (`check_*.py`).
- `LegalProofs/USTax/` — Foundational US federal tax modules (`Entity/`, `Estate/`, `Family/`, `Hunt/`, `Retirement/`, `TaxCourt/`, `Trusts/`, `WashSale/`).
- `TaxCode/` — Title 26 drafting checks (`taxcheck`) and Form 1040 / individual tax base imported by `USTax`.
- `docs/DESIGN.md` — Project objective and upstream `global-law` submodule proposal.
- `docs/351-lean-complete-implementation-plan.md` — Detailed § 351 statutory inventory, diagnostic corpus, and release gates.

## License & Upstream Attribution

Licensed under the **MIT + NO CLAUDE License (MITNC-1.0)** (`LicenseRef-MITNC-1.0`; see [`LICENSE`](LICENSE)).

The `TaxCode/` library, `LegalProofs/Basic.lean`, `LegalProofs/Calendar.lean`, and the foundational `LegalProofs/USTax/` modules (outside `LegalProofs/USTax/Corporate/`) were extracted from [`lexifina/global-law`](https://github.com/lexifina/global-law) at commit `b0b1acddd6f`, which is dedicated to the public domain under CC0 1.0 Universal.
