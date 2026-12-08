# Verification Report — ARR-2026-627PF1B4KK9VTRYT (Version 2)

- **Record:** `ARR-2026-627PF1B4KK9VTRYT` (v2)
- **Repository:** `https://github.com/lluiseriksson/lattice-gauge-block-coercivity-v2`
- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` (standalone Init-only, zero Mathlib)
- **Compiler Flags:** `-DwarningAsError=true`
- **Audited Lean Declarations:** 36 theorems in `lean/LatticeGaugeBlockCoercivity.lean`
- **Axiom Audit (`lean/AuditAxioms.lean`):** Strictly within `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `native_decide`, 0 custom axioms, 0 warnings.
- **Zero-Float Exact Python/SymPy Suite:**
  - `src/ast_zero_float_audit.py`: PASS (0 float literals, 0 `float()` calls, 0 float-library imports in `src/exact_verify.py` and `tests/test_lattice_gauge_coercivity.py`).
  - `src/exact_verify.py`: 7/7 exact symbolic/rational suites PASS (`data/exact_benchmarks.json`).
  - `pytest -W error -v`: 8/8 tests PASS.
- **PDF Presentation & Hygiene Audit:**
  - `check_pdf_presentation.py --pdf paper.pdf --arr-id ARR-2026-627PF1B4KK9VTRYT`: PASS (0 errors).
  - Page-1 vertical left-margin bold `AIRR.SCIENCE` stamp verified.
  - Zero legacy-archive references across all repository and PDF text.
