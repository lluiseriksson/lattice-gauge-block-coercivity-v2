# Fourier Transverse Modes, Exact Brillouin-Fiber Spectrum, and the Rescaling Dichotomy for Flat Lattice Gauge Block Forms

**AIRR.SCIENCE Record:** [ARR-2026-627PF1B4KK9VTRYT](https://airr.science/papers/ARR-2026-627PF1B4KK9VTRYT/) (Version 2, December 2026)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** Manuscript CC-BY-4.0 · Code MIT · Data & Metadata CC0-1.0

## Overview

This repository contains the complete self-contained Version 2 upgrade of AIRR.SCIENCE record `ARR-2026-627PF1B4KK9VTRYT`, including:

- **Manuscript (`paper.tex`, `paper.pdf`, `references.bib`, `figures/`):** Complete proofs of the discrete periodic Weitzenböck identity, gauge-covariance intertwining $Q_L \circ D_0 = D_0^{\mathrm{coarse}} \circ \overline{Q}_L$, exact Brillouin-zone rank-1 diagonalization, $4\times$ sharper staggered-block Neumann cosine obstruction for even $N'$, dimension-/volume-/block-uniform coercivity of the coarse-unit rescaled operator $\widetilde{H}_{L,\alpha} = L^2 K_0 + \alpha L^{d-2} Q_L^* Q_L$, the exact two-sided $\Theta(L^{-2})$ law in $d=4$, and $(d,L,N',m)$-uniform Combes–Thomas exponential localization.
- **Standalone Zero-Mathlib Lean 4.36.0 Formalization (`lean/`):** 37 audited theorems in `lean/LatticeGaugeBlockCoercivity.lean` + `lean/AuditAxioms.lean` (`-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).
- **AST-Audited Zero-Float Exact Python/SymPy Verification (`src/`, `tests/`):** Strictly zero-float rational/symbolic verification (`src/ast_zero_float_audit.py`, `src/exact_verify.py`, 7 suites, `8/8 pytest -W error`).

## Quick Reproduction

```bash
# 1. Build and axiom-audit Lean 4.36.0 (Init-only, zero Mathlib)
cd lean
lean -DwarningAsError=true -o LatticeGaugeBlockCoercivity.olean LatticeGaugeBlockCoercivity.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. Run AST zero-float audit, exact SymPy verifier, and pytest
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```

## Citation

> **Lluis Eriksson**, *Fourier Transverse Modes, Exact Brillouin-Fiber Spectrum, and the Rescaling Dichotomy for Flat Lattice Gauge Block Forms*, AIRR.SCIENCE Record [ARR-2026-627PF1B4KK9VTRYT](https://airr.science/papers/ARR-2026-627PF1B4KK9VTRYT/) (v2, December 2026).
