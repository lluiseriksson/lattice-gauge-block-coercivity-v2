"""Zero-Float Pytest Suite for ARR-2026-627PF1B4KK9VTRYT (Version 2)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    violations = ast_zero_float_audit.run_audit(ROOT)
    assert violations == [], f"Zero-float AST violations: {violations}"


def test_weitzenbock_and_plaquette_convention() -> None:
    res = exact_verify.verify_weitzenbock_and_plaquette_convention()
    assert res["passed"] is True
    assert len(res["cases"]) == 4


def test_intertwining_and_kernels() -> None:
    res = exact_verify.verify_intertwining_and_kernels()
    assert res["passed"] is True
    assert len(res["cases"]) == 5


def test_transverse_witnesses_and_factor4() -> None:
    res = exact_verify.verify_transverse_witnesses_and_factor4()
    assert res["passed"] is True
    assert len(res["records"]) == 5


def test_brillouin_fiber_rank1_and_parseval() -> None:
    res = exact_verify.verify_brillouin_fiber_rank1_and_parseval()
    assert res["passed"] is True
    assert len(res["cases"]) == 3


def test_exact_hard_constraint_eigenvalues() -> None:
    res = exact_verify.verify_exact_hard_constraint_eigenvalues()
    assert res["passed"] is True
    assert len(res["cases"]) == 4


def test_uniform_rescaled_coercivity_and_d4_law() -> None:
    res = exact_verify.verify_uniform_rescaled_coercivity_and_d4_law()
    assert res["passed"] is True
    assert res["discriminant_zero"] is True
    assert res["sos_completion_zero"] is True


def test_combes_thomas_bounds() -> None:
    res = exact_verify.verify_combes_thomas_bounds()
    assert res["passed"] is True
    assert len(res["rows"]) == 5
