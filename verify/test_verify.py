"""Standalone Zero-Float pure-stdlib pytest suite for SelectiveEval."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from verify_selective_eval import (  # noqa: E402
    EXPECTED_BARREL_BYTES,
    EXPECTED_BARREL_LINES,
    EXPECTED_BARREL_SHA256,
    EXPECTED_MASTER_SHA256,
    EXPECTED_MATHLIB_REV,
    EXPECTED_STATEMENT_SHA256,
    MASTER_THEOREMS,
    MODULE_MANIFEST,
    PRIMARY_SOURCE_SCOPE,
    additive_energy4,
    answer_all_bin_thresh,
    answer_all_cont_thresh,
    blr_triple_density,
    clamped_potential,
    diam_sel,
    f2_dot,
    fwht_exact,
    kappa,
    kappa_star,
    kappa_star_sel,
    lorenz_dual_at,
    lorenz_tail_val,
    pinsker_selective_sample_lb,
    pos_part,
    rho_eff,
    robust_budget_bin,
    robust_budget_cont,
    robust_budget_naive,
    selective_risk,
    tail_coupling_gate,
    tree_descent_reject_prob,
    two_bin_farkas_dual,
    two_bin_lp_mat,
    two_bin_lp_rhs,
    u_minus,
    u_plus,
    verify_all,
    verify_farkas_refuted,
    worst_selective_risk_frac,
)

ALLOWED_ENGINE_IMPORTS = frozenset(
    {
        "__future__",
        "dataclasses",
        "fractions",
        "hashlib",
        "itertools",
        "json",
        "pathlib",
        "re",
        "time",
        "typing",
    }
)
FORBIDDEN_FLOAT_NAMES = frozenset({"float", "complex", "round"})


@pytest.fixture(scope="module")
def report() -> dict[str, Any]:
    """Run all 4 exact Zero-Float checks and the 11-module static Lean manifest audit."""
    return verify_all()


def _assert_no_float_values(obj: Any, path: str = "$") -> None:
    assert not isinstance(obj, float), f"Float found in JSON report at {path}: {obj!r}"
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_float_values(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_no_float_values(v, f"{path}[{idx}]")


def test_01_pure_stdlib_zero_float_ast_isolation() -> None:
    """Confirm verify_selective_eval.py uses pure stdlib only with strict Zero-Float AST."""
    fp = VERIFY_DIR.joinpath("verify_selective_eval.py")
    tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), f"Float literal at line {node.lineno}"
        assert not isinstance(node, ast.Div), "True-division '/' forbidden in exact verifier"
        if isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN_FLOAT_NAMES, f"Forbidden float helper {node.id!r}"
    assert roots.issubset(ALLOWED_ENGINE_IMPORTS), sorted(roots - ALLOWED_ENGINE_IMPORTS)


def test_02_manifest_11_modules_and_statement_purity(report: dict[str, Any]) -> None:
    """Verify exact SHA-256, line/byte counts, Lean 4.36 module headers, and proof-free Statement.lean."""
    assert len(MODULE_MANIFEST) == 11
    assert len(MASTER_THEOREMS) == 6
    lean = report["lean_static_audit"]
    assert lean["passed"] is True, lean["violations"]
    assert lean["module_count"] == 11
    assert lean["total_lines"] == 9_964
    assert lean["total_bytes"] == 516_569
    assert lean["barrel_lines"] == EXPECTED_BARREL_LINES == 24
    assert lean["barrel_bytes"] == EXPECTED_BARREL_BYTES == 962
    assert lean["barrel_sha256"] == EXPECTED_BARREL_SHA256
    assert lean["max_module_lines"] == 2_246
    assert lean["total_src_theorems"] == 208
    assert lean["statement_sha256"] == EXPECTED_STATEMENT_SHA256
    assert lean["master_sha256"] == EXPECTED_MASTER_SHA256
    stmt = lean["statement_module_purity"]
    assert stmt["lines"] == 819
    assert stmt["bytes"] == 48_945
    assert stmt["import_count"] == 8
    assert stmt["exact_imports"] is True
    assert stmt["mathlib_only_imports"] is True
    assert stmt["forbidden_statement_tokens"] == []
    assert stmt["zero_proofs"] is True
    assert lean["mathlib_manifest"]["rev"] == EXPECTED_MATHLIB_REV
    assert "heuristic" in PRIMARY_SOURCE_SCOPE["exploratory_solver_disclosure"]
    assert len(PRIMARY_SOURCE_SCOPE["open_boundaries"]) == 4


def test_03_main_thm1_clamped_potential_and_3regime_ipp(report: dict[str, Any]) -> None:
    """Verify Main Theorem 1: Psi_gamma, balanced tree descent, 3-regime IPP, and NV1/NV2."""
    t1 = report["checks"]["MainThm1_ClampedPotential_And_3Regime_SelectiveIPP"]
    assert t1["status"] == "PASS" and t1["passed"] is True
    assert t1["pointwise_psi_checks"] == 1014
    assert t1["tree_honest_m_checked"] == 9
    assert t1["tree_martingale_checks"] == 36
    assert t1["pstar_bernstein_chernoff_checks"] == 637
    assert t1["valid_sigma_pinsker_checks"] == 4
    assert t1["nv1_2kappa_star"] == "7/10"
    assert t1["nv1_2kappa"] == "4/5"
    assert t1["nv1_martingale_gap"] == "11/40"
    assert t1["nv1_pinsker_lb"] == "405/128"
    assert t1["nv2_sel_2kappa_star"] == "11/20"
    assert t1["nv2_sel_2kappa"] == "3/5"
    assert t1["nv2_blackout_risks"] == ["0", "1"]


def test_04_main_thm2_robust_boundaries_lorenz_farkas_and_2bin(report: dict[str, Any]) -> None:
    """Verify Main Theorem 2: B_bin < B_cont < B_naive, Lorenz-CVaR, universal 2-bin & Farkas."""
    t2 = report["checks"]["MainThm2_RobustBoundaries_LorenzFarkas_And_2Bin"]
    assert t2["status"] == "PASS" and t2["passed"] is True
    assert t2["split_grid_checks"] == 1296
    assert t2["constructive_attainment_checks"] >= 1000
    assert t2["lorenz_cvar_checks"] == 25
    assert t2["universal_2bin_family_checks"] >= 80
    assert t2["nv3_budgets"] == ["2/5", "13/25", "14/25"]
    assert t2["nv3_2bin_risks"] == ["29/55", "23/40", "27/40", "4/5"]
    assert t2["nv3_dilution_risk"] == "11/20"
    assert t2["nv3_farkas_rev050_margin"] == "3/220"
    assert t2["nv3_farkas_inf060_margin"] == "3/620"


def test_05_main_thm3_passive_amenability_and_f2_evenodd(report: dict[str, Any]) -> None:
    """Verify Main Theorem 3: passive amenability, F_2^d Walsh-Fourier, BLR hit, H_1 blackout & blindness."""
    t3 = report["checks"]["MainThm3_PassiveAmenability_And_F2_EvenOdd_Phase"]
    assert t3["status"] == "PASS" and t3["passed"] is True
    assert t3["passive_amenability_checks"] == 4
    assert t3["exhaustive_f2_d123_subsets"] == 273
    assert t3["subspace_sharpness_d1_5"] == 15
    assert t3["subspace_eq_hits_d123"] > 0
    assert t3["blr_f2_3_checks"] == 1488
    assert t3["nv4_blr_equality"] == "1/2"
    assert t3["h1_even_blackout_2_4_6"] == [0, 0, 0]
    assert t3["h1_e4_energy"] == "1/8"
    assert t3["affine_3q_checks"] == 64
    assert t3["codim2_blind_coset"] == [3, 7]


def test_06_direct_api_spot_checks() -> None:
    """Direct Zero-Float API spot checks across all exported primitives."""
    assert pos_part(Fraction(-1, 5)) == Fraction(0) and pos_part(Fraction(2, 5)) == Fraction(2, 5)
    assert u_minus(Fraction(1, 5), Fraction(1, 10)) == Fraction(0)
    assert u_plus(Fraction(1, 5), Fraction(9, 10)) == Fraction(1)
    assert clamped_potential(Fraction(1, 4), Fraction(1, 10)) == Fraction(1, 4)
    assert clamped_potential(Fraction(1, 4), Fraction(9, 10)) == Fraction(3, 4)
    assert kappa(Fraction(1, 5), Fraction(1, 4)) == Fraction(2, 5)
    assert kappa_star(Fraction(1, 5), Fraction(1, 4)) == Fraction(7, 20)
    assert rho_eff(Fraction(1, 5), Fraction(1, 10)) == Fraction(1, 8)
    assert kappa_star_sel(Fraction(1, 5), Fraction(1, 10), Fraction(1, 5)) == Fraction(11, 40)
    assert diam_sel(Fraction(3, 5), Fraction(1, 5), Fraction(0)) == Fraction(1)
    assert pinsker_selective_sample_lb(
        Fraction(1, 5), Fraction(1, 10), Fraction(1, 5), Fraction(0), Fraction(3, 5), Fraction(1, 4), Fraction(1, 4)
    ) == Fraction(405, 128)

    p3 = [Fraction(0), Fraction(1), Fraction(1, 2)]
    v3 = [Fraction(0), Fraction(0), Fraction(1, 2)]
    ez3 = tree_descent_reject_prob(
        v3,
        Fraction(1, 4),
        sum(p3, Fraction(0)),
        lambda _sv, lo_i, hi_i, _w: (
            sum(p3[lo_i : lo_i + (hi_i - lo_i) // 2], Fraction(0)),
            sum(p3[lo_i + (hi_i - lo_i) // 2 : hi_i], Fraction(0)),
        ),
    )
    assert ez3 == Fraction(1, 3)

    assert robust_budget_bin(Fraction(1, 10), Fraction(1, 5), Fraction(1, 10), Fraction(1, 5)) == Fraction(2, 5)
    assert robust_budget_cont(Fraction(1, 10), Fraction(1, 5), Fraction(1, 10), Fraction(1, 5)) == Fraction(13, 25)
    assert robust_budget_naive(Fraction(1, 10), Fraction(1, 5), Fraction(1, 10), Fraction(1, 5)) == Fraction(14, 25)
    assert answer_all_cont_thresh(Fraction(1, 5), Fraction(1, 5), Fraction(1, 4)) == Fraction(-1, 5) < Fraction(0)
    assert answer_all_bin_thresh(Fraction(1, 2), Fraction(1, 5), Fraction(1, 4)) == Fraction(2, 15)

    ps, vs = [Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 5), Fraction(4, 5)]
    assert lorenz_tail_val(ps, vs, Fraction(0), Fraction(1, 2)) == lorenz_dual_at(
        ps, vs, Fraction(0), Fraction(1, 2), Fraction(4, 5)
    )
    assert worst_selective_risk_frac(
        [Fraction(7, 20), Fraction(3, 20), Fraction(1, 2)],
        [Fraction(0), Fraction(1), Fraction(7, 20)],
        [0, 0, 1],
        [Fraction(13, 20), Fraction(1)],
        Fraction(1, 4),
        Fraction(0),
    ) == Fraction(29, 55)
    assert verify_farkas_refuted(
        two_bin_lp_mat(Fraction(3, 10), Fraction(7, 20), Fraction(1, 2)),
        two_bin_lp_rhs(),
        two_bin_farkas_dual(Fraction(3, 10), Fraction(5, 44), Fraction(3, 22), Fraction(3, 220)),
    ) == Fraction(3, 220)

    gate4 = tail_coupling_gate([Fraction(1, 4)] * 4, Fraction(1, 2), {0, 1})
    assert selective_risk([Fraction(1, 4)] * 4, [Fraction(0), Fraction(0), Fraction(1), Fraction(1)], gate4) == Fraction(1)
    assert fwht_exact([Fraction(0), Fraction(1), Fraction(1), Fraction(1)]) == [
        Fraction(3, 4), Fraction(-1, 4), Fraction(-1, 4), Fraction(-1, 4)
    ]
    assert blr_triple_density(2, 0b1110) == Fraction(3, 8)
    assert additive_energy4(3, 0b10101010) == Fraction(1, 8)
    assert f2_dot(3, 7) == 0 and f2_dot(3, 1) == 1


def test_07_nonvacuity_and_zero_float_json_report(report: dict[str, Any]) -> None:
    """Verify all 5 Non-Vacuity witnesses, JSON serialization, max_abs_error == 0, and Zero-Float output."""
    nv = report["checks"]["NonVacuity_5_Witnesses"]
    assert nv["status"] == "PASS" and nv["passed"] is True
    assert nv["witness_count"] == 5
    assert nv["witnesses"]["NV1_open_range_and_pinsker"]["pinsker_lb"] == "405/128"
    assert nv["witnesses"]["NV2_selective_blackout_and_interior"]["fin4_risks"] == ["0", "1"]
    assert nv["witnesses"]["NV3_split_2bin_and_farkas"]["farkas_rev050_margin"] == "3/220"
    assert nv["witnesses"]["NV3_split_2bin_and_farkas"]["farkas_inf060_margin"] == "3/620"
    assert nv["witnesses"]["NV4_f2_sharpness_blr_and_blindness"]["blr_exact_hit"] == "1/2"
    assert nv["witnesses"]["NV5_passive_amenability_2x"]["risk_diff"] == "1"

    assert report["status"] == "PASS"
    assert report["passed"] is True
    assert report["max_abs_error"] == "0"
    assert report["checks_passed"] == 4
    assert report["checks_total"] == 4
    assert isinstance(report["wall_time_ms"], int)
    _assert_no_float_values(report)
    decoded = json.loads(json.dumps(report))
    assert decoded["status"] == "PASS" and decoded["max_abs_error"] == "0"
    _assert_no_float_values(decoded)
