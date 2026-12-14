"""Pure-stdlib Zero-Float exact verification suite for SelectiveEval.

Standalone original study: "Certifiable Black-Box Selective Evaluation: Closing the
Evaluator-Mismatch Interactive Gap, Robust Feasibility Polytopes, and Even-Odd
Self-Correction Phase Transitions" (Yoon-Jong Lee, 2026), conservatively extending:
  - A1: Kunal Talwar, "Toward a theory of Evaluability", NeurIPS 2026 (arXiv:2611.10996v1)
  - A2: Geoffroy Couteau, Nikolas Melissaris, Tamara Paris, "Interactive Proofs of
        Proximity for Model Evaluation" (arXiv:2609.32007v2)
  - A3: Varun Kotte, "When Can Risk Control Certify LLM Outputs? Feasibility under
        Abstention Budgets" (arXiv:2606.29054v3)

Zero external runtime dependencies (Python 3.10+ standard library only), strict
Zero-Float arithmetic (exact int and fractions.Fraction, max_abs_error == "0"),
and 11-module + barrel static Lean 4.36.0 manifest & hygiene audit.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import re
import time
from typing import Any, Callable, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
EXPECTED_PACKAGE_NAME = "selective_eval_certification"
EXPECTED_BARREL_LINES = 24
EXPECTED_BARREL_BYTES = 962
EXPECTED_BARREL_SHA256 = "59f5ae5bc467c1aad9747a78fa14f2eff6938ac777b680cd7a39803e67d48c21"
EXPECTED_STATEMENT_SHA256 = "011a4eeff1a1c0468db7030eaf3bd9b3321ed98e0363e98a651caf2f3a2d7224"
EXPECTED_MASTER_SHA256 = "23c17f6ba35a0ccac6edf979ccd351f8f4407e8006c3ff3bd22e5511c8bdcf4a"

STATEMENT_ONLY_IMPORTS: tuple[str, ...] = (
    "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Mathlib.Algebra.Order.Floor.Ring",
    "Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "Mathlib.Data.Finset.Card",
    "Mathlib.Data.Fintype.BigOperators",
    "Mathlib.Data.Fintype.Pi",
    "Mathlib.Data.Nat.Log",
    "Mathlib.Data.ZMod.Basic",
)

MASTER_THEOREMS: tuple[str, ...] = (
    "mainTheorem1Spec",
    "mainTheorem2Spec",
    "mainTheorem3Spec",
    "mainTheorem4Spec",
    "selectiveEvalMaster",
    "selectiveEval_universal_summary",
)

FORBIDDEN_LEAN_TOKENS: tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "csimp",
    "partial",
    "initialize",
    "builtin_initialize",
    "run_cmd",
    "opaque",
    "macro",
    "macro_rules",
    "syntax",
    "maxHeartbeats",
)

_Z = Fraction(0)
_ONE = Fraction(1)
_HALF = Fraction(1, 2)


@dataclass(frozen=True)
class ModuleSpec:
    name: str
    lines: int
    bytes: int
    sha256: str
    src_theorems: int

    @property
    def rel_path(self) -> str:
        return f"SelectiveEval/{self.name}.lean"


MODULE_MANIFEST: tuple[ModuleSpec, ...] = (
    ModuleSpec("Statement", 819, 48945, EXPECTED_STATEMENT_SHA256, 0),
    ModuleSpec("ClampedDescent", 810, 39781, "6d1f5baee465d5ce5b8a3111e0e7275dfbe2eb3bdae3f84d464ffbc7d57d0cc4", 28),
    ModuleSpec("FiniteConcentration", 1300, 69746, "d982ed6d2b88b7006421987cafe7517fc60f4e83decc1ef999e82363ee51defd", 27),
    ModuleSpec("IPPPhaseTransition", 2246, 124998, "43d6a443f87f962ff8175ce9d75b15fae457b19d531ed14ea0a6b52ace203cca", 35),
    ModuleSpec("RobustBoundaries", 1411, 65876, "d68810c75eaaf881659618c13b1967026317910192d5663f1f8f856ba0df03cf", 20),
    ModuleSpec("KBinFarkasLP", 1071, 53871, "eb6e398a8cdb4a04be5b38b76e2b68e96dcbef361afa2e773aa7cfc3a33a8dd0", 14),
    ModuleSpec("PassiveAmenability", 395, 20162, "a90cf08ff298df4ed5a09a82982536c029eb74dc3ea41904b73ddb2a21ba7703", 9),
    ModuleSpec("F2FourierCore", 518, 23382, "7eb8bc635507651932c8f572d9f14d97c2dd911520a23b54d508383331317c37", 41),
    ModuleSpec("SelfCorrectionPhase", 671, 32392, "8b94eab7b2fd0db8f43108655c910b6c1f34e15b2912867889faeb4177fb7ac8", 15),
    ModuleSpec("Witnesses", 608, 30832, "550d91859fb8ba7c97155506e90454f2cef2ff5756fe6baae2deedceae35d2a1", 13),
    ModuleSpec("Master", 115, 6584, EXPECTED_MASTER_SHA256, 6),
)

OPEN_BOUNDARIES: tuple[str, ...] = (
    "Tightening the verifier query lower bound in the gamma > 0 interior (A2 Cor. B.6(4)): clamped analysis closes the gap threshold g > 2*kappa* and sample complexity Theta(ln(1/delta)/(eta*)^2) for all (rho, gamma) while cutting queries by (1 - 2*gamma), whereas matching query lower bounds in gamma/eta* remain open.",
    "Adaptive or online evaluator disagreement and hidden abstention gates: following A2 Sec. 4.2, evaluators (f_P, f_V) are fixed non-adaptively before protocol execution and abstention phi(x) is publicly observable; online adversarial evaluators or hidden gates remain open.",
    "Beyond linear parity self-correctors and non-coset worst-case 3-query recovery: Main Theorem 3 establishes universal E_4(A) > 0 additive energy and exact pointwise 3-query affine coset recovery, while worst-case non-coset 3-query recovery and higher-degree or real-valued self-correctors (A1 Sec. 8) remain open.",
    "Finite-sample statistical calibration of the K-bin robust LP: Main Theorem 2 characterizes exact population and empirical LP feasibility and algebraic Farkas duality; combining K-bin robust LPs with finite-sample confidence envelopes under simultaneous distribution shift remains open.",
)

PRIMARY_SOURCE_SCOPE: dict[str, Any] = {
    "title": "Certifiable Black-Box Selective Evaluation: Closing the Evaluator-Mismatch Interactive Gap, Robust Feasibility Polytopes, and Even-Odd Self-Correction Phase Transitions",
    "anchors": {
        "A1": {"author": "Kunal Talwar", "venue": "NeurIPS 2026", "arxiv_id": "arXiv:2611.10996v1"},
        "A2": {"authors": "Geoffroy Couteau, Nikolas Melissaris, Tamara Paris", "arxiv_id": "arXiv:2609.32007v2"},
        "A3": {"author": "Varun Kotte", "arxiv_id": "arXiv:2606.29054v3"},
    },
    "exploratory_solver_disclosure": (
        "During preliminary hypothesis discovery (not shipped as proof evidence), exploratory "
        "exact rational LP and Farkas scripts were used solely for heuristic candidate-parameter "
        "search prior to exact verification. Every check in verify/verify_selective_eval.py uses "
        "100% Python standard library Zero-Float arithmetic (max_abs_error = 0), and every theorem "
        "is proved in the Lean 4.36.0 kernel."
    ),
    "open_boundaries": OPEN_BOUNDARIES,
}


# --- Pure-Stdlib Zero-Float Mathematical Primitives ---


def _fdiv(a: Fraction | int, b: Fraction | int) -> Fraction:
    fa, fb = Fraction(a), Fraction(b)
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def pos_part(x: Fraction) -> Fraction:
    return x if x > _Z else _Z


def u_minus(gamma: Fraction, v: Fraction) -> Fraction:
    return pos_part(v - gamma)


def u_plus(gamma: Fraction, v: Fraction) -> Fraction:
    return _ONE if v + gamma > _ONE else v + gamma


def clamped_potential(gamma: Fraction, v: Fraction) -> Fraction:
    hi = _ONE - gamma
    t = hi if v > hi else v
    return gamma if t < gamma else t


def kappa(rho: Fraction, gamma: Fraction) -> Fraction:
    return rho + (_ONE - rho) * gamma


def kappa_star(rho: Fraction, gamma: Fraction) -> Fraction:
    return rho + (_ONE - 2 * rho) * gamma


def rho_eff(beta: Fraction, rho: Fraction) -> Fraction:
    r = _fdiv(rho, _ONE - beta)
    return _ONE if r > _ONE else r


def kappa_star_sel(beta: Fraction, rho: Fraction, gamma: Fraction) -> Fraction:
    return kappa_star(rho_eff(beta, rho), gamma)


def diam_sel(beta: Fraction, rho: Fraction, gamma: Fraction) -> Fraction:
    return 2 * kappa_star_sel(beta, rho, gamma) if (beta < _ONE - 2 * rho and gamma < _HALF) else _ONE


def selective_risk(probs: Sequence[Fraction], losses: Sequence[Fraction], gate: Sequence[Fraction]) -> Fraction:
    return _fdiv(
        sum((p * l * phi for p, l, phi in zip(probs, losses, gate)), _Z),
        sum((p * phi for p, phi in zip(probs, gate)), _Z),
    )


def tree_descent_reject_prob(
    vals: Sequence[Fraction],
    gamma: Fraction,
    w: Fraction,
    split_fn: Callable[[Sequence[Fraction], int, int, Fraction], tuple[Fraction, Fraction]],
    offset: int = 0,
) -> Fraction:
    """Exact length-proportional balanced binary-tree descent rejection probability."""
    m = len(vals)
    if w < _Z or w > Fraction(m):
        return _ONE
    if m == 1:
        return _Z if abs(w - vals[0]) <= gamma else _ONE
    ml, mr = m // 2, m - m // 2
    wl, wr = split_fn(vals, offset, offset + m, w)
    if wl + wr != w or wl < _Z or wl > Fraction(ml) or wr < _Z or wr > Fraction(mr):
        return _ONE
    return (
        Fraction(ml, m) * tree_descent_reject_prob(vals[:ml], gamma, wl, split_fn, offset)
        + Fraction(mr, m) * tree_descent_reject_prob(vals[ml:], gamma, wr, split_fn, offset + ml)
    )


def _min_ez_tree_exact(vals: Sequence[Fraction], gamma: Fraction, w: Fraction) -> Fraction:
    m = len(vals)
    if w < _Z or w > Fraction(m):
        return _ONE
    if m == 1:
        return _Z if abs(w - vals[0]) <= gamma else _ONE
    ml, mr = m // 2, m - m // 2
    lo, hi = max(_Z, w - Fraction(mr)), min(Fraction(ml), w)
    psi_l = sum((clamped_potential(gamma, v) for v in vals[:ml]), _Z)
    psi_r = sum((clamped_potential(gamma, v) for v in vals[ml:]), _Z)
    cands = (
        lo,
        hi,
        _fdiv(lo + hi, 2),
        w * Fraction(ml, m),
        psi_l,
        w - psi_r,
        lo + Fraction(1, 3) * (hi - lo),
        lo + Fraction(2, 3) * (hi - lo),
    )
    best = _ONE
    for wl in cands:
        if lo <= wl <= hi:
            ez = (
                Fraction(ml, m) * _min_ez_tree_exact(vals[:ml], gamma, wl)
                + Fraction(mr, m) * _min_ez_tree_exact(vals[ml:], gamma, w - wl)
            )
            if ez < best:
                best = ez
    return best


def pinsker_selective_sample_lb(
    beta: Fraction,
    rho: Fraction,
    gamma: Fraction,
    eps_c: Fraction,
    eps_f: Fraction,
    delta: Fraction,
    alpha0: Fraction,
) -> Fraction:
    eta_sel = (eps_f - eps_c) - 2 * kappa_star_sel(beta, rho, gamma)
    num = alpha0 * (_ONE - alpha0) * (_ONE - beta - 2 * rho) * ((_ONE - 2 * gamma) ** 2) * ((_ONE - 2 * delta) ** 2)
    return _fdiv(num, 2 * ((_ONE - beta) ** 2) * (eta_sel ** 2))


def robust_budget_cont(alpha: Fraction, beta: Fraction, rho: Fraction, gamma: Fraction) -> Fraction:
    raw = alpha * (_ONE - beta) + beta + rho + pos_part(_ONE - beta - rho) * gamma
    return _ONE if raw > _ONE else raw


def robust_budget_naive(alpha: Fraction, beta: Fraction, rho: Fraction, gamma: Fraction) -> Fraction:
    return alpha * (_ONE - beta) + beta + rho + (_ONE - rho) * gamma


def robust_budget_bin(alpha: Fraction, beta: Fraction, rho: Fraction, gamma: Fraction) -> Fraction:
    raw = beta + rho + _fdiv(alpha * (_ONE - beta), _ONE - gamma)
    return _ONE if raw > _ONE else raw


def answer_all_cont_thresh(alpha: Fraction, rho: Fraction, gamma: Fraction) -> Fraction:
    return alpha - kappa(rho, gamma)


def answer_all_bin_thresh(alpha: Fraction, rho: Fraction, gamma: Fraction) -> Fraction:
    return _fdiv(alpha - kappa(rho, gamma), _ONE - gamma)


def lorenz_dual_at(probs: Sequence[Fraction], vals: Sequence[Fraction], gamma: Fraction, q: Fraction, t: Fraction) -> Fraction:
    return q * t - sum((p * pos_part(t - u_minus(gamma, v)) for p, v in zip(probs, vals)), _Z)


def lorenz_tail_val(probs: Sequence[Fraction], vals: Sequence[Fraction], gamma: Fraction, q: Fraction) -> Fraction:
    rem, total = q, _Z
    for u_val, p in sorted(((u_minus(gamma, v), p) for p, v in zip(probs, vals)), key=lambda item: item[0]):
        take = p if p < rem else rem
        total += take * u_val
        rem -= take
    return total


def worst_selective_risk_frac(
    probs: Sequence[Fraction],
    vals: Sequence[Fraction],
    bins: Sequence[int],
    phi: Sequence[Fraction],
    rho: Fraction,
    gamma: Fraction,
) -> Fraction:
    cov = sum((probs[i] * phi[bins[i]] for i in range(len(probs))), _Z)
    up = [u_plus(gamma, v) for v in vals]
    base = sum((probs[i] * up[i] * phi[bins[i]] for i in range(len(probs))), _Z)
    rem, extra = rho, _Z
    for headroom, px in sorted(((phi[bins[i]] * (_ONE - up[i]), probs[i]) for i in range(len(probs))), reverse=True):
        take = px if px < rem else rem
        extra += take * headroom
        rem -= take
    return _fdiv(base + extra, cov)


def two_bin_lp_mat(p: Fraction, v2: Fraction, alpha: Fraction) -> list[list[Fraction]]:
    """Exact 10 x 6 linear-inequality matrix A matching SelectiveEval/Witnesses.lean."""
    return [[-_ONE if j == i else _Z for j in range(6)] for i in range(6)] + [
        [-_ONE, -_ONE, _Z, _Z, _Z, _Z],
        [_ONE, _Z, -_ONE, -_ONE, _Z, _Z],
        [_Z, _ONE - v2, -_ONE, _Z, _Z, -_ONE],
        [_fdiv(p - alpha, 2), _fdiv(v2 - alpha, 2), Fraction(1, 4), _fdiv(_ONE - p, 2), _fdiv(p, 2), _HALF],
    ]


def two_bin_lp_rhs() -> list[Fraction]:
    return [-_ONE if i == 6 else _Z for i in range(10)]


def two_bin_farkas_dual(p: Fraction, w0: Fraction, w2: Fraction, c: Fraction) -> list[Fraction]:
    return [_Z, _Z, _Z, _fdiv(_ONE - p, 2) - w0, _fdiv(p, 2), _HALF - w2, c, w0, w2, _ONE]


def verify_farkas_refuted(
    mat: Sequence[Sequence[Fraction]],
    rhs: Sequence[Fraction],
    y: Sequence[Fraction],
) -> Fraction:
    """Verify exact Farkas refutation: y >= 0, y^T A = 0, y^T b < 0; return margin -(y^T b) > 0."""
    m, n = len(mat), len(mat[0])
    assert len(rhs) == m and len(y) == m and all(yi >= _Z for yi in y)
    for j in range(n):
        assert sum((y[i] * mat[i][j] for i in range(m)), _Z) == _Z
    yb = sum((y[i] * rhs[i] for i in range(m)), _Z)
    assert yb < _Z
    return -yb


def tail_coupling_gate(probs: Sequence[Fraction], beta: Fraction, seen: set[int]) -> list[Fraction]:
    tail, cov_req = sum((probs[i] for i in range(len(probs)) if i not in seen), _Z), _ONE - beta
    seen_w = _Z if cov_req <= tail else _fdiv(cov_req - tail, _ONE - tail)
    return [seen_w if i in seen else _ONE for i in range(len(probs))]


def fwht_exact(vec: Sequence[Fraction]) -> list[Fraction]:
    arr, n, h = list(vec), len(vec), 1
    while h < n:
        for i in range(0, n, 2 * h):
            for j in range(i, i + h):
                arr[j], arr[j + h] = arr[j] + arr[j + h], arr[j] - arr[j + h]
        h *= 2
    return [_fdiv(x, n) for x in arr]


def blr_triple_density(d: int, subset_mask: int) -> Fraction:
    return sum((c ** 3 for c in fwht_exact([_ONE if (subset_mask >> x) & 1 else _Z for x in range(1 << d)])), _Z)


def additive_energy4(d: int, subset_mask: int) -> Fraction:
    return sum((c ** 4 for c in fwht_exact([_ONE if (subset_mask >> x) & 1 else _Z for x in range(1 << d)])), _Z)


def f2_dot(a: int, x: int) -> int:
    return (a & x).bit_count() & 1


# --- Verification Checks 1-4 ---


def verify_main_thm1() -> dict[str, Any]:
    """Verify Psi_gamma, length-proportional tree descent (m=1..9), 3-regime IPP, and NV1/NV2."""
    grid, pt_checks = [Fraction(i, 12) for i in range(13)], 0
    for gi in range(6):
        g = Fraction(gi, 12)
        for v in grid:
            pv = clamped_potential(g, v)
            assert g <= pv <= _ONE - g
            for p in grid:
                if abs(p - v) <= g:
                    assert abs(p - pv) <= g
                assert abs(p - pv) <= _ONE - g
                pt_checks += 1
    assert pt_checks == 1014

    honest_checks = mart_checks = 0
    for m in range(1, 10):
        g = Fraction(m % 4, 10)
        vals = [Fraction((3 * j + m) % 11, 10) for j in range(m)]
        p_vals = [vals[j] if j % 3 else (_ONE if vals[j] < _HALF else _Z) for j in range(m)]

        def _honest_split(
            _sv: Sequence[Fraction],
            lo_i: int,
            hi_i: int,
            _w: Fraction,
            _pv: Sequence[Fraction] = p_vals,
        ) -> tuple[Fraction, Fraction]:
            mid = lo_i + (hi_i - lo_i) // 2
            return sum(_pv[lo_i:mid], _Z), sum(_pv[mid:hi_i], _Z)

        assert tree_descent_reject_prob(vals, g, sum(p_vals, _Z), _honest_split) == Fraction(
            sum(1 for pj, vj in zip(p_vals, vals) if abs(pj - vj) > g), m
        )
        honest_checks += 1
        psi_bar = _fdiv(sum((clamped_potential(g, v) for v in vals), _Z), m)
        for num_w in (0, m, (m * 3) // 4, m // 2):
            w = Fraction(num_w)
            assert _min_ez_tree_exact(vals, g, w) >= _fdiv(pos_part(abs(_fdiv(w, m) - psi_bar) - g), _ONE - 2 * g)
            mart_checks += 1
    assert honest_checks == 9 and mart_checks == 36

    pstar_checks = 0
    for ri in range(10):
        r = Fraction(ri, 20)
        for gi in range(10):
            g, ks = Fraction(gi, 20), kappa_star(r, Fraction(gi, 20))
            assert kappa(r, g) - ks == r * g
            for gapi in range(1, 21):
                gap = Fraction(gapi, 20)
                if gap <= 2 * ks:
                    continue
                es = gap - 2 * ks
                d_step = _fdiv(es, 4 * (_ONE - 2 * g))
                p_hon, tau, p_star = r + d_step, r + 2 * d_step, r + 3 * d_step
                assert p_hon < tau < p_star <= Fraction(3, 4)
                cq = _fdiv(64 * (_ONE - 2 * g) * (r * (_ONE - 2 * g) + es), es * es)
                assert _fdiv(cq * d_step * d_step, 2 * (p_hon + _fdiv(d_step, 3))) >= Fraction(2)
                assert _fdiv(cq * d_step * d_step, 2 * p_star) >= Fraction(2)
                pstar_checks += 1
    assert pstar_checks == 637

    a0, dlt, b3_checks = Fraction(1, 4), Fraction(1, 10), 0
    for b, r, g, ec, es in (
        (_Z, _Z, _Z, Fraction(12, 25), Fraction(1, 10)),
        (_Z, Fraction(1, 10), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10)),
        (Fraction(1, 5), Fraction(1, 10), Fraction(1, 10), Fraction(1, 20), Fraction(1, 20)),
        (Fraction(2, 5), Fraction(1, 10), Fraction(1, 10), Fraction(1, 25), Fraction(1, 25)),
    ):
        re_v = rho_eff(b, r)
        l_span = (_ONE - 2 * re_v) * (_ONE - 2 * g)
        assert 2 * es <= (_ONE - 2 * a0) * l_span and ec + 2 * es <= (_ONE - a0) * l_span
        sig = (_ONE - a0) * l_span - ec - 2 * es
        py, pn = _fdiv(sig + ec, l_span), _fdiv(sig + ec + 2 * es, l_span)
        assert _Z <= sig <= _ONE and a0 <= py < pn <= _ONE - a0
        ef = ec + 2 * kappa_star_sel(b, r, g) + es
        lb_full = pinsker_selective_sample_lb(b, r, g, ec, ef, dlt, a0)
        assert lb_full == _fdiv(_ONE, _ONE - b) * _fdiv(
            a0 * (_ONE - a0) * (_ONE - 2 * re_v) * ((_ONE - 2 * g) ** 2) * ((_ONE - 2 * dlt) ** 2),
            2 * es * es,
        )
        b3_checks += 1

    nv1_2ks, nv1_2k = 2 * kappa_star(Fraction(1, 5), Fraction(1, 4)), 2 * kappa(Fraction(1, 5), Fraction(1, 4))
    nv1_gap = Fraction(1, 5) + _fdiv(Fraction(3, 4) * (Fraction(3, 4) - nv1_2ks), _ONE - 2 * Fraction(1, 4))
    nv1_pinsker = pinsker_selective_sample_lb(
        Fraction(1, 5), Fraction(1, 10), Fraction(1, 5), _Z, Fraction(3, 5), Fraction(1, 4), Fraction(1, 4)
    )
    assert nv1_2ks == Fraction(7, 10) < Fraction(3, 4) < nv1_2k == Fraction(4, 5)
    assert nv1_gap == Fraction(11, 40) > Fraction(1, 5) and nv1_pinsker == Fraction(405, 128)

    d4, phi4, fv4 = [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5), _Z], [_Z, _ONE, _ONE, _Z], [_Z, _Z, _ONE, _Z]
    fpy4, fpn4 = [_Z, _Z, _Z, _Z], [_Z, _ONE, _ONE, _Z]
    assert sum(d4, _Z) == _ONE and sum((p * ph for p, ph in zip(d4, phi4)), _Z) == Fraction(2, 5)
    assert sum((d4[i] for i in range(4) if fpy4[i] != fv4[i]), _Z) == sum(
        (d4[i] for i in range(4) if fpn4[i] != fv4[i]), _Z
    ) == Fraction(1, 5)
    assert selective_risk(d4, fpy4, phi4) == _Z and selective_risk(d4, fpn4, phi4) == _ONE
    assert diam_sel(Fraction(3, 5), Fraction(1, 5), _Z) == _ONE
    nv2_sel_ks = diam_sel(Fraction(1, 5), Fraction(1, 10), Fraction(1, 5))
    nv2_sel_k = 2 * kappa(rho_eff(Fraction(1, 5), Fraction(1, 10)), Fraction(1, 5))
    assert nv2_sel_ks == Fraction(11, 20) < Fraction(23, 40) < nv2_sel_k == Fraction(3, 5)
    return {
        "passed": True,
        "pointwise_psi_checks": pt_checks,
        "tree_honest_m_checked": honest_checks,
        "tree_martingale_checks": mart_checks,
        "pstar_bernstein_chernoff_checks": pstar_checks,
        "valid_sigma_pinsker_checks": b3_checks,
        "nv1_2kappa_star": str(nv1_2ks),
        "nv1_2kappa": str(nv1_2k),
        "nv1_martingale_gap": str(nv1_gap),
        "nv1_pinsker_lb": str(nv1_pinsker),
        "nv2_sel_2kappa_star": str(nv2_sel_ks),
        "nv2_sel_2kappa": str(nv2_sel_k),
        "nv2_blackout_risks": ["0", "1"],
    }


def verify_main_thm2() -> dict[str, Any]:
    """Verify B_bin < B_cont < B_naive, no-(_)_+ answer-all, Lorenz-CVaR, K-bin LP & NV3 Farkas."""
    split_checks = attain_checks = 0
    for ai, bi, ri, gi in itertools.product(range(6), repeat=4):
        a, b, r, g = Fraction(ai, 10), Fraction(bi, 10), Fraction(ri, 10), Fraction(gi, 10)
        bc, bn, bb = robust_budget_cont(a, b, r, g), robust_budget_naive(a, b, r, g), robust_budget_bin(a, b, r, g)
        assert bb <= bc <= min(_ONE, bn)
        if b > _Z and g > _Z and b + r < _ONE and bc < _ONE:
            fp_g = _fdiv(a * (_ONE - b), _ONE - b - r)
            fv_g = fp_g + g
            assert bn - bc == b * g and _Z <= fp_g <= _ONE and _Z <= fv_g <= _ONE and b + r + (_ONE - b - r) * fv_g == bc
            attain_checks += 1
        if g > _Z and bb < _ONE:
            assert bb < bc and bc - bb == g * (_ONE - b - r - _fdiv(a * (_ONE - b), _ONE - g))
            assert (_ONE - g) * pos_part(bb - b - r) == a * (_ONE - b)
            attain_checks += 1
        c_aa, b_aa = answer_all_cont_thresh(a, r, g), answer_all_bin_thresh(a, r, g)
        assert (c_aa < _Z) == (b_aa < _Z) == (a < kappa(r, g)) and b_aa < _ONE - r and (a < kappa(r, g) or c_aa <= b_aa)
        split_checks += 1
    assert split_checks == 1296 and Fraction(3, 5) * (_ONE - Fraction(1, 5)) > pos_part(Fraction(3, 5) - Fraction(1, 5))

    lorenz_checks = 0
    for seed in range(25):
        n_pts = 3 + (seed % 6)
        weights = [1 + ((seed * 3 + i * 2) % 5) for i in range(n_pts)]
        probs = [Fraction(w, sum(weights)) for w in weights]
        vals = [Fraction((seed * 7 + i * 3) % 11, 10) for i in range(n_pts)]
        g, r, b = Fraction(seed % 5, 10), Fraction((seed // 5) % 5, 10), Fraction((seed * 2) % 7, 10)
        q = pos_part(_ONE - b - r)
        assert lorenz_tail_val(probs, vals, g, q) == max(
            lorenz_dual_at(probs, vals, g, q, t) for t in ({u_minus(g, v) for v in vals} | {_Z})
        )
        ratios = [_fdiv(lorenz_tail_val(probs, vals, g, pos_part(Fraction(i, 20) - r)), Fraction(i, 20)) for i in range(1, 21)]
        assert all(ratios[i] <= ratios[i + 1] for i in range(len(ratios) - 1))
        lorenz_checks += 1

    fam_ok = 0
    for pi in range(1, 8):
        for vi in range(pi + 1, 10):
            p_q, v2_q = Fraction(pi, 10), Fraction(vi, 10)
            r_lo, r_hi = _fdiv(v2_q - p_q, 2 * v2_q), _fdiv(_ONE - p_q, 2)
            if r_lo < r_hi:
                for step in (Fraction(1, 4), _HALF, _ONE):
                    rq = r_lo + step * (r_hi - r_lo)
                    fp, fv, fb = [_fdiv(_ONE - p_q, 2), _fdiv(p_q, 2), _HALF], [_Z, _ONE, v2_q], [0, 0, 1]
                    r10 = worst_selective_risk_frac(fp, fv, fb, [_ONE, _Z], rq, _Z)
                    r01 = worst_selective_risk_frac(fp, fv, fb, [_Z, _ONE], rq, _Z)
                    r11 = worst_selective_risk_frac(fp, fv, fb, [_ONE, _ONE], rq, _Z)
                    r_he = worst_selective_risk_frac(fp, fv, fb, [_ONE - v2_q, _ONE], rq, _Z)
                    assert r10 == p_q + 2 * rq and r01 == v2_q + 2 * rq * (_ONE - v2_q) and r11 == _fdiv(p_q + v2_q, 2) + rq
                    assert r_he == _fdiv((_ONE - v2_q) * p_q + v2_q + 2 * rq * (_ONE - v2_q), 2 - v2_q)
                    assert r_he < r01 < r10 and r_he < r11
                    fam_ok += 1
    assert fam_ok >= 80

    rev_p, rev_v, rev_b = [Fraction(7, 20), Fraction(3, 20), _HALF], [_Z, _ONE, Fraction(7, 20)], [0, 0, 1]
    r_10 = worst_selective_risk_frac(rev_p, rev_v, rev_b, [_ONE, _Z], Fraction(1, 4), _Z)
    r_01 = worst_selective_risk_frac(rev_p, rev_v, rev_b, [_Z, _ONE], Fraction(1, 4), _Z)
    r_11 = worst_selective_risk_frac(rev_p, rev_v, rev_b, [_ONE, _ONE], Fraction(1, 4), _Z)
    r_he = worst_selective_risk_frac(rev_p, rev_v, rev_b, [Fraction(13, 20), _ONE], Fraction(1, 4), _Z)
    assert (r_he, r_11, r_01, r_10) == (Fraction(29, 55), Fraction(23, 40), Fraction(27, 40), Fraction(4, 5))
    assert r_he < r_11 < r_01 < r_10
    for sc in (Fraction(1, 3), _HALF, Fraction(3, 4)):
        assert worst_selective_risk_frac(rev_p, rev_v, rev_b, [sc * Fraction(13, 20), sc], Fraction(1, 4), _Z) == r_he
    dil_p, dil_v, dil_b = [Fraction(7, 20), Fraction(3, 20), Fraction(7, 20), Fraction(3, 20)], [_Z, _ONE, _Z, _ONE], [0, 0, 1, 1]
    dil_half = worst_selective_risk_frac(dil_p, dil_v, dil_b, [_HALF, _HALF], Fraction(1, 4), _Z)
    assert dil_half == worst_selective_risk_frac(dil_p, dil_v, dil_b, [_ONE, _ONE], Fraction(1, 4), _Z) == Fraction(11, 20)
    assert dil_half <= Fraction(3, 10) + _fdiv(_HALF * Fraction(1, 4), _HALF)

    bb_nv3 = robust_budget_bin(Fraction(1, 10), Fraction(1, 5), Fraction(1, 10), Fraction(1, 5))
    bc_nv3 = robust_budget_cont(Fraction(1, 10), Fraction(1, 5), Fraction(1, 10), Fraction(1, 5))
    bn_nv3 = robust_budget_naive(Fraction(1, 10), Fraction(1, 5), Fraction(1, 10), Fraction(1, 5))
    assert (bb_nv3, bc_nv3, bn_nv3) == (Fraction(2, 5), Fraction(13, 25), Fraction(14, 25))
    m_rev050 = verify_farkas_refuted(
        two_bin_lp_mat(Fraction(3, 10), Fraction(7, 20), _HALF),
        two_bin_lp_rhs(),
        two_bin_farkas_dual(Fraction(3, 10), Fraction(5, 44), Fraction(3, 22), Fraction(3, 220)),
    )
    m_inf060 = verify_farkas_refuted(
        two_bin_lp_mat(Fraction(2, 5), Fraction(9, 20), Fraction(3, 5)),
        two_bin_lp_rhs(),
        two_bin_farkas_dual(Fraction(2, 5), Fraction(13, 124), Fraction(9, 62), Fraction(3, 620)),
    )
    assert m_rev050 == Fraction(3, 220) and m_inf060 == Fraction(3, 620)
    return {
        "passed": True,
        "split_grid_checks": split_checks,
        "constructive_attainment_checks": attain_checks,
        "lorenz_cvar_checks": lorenz_checks,
        "universal_2bin_family_checks": fam_ok,
        "nv3_budgets": [str(bb_nv3), str(bc_nv3), str(bn_nv3)],
        "nv3_2bin_risks": [str(r_he), str(r_11), str(r_01), str(r_10)],
        "nv3_dilution_risk": str(dil_half),
        "nv3_farkas_rev050_margin": str(m_rev050),
        "nv3_farkas_inf060_margin": str(m_inf060),
    }


def verify_main_thm3() -> dict[str, Any]:
    """Verify passive 1/(1-beta) amenability, F_2^d Walsh-Fourier T_3/E_4, BLR, H_1 blackout & blindness."""
    amen_checks = 0
    for probs, seen, beta in (
        ([Fraction(1, 4)] * 4, {0, 1}, _HALF),
        ([Fraction(1, 5), Fraction(1, 5), Fraction(3, 10), Fraction(3, 10)], {0, 1}, Fraction(1, 4)),
        ([Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)], {0}, Fraction(3, 4)),
        ([Fraction(1, 3), Fraction(1, 3), Fraction(1, 6), Fraction(1, 6)], {0, 2}, Fraction(1, 3)),
    ):
        phi = tail_coupling_gate(probs, beta, seen)
        tail = sum((probs[i] for i in range(len(probs)) if i not in seen), _Z)
        assert all(_Z <= ph <= _ONE for ph in phi) and sum((p * ph for p, ph in zip(probs, phi)), _Z) == max(_ONE - beta, tail)
        r0 = selective_risk(probs, [_Z] * len(probs), phi)
        r1 = selective_risk(probs, [_Z if i in seen else _ONE for i in range(len(probs))], phi)
        bound = min(_ONE, _fdiv(tail, _ONE - beta))
        assert r0 == _Z and r1 == bound and abs(r0 - r1) == bound
        amen_checks += 1

    exh_d123 = subsp_eq_hits = 0
    for d in (1, 2, 3):
        n = 1 << d
        for mask in range(1, 1 << n):
            av = [_ONE if (mask >> x) & 1 else _Z for x in range(n)]
            cov = _fdiv(sum(av, _Z), n)
            b, ah = _ONE - cov, fwht_exact(av)
            assert sum((c * c for c in ah), _Z) == cov
            pts = [x for x in range(n) if (mask >> x) & 1]
            t3 = sum((c ** 3 for c in ah), _Z)
            assert t3 == Fraction(sum(1 for x in pts for y in pts if (mask >> (x ^ y)) & 1), n * n)
            assert t3 >= cov * pos_part(_ONE - 2 * b)
            for x in range(n):
                assert Fraction(sum(1 for y in pts if (mask >> (x ^ y)) & 1), n) >= pos_part(_ONE - 2 * b)
            xor_counts = [0] * n
            for x in pts:
                for y in pts:
                    xor_counts[x ^ y] += 1
            e4 = sum((c ** 4 for c in ah), _Z)
            assert e4 == Fraction(sum(cnt * cnt for cnt in xor_counts), n ** 3)
            assert e4 >= (cov ** 4) + _fdiv((cov ** 2) * (b ** 2), n - 1)
            exh_d123 += 1
            if t3 == cov * pos_part(_ONE - 2 * b) and _Z < b < _HALF:
                subsp_eq_hits += 1
    assert exh_d123 == 273

    subsp_cases = 0
    for d in range(1, 6):
        n = 1 << d
        for m in range(1, d + 1):
            bm = Fraction(1, 1 << m)
            assert blr_triple_density(d, sum(1 << x for x in range(n) if (x & ((1 << m) - 1)) != 0)) == (_ONE - bm) * (_ONE - 2 * bm)
            subsp_cases += 1
    assert subsp_cases == 15 and blr_triple_density(2, 0b1110) == Fraction(3, 8) > Fraction(1, 4)

    blr_ok = 0
    for mask in range(1, 256):
        pts = [x for x in range(8) if (mask >> x) & 1]
        b = _ONE - Fraction(len(pts), 8)
        if b >= _HALF:
            continue
        for esz in (1, 2):
            if esz > len(pts):
                continue
            eset, esel = set(pts[:esz]), Fraction(esz, len(pts))
            for x in range(8):
                val_y = [y for y in pts if (x ^ y) in pts]
                bad_y = [y for y in val_y if (y in eset) != ((x ^ y) in eset)]
                assert Fraction(len(bad_y), len(val_y)) <= _fdiv(2 * (_ONE - b) * esel, _ONE - 2 * b)
                blr_ok += 1
    assert blr_ok == 1488

    a_nv4, e_nv4 = {2, 3, 4, 5, 6, 7}, {4}
    vy_nv4 = [y for y in a_nv4 if (2 ^ y) in a_nv4]
    nv4_blr_lhs = Fraction(sum(1 for y in vy_nv4 if (y in e_nv4) != ((2 ^ y) in e_nv4)), len(vy_nv4))
    assert nv4_blr_lhs == _fdiv(2 * Fraction(3, 4) * Fraction(1, 6), _HALF) == _HALF

    h1, h0 = [1, 3, 5, 7], [0, 2, 4, 6]
    b2 = sum(1 for a, b in itertools.product(h1, repeat=2) if (a ^ b) in h1)
    b4 = sum(1 for a, b, c, d_v in itertools.product(h1, repeat=4) if (a ^ b ^ c ^ d_v) in h1)
    b6 = sum(1 for t in itertools.product(h1, repeat=6) if (t[0] ^ t[1] ^ t[2] ^ t[3] ^ t[4] ^ t[5]) in h1)
    assert (b2, b4, b6) == (0, 0, 0)
    for d_h in range(1, 6):
        h1_d = sum(1 << x for x in range(1 << d_h) if x & 1)
        assert blr_triple_density(d_h, h1_d) == _Z and additive_energy4(d_h, h1_d) == Fraction(1, 8)

    aff_checks = 0
    for emask in range(16):
        eset = {h1[i] for i in range(4) if (emask >> i) & 1}
        esel = Fraction(len(eset), 4)
        for x in h1:
            bad3 = sum(1 for y1 in h1 for y2 in h1 if ((y1 in eset) ^ (y2 in eset) ^ ((x ^ y1 ^ y2) in eset)))
            assert Fraction(bad3, 16) <= 3 * esel
            aff_checks += 1
    assert aff_checks == 64 and all((x ^ y) in h1 for x in h0 for y in h1)
    assert all(f2_dot(0, x) == f2_dot(1, x) for x in h0) and all(f2_dot(0, x) != f2_dot(1, x) for x in h1)
    cos2 = [3, 7]
    assert all((x ^ y1 ^ y2) in cos2 for x in cos2 for y1 in cos2 for y2 in cos2)
    assert all(f2_dot(0, x) == f2_dot(3, x) for x in cos2) and f2_dot(0, 1) != f2_dot(3, 1)
    assert diam_sel(_Z, Fraction(1, 5), Fraction(1, 4)) == 2 * kappa_star(Fraction(1, 5), Fraction(1, 4))
    assert diam_sel(_HALF, Fraction(1, 4), Fraction(1, 4)) == diam_sel(_Z, Fraction(1, 10), _HALF) == _ONE
    assert _fdiv(_ONE - 2 * _Z, 4 * (_ONE - _Z)) == Fraction(1, 4) and _fdiv(_ONE - 2 * _HALF, 4 * (_ONE - _HALF)) == _Z
    assert robust_budget_cont(Fraction(1, 10), Fraction(1, 5), _Z, _Z) == Fraction(7, 25)
    return {
        "passed": True,
        "passive_amenability_checks": amen_checks,
        "exhaustive_f2_d123_subsets": exh_d123,
        "subspace_sharpness_d1_5": subsp_cases,
        "subspace_eq_hits_d123": subsp_eq_hits,
        "blr_f2_3_checks": blr_ok,
        "nv4_blr_equality": str(nv4_blr_lhs),
        "h1_even_blackout_2_4_6": [b2, b4, b6],
        "h1_e4_energy": "1/8",
        "affine_3q_checks": aff_checks,
        "codim2_blind_coset": cos2,
    }


def verify_nonvacuity(t1: dict[str, Any], t2: dict[str, Any], t3: dict[str, Any]) -> dict[str, Any]:
    """Verify all 5 Non-Vacuity witnesses (NV1-NV5) 1:1 matching MainTheorem4Spec."""
    assert t1["nv1_2kappa_star"] == "7/10" and t1["nv1_2kappa"] == "4/5"
    assert t1["nv1_martingale_gap"] == "11/40" and t1["nv1_pinsker_lb"] == "405/128"
    assert t1["nv2_sel_2kappa_star"] == "11/20" and t1["nv2_sel_2kappa"] == "3/5"
    assert t1["nv2_blackout_risks"] == ["0", "1"]
    assert t2["nv3_budgets"] == ["2/5", "13/25", "14/25"]
    assert t2["nv3_2bin_risks"] == ["29/55", "23/40", "27/40", "4/5"]
    assert t2["nv3_farkas_rev050_margin"] == "3/220" and t2["nv3_farkas_inf060_margin"] == "3/620"
    assert t3["nv4_blr_equality"] == "1/2" and t3["h1_even_blackout_2_4_6"] == [0, 0, 0]
    assert t3["h1_e4_energy"] == "1/8" and t3["codim2_blind_coset"] == [3, 7]
    u4_probs = [Fraction(1, 4)] * 4
    phi_nv5 = tail_coupling_gate(u4_probs, _HALF, {0, 1})
    r_nv5_0 = selective_risk(u4_probs, [_Z] * 4, phi_nv5)
    r_nv5_1 = selective_risk(u4_probs, [_Z, _Z, _ONE, _ONE], phi_nv5)
    assert r_nv5_0 == _Z and r_nv5_1 == _ONE and abs(r_nv5_0 - r_nv5_1) == _ONE
    return {
        "passed": True,
        "witness_count": 5,
        "witnesses": {
            "NV1_open_range_and_pinsker": {
                "two_kappa_star": t1["nv1_2kappa_star"],
                "two_kappa": t1["nv1_2kappa"],
                "martingale_gap": t1["nv1_martingale_gap"],
                "pinsker_lb": t1["nv1_pinsker_lb"],
            },
            "NV2_selective_blackout_and_interior": {
                "diam_sel_blackout": "1",
                "fin4_risks": t1["nv2_blackout_risks"],
                "sel_two_kappa_star": t1["nv2_sel_2kappa_star"],
                "sel_two_kappa": t1["nv2_sel_2kappa"],
            },
            "NV3_split_2bin_and_farkas": {
                "budgets": t2["nv3_budgets"],
                "two_bin_risks": t2["nv3_2bin_risks"],
                "farkas_rev050_margin": t2["nv3_farkas_rev050_margin"],
                "farkas_inf060_margin": t2["nv3_farkas_inf060_margin"],
            },
            "NV4_f2_sharpness_blr_and_blindness": {
                "t3_f2_2_complement": "3/8",
                "blr_exact_hit": t3["nv4_blr_equality"],
                "h1_t3": "0",
                "h1_e4": t3["h1_e4_energy"],
                "codim2_coset": t3["codim2_blind_coset"],
            },
            "NV5_passive_amenability_2x": {
                "unseen_tail_mass": "1/2",
                "risk_diff": str(abs(r_nv5_0 - r_nv5_1)),
            },
        },
    }


# --- Static Lean 4.36.0 Manifest & Purity Audit ---


def _strip_lean_comments_and_strings(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth, i = depth + 1, i + 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth, i = depth - 1, i + 2
        elif depth == 0 and src[i] == '"':
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
        else:
            if depth == 0 or src[i] == "\n":
                out.append(src[i])
            i += 1
    return "".join(out)


def audit_lean_manifest(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Verify exact SHA-256, Lean 4.36 module headers, proof-free Statement.lean, and zero forbidden tokens."""
    violations: list[str] = []
    tot_lines = tot_bytes = tot_src = max_lines = 0
    stmt_info: dict[str, Any] = {}
    master_sha = ""

    barrel_fp = repo_root.joinpath("SelectiveEval.lean")
    barrel_raw = barrel_fp.read_bytes()
    barrel_txt = barrel_raw.decode("utf-8")
    barrel_sha = hashlib.sha256(barrel_raw).hexdigest()
    barrel_lines = len(barrel_txt.splitlines())
    if barrel_lines != EXPECTED_BARREL_LINES or len(barrel_raw) != EXPECTED_BARREL_BYTES or barrel_sha != EXPECTED_BARREL_SHA256:
        violations.append("SelectiveEval.lean barrel manifest mismatch")
    if not barrel_txt.lstrip().startswith("module"):
        violations.append("SelectiveEval.lean missing leading 'module' header")

    for spec in MODULE_MANIFEST:
        fp = repo_root.joinpath(spec.rel_path)
        if not fp.is_file():
            violations.append(f"Missing module: {spec.rel_path}")
            continue
        raw = fp.read_bytes()
        text = raw.decode("utf-8")
        lines = text.splitlines()
        sha = hashlib.sha256(raw).hexdigest()
        code = _strip_lean_comments_and_strings(text)
        if not text.lstrip().startswith("module"):
            violations.append(f"{spec.rel_path}: missing Lean 4.36 'module' header")
        src_thms = len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", code, re.M))
        bad_toks = [kw for kw in FORBIDDEN_LEAN_TOKENS if re.search(rf"\b{kw}\b", code)]
        if re.search(r"\bIO\.", code):
            bad_toks.append("IO.")
        if re.search(r"\bLean\.Elab\b", code):
            bad_toks.append("Lean.Elab")
        if len(lines) != spec.lines:
            violations.append(f"{spec.rel_path}: lines {len(lines)} != {spec.lines}")
        if len(raw) != spec.bytes:
            violations.append(f"{spec.rel_path}: bytes {len(raw)} != {spec.bytes}")
        if sha != spec.sha256:
            violations.append(f"{spec.rel_path}: sha256 mismatch")
        if src_thms != spec.src_theorems:
            violations.append(f"{spec.rel_path}: src_theorems {src_thms} != {spec.src_theorems}")
        if bad_toks:
            violations.append(f"{spec.rel_path}: forbidden tokens {bad_toks}")
        if spec.name == "Statement":
            imps = [
                re.sub(r"^(?:public\s+)?import\s+", "", ln.strip())
                for ln in code.splitlines()
                if re.match(r"^(?:public\s+)?import\s+", ln.strip())
            ]
            math_only = all(x.startswith("Mathlib.") for x in imps) and not any(x.startswith("SelectiveEval.") for x in imps)
            exact_imps = tuple(imps) == STATEMENT_ONLY_IMPORTS
            forb_stmt = [kw for kw in ("theorem", "lemma", "example", "by") if re.search(rf"\b{kw}\b", code)]
            if not exact_imps or not math_only or forb_stmt or src_thms != 0 or len(lines) > 1000 or len(raw) > 102400:
                violations.append("SelectiveEval/Statement.lean purity or cap check failed")
            stmt_info = {
                "lines": len(lines),
                "bytes": len(raw),
                "sha256": sha,
                "import_count": len(imps),
                "exact_imports": exact_imps,
                "mathlib_only_imports": math_only,
                "forbidden_statement_tokens": forb_stmt,
                "zero_proofs": src_thms == 0,
            }
        if spec.name == "Master":
            master_sha = sha
            for thm in MASTER_THEOREMS:
                if not re.search(rf"\btheorem\s+{re.escape(thm)}\b", code):
                    violations.append(f"SelectiveEval/Master.lean missing {thm}")
        tot_lines += len(lines)
        tot_bytes += len(raw)
        tot_src += src_thms
        max_lines = max(max_lines, len(lines))

    manifest_data = json.loads(repo_root.joinpath("lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_entry = next((p for p in manifest_data.get("packages", []) if p.get("name") == "mathlib"), {})
    if manifest_data.get("name") != EXPECTED_PACKAGE_NAME:
        violations.append(f"lake-manifest.json name mismatch: {manifest_data.get('name')!r}")
    if mathlib_entry.get("rev") != EXPECTED_MATHLIB_REV:
        violations.append(f"Mathlib rev mismatch: {mathlib_entry.get('rev')!r}")

    return {
        "passed": not violations,
        "violations": violations,
        "module_count": len(MODULE_MANIFEST),
        "total_lines": tot_lines,
        "total_bytes": tot_bytes,
        "barrel_lines": barrel_lines,
        "barrel_bytes": len(barrel_raw),
        "barrel_sha256": barrel_sha,
        "max_module_lines": max_lines,
        "total_src_theorems": tot_src,
        "statement_sha256": stmt_info.get("sha256", ""),
        "master_sha256": master_sha,
        "statement_module_purity": stmt_info,
        "mathlib_manifest": {"rev": mathlib_entry.get("rev"), "inputRev": mathlib_entry.get("inputRev")},
    }


def verify_all(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Run all 4 exact Zero-Float theorem/witness checks plus the 11-module static Lean manifest audit."""
    t0_ns = time.monotonic_ns()
    t1, t2, t3 = verify_main_thm1(), verify_main_thm2(), verify_main_thm3()
    checks = {
        "MainThm1_ClampedPotential_And_3Regime_SelectiveIPP": {"status": "PASS", **t1},
        "MainThm2_RobustBoundaries_LorenzFarkas_And_2Bin": {"status": "PASS", **t2},
        "MainThm3_PassiveAmenability_And_F2_EvenOdd_Phase": {"status": "PASS", **t3},
        "NonVacuity_5_Witnesses": {"status": "PASS", **verify_nonvacuity(t1, t2, t3)},
    }
    lean_static = audit_lean_manifest(repo_root)
    passed_checks = sum(1 for v in checks.values() if v.get("passed") is True)
    all_passed = passed_checks == len(checks) and lean_static["passed"]
    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    return {
        "package": EXPECTED_PACKAGE_NAME,
        "status": "PASS" if all_passed else "FAIL",
        "passed": all_passed,
        "max_abs_error": "0",
        "checks_passed": passed_checks,
        "checks_total": len(checks),
        "lean_static_audit": lean_static,
        "checks": checks,
        "wall_time_ms": elapsed_ms,
        "scope": PRIMARY_SOURCE_SCOPE,
    }


def main() -> int:
    report = verify_all()
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
