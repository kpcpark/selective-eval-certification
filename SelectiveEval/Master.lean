module

public import SelectiveEval.Statement
public import SelectiveEval.ClampedDescent
public import SelectiveEval.FiniteConcentration
public import SelectiveEval.IPPPhaseTransition
public import SelectiveEval.RobustBoundaries
public import SelectiveEval.KBinFarkasLP
public import SelectiveEval.PassiveAmenability
public import SelectiveEval.F2FourierCore
public import SelectiveEval.SelfCorrectionPhase
public import SelectiveEval.Witnesses

/-!
# Certifiable Black-Box Selective Evaluation: Closing the Evaluator-Mismatch
# Interactive Gap, Robust Feasibility Polytopes, and Even–Odd Self-Correction
# Phase Transitions
## Module 10: Thin Master Assembly (`SelectiveEval/Master.lean`)

Thin master assembly importing all 10 preceding modules (`SelectiveEval.Statement`,
`SelectiveEval.ClampedDescent`, `SelectiveEval.FiniteConcentration`, `SelectiveEval.IPPPhaseTransition`,
`SelectiveEval.RobustBoundaries`, `SelectiveEval.KBinFarkasLP`, `SelectiveEval.PassiveAmenability`,
`SelectiveEval.F2FourierCore`, `SelectiveEval.SelfCorrectionPhase`, and `SelectiveEval.Witnesses`) and
discharging all four top-level `: Prop` specifications exported by
`SelectiveEval/Statement.lean` (Module 0, Mathlib-only, proof-free) verbatim with zero
`sorry`, zero custom `axiom`, zero `native_decide`, and zero `maxHeartbeats` overrides:

1. `mainTheorem1Spec : MainTheorem1Spec` — Clamped verifier potential `Ψ_γ` and exact
   `κ★ = ρ + (1 - 2ρ)γ` mean discrepancy; length-proportional balanced binary-tree
   One-Banded-Descent Clamped Martingale Lemma for all `m ≥ 1` (denominator `1 - 2γ`);
   3-regime selective interactive phase transition closing `A2 App. B.1`'s explicit open
   range `2κ★ < g ≤ 2κ` (Regime 1 `β = 0`), extending via first-`m_eff` truncation
   across `0 < β < 1 - 2ρ` (Regime 2), proving total selective-hiding impossibility on
   both strict (`g < diam_sel`) and closed (`g ≤ diam_sel`) soundness (Regime 3), and
   proving the matching finite-Pinsker selective sample lower bound.
2. `mainTheorem2Spec : MainTheorem2Spec` — Exact score-free robust feasibility boundaries
   across all 3 mismatch classes (`M^set ⊆ M^frac ⊆ M^coupled`) with strict binary-vs-
   continuous separation (`B_bin < B_cont < B_naive`) and no-`(_)_+` answer-all threshold
   split; coupled-oracle single-scalar Lorenz–CVaR Farkas `IFF` and ratio monotonicity;
   pure algebraic Fourier–Motzkin Strong Farkas Lemma and exact `K`-bin robust LP
   equivalence; universal randomized dilution law; and universal 2-bin refutation of
   monotone proxy-mean thresholding (`A3 Prop. 5(c)`) with headroom-equalized fractional
   dominance over all three deterministic subsets.
3. `mainTheorem3Spec : MainTheorem3Spec` — Passive contaminated selective amenability
   tightening (`1 / (1 - β)` factor extending `A1 Thm. 9`) with matching unseen-tail
   sensitivity; self-contained `F_2^d` Fourier analysis proving valid-pair density
   `(1 - 2β)_+`, global `T_3(A) ≥ (1 - β)(1 - 2β)_+`, exact subspace-complement sharpness
   at every `β = 2^{-m}`, and selective BLR tolerance `2(1 - β) ε_sel / (1 - 2β)` for
   `β < 1/2`; total even-query (`2k`-query) blackout on `H_1`, universal additive-energy
   lower bound `E_4(A) ≥ (1 - β)^4 + (1 - β)^2 β^2 / (2^d - 1)`, 3-query affine coset
   recovery (`≤ 3 ε_sel`), and exact codim-1 vs. codim-`≥ 2` coset blindness.
4. `mainTheorem4Spec : MainTheorem4Spec` — Concrete kernel-verified extremal realizability
   and non-vacuity witness suite (`NV1`–`NV5`), including verified `FarkasRefuted`
   infeasibility certificates and exact `F_2^3` BLR `1/2 = 1/2` attainment.
5. `selectiveEvalMaster` — Master conjunction of all four headline specifications.
-/

namespace SelectiveEval

@[expose] public section

/-- **Main Theorem 1:** Clamped-potential banded dsIPP closing `A2 App. B.1`'s open range
`2κ★ < g ≤ 2κ`, seamless 3-regime selective interactive phase transition, and matching
finite-Pinsker selective sample lower bound. -/
theorem mainTheorem1Spec : MainTheorem1Spec :=
  mainTheorem1_proved

/-- **Main Theorem 2:** Exact binary-vs-continuous score-free robust feasibility split,
3-class mismatch hierarchy & Lorenz–CVaR Farkas duality, algebraic Fourier–Motzkin
Strong Farkas `K`-bin LP equivalence, dilution law, and universal 2-bin refutation of
monotone proxy-mean thresholding (`A3 Prop. 5(c)`). -/
theorem mainTheorem2Spec : MainTheorem2Spec :=
  mainTheorem2_proved

/-- **Main Theorem 3:** Passive `1 / (1 - β)` contaminated selective amenability tightening
(`A1 Thm. 9`) and the exact Fourier-analytic even-vs-odd query self-correction phase
transition on `F_2^d` across `β = 1 / 2`. -/
theorem mainTheorem3Spec : MainTheorem3Spec :=
  mainTheorem3_proved

/-- **Main Theorem 4 (`NV1`–`NV5`):** Constructive extremal realizability and non-vacuity
kernel witness suite across every regime, boundary, and phase transition. -/
theorem mainTheorem4Spec : MainTheorem4Spec :=
  mainTheorem4_proved

/-- **Selective Evaluation Master Conjunction:** All four headline `∀` specifications discharged
verbatim from Modules 0–9. -/
theorem selectiveEvalMaster :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧ MainTheorem4Spec :=
  ⟨mainTheorem1Spec, mainTheorem2Spec, mainTheorem3Spec, mainTheorem4Spec⟩

/-- Explicit universal `∀` summary projecting the clamped-potential martingale bound,
algebraic Fourier–Motzkin Strong Farkas equivalence, sharp subspace-complement BLR
density, and universal even-query blackout on `H_1`. -/
theorem selectiveEval_universal_summary :
    (∀ (m : ℕ) (v : Fin m → ℝ) (γ W : ℝ) (P : TreeProver),
      1 ≤ m → IsUnitValued v → 0 ≤ γ → γ < 1 / 2 → 0 ≤ W → W ≤ (m : ℝ) →
      posPart (|W / (m : ℝ) - (∑ j : Fin m, clampedPotential γ (v j)) / (m : ℝ)| - γ) /
        (1 - 2 * γ) ≤ treeDescentRejectProb m v γ P W) ∧
    (∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      ¬ LinearSysFeasible A b ↔ FarkasRefuted A b) ∧
    (∀ d m : ℕ, 1 ≤ m → m ≤ d →
      blrTripleDensity (subspaceComplement d m) =
        (1 - 1 / (2 ^ m : ℝ)) * (1 - 2 / (2 ^ m : ℝ))) ∧
    (∀ (d k : ℕ) (hd : 1 ≤ d), 1 ≤ k →
      ∀ x ∈ affineHyperplane1 d hd, ∀ ys : Fin (2 * k) → F2Vec d,
        (∀ i, ys i ∈ affineHyperplane1 d hd) → (∑ i : Fin (2 * k), ys i) ≠ x) :=
  ⟨mainTheorem1Spec.2.2.1,
   mainTheorem2Spec.2.2.2.1,
   mainTheorem3Spec.2.2.2.1,
   mainTheorem3Spec.2.2.2.2.1⟩

end

end SelectiveEval
