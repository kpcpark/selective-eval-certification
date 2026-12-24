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
   adapting A2 Fig. 6's balanced-tree skeleton in our finite exact-real-message model
   (retained-emission count `m_eff`, raw-draw count `M` scaling as `1/(1-β)`, explicit rounded
   leaf-query bound `q`, round count, `q`-leaf locality; doubly-sublinear efficiency criteria,
   runtime, and message bit-cost are not formalized) to establish correctness and query locality
   on `2κ★ < g ≤ 2κ` (Regime 1 `β = 0`) and across `0 < β < 1 - 2ρ` (Regime 2);
   Regime 3 impossibility separating strict (`g < diam_sel, ε_f < 1`) from closed
   (`g ≤ diam_sel, ε_f ≤ 1`) soundness; and finite-Pinsker sample lower bound with explicit
   `(1 - 2ρ/(1-β))(1 - 2γ)^2(1 - 2δ)^2` prefactor under interior conditions.
2. `mainTheorem2Spec : MainTheorem2Spec` — Existential score-free robust feasibility boundaries
   across all 3 mismatch classes (`M^set ⊆ M^frac ⊆ M^coupled`, expected-mass `M^frac`) with
   explicit strict-separation conditions and capped `min(1, ·)` formulas, plus discrete-subset
   (`MismatchSet`) no-`(_)_+` answer-all certification thresholds; coupled-oracle single-scalar
   Lorenz–CVaR Farkas `IFF` and ratio monotonicity; pure algebraic Fourier–Motzkin Strong
   Farkas Lemma and partition-measurable (`bin`-constant) `K`-bin robust LP equivalence;
   positive-scaling algebraic homogeneity (randomized-gate dilution when scaled weights stay in
   `[0, 1]`); and a universal 2-bin positive-mismatch (`ρ > 0`, `M^frac`) limit on extending
   Kotte's zero-mismatch `Prop. 5(c)` with fractional dominance over deterministic bin-constant
   gates.
3. `mainTheorem3Spec : MainTheorem3Spec` — Passive contaminated selective amenability
   tightening (extending `A1 Thm. 9`) with exact unseen-tail sensitivity `min(1, t / (1 - β))`
   (linear `1 / (1 - β)` up to `t ≤ 1 - β`); self-contained `F_2^d` Fourier analysis proving
   a uniform 2-query BLR guarantee below `β = 1/2` (`validPairs` density `(1 - 2β)_+`, global
   `T_3(A) ≥ (1 - β)(1 - 2β)_+`, exact subspace-complement sharpness at every `β = 2^{-m}`,
   selective tolerance `2(1 - β) ε_sel / (1 - 2β)`) contrasted at `β = 1/2` with the offset
   hyperplane `H_1` even-parity-sum obstruction (`2k`-sums); global additive-energy lower bound
   `E_4(A) ≥ (1 - β)^4 + (1 - β)^2 β^2 / (2^d - 1)` separated from pointwise 3-query affine-coset
   recovery (`≤ 3 ε_sel`); and offset-`H_1` codim-1 calculation vs. universal codim-`≥ 2`
   affine-coset blindness.
4. `mainTheorem4Spec : MainTheorem4Spec` — Concrete kernel witnesses (`NV1`–`NV5`) for Regime
   1/2 clamped interiors, Pinsker bound, blackout strict impossibility, binary-vs-continuous
   separation, 2-bin reversal & `FarkasRefuted` certificates, `F_2^d` BLR/`H_1`/codim-2
   witnesses, and passive `2×` unseen-tail amplification.
5. `selectiveEvalMaster` — Master conjunction of all four headline specifications.
-/

namespace SelectiveEval

@[expose] public section

/-- **Main Theorem 1:** Clamped-potential interactive protocol adapting A2 Fig. 6's balanced-tree
skeleton with correctness, explicit sample/round/query counts (`m_eff`, `M` scaling as `1/(1-β)`,
rounded leaf-query bound `q`, round count), and `q`-leaf score-query locality on
`2κ★ < g ≤ 2κ` (Regime 1) and `0 < β < 1 - 2ρ` (Regime 2) in the finite exact-real-message model
(verifier runtime, message bit-cost, and doubly-sublinear efficiency criteria are not formalized),
3-regime selective boundaries (strict vs. closed separated), and finite-Pinsker sample lower bound
with explicit `(1 - 2ρ/(1-β))(1 - 2γ)^2(1 - 2δ)^2` prefactor under interior conditions. -/
theorem mainTheorem1Spec : MainTheorem1Spec :=
  mainTheorem1_proved

/-- **Main Theorem 2:** Existential score-free robust feasibility boundaries across all 3 classes
(explicit strict-separation conditions & capped `min(1, ·)` formulas) and `MismatchSet`
answer-all thresholds; 3-class hierarchy (expected-mass `MismatchFrac`) & Lorenz–CVaR Farkas
duality; algebraic Fourier–Motzkin Strong Farkas for partition-measurable `K`-bin LPs;
positive-scaling algebraic homogeneity; and 2-bin positive-mismatch (`ρ > 0`, `M^frac`) limit
on extending Kotte's zero-mismatch `Prop. 5(c)` with bin-constant fractional dominance. -/
theorem mainTheorem2Spec : MainTheorem2Spec :=
  mainTheorem2_proved

/-- **Main Theorem 3:** Passive contaminated selective amenability tightening (`A1 Thm. 9`) with
exact `min(1, t / (1 - β))` unseen-tail sensitivity, uniform 2-query BLR guarantee on `F_2^d`
for `β < 1 / 2` vs. offset-hyperplane `H_1` even-parity-sum obstruction at `β = 1 / 2`,
global `E_4(A)` vs. pointwise affine-coset 3-query recovery, and offset-`H_1` codim-1
calculation vs. universal codim-`≥ 2` affine-coset blindness. -/
theorem mainTheorem3Spec : MainTheorem3Spec :=
  mainTheorem3_proved

/-- **Main Theorem 4 (`NV1`–`NV5`):** Concrete kernel witnesses for Regime 1/2 clamped interiors,
Pinsker bound, blackout strict impossibility, binary-vs-continuous separation, 2-bin reversal
& Farkas infeasibility, `F_2^d` BLR/`H_1`/codim-2 witnesses, and passive `2×` amplification. -/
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
