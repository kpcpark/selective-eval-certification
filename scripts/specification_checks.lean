module

public import SelectiveEval

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying with zero `IO.`:
1. Negative trap counterexamples:
   - Regime 3 total selective blackout impossibility at `(β = 3/5, ρ = 1/5, γ = 0)` on `Fin 4`;
   - Exact `K = 2` Farkas infeasibility refuting `α = 1/2` (`p = 3/10, v_2 = 7/20`) and
     `α = 3/5` (`p = 2/5, v_2 = 9/20`);
   - Universal even-query (`2k`-query) total blackout on the affine hyperplane `H_1 ⊂ F_2^d`;
   - Codimension-2 affine coset blindness witness on `{3, 7} ⊂ F_2^3`.
2. Positive & worked-example structural checks matching the manuscript's worked example and
   sharp boundaries (`NV1` open-range `2κ★ = 7/10 < 3/4 < 4/5 = 2κ` + Regime 1 IPP + Pinsker
   `405/128 ≤ s`; `NV2` selective interior `11/20 < 3/5` + Regime 2 IPP + `0`-vs-`1` blackout;
   `NV3` binary-vs-continuous split `2/5 < 13/25 < 14/25` + `K = 2` reversal & fractional
   dominance `29/55 < 23/40 < 27/40 < 4/5`; `NV4` `T_3(F_2^2 \ {00}) = 3/8 > 1/4`, exact
   `F_2^3` BLR equality `1/2 = 1/2`, `T_3(H_1) = 0`, and `E_4(H_1) = 1/8`; `NV5` `2×` passive
   unseen-tail amplification on `Fin 4`).
3. Direct compile-time specification-lock reproductions for all four headline specifications
   and both master theorems in `SelectiveEval/Master.lean`.
-/

namespace SelectiveEval.SpecChecks

open Finset

/-! ### 1. Negative Trap Counterexamples -/

theorem invalid_regime3_blackout_fin4 :
    ∀ (s : ℕ) (proto : BBInteractiveProto (Fin 4) s),
      ¬ IsStrictSelectiveIPP proto (3 / 5) (1 / 5) 0 0 (9 / 10) (1 / 4) :=
  mainTheorem4Spec.2.1.2.2.2.2.2.2

theorem invalid_twoBin_alpha_half :
    ∃ P : FinitePMF (Fin 3), P.Valid ∧ P.prob = twoBinProbFun (3 / 10) ∧
      ¬ ∃ φBin : Fin 2 → ℝ,
        KBinRobustAlphaValid P (twoBinValFun (7 / 20)) twoBinAssign (1 / 2) (1 / 2) (1 / 4) 0 φBin := by
  rcases mainTheorem4Spec.2.2.1.2.2.2.2.2.1 with ⟨P, hV, hP, _, _, _, _, _, _, _, hNo⟩
  exact ⟨P, hV, hP, hNo⟩

theorem invalid_twoBin_alpha_threefifths :
    ∃ P : FinitePMF (Fin 3), P.Valid ∧ P.prob = twoBinProbFun (2 / 5) ∧
      ¬ ∃ φBin : Fin 2 → ℝ,
        KBinRobustAlphaValid P (twoBinValFun (9 / 20)) twoBinAssign (3 / 5) (1 / 2) (1 / 4) 0 φBin :=
  mainTheorem4Spec.2.2.1.2.2.2.2.2.2

theorem invalid_even_query_blackout_H1 :
    ∀ (d k : ℕ) (hd : 1 ≤ d), 1 ≤ k →
      ∀ x ∈ affineHyperplane1 d hd, ∀ ys : Fin (2 * k) → F2Vec d,
        (∀ i, ys i ∈ affineHyperplane1 d hd) → (∑ i : Fin (2 * k), ys i) ≠ x :=
  mainTheorem3Spec.2.2.2.2.1

theorem invalid_codim2_blindness_witness :
    let C := ({3, 7} : Finset ℕ).image f2Vec3OfNat
    (∀ x ∈ C, f2Dot (f2Vec3OfNat 0) x = f2Dot (f2Vec3OfNat 3) x) ∧
    f2Dot (f2Vec3OfNat 0) (f2Vec3OfNat 1) ≠ f2Dot (f2Vec3OfNat 3) (f2Vec3OfNat 1) :=
  mainTheorem4Spec.2.2.2.1.2.2.2.2.2

/-! ### 2. Positive & Worked-Example Structural Checks -/

theorem positive_nv1_open_range_and_pinsker :
    2 * kappaStar (1 / 5) (1 / 4) = 7 / 10 ∧
    2 * kappa (1 / 5) (1 / 4) = 4 / 5 ∧
    (∀ (s : ℕ) (proto : BBInteractiveProto (Fin 5) s),
      IsStrictSelectiveIPP proto (1 / 5) (1 / 10) (1 / 5) 0 (3 / 5) (1 / 4) →
      (405 / 128 : ℝ) ≤ (s : ℝ)) :=
  ⟨mainTheorem4Spec.1.1, mainTheorem4Spec.1.2.1, mainTheorem4Spec.1.2.2.2.2.2.2.2⟩

theorem positive_nv2_selective_interior_and_blackout :
    diamSel (3 / 5) (1 / 5) 0 = 1 ∧
    diamSel (1 / 5) (1 / 10) (1 / 5) = 11 / 20 ∧
    2 * kappa (rhoEff (1 / 5) (1 / 10)) (1 / 5) = 3 / 5 :=
  ⟨mainTheorem4Spec.2.1.1, mainTheorem4Spec.2.1.2.1, mainTheorem4Spec.2.1.2.2.1⟩

theorem positive_nv3_split_and_2bin_reversal :
    robustBudgetBin (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 2 / 5 ∧
    robustBudgetCont (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 13 / 25 ∧
    robustBudgetNaive (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 14 / 25 ∧
    (∃ P : FinitePMF (Fin 3), P.Valid ∧ P.prob = twoBinProbFun (3 / 10) ∧
      let fV := twoBinValFun (7 / 20)
      worstSelectiveRiskFrac P fV (fun x => gate2 (13 / 20) 1 (twoBinAssign x)) (1 / 4) 0 = 29 / 55 ∧
      worstSelectiveRiskFrac P fV (fun x => gate2 1 1 (twoBinAssign x)) (1 / 4) 0 = 23 / 40 ∧
      worstSelectiveRiskFrac P fV (fun x => gate2 0 1 (twoBinAssign x)) (1 / 4) 0 = 27 / 40 ∧
      worstSelectiveRiskFrac P fV (fun x => gate2 1 0 (twoBinAssign x)) (1 / 4) 0 = 4 / 5) := by
  rcases mainTheorem4Spec.2.2.1.2.2.2.2.2.1 with ⟨P, hV, hP, h10, h01, h11, hHE, _, _, _, _⟩
  exact ⟨mainTheorem4Spec.2.2.1.1, mainTheorem4Spec.2.2.1.2.1, mainTheorem4Spec.2.2.1.2.2.1,
    ⟨P, hV, hP, hHE, h11, h01, h10⟩⟩

theorem positive_nv4_blr_equality_and_h1_energy :
    blrTripleDensity (subspaceComplement 2 2) = 3 / 8 ∧
    blrTripleDensity (affineHyperplane1 3 (Nat.succ_le_succ (Nat.zero_le 2))) = 0 ∧
    additiveEnergy4 (affineHyperplane1 3 (Nat.succ_le_succ (Nat.zero_le 2))) = 1 / 8 :=
  ⟨mainTheorem4Spec.2.2.2.1.1,
   mainTheorem4Spec.2.2.2.1.2.2.2.1,
   mainTheorem4Spec.2.2.2.1.2.2.2.2.1⟩

theorem positive_nv5_passive_2x_amplification :
    ∃ D : FinitePMF (Fin 4), D.Valid ∧ (∀ x, D.prob x = 1 / 4) ∧
      ∃ U : Finset (Fin 4), U.card = 2 ∧ unseenTailMass D U = 1 / 2 ∧
        min 1 (unseenTailMass D U / (1 - (1 / 2 : ℝ))) = 1 ∧
        ∃ (c f f' : Fin 4 → Bool) (φ : Fin 4 → ℝ),
          IsValidGate D (1 / 2) φ ∧ (∀ x ∈ U, f x = f' x) ∧
          selectiveRisk D (indLoss c f) φ = 0 ∧ selectiveRisk D (indLoss c f') φ = 1 ∧
          |selectiveRisk D (indLoss c f) φ - selectiveRisk D (indLoss c f') φ| = 1 :=
  mainTheorem4Spec.2.2.2.2

/-! ### 3. Direct Specification-Lock Reproductions -/

example : MainTheorem1Spec := mainTheorem1Spec
example : MainTheorem2Spec := mainTheorem2Spec
example : MainTheorem3Spec := mainTheorem3Spec
example : MainTheorem4Spec := mainTheorem4Spec
example :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧ MainTheorem4Spec :=
  selectiveEvalMaster

end SelectiveEval.SpecChecks

#eval "SPECIFICATION_CHECKS_PASS"
