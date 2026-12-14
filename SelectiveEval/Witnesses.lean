module

public import SelectiveEval.Statement
public import SelectiveEval.IPPPhaseTransition
public import SelectiveEval.KBinFarkasLP
public import SelectiveEval.PassiveAmenability
public import SelectiveEval.F2FourierCore
public import SelectiveEval.SelfCorrectionPhase
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certifiable Black-Box Selective Evaluation
## Module 9: Constructive Extremal Realizability & Non-Vacuity Witness Suite (`NV1`–`NV5`)

Proves **`mainTheorem4_proved : MainTheorem4Spec`** from `SelectiveEval/Statement.lean`:
1. **`NV1`:** Concrete `A2 App. B.1` open-range witness `(ρ = 1/5, γ = 1/4, g = 3/4)`
   separating `2κ★ = 7/10 < 3/4 < 4/5 = 2κ` with explicit martingale gap `11/40 > 1/5`.
2. **`NV2`:** Concrete selective blackout witness `(β = 3/5, ρ = 1/5, γ = 0)` and
   selective interior separation `(β = 1/5, ρ = 1/10, γ = 1/5)`.
3. **`NV3`:** Binary-vs-continuous score-free split (`2/5 < 13/25 < 14/25`), explicit
   `K = 2` Robust Score-Order Reversal & Headroom-Equalized Fractional Dominance
   (`29/55 < 23/40 < 27/40 < 4/5`), and kernel-verified rational `FarkasRefuted`
   infeasibility certificates for `nv3_rev_050` (`α = 1/2`) and `nv3_inf_060` (`α = 3/5`).
4. **`NV4`:** Exact `F_2^2 \ {00}` sharpness (`3/8 > 1/4`), exact `F_2^3` BLR equality
   attainment (`1/2 = 1/2`), universal `T_3(H_1) = 0` & `E_4(H_1) = 1/8`, and codim-2
   coset blindness on `{3, 7} ⊂ F_2^3`.
5. **`NV5`:** Passive selective amenability `2×` unseen-tail amplification witness on `Fin 4`.
-/

namespace SelectiveEval

@[expose] public section

open Finset

/-! ### 1. `NV1` & `NV2`: Open-Range Clamped Potential & Selective Phase Witnesses -/

theorem nv1_witness :
    2 * kappaStar (1 / 5) (1 / 4) = 7 / 10 ∧
    2 * kappa (1 / 5) (1 / 4) = 4 / 5 ∧
    (7 / 10 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 4 / 5 ∧
    (1 / 5 : ℝ) + (3 / 4) * ((3 / 4) - 2 * kappaStar (1 / 5) (1 / 4)) / (1 - 2 * (1 / 4)) = 11 / 40 ∧
    (1 / 5 : ℝ) < 11 / 40 ∧
    (let η1 := (3 / 4 : ℝ) - 2 * kappaStar (1 / 5) (1 / 4)
     let m1 := clampedSampleCount η1 (1 / 4)
     let q1 := clampedQueryCount (1 / 5) (1 / 4) η1 (1 / 4)
     let proto1 := selectiveClampedBBProto (Fin 2) m1 m1 q1 0 (1 / 4) (η1 / 8)
       (clampedAcceptThresh (1 / 5) (1 / 4) η1)
     1 ≤ m1 ∧ 1 ≤ q1 ∧ IsStrictSelectiveIPP proto1 0 (1 / 5) (1 / 4) 0 (3 / 4) ((1 / 4 : ℝ) / 3)) ∧
    (∀ (s : ℕ) (proto : BBInteractiveProto (Fin 5) s),
      IsStrictSelectiveIPP proto (1 / 5) (1 / 10) (1 / 5) 0 (3 / 5) (1 / 4) →
      (405 / 128 : ℝ) ≤ (s : ℝ)) := by
  have hbase : 2 * kappaStar (1 / 5) (1 / 4) = 7 / 10 ∧
      2 * kappa (1 / 5) (1 / 4) = 4 / 5 ∧
      (7 / 10 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 4 / 5 ∧
      (1 / 5 : ℝ) + (3 / 4) * ((3 / 4) - 2 * kappaStar (1 / 5) (1 / 4)) / (1 - 2 * (1 / 4)) = 11 / 40 ∧
      (1 / 5 : ℝ) < 11 / 40 := by
    unfold kappaStar kappa
    norm_num
  have hreg1 := regime1_clamped_ipp (X := Fin 2) (1 / 5) (1 / 4) 0 (3 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold kappaStar; norm_num) (by norm_num) (by norm_num)
  dsimp only at hreg1
  rw [sub_zero] at hreg1
  have hpinsk : ∀ (s : ℕ) (proto : BBInteractiveProto (Fin 5) s),
      IsStrictSelectiveIPP proto (1 / 5) (1 / 10) (1 / 5) 0 (3 / 5) (1 / 4) →
      (405 / 128 : ℝ) ≤ (s : ℝ) := by
    intro s proto hipp
    have hlb := selective_ipp_sample_lb s proto (1 / 5) (1 / 10) (1 / 5) 0 (3 / 5) (1 / 4) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by unfold kappaStarSel kappaStar rhoEff; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold kappaStarSel kappaStar rhoEff; norm_num)
      (by unfold kappaStarSel kappaStar rhoEff; norm_num)
      hipp
    have hval : (1 / 4 : ℝ) * (1 - 1 / 4) * (1 - 1 / 5 - 2 * (1 / 10)) * (1 - 2 * (1 / 5)) ^ 2 *
        (1 - 2 * (1 / 4)) ^ 2 /
        (2 * (1 - 1 / 5) ^ 2 * ((3 / 5 - 0) - 2 * kappaStarSel (1 / 5) (1 / 10) (1 / 5)) ^ 2) =
        405 / 128 := by
      unfold kappaStarSel kappaStar rhoEff
      norm_num
    linarith
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2,
    ⟨hreg1.1, hreg1.2.1, hreg1.2.2.1⟩, hpinsk⟩

theorem nv2_witness :
    diamSel (3 / 5) (1 / 5) 0 = 1 ∧
    diamSel (1 / 5) (1 / 10) (1 / 5) = 11 / 20 ∧
    2 * kappa (rhoEff (1 / 5) (1 / 10)) (1 / 5) = 3 / 5 ∧
    (11 / 20 : ℝ) < 3 / 5 ∧
    (∃ (D : FinitePMF (Fin 4)) (fV φ fPY fPN : Fin 4 → ℝ),
      D.Valid ∧ IsValidGate D (3 / 5) φ ∧
      MismatchSet D (1 / 5) 0 fPY fV ∧ MismatchSet D (1 / 5) 0 fPN fV ∧
      selectiveRisk D fPY φ = 0 ∧ selectiveRisk D fPN φ = 1) ∧
    (let ρe2 := rhoEff (1 / 5) (1 / 10)
     let η2 := (23 / 40 : ℝ) - 2 * kappaStarSel (1 / 5) (1 / 10) (1 / 5)
     let mEff2 := clampedSampleCount η2 (1 / 4)
     let M2 := selectiveRawSampleCount (1 / 5) mEff2 (1 / 4)
     let q2 := clampedQueryCount ρe2 (1 / 5) η2 (1 / 4)
     let proto2 := selectiveClampedBBProto (Fin 2) M2 mEff2 q2 0 (1 / 5) (η2 / 8)
       (clampedAcceptThresh ρe2 (1 / 5) η2)
     1 ≤ mEff2 ∧ mEff2 ≤ M2 ∧ 1 ≤ q2 ∧
       IsStrictSelectiveIPP proto2 (1 / 5) (1 / 10) (1 / 5) 0 (23 / 40) (7 * (1 / 4 : ℝ) / 12)) ∧
    (∀ (s : ℕ) (proto : BBInteractiveProto (Fin 4) s),
      ¬ IsStrictSelectiveIPP proto (3 / 5) (1 / 5) 0 0 (9 / 10) (1 / 4)) := by
  have hbase : diamSel (3 / 5) (1 / 5) 0 = 1 ∧
      diamSel (1 / 5) (1 / 10) (1 / 5) = 11 / 20 ∧
      2 * kappa (rhoEff (1 / 5) (1 / 10)) (1 / 5) = 3 / 5 ∧
      (11 / 20 : ℝ) < 3 / 5 := by
    unfold diamSel kappaStarSel kappaStar kappa rhoEff
    norm_num
  have hbo : ∃ (D : FinitePMF (Fin 4)) (fV φ fPY fPN : Fin 4 → ℝ),
      D.Valid ∧ IsValidGate D (3 / 5) φ ∧
      MismatchSet D (1 / 5) 0 fPY fV ∧ MismatchSet D (1 / 5) 0 fPN fV ∧
      selectiveRisk D fPY φ = 0 ∧ selectiveRisk D fPN φ = 1 := by
    let D : FinitePMF (Fin 4) := ⟨![3 / 5, 1 / 5, 1 / 5, 0]⟩
    let fV : Fin 4 → ℝ := ![0, 0, 1, 0]
    let φ : Fin 4 → ℝ := ![0, 1, 1, 0]
    let fPY : Fin 4 → ℝ := ![0, 0, 0, 0]
    let fPN : Fin 4 → ℝ := ![0, 1, 1, 0]
    have hD : D.Valid := by
      refine ⟨fun i => by fin_cases i <;> simp [D] <;> norm_num, ?_⟩
      rw [Fin.sum_univ_four]; simp [D]; norm_num
    have hcov : coverage D φ = 2 / 5 := by
      unfold coverage FinitePMF.expect; rw [Fin.sum_univ_four]; simp [D, φ]; norm_num
    have hgate : IsValidGate D (3 / 5) φ :=
      ⟨fun i => by fin_cases i <;> simp [φ], by linarith⟩
    have hmisY : MismatchSet D (1 / 5) 0 fPY fV := by
      refine ⟨fun i => by fin_cases i <;> simp [fPY],
        fun i => by fin_cases i <;> simp [fV], {(2 : Fin 4)},
        by simp [FinitePMF.setProb, D], fun i hi => ?_⟩
      fin_cases i
      · simp [fPY, fV]
      · simp [fPY, fV]
      · exact absurd (by simp) hi
      · simp [fPY, fV]
    have hmisN : MismatchSet D (1 / 5) 0 fPN fV := by
      refine ⟨fun i => by fin_cases i <;> simp [fPN],
        fun i => by fin_cases i <;> simp [fV], {(1 : Fin 4)},
        by simp [FinitePMF.setProb, D], fun i hi => ?_⟩
      fin_cases i
      · simp [fPN, fV]
      · exact absurd (by simp) hi
      · simp [fPN, fV]
      · simp [fPN, fV]
    have hrY : selectiveRisk D fPY φ = 0 := by
      unfold selectiveRisk; rw [Fin.sum_univ_four, hcov]; simp [D, fPY, φ]
    have hrN : selectiveRisk D fPN φ = 1 := by
      unfold selectiveRisk; rw [Fin.sum_univ_four, hcov]; simp [D, fPN, φ]; norm_num
    exact ⟨D, fV, φ, fPY, fPN, hD, hgate, hmisY, hmisN, hrY, hrN⟩
  have hreg2 := regime2_selective_clamped_ipp (X := Fin 2) (1 / 5) (1 / 10) (1 / 5) 0 (23 / 40) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold kappaStarSel kappaStar rhoEff; norm_num) (by norm_num) (by norm_num)
  dsimp only at hreg2
  rw [sub_zero] at hreg2
  have hreg3 : ∀ (s : ℕ) (proto : BBInteractiveProto (Fin 4) s),
      ¬ IsStrictSelectiveIPP proto (3 / 5) (1 / 5) 0 0 (9 / 10) (1 / 4) := fun s proto =>
    regime3_impossibility_strict s proto (3 / 5) (1 / 5) 0 0 (9 / 10) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hbase.1]; norm_num)
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hbo,
    ⟨hreg2.1, hreg2.2.1, hreg2.2.2.1, hreg2.2.2.2.1⟩, hreg3⟩

/-! ### 2. `NV3`: Binary–Continuous Split, `K = 2` Reversal & Verified Farkas Refutations -/

/-- Explicit `10 × 6` linear-inequality encoding `A x ≤ b` of the 2-bin robust certification LP
on `twoBinProbFun p` / `twoBinValFun v2` at `β = 1/2, ρ = 1/4, γ = 0` in variables
`x = (φ₀, φ₁, λ, s₀, s₁, s₂)`. -/
noncomputable def twoBinLPMat (p v2 α : ℝ) (i : Fin 10) (j : Fin 6) : ℝ :=
  match i.val with
  | 0 => if j.val = 0 then -1 else 0
  | 1 => if j.val = 1 then -1 else 0
  | 2 => if j.val = 2 then -1 else 0
  | 3 => if j.val = 3 then -1 else 0
  | 4 => if j.val = 4 then -1 else 0
  | 5 => if j.val = 5 then -1 else 0
  | 6 => if j.val = 0 ∨ j.val = 1 then -1 else 0
  | 7 => if j.val = 0 then 1 else if j.val = 2 ∨ j.val = 3 then -1 else 0
  | 8 => if j.val = 1 then 1 - v2 else if j.val = 2 ∨ j.val = 5 then -1 else 0
  | _ =>
    match j.val with
    | 0 => (p - α) / 2
    | 1 => (v2 - α) / 2
    | 2 => 1 / 4
    | 3 => (1 - p) / 2
    | 4 => p / 2
    | _ => 1 / 2

def twoBinLPRhs (i : Fin 10) : ℝ :=
  if i.val = 6 then -1 else 0

/-- Verified rational Farkas dual vector `y ≥ 0` refuting `twoBinLPMat p v2 α · x ≤ twoBinLPRhs`. -/
noncomputable def twoBinFarkasDual (p w0 w2 c : ℝ) (i : Fin 10) : ℝ :=
  match i.val with
  | 3 => (1 - p) / 2 - w0
  | 4 => p / 2
  | 5 => 1 / 2 - w2
  | 6 => c
  | 7 => w0
  | 8 => w2
  | 9 => 1
  | _ => 0

theorem twoBinLP_farkasRefuted {p v2 α w0 w2 c : ℝ}
    (hp0 : 0 ≤ p) (hw0 : 0 ≤ w0) (hw0_ub : w0 ≤ (1 - p) / 2)
    (hw2 : 0 ≤ w2) (hw2_ub : w2 ≤ 1 / 2) (hc : 0 < c)
    (hlam : w0 + w2 = 1 / 4)
    (hc0 : (p - α) / 2 + w0 = c)
    (hc1 : (v2 - α) / 2 + (1 - v2) * w2 = c) :
    FarkasRefuted (twoBinLPMat p v2 α) twoBinLPRhs := by
  refine ⟨twoBinFarkasDual p w0 w2 c, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp only [twoBinFarkasDual] <;> norm_num <;> linarith
  · intro j
    fin_cases j <;>
      (rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
           Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
           Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
           Fin.sum_univ_one];
       dsimp only [twoBinFarkasDual, twoBinLPMat];
       norm_num <;>
       linarith)
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_one]
    dsimp only [twoBinFarkasDual, twoBinLPRhs]
    norm_num
    linarith

theorem twoBin_not_alphaValid_of_farkas {p v2 α : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv0 : 0 ≤ v2) (hv1 : v2 ≤ 1)
    (href : FarkasRefuted (twoBinLPMat p v2 α) twoBinLPRhs) :
    ¬ ∃ φBin : Fin 2 → ℝ,
      KBinRobustAlphaValid ⟨twoBinProbFun p⟩ (twoBinValFun v2) twoBinAssign α (1 / 2) (1 / 4) 0 φBin := by
  rintro ⟨φBin, hval⟩
  let P : FinitePMF (Fin 3) := ⟨twoBinProbFun p⟩
  have hP : P.Valid := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp only [P, twoBinProbFun] <;> linarith
    · rw [Fin.sum_univ_three]; dsimp only [P, twoBinProbFun]; ring
  have hfV : IsUnitValued (twoBinValFun v2) := fun i => by
    fin_cases i <;> dsimp only [twoBinValFun] <;> constructor <;> linarith
  have hlp := (kBinRobustAlphaValid_iff_lpFeasible P (twoBinValFun v2) twoBinAssign φBin
    hP hfV (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 0)).mp hval
  rcases hlp with ⟨⟨hφunit, hcov⟩, lam, s, hlam0, hs0, hs_ge, hrisk⟩
  have hu0 : uPlus 0 (twoBinValFun v2 0) = 0 := by
    unfold uPlus twoBinValFun; rw [add_zero]; exact min_eq_right (by norm_num)
  have hu1 : uPlus 0 (twoBinValFun v2 1) = 1 := by
    unfold uPlus twoBinValFun; rw [add_zero]; exact min_eq_left le_rfl
  have hu2 : uPlus 0 (twoBinValFun v2 2) = v2 := by
    unfold uPlus twoBinValFun; rw [add_zero]; exact min_eq_right hv1
  have hφ0_0 : 0 ≤ φBin 0 := (hφunit 0).1
  have hφ1_0 : 0 ≤ φBin 1 := (hφunit 2).1
  have h0eq : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := rfl
  have h1eq : (⟨1, Nat.one_lt_two⟩ : Fin 2) = 1 := rfl
  have hcov_lin : 1 ≤ φBin 0 + φBin 1 := by
    unfold coverage FinitePMF.expect at hcov
    rw [Fin.sum_univ_three] at hcov
    dsimp only [P, twoBinProbFun, twoBinAssign] at hcov
    rw [h0eq, h1eq] at hcov
    have hsum : (1 - p) / 2 * φBin 0 + p / 2 * φBin 0 + 1 / 2 * φBin 1 = (φBin 0 + φBin 1) / 2 := by
      ring
    linarith
  have hs0_ge : φBin 0 - lam ≤ s 0 := by
    have h := hs_ge 0
    rw [hu0] at h; dsimp only [twoBinAssign] at h; rw [h0eq] at h; linarith
  have hs2_ge : φBin 1 * (1 - v2) - lam ≤ s 2 := by
    have h := hs_ge 2
    rw [hu2] at h; dsimp only [twoBinAssign] at h; rw [h1eq] at h; linarith
  have hrisk_lin : (p - α) / 2 * φBin 0 + (v2 - α) / 2 * φBin 1 + (1 / 4) * lam +
      ((1 - p) / 2) * s 0 + (p / 2) * s 1 + (1 / 2) * s 2 ≤ 0 := by
    unfold FinitePMF.expect at hrisk
    rw [Fin.sum_univ_three] at hrisk
    dsimp only [P, twoBinProbFun, twoBinAssign] at hrisk
    rw [hu0, hu1, hu2, h0eq, h1eq] at hrisk
    have heq : (p - α) / 2 * φBin 0 + (v2 - α) / 2 * φBin 1 + 1 / 4 * lam +
        (1 - p) / 2 * s 0 + p / 2 * s 1 + 1 / 2 * s 2 =
        1 / 4 * lam + ((1 - p) / 2 * ((0 - α) * φBin 0 + s 0) +
          p / 2 * ((1 - α) * φBin 0 + s 1) + 1 / 2 * ((v2 - α) * φBin 1 + s 2)) := by ring
    linarith
  have hfeas : LinearSysFeasible (twoBinLPMat p v2 α) twoBinLPRhs := by
    let x : Fin 6 → ℝ := fun j =>
      match j.val with
      | 0 => φBin 0
      | 1 => φBin 1
      | 2 => lam
      | 3 => s 0
      | 4 => s 1
      | _ => s 2
    refine ⟨x, fun i => ?_⟩
    fin_cases i <;>
      (rw [Fin.sum_univ_six]; dsimp only [twoBinLPMat, twoBinLPRhs, x]; norm_num;
       linarith [hφ0_0, hφ1_0, hlam0, hs0 0, hs0 1, hs0 2, hcov_lin, hs0_ge, hs2_ge, hrisk_lin])
  exact farkas_weak (twoBinLPMat p v2 α) twoBinLPRhs href hfeas

theorem nv3_witness :
    robustBudgetBin (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 2 / 5 ∧
    robustBudgetCont (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 13 / 25 ∧
    robustBudgetNaive (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 14 / 25 ∧
    (2 / 5 : ℝ) < 13 / 25 ∧ (13 / 25 : ℝ) < 14 / 25 ∧
    (∃ P : FinitePMF (Fin 3), P.Valid ∧ P.prob = twoBinProbFun (3 / 10) ∧
      let fV := twoBinValFun (7 / 20)
      worstSelectiveRiskFrac P fV (fun x => gate2 1 0 (twoBinAssign x)) (1 / 4) 0 = 4 / 5 ∧
      worstSelectiveRiskFrac P fV (fun x => gate2 0 1 (twoBinAssign x)) (1 / 4) 0 = 27 / 40 ∧
      worstSelectiveRiskFrac P fV (fun x => gate2 1 1 (twoBinAssign x)) (1 / 4) 0 = 23 / 40 ∧
      worstSelectiveRiskFrac P fV (fun x => gate2 (13 / 20) 1 (twoBinAssign x)) (1 / 4) 0 = 29 / 55 ∧
      (29 / 55 : ℝ) < 23 / 40 ∧ (23 / 40 : ℝ) < 27 / 40 ∧ (27 / 40 : ℝ) < 4 / 5 ∧
      (¬ ∃ φBin : Fin 2 → ℝ, KBinRobustAlphaValid P fV twoBinAssign (1 / 2) (1 / 2) (1 / 4) 0 φBin)) ∧
    (∃ P : FinitePMF (Fin 3), P.Valid ∧ P.prob = twoBinProbFun (2 / 5) ∧
      ¬ ∃ φBin : Fin 2 → ℝ,
        KBinRobustAlphaValid P (twoBinValFun (9 / 20)) twoBinAssign (3 / 5) (1 / 2) (1 / 4) 0 φBin) := by
  have hsplit : robustBudgetBin (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 2 / 5 ∧
      robustBudgetCont (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 13 / 25 ∧
      robustBudgetNaive (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 14 / 25 ∧
      (2 / 5 : ℝ) < 13 / 25 ∧ (13 / 25 : ℝ) < 14 / 25 := by
    unfold robustBudgetBin robustBudgetCont robustBudgetNaive posPart
    norm_num
  rcases twoBin_refutation (p := 3 / 10) (v2 := 7 / 20) (ρ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    ⟨P1, hP1_val, hP1_prob, _, _, _, _, hr10, hr01, hr11, hrHE, _, _, _⟩
  have hP1_eq : P1 = ⟨twoBinProbFun (3 / 10)⟩ := by
    cases P1
    dsimp only at hP1_prob
    rw [hP1_prob]
  have href1 : FarkasRefuted (twoBinLPMat (3 / 10) (7 / 20) (1 / 2)) twoBinLPRhs :=
    twoBinLP_farkasRefuted (w0 := 5 / 44) (w2 := 3 / 22) (c := 3 / 220)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hno1 : ¬ ∃ φBin : Fin 2 → ℝ,
      KBinRobustAlphaValid P1 (twoBinValFun (7 / 20)) twoBinAssign (1 / 2) (1 / 2) (1 / 4) 0 φBin := by
    rw [hP1_eq]
    exact twoBin_not_alphaValid_of_farkas (by norm_num) (by norm_num) (by norm_num) (by norm_num) href1
  have href2 : FarkasRefuted (twoBinLPMat (2 / 5) (9 / 20) (3 / 5)) twoBinLPRhs :=
    twoBinLP_farkasRefuted (w0 := 13 / 124) (w2 := 9 / 62) (c := 3 / 620)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hno2 : ¬ ∃ φBin : Fin 2 → ℝ,
      KBinRobustAlphaValid ⟨twoBinProbFun (2 / 5)⟩ (twoBinValFun (9 / 20)) twoBinAssign
        (3 / 5) (1 / 2) (1 / 4) 0 φBin :=
    twoBin_not_alphaValid_of_farkas (by norm_num) (by norm_num) (by norm_num) (by norm_num) href2
  have hP2_val : (⟨twoBinProbFun (2 / 5)⟩ : FinitePMF (Fin 3)).Valid := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp only [twoBinProbFun] <;> norm_num
    · rw [Fin.sum_univ_three]; dsimp only [twoBinProbFun]; norm_num
  have h13 : (1 - (7 / 20 : ℝ)) = 13 / 20 := by norm_num
  rw [h13] at hrHE
  refine ⟨hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1, hsplit.2.2.2.2, ?_, ?_⟩
  · refine ⟨P1, hP1_val, hP1_prob, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, hno1⟩
    · rw [hr10]; norm_num
    · rw [hr01]; norm_num
    · rw [hr11]; norm_num
    · rw [hrHE]; norm_num
  · exact ⟨⟨twoBinProbFun (2 / 5)⟩, hP2_val, rfl, hno2⟩

/-! ### 3. `NV4`: $\mathbb{F}_2^d$ Sharpness, Exact BLR `1/2 = 1/2` Witness & `H_1` Phase Transition -/

theorem blrTripleDensity_affineHyperplane1 (d : ℕ) (hd : 1 ≤ d) :
    blrTripleDensity (affineHyperplane1 d hd) = 0 := by
  rw [blrTripleDensity_eq_card]
  have hemp : (Finset.univ.filter fun p : F2Vec d × F2Vec d =>
      p.1 ∈ affineHyperplane1 d hd ∧ p.2 ∈ affineHyperplane1 d hd ∧
      p.1 + p.2 ∈ affineHyperplane1 d hd) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ h
    rcases h with ⟨h1, h2, h12⟩
    have hc1 : p.1 ⟨0, hd⟩ = 1 := (Finset.mem_filter.mp h1).2
    have hc2 : p.2 ⟨0, hd⟩ = 1 := (Finset.mem_filter.mp h2).2
    have hc12 : (p.1 + p.2) ⟨0, hd⟩ = 1 := (Finset.mem_filter.mp h12).2
    change p.1 ⟨0, hd⟩ + p.2 ⟨0, hd⟩ = 1 at hc12
    rw [hc1, hc2] at hc12
    exact absurd hc12 (by decide)
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

theorem additiveEnergy4_affineHyperplane1 (d : ℕ) (hd : 1 ≤ d) :
    additiveEnergy4 (affineHyperplane1 d hd) = 1 / 8 := by
  set H := affineHyperplane1 d hd
  have hH_eq : H = subspaceComplement d 1 := by
    ext x
    simp only [H, affineHyperplane1, subspaceComplement, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨⟨0, hd⟩, Nat.zero_lt_one, ?_⟩
      rw [hx]; decide
    · rintro ⟨i, hi, hne⟩
      have hi0 : i = ⟨0, hd⟩ := Fin.ext (by dsimp; omega)
      subst hi0
      rcases zmod2_eq_zero_or_one (x ⟨0, hd⟩) with h0 | h1
      · exact absurd h0 hne
      · exact h1
  have hH_sdiff : H = Finset.univ \ coordZeroSubspace d 1 := by
    rw [hH_eq]
    ext x
    simp only [subspaceComplement, coordZeroSubspace, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_forall, exists_prop]
  have hHcard : H.card = 2 ^ (d - 1) := by
    rw [hH_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, f2Vec_card,
      coordZeroSubspace_card d 1 hd]
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [← Nat.add_sub_of_le hd, pow_add, pow_one]
    omega
  rw [additiveEnergy4_eq_card]
  have hfilt_eq : (Finset.univ.filter fun q : F2Vec d × F2Vec d × F2Vec d =>
      q.1 ∈ H ∧ q.2.1 ∈ H ∧ q.2.2 ∈ H ∧ q.1 + q.2.1 + q.2.2 ∈ H) = H ×ˢ (H ×ˢ H) := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨hx, hy, hz, _⟩; exact ⟨hx, hy, hz⟩
    · rintro ⟨hx, hy, hz⟩
      refine ⟨hx, hy, hz, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change x ⟨0, hd⟩ + y ⟨0, hd⟩ + z ⟨0, hd⟩ = 1
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hz).2]
      decide
  rw [hfilt_eq, Finset.card_product, Finset.card_product, hHcard]
  have hpow_r : (2 ^ d : ℝ) = 2 * (2 ^ (d - 1) : ℝ) := by
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [← Nat.add_sub_of_le hd, pow_add, pow_one]
    exact_mod_cast hpow
  push_cast
  rw [hpow_r]
  have hne : (2 ^ (d - 1) : ℝ) ≠ 0 := by positivity
  field_simp [hne]
  ring

private theorem f2Vec3_eq_iff (x y : F2Vec 3) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private theorem f2Vec3OfNat_injOn :
    ∀ a ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
    ∀ b ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
      f2Vec3OfNat a = f2Vec3OfNat b → a = b := by
  decide

private theorem f2Vec3_mem_univ_ofNat (z : F2Vec 3) :
    z ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ).image f2Vec3OfNat := by
  have h0 := zmod2_eq_zero_or_one (z 0)
  have h1 := zmod2_eq_zero_or_one (z 1)
  have h2 := zmod2_eq_zero_or_one (z 2)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Finset.mem_image.mpr ⟨0, by decide, (f2Vec3_eq_iff _ _).mpr ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide⟩⟩
  · exact Finset.mem_image.mpr ⟨4, by decide, (f2Vec3_eq_iff _ _).mpr ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide⟩⟩
  · exact Finset.mem_image.mpr ⟨2, by decide, (f2Vec3_eq_iff _ _).mpr ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide⟩⟩
  · exact Finset.mem_image.mpr ⟨6, by decide, (f2Vec3_eq_iff _ _).mpr ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide⟩⟩
  · exact Finset.mem_image.mpr ⟨1, by decide, (f2Vec3_eq_iff _ _).mpr ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide⟩⟩
  · exact Finset.mem_image.mpr ⟨5, by decide, (f2Vec3_eq_iff _ _).mpr ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide⟩⟩
  · exact Finset.mem_image.mpr ⟨3, by decide, (f2Vec3_eq_iff _ _).mpr ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide⟩⟩
  · exact Finset.mem_image.mpr ⟨7, by decide, (f2Vec3_eq_iff _ _).mpr ⟨by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide⟩⟩

theorem nv4_witness :
    blrTripleDensity (subspaceComplement 2 2) = 3 / 8 ∧ (1 / 4 : ℝ) < 3 / 8 ∧
    (let A3 := ({2, 3, 4, 5, 6, 7} : Finset ℕ).image f2Vec3OfNat
     let x3 := f2Vec3OfNat 2
     let f3 : F2Vec 3 → ZMod 2 := fun z => if z = f2Vec3OfNat 4 then 1 else 0
     (((validPairs A3 x3).filter fun y => f3 y + f3 (x3 + y) ≠ f2Dot 0 x3).card : ℝ) /
       ((validPairs A3 x3).card : ℝ) = 1 / 2 ∧
     2 * (1 - (1 / 4 : ℝ)) * selectiveParityErr A3 0 f3 / (1 - 2 * (1 / 4 : ℝ)) = 1 / 2) ∧
    blrTripleDensity (affineHyperplane1 3 (Nat.succ_le_succ (Nat.zero_le 2))) = 0 ∧
    additiveEnergy4 (affineHyperplane1 3 (Nat.succ_le_succ (Nat.zero_le 2))) = 1 / 8 ∧
    (let C := ({3, 7} : Finset ℕ).image f2Vec3OfNat
     (∀ x ∈ C, f2Dot (f2Vec3OfNat 0) x = f2Dot (f2Vec3OfNat 3) x) ∧
     f2Dot (f2Vec3OfNat 0) (f2Vec3OfNat 1) ≠ f2Dot (f2Vec3OfNat 3) (f2Vec3OfNat 1)) := by
  have hsub2 : blrTripleDensity (subspaceComplement 2 2) = 3 / 8 := by
    rw [blrTripleDensity_subspaceComplement 2 2 (by omega) (by omega)]
    norm_num
  have hblr_eq :
      let A3 := ({2, 3, 4, 5, 6, 7} : Finset ℕ).image f2Vec3OfNat
      let x3 := f2Vec3OfNat 2
      let f3 : F2Vec 3 → ZMod 2 := fun z => if z = f2Vec3OfNat 4 then 1 else 0
      (((validPairs A3 x3).filter fun y => f3 y + f3 (x3 + y) ≠ f2Dot 0 x3).card : ℝ) /
        ((validPairs A3 x3).card : ℝ) = 1 / 2 ∧
      2 * (1 - (1 / 4 : ℝ)) * selectiveParityErr A3 0 f3 / (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 := by
    dsimp only
    set A3 : Finset (F2Vec 3) := ({2, 3, 4, 5, 6, 7} : Finset ℕ).image f2Vec3OfNat
    set x3 : F2Vec 3 := f2Vec3OfNat 2
    set f3 : F2Vec 3 → ZMod 2 := fun z => if z = f2Vec3OfNat 4 then 1 else 0
    have hA3_card : A3.card = 6 := by
      have hsub : ({2, 3, 4, 5, 6, 7} : Finset ℕ) ⊆ {0, 1, 2, 3, 4, 5, 6, 7} := by decide
      rw [Finset.card_image_of_injOn]
      · decide
      · intro a ha b hb hab
        exact f2Vec3OfNat_injOn a (hsub ha) b (hsub hb) hab
    have herr_set : A3.filter (fun z => f3 z ≠ f2Dot 0 z) = {f2Vec3OfNat 4} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hne⟩
        rw [f2Dot_zero_left] at hne
        dsimp only [f3] at hne
        by_contra h4
        simp [h4] at hne
      · rintro rfl
        refine ⟨Finset.mem_image.mpr ⟨4, by decide, rfl⟩, ?_⟩
        rw [f2Dot_zero_left]
        dsimp only [f3]
        simp
    have herr_val : selectiveParityErr A3 0 f3 = 1 / 6 := by
      unfold selectiveParityErr
      rw [herr_set, Finset.card_singleton, hA3_card]
      norm_num
    have hvp_set : validPairs A3 x3 = ({4, 5, 6, 7} : Finset ℕ).image f2Vec3OfNat := by
      ext y
      rcases Finset.mem_image.mp (f2Vec3_mem_univ_ofNat y) with ⟨k, hk, rfl⟩
      simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and, A3, x3, Finset.mem_image]
      fin_cases hk <;> decide
    have hvp_card : (validPairs A3 x3).card = 4 := by
      have hsub : ({4, 5, 6, 7} : Finset ℕ) ⊆ {0, 1, 2, 3, 4, 5, 6, 7} := by decide
      rw [hvp_set, Finset.card_image_of_injOn]
      · decide
      · intro a ha b hb hab
        exact f2Vec3OfNat_injOn a (hsub ha) b (hsub hb) hab
    have hbad_set : (validPairs A3 x3).filter (fun y => f3 y + f3 (x3 + y) ≠ f2Dot 0 x3) =
        ({4, 6} : Finset ℕ).image f2Vec3OfNat := by
      ext y
      rw [hvp_set, Finset.mem_filter]
      constructor
      · rintro ⟨hy, hne⟩
        rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
        fin_cases hk
        · exact Finset.mem_image.mpr ⟨4, by decide, rfl⟩
        · exfalso; apply hne; dsimp only [f3, x3]; decide
        · exact Finset.mem_image.mpr ⟨6, by decide, rfl⟩
        · exfalso; apply hne; dsimp only [f3, x3]; decide
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
        fin_cases hk
        · exact ⟨Finset.mem_image.mpr ⟨4, by decide, rfl⟩, by dsimp only [f3, x3]; decide⟩
        · exact ⟨Finset.mem_image.mpr ⟨6, by decide, rfl⟩, by dsimp only [f3, x3]; decide⟩
    have hbad_card : ((validPairs A3 x3).filter (fun y => f3 y + f3 (x3 + y) ≠ f2Dot 0 x3)).card = 2 := by
      have hsub : ({4, 6} : Finset ℕ) ⊆ {0, 1, 2, 3, 4, 5, 6, 7} := by decide
      rw [hbad_set, Finset.card_image_of_injOn]
      · decide
      · intro a ha b hb hab
        exact f2Vec3OfNat_injOn a (hsub ha) b (hsub hb) hab
    rw [hbad_card, hvp_card, herr_val]
    norm_num
  have hcodim2 :
      let C := ({3, 7} : Finset ℕ).image f2Vec3OfNat
      (∀ x ∈ C, f2Dot (f2Vec3OfNat 0) x = f2Dot (f2Vec3OfNat 3) x) ∧
      f2Dot (f2Vec3OfNat 0) (f2Vec3OfNat 1) ≠ f2Dot (f2Vec3OfNat 3) (f2Vec3OfNat 1) := by
    dsimp only
    refine ⟨?_, by decide⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    fin_cases hk <;> decide
  exact ⟨hsub2, by norm_num, hblr_eq,
    blrTripleDensity_affineHyperplane1 3 (Nat.succ_le_succ (Nat.zero_le 2)),
    additiveEnergy4_affineHyperplane1 3 (Nat.succ_le_succ (Nat.zero_le 2)),
    hcodim2⟩

/-! ### 4. `NV5`: Passive Selective Amenability `2×` Amplification Witness & Assembly -/

theorem nv5_witness :
    ∃ D : FinitePMF (Fin 4), D.Valid ∧ (∀ x, D.prob x = 1 / 4) ∧
      ∃ U : Finset (Fin 4), U.card = 2 ∧ unseenTailMass D U = 1 / 2 ∧
        min 1 (unseenTailMass D U / (1 - (1 / 2 : ℝ))) = 1 ∧
        ∃ (c f f' : Fin 4 → Bool) (φ : Fin 4 → ℝ),
          IsValidGate D (1 / 2) φ ∧ (∀ x ∈ U, f x = f' x) ∧
          selectiveRisk D (indLoss c f) φ = 0 ∧ selectiveRisk D (indLoss c f') φ = 1 ∧
          |selectiveRisk D (indLoss c f) φ - selectiveRisk D (indLoss c f') φ| = 1 := by
  let D : FinitePMF (Fin 4) := ⟨fun _ => 1 / 4⟩
  let U : Finset (Fin 4) := {0, 1}
  have hD : D.Valid := by
    refine ⟨fun _ => by norm_num, ?_⟩
    rw [Fin.sum_univ_four]; dsimp only [D]; norm_num
  have hUcard : U.card = 2 := by decide
  have hsdiff : (Finset.univ : Finset (Fin 4)) \ U = {2, 3} := by decide
  have htail : unseenTailMass D U = 1 / 2 := by
    unfold unseenTailMass FinitePMF.setProb
    rw [hsdiff, Finset.sum_pair (by decide)]
    dsimp only [D]; norm_num
  have hmin1 : min 1 (unseenTailMass D U / (1 - (1 / 2 : ℝ))) = 1 := by
    rw [htail]; norm_num
  let c : Fin 4 → Bool := fun _ => false
  let f' : Fin 4 → Bool := fun x => if x ∈ U then c x else !(c x)
  let φ : Fin 4 → ℝ := tailCouplingGate D (1 / 2) U
  have hpr := tailCouplingGate_props D c U hD (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hr0 : selectiveRisk D (indLoss c c) φ = 0 := hpr.2.1
  have hr1 : selectiveRisk D (indLoss c f') φ = 1 := by
    have h := hpr.2.2
    rw [hmin1] at h
    exact h
  refine ⟨D, hD, fun _ => rfl, U, hUcard, htail, hmin1, c, c, f', φ, hpr.1,
    fun x hx => by dsimp only [f']; simp [hx], hr0, hr1, ?_⟩
  rw [hr0, hr1]; norm_num

/-- Complete proof of **Main Theorem 4** (`MainTheorem4Spec`, `NV1`–`NV5`). -/
theorem mainTheorem4_proved : MainTheorem4Spec :=
  ⟨nv1_witness, nv2_witness, nv3_witness, nv4_witness, nv5_witness⟩

end

end SelectiveEval
