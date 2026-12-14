module

public import SelectiveEval.Statement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certifiable Black-Box Selective Evaluation
## Module 1: Clamped Verifier Potential & Length-Proportional Balanced Binary-Tree Martingale

Proves **Main Theorem 1(a)** from `SelectiveEval/Statement.lean`:
1. Pointwise clamped-potential bounds (`|p - Ψ_γ(v)| ≤ γ` off `B`, `≤ 1 - γ` everywhere)
   and exact `κ★ = ρ + (1 - 2ρ)γ` mean discrepancy under `MismatchSet`.
2. The exact One-Banded-Descent Clamped Martingale Lemma on the length-proportional
   balanced binary interval tree `𝒯_m` for ALL `m ≥ 1`, sharpening A2 `Lem. A.1` from
   unclipped `v̄` and denominator `1 - γ` to clamped `Ψ_γ(v)` and denominator `1 - 2γ`.
3. Exact honest partial-sum leaf-rejection identity and uniform leaf-path equivalence
   bridging `treeDescentRejectProb` to `selectiveClampedBBProto` in Module 3.
-/

namespace SelectiveEval

@[expose] public section

open Finset

private theorem ite_true_eq {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_false_eq {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ### 1. Pointwise Clamped Potential & Mean Discrepancy (`Thm 1a-i`) -/

theorem clampedPotential_bounds {γ v : ℝ} (_hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) :
    γ ≤ clampedPotential γ v ∧ clampedPotential γ v ≤ 1 - γ := by
  unfold clampedPotential
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem clampedPotential_unit {γ v : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) :
    0 ≤ clampedPotential γ v ∧ clampedPotential γ v ≤ 1 := by
  have ⟨h1, h2⟩ := clampedPotential_bounds (v := v) hγ0 hγ
  exact ⟨by linarith, by linarith⟩

theorem clampedPotential_abs_sub_le_one_sub {p v γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) :
    |p - clampedPotential γ v| ≤ 1 - γ := by
  have ⟨h1, h2⟩ := clampedPotential_bounds (v := v) hγ0 hγ
  rw [abs_le]
  constructor <;> linarith

theorem clampedPotential_abs_sub_le_gamma {p v γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hpv : |p - v| ≤ γ) :
    |p - clampedPotential γ v| ≤ γ := by
  rw [abs_le] at hpv ⊢
  unfold clampedPotential
  by_cases hv1 : v ≤ 1 - γ
  · rw [min_eq_right hv1]
    by_cases hv2 : γ ≤ v
    · rw [max_eq_right hv2]; exact hpv
    · push Not at hv2
      rw [max_eq_left (le_of_lt hv2)]
      constructor <;> linarith
  · push Not at hv1
    rw [min_eq_left (le_of_lt hv1), max_eq_right (by linarith)]
    constructor <;> linarith

theorem kappaStar_eq (ρ γ : ℝ) : kappaStar ρ γ = γ + ρ * (1 - 2 * γ) := by
  unfold kappaStar; ring

theorem kappaStar_le_kappa {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    kappaStar ρ γ ≤ kappa ρ γ := by
  unfold kappaStar kappa
  nlinarith

theorem rhoEff_eq_div {β ρ : ℝ} (_hβ0 : 0 ≤ β) (hρ0 : 0 ≤ ρ) (hβρ : β < 1 - 2 * ρ) :
    rhoEff β ρ = ρ / (1 - β) := by
  unfold rhoEff
  have h1β : 0 < 1 - β := by linarith
  apply min_eq_right
  rw [div_le_one h1β]
  linarith

theorem rhoEff_lt_half {β ρ : ℝ} (hβ0 : 0 ≤ β) (hρ0 : 0 ≤ ρ) (hβρ : β < 1 - 2 * ρ) :
    rhoEff β ρ < 1 / 2 := by
  rw [rhoEff_eq_div hβ0 hρ0 hβρ]
  have h1β : 0 < 1 - β := by linarith
  rw [div_lt_div_iff₀ h1β (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem clampedPotential_expect_abs_le_kappaStar {X : Type} [Fintype X]
    (P : FinitePMF X) {ρ γ : ℝ} {fP fV : X → ℝ}
    (hP : P.Valid) (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hmis : MismatchSet P ρ γ fP fV) :
    P.expect (fun x => |fP x - clampedPotential γ (fV x)|) ≤ kappaStar ρ γ := by
  classical
  rcases hmis with ⟨hfP, _hfV, B, hBρ, hBoff⟩
  have h_pt : ∀ x : X,
      P.prob x * |fP x - clampedPotential γ (fV x)| ≤
        P.prob x * (γ + (if x ∈ B then (1 - 2 * γ) else 0)) := by
    intro x
    apply mul_le_mul_of_nonneg_left _ (hP.1 x)
    by_cases hx : x ∈ B
    · simp only [hx, ↓reduceIte]
      have := clampedPotential_abs_sub_le_one_sub (v := fV x) (hfP x).1 (hfP x).2 hγ0 hγ
      linarith
    · simp only [hx, ↓reduceIte, add_zero]
      exact clampedPotential_abs_sub_le_gamma (hfP x).1 (hfP x).2 hγ0 hγ (hBoff x hx)
  calc
    P.expect (fun x => |fP x - clampedPotential γ (fV x)|)
        ≤ ∑ x : X, P.prob x * (γ + (if x ∈ B then (1 - 2 * γ) else 0)) :=
          Finset.sum_le_sum fun x _ => h_pt x
    _ = (∑ x : X, P.prob x) * γ + (∑ x : X, if x ∈ B then P.prob x else 0) * (1 - 2 * γ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
    _ = γ + P.setProb B * (1 - 2 * γ) := by
          rw [hP.2, one_mul]
          unfold FinitePMF.setProb
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun x : X => x ∈ B) = B := by
            ext x; simp
          rw [hfilt]
    _ ≤ γ + ρ * (1 - 2 * γ) := by
          have h12 : 0 ≤ 1 - 2 * γ := by linarith
          nlinarith
    _ = kappaStar ρ γ := (kappaStar_eq ρ γ).symm

theorem clampedPotential_abs_expect_sub_le_kappaStar {X : Type} [Fintype X]
    (P : FinitePMF X) {ρ γ : ℝ} {fP fV : X → ℝ}
    (hP : P.Valid) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hmis : MismatchSet P ρ γ fP fV) :
    |P.expect fP - P.expect (fun x => clampedPotential γ (fV x))| ≤ kappaStar ρ γ := by
  have hdiff :
      P.expect fP - P.expect (fun x => clampedPotential γ (fV x)) =
        ∑ x : X, P.prob x * (fP x - clampedPotential γ (fV x)) := by
    unfold FinitePMF.expect
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hdiff]
  calc
    |∑ x : X, P.prob x * (fP x - clampedPotential γ (fV x))|
        ≤ ∑ x : X, |P.prob x * (fP x - clampedPotential γ (fV x))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = P.expect (fun x => |fP x - clampedPotential γ (fV x)|) := by
          unfold FinitePMF.expect
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hP.1 x)]
    _ ≤ kappaStar ρ γ :=
          clampedPotential_expect_abs_le_kappaStar P hP hρ0 hρ1 hγ0 hγ hmis

/-! ### 2. One-Banded-Descent Clamped Martingale Lemma (`Thm 1a-ii`) -/

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

theorem posPart_abs_sub_convex {p q a b γ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    posPart (|p * a + q * b| - γ) ≤ p * posPart (|a| - γ) + q * posPart (|b| - γ) := by
  unfold posPart
  apply max_le
  · have h1 : 0 ≤ p * max 0 (|a| - γ) := mul_nonneg hp (le_max_left _ _)
    have h2 : 0 ≤ q * max 0 (|b| - γ) := mul_nonneg hq (le_max_left _ _)
    linarith
  · have hab : |p * a + q * b| ≤ p * |a| + q * |b| := by
      calc |p * a + q * b| ≤ |p * a| + |q * b| := abs_add_le _ _
        _ = p * |a| + q * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
    have ha : |a| - γ ≤ max 0 (|a| - γ) := le_max_right _ _
    have hb : |b| - γ ≤ max 0 (|b| - γ) := le_max_right _ _
    have hpa : p * (|a| - γ) ≤ p * max 0 (|a| - γ) := mul_le_mul_of_nonneg_left ha hp
    have hqb : q * (|b| - γ) ≤ q * max 0 (|b| - γ) := mul_le_mul_of_nonneg_left hb hq
    have hsum : p * |a| + q * |b| - γ = p * (|a| - γ) + q * (|b| - γ) := by
      calc p * |a| + q * |b| - γ = p * |a| + q * |b| - (p + q) * γ := by rw [hpq, one_mul]
        _ = p * (|a| - γ) + q * (|b| - γ) := by ring
    linarith

theorem clamped_avg_bounds {v : ℕ → ℝ} {l r : ℕ} {γ : ℝ}
    (hlr : l < r) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) :
    γ ≤ (∑ j ∈ Finset.Ico l r, clampedPotential γ (v j)) / ((r - l : ℕ) : ℝ) ∧
    (∑ j ∈ Finset.Ico l r, clampedPotential γ (v j)) / ((r - l : ℕ) : ℝ) ≤ 1 - γ := by
  have hlen_pos : (0 : ℝ) < ((r - l : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hlr
  have hcard : (Finset.Ico l r).card = r - l := Nat.card_Ico l r
  constructor
  · rw [le_div_iff₀ hlen_pos]
    calc γ * ((r - l : ℕ) : ℝ) = ∑ _j ∈ Finset.Ico l r, γ := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.Ico l r, clampedPotential γ (v j) :=
          Finset.sum_le_sum fun j _ => (clampedPotential_bounds hγ0 hγ).1
  · rw [div_le_iff₀ hlen_pos]
    calc ∑ j ∈ Finset.Ico l r, clampedPotential γ (v j)
          ≤ ∑ _j ∈ Finset.Ico l r, (1 - γ) :=
            Finset.sum_le_sum fun j _ => (clampedPotential_bounds hγ0 hγ).2
      _ = (1 - γ) * ((r - l : ℕ) : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]

theorem clamped_ratio_le_one {v : ℕ → ℝ} {l r : ℕ} {γ W : ℝ}
    (hlr : l < r) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hW0 : 0 ≤ W) (hW1 : W ≤ ((r - l : ℕ) : ℝ)) :
    posPart (|W / ((r - l : ℕ) : ℝ) -
      (∑ j ∈ Finset.Ico l r, clampedPotential γ (v j)) / ((r - l : ℕ) : ℝ)| - γ) /
        (1 - 2 * γ) ≤ 1 := by
  have hlen_pos : (0 : ℝ) < ((r - l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlr
  have h12 : 0 < 1 - 2 * γ := by linarith
  have hW_unit0 : 0 ≤ W / ((r - l : ℕ) : ℝ) := div_nonneg hW0 (le_of_lt hlen_pos)
  have hW_unit1 : W / ((r - l : ℕ) : ℝ) ≤ 1 := (div_le_one hlen_pos).2 hW1
  have ⟨hψ0, hψ1⟩ := clamped_avg_bounds (v := v) hlr hγ0 hγ
  have habs : |W / ((r - l : ℕ) : ℝ) -
      (∑ j ∈ Finset.Ico l r, clampedPotential γ (v j)) / ((r - l : ℕ) : ℝ)| ≤ 1 - γ := by
    rw [abs_le]; constructor <;> linarith
  rw [div_le_one h12]
  unfold posPart
  exact max_le (le_of_lt h12) (by linarith)

theorem treeDescentRejectProbAux_lb (v : ℕ → ℝ) (γ : ℝ) (P : TreeProver)
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) :
    ∀ (fuel l r : ℕ) (W : ℝ),
      l < r → r - l ≤ 2 ^ fuel →
      (∀ j ∈ Finset.Ico l r, 0 ≤ v j ∧ v j ≤ 1) →
      0 ≤ W → W ≤ ((r - l : ℕ) : ℝ) →
      posPart (|W / ((r - l : ℕ) : ℝ) -
        (∑ j ∈ Finset.Ico l r, clampedPotential γ (v j)) / ((r - l : ℕ) : ℝ)| - γ) /
          (1 - 2 * γ) ≤ treeDescentRejectProbAux v γ P fuel l r W := by
  intro fuel
  induction fuel with
  | zero =>
    intro l r W hlr hlen _hv hW0 hW1
    have hrl1 : r - l = 1 := by omega
    have hr_eq : r = l + 1 := by omega
    subst hr_eq
    have hIco : Finset.Ico l (l + 1) = {l} := Nat.Ico_succ_singleton l
    simp only [treeDescentRejectProbAux, hrl1, Nat.cast_one, div_one, hIco, Finset.sum_singleton]
    split_ifs with hcond
    · rcases hcond with ⟨_, _, hWv⟩
      have hW_cl : |W - clampedPotential γ (v l)| ≤ γ :=
        clampedPotential_abs_sub_le_gamma hW0 (by simpa [hrl1] using hW1) hγ0 hγ hWv
      have hpos0 : posPart (|W - clampedPotential γ (v l)| - γ) = 0 := by
        unfold posPart; exact max_eq_left (by linarith)
      rw [hpos0, zero_div]
    · have h1 := clamped_ratio_le_one (v := v) (l := l) (r := l + 1) hlr hγ0 hγ hW0 hW1
      simpa [hrl1, hIco] using h1
  | succ fuel ih =>
    intro l r W hlr hlen hv hW0 hW1
    unfold treeDescentRejectProbAux
    have hWrange : 0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ) := ⟨hW0, hW1⟩
    rw [ite_false_eq (not_not.2 hWrange)]
    by_cases hleaf : r - l ≤ 1
    · rw [ite_true_eq hleaf]
      have hrl1 : r - l = 1 := by omega
      have hr_eq : r = l + 1 := by omega
      subst hr_eq
      have hIco : Finset.Ico l (l + 1) = {l} := Nat.Ico_succ_singleton l
      simp only [hrl1, Nat.cast_one, div_one, hIco, Finset.sum_singleton]
      split_ifs with hWv
      · have hW_cl : |W - clampedPotential γ (v l)| ≤ γ :=
          clampedPotential_abs_sub_le_gamma hW0 (by simpa [hrl1] using hW1) hγ0 hγ hWv
        have hpos0 : posPart (|W - clampedPotential γ (v l)| - γ) = 0 := by
          unfold posPart; exact max_eq_left (by linarith)
        rw [hpos0, zero_div]
      · have h1 := clamped_ratio_le_one (v := v) (l := l) (r := l + 1) hlr hγ0 hγ hW0 hW1
        simpa [hrl1, hIco] using h1
    · rw [ite_false_eq hleaf]
      dsimp only
      set mid := l + (r - l) / 2
      set mL := mid - l
      set mR := r - mid
      set len := r - l
      rcases hP : P l r W with ⟨WL, WR⟩
      dsimp only
      by_cases hgood : 0 ≤ WL ∧ WL ≤ (mL : ℝ) ∧ 0 ≤ WR ∧ WR ≤ (mR : ℝ) ∧ WL + WR = W
      · rw [ite_false_eq (not_not.2 hgood)]
        rcases hgood with ⟨hWL0, hWL1, hWR0, hWR1, hWsum⟩
        have hlmid : l < mid := by omega
        have hmidr : mid < r := by omega
        have hmL_pow : mid - l ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hmR_pow : r - mid ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hvL : ∀ j ∈ Finset.Ico l mid, 0 ≤ v j ∧ v j ≤ 1 := fun j hj =>
          hv j (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hj).1, lt_trans (Finset.mem_Ico.1 hj).2 hmidr⟩)
        have hvR : ∀ j ∈ Finset.Ico mid r, 0 ≤ v j ∧ v j ≤ 1 := fun j hj =>
          hv j (Finset.mem_Ico.2 ⟨le_trans (le_of_lt hlmid) (Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2⟩)
        have ihL := ih l mid WL hlmid hmL_pow hvL hWL0 hWL1
        have ihR := ih mid r WR hmidr hmR_pow hvR hWR0 hWR1
        have hlen_pos : (0 : ℝ) < (len : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlr
        have hmL_pos : (0 : ℝ) < (mL : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlmid
        have hmR_pos : (0 : ℝ) < (mR : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmidr
        have hmLmR : (mL : ℝ) + (mR : ℝ) = (len : ℝ) := by
          have : mL + mR = len := by omega
          exact_mod_cast this
        have hpL_nn : 0 ≤ (mL : ℝ) / (len : ℝ) := div_nonneg (le_of_lt hmL_pos) (le_of_lt hlen_pos)
        have hpR_nn : 0 ≤ (mR : ℝ) / (len : ℝ) := div_nonneg (le_of_lt hmR_pos) (le_of_lt hlen_pos)
        have hp_sum : (mL : ℝ) / (len : ℝ) + (mR : ℝ) / (len : ℝ) = 1 := by
          rw [← add_div, hmLmR, div_self (ne_of_gt hlen_pos)]
        have hsum_split :
            ∑ j ∈ Finset.Ico l r, clampedPotential γ (v j) =
              (∑ j ∈ Finset.Ico l mid, clampedPotential γ (v j)) +
              (∑ j ∈ Finset.Ico mid r, clampedPotential γ (v j)) :=
          (Finset.sum_Ico_consecutive (fun j => clampedPotential γ (v j))
            (le_of_lt hlmid) (le_of_lt hmidr)).symm
        set aL := WL / (mL : ℝ) - (∑ j ∈ Finset.Ico l mid, clampedPotential γ (v j)) / (mL : ℝ)
        set aR := WR / (mR : ℝ) - (∑ j ∈ Finset.Ico mid r, clampedPotential γ (v j)) / (mR : ℝ)
        have hcomb :
            ((mL : ℝ) / (len : ℝ)) * aL + ((mR : ℝ) / (len : ℝ)) * aR =
              W / (len : ℝ) - (∑ j ∈ Finset.Ico l r, clampedPotential γ (v j)) / (len : ℝ) := by
          rw [hsum_split, ← hWsum]
          dsimp only [aL, aR]
          have hmL_ne : (mL : ℝ) ≠ 0 := ne_of_gt hmL_pos
          have hmR_ne : (mR : ℝ) ≠ 0 := ne_of_gt hmR_pos
          have hlen_ne : (len : ℝ) ≠ 0 := ne_of_gt hlen_pos
          field_simp [hmL_ne, hmR_ne, hlen_ne]
          ring
        have h12 : 0 < 1 - 2 * γ := by linarith
        calc
          posPart (|W / (len : ℝ) - (∑ j ∈ Finset.Ico l r, clampedPotential γ (v j)) / (len : ℝ)| - γ) /
              (1 - 2 * γ)
              = posPart (|((mL : ℝ) / (len : ℝ)) * aL + ((mR : ℝ) / (len : ℝ)) * aR| - γ) /
                  (1 - 2 * γ) := by rw [hcomb]
          _ ≤ (((mL : ℝ) / (len : ℝ)) * posPart (|aL| - γ) +
                ((mR : ℝ) / (len : ℝ)) * posPart (|aR| - γ)) / (1 - 2 * γ) := by
                apply div_le_div_of_nonneg_right
                  (posPart_abs_sub_convex hpL_nn hpR_nn hp_sum) (le_of_lt h12)
          _ = ((mL : ℝ) / (len : ℝ)) * (posPart (|aL| - γ) / (1 - 2 * γ)) +
              ((mR : ℝ) / (len : ℝ)) * (posPart (|aR| - γ) / (1 - 2 * γ)) := by ring
          _ ≤ ((mL : ℝ) / (len : ℝ)) * treeDescentRejectProbAux v γ P fuel l mid WL +
              ((mR : ℝ) / (len : ℝ)) * treeDescentRejectProbAux v γ P fuel mid r WR := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left ihL hpL_nn)
                  (mul_le_mul_of_nonneg_left ihR hpR_nn)
      · rw [ite_true_eq hgood]
        exact clamped_ratio_le_one (v := v) hlr hγ0 hγ hW0 hW1

theorem nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

theorem treeDescentRejectProb_lb {m : ℕ} (v : Fin m → ℝ) {γ W : ℝ} (P : TreeProver)
    (hm : 1 ≤ m) (hv : IsUnitValued v) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hW0 : 0 ≤ W) (hW1 : W ≤ (m : ℝ)) :
    posPart (|W / (m : ℝ) - (∑ j : Fin m, clampedPotential γ (v j)) / (m : ℝ)| - γ) /
      (1 - 2 * γ) ≤ treeDescentRejectProb m v γ P W := by
  unfold treeDescentRejectProb
  set vExt : ℕ → ℝ := fun j => if h : j < m then v ⟨j, h⟩ else 0
  have hsum_eq :
      ∑ j ∈ Finset.Ico 0 m, clampedPotential γ (vExt j) =
        ∑ j : Fin m, clampedPotential γ (v j) := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [vExt, j.isLt]
  have hlb := treeDescentRejectProbAux_lb vExt γ P hγ0 hγ m 0 m W
    (by omega) (by simpa using nat_le_two_pow m)
    (fun j hj => by
      have hjm : j < m := (Finset.mem_Ico.1 hj).2
      simpa [vExt, hjm] using hv ⟨j, hjm⟩)
    hW0 (by simpa using hW1)
  rw [hsum_eq, Nat.sub_zero] at hlb
  exact hlb

theorem treeDescentRejectProbAux_honest (pExt vExt : ℕ → ℝ) (γ : ℝ) (_hγ0 : 0 ≤ γ) :
    ∀ (fuel l r : ℕ),
      l < r → r - l ≤ 2 ^ fuel →
      (∀ j ∈ Finset.Ico l r, 0 ≤ pExt j ∧ pExt j ≤ 1) →
      treeDescentRejectProbAux vExt γ
        (fun a b _ => let mid := a + (b - a) / 2;
          (∑ j ∈ Finset.Ico a mid, pExt j, ∑ j ∈ Finset.Ico mid b, pExt j))
        fuel l r (∑ j ∈ Finset.Ico l r, pExt j) =
      (∑ j ∈ Finset.Ico l r, if γ < |pExt j - vExt j| then (1 : ℝ) else 0) /
        ((r - l : ℕ) : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l r hlr hlen hp
    have hrl1 : r - l = 1 := by omega
    have hr_eq : r = l + 1 := by omega
    subst hr_eq
    have hIco : Finset.Ico l (l + 1) = {l} := Nat.Ico_succ_singleton l
    have hpl := hp l (by rw [hIco]; simp)
    simp only [treeDescentRejectProbAux, hrl1, Nat.cast_one, div_one, hIco, Finset.sum_singleton]
    by_cases h : |pExt l - vExt l| ≤ γ
    · have hnot : ¬ (γ < |pExt l - vExt l|) := not_lt.2 h
      simp [hpl.1, hpl.2, h, hnot]
    · have hlt : γ < |pExt l - vExt l| := lt_of_not_ge h
      simp [hpl.1, hpl.2, h, hlt]
  | succ fuel ih =>
    intro l r hlr hlen hp
    have hsum0 : 0 ≤ ∑ j ∈ Finset.Ico l r, pExt j :=
      Finset.sum_nonneg fun j hj => (hp j hj).1
    have hsum1 : ∑ j ∈ Finset.Ico l r, pExt j ≤ ((r - l : ℕ) : ℝ) := by
      calc ∑ j ∈ Finset.Ico l r, pExt j ≤ ∑ _j ∈ Finset.Ico l r, (1 : ℝ) :=
            Finset.sum_le_sum fun j hj => (hp j hj).2
        _ = ((r - l : ℕ) : ℝ) := by simp [Nat.card_Ico]
    unfold treeDescentRejectProbAux
    rw [ite_false_eq (not_not.2 ⟨hsum0, hsum1⟩)]
    by_cases hleaf : r - l ≤ 1
    · rw [ite_true_eq hleaf]
      have hrl1 : r - l = 1 := by omega
      have hr_eq : r = l + 1 := by omega
      subst hr_eq
      have hIco : Finset.Ico l (l + 1) = {l} := Nat.Ico_succ_singleton l
      simp only [hrl1, Nat.cast_one, div_one, hIco, Finset.sum_singleton]
      by_cases h : |pExt l - vExt l| ≤ γ
      · simp [h, not_lt.2 h]
      · simp [h, lt_of_not_ge h]
    · rw [ite_false_eq hleaf]
      dsimp only
      set mid := l + (r - l) / 2
      have hlmid : l < mid := by omega
      have hmidr : mid < r := by omega
      have hpL : ∀ j ∈ Finset.Ico l mid, 0 ≤ pExt j ∧ pExt j ≤ 1 := fun j hj =>
        hp j (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hj).1, lt_trans (Finset.mem_Ico.1 hj).2 hmidr⟩)
      have hpR : ∀ j ∈ Finset.Ico mid r, 0 ≤ pExt j ∧ pExt j ≤ 1 := fun j hj =>
        hp j (Finset.mem_Ico.2 ⟨le_trans (le_of_lt hlmid) (Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2⟩)
      have hWL0 : 0 ≤ ∑ j ∈ Finset.Ico l mid, pExt j := Finset.sum_nonneg fun j hj => (hpL j hj).1
      have hWL1 : ∑ j ∈ Finset.Ico l mid, pExt j ≤ ((mid - l : ℕ) : ℝ) := by
        calc ∑ j ∈ Finset.Ico l mid, pExt j ≤ ∑ _j ∈ Finset.Ico l mid, (1 : ℝ) :=
              Finset.sum_le_sum fun j hj => (hpL j hj).2
          _ = ((mid - l : ℕ) : ℝ) := by simp [Nat.card_Ico]
      have hWR0 : 0 ≤ ∑ j ∈ Finset.Ico mid r, pExt j := Finset.sum_nonneg fun j hj => (hpR j hj).1
      have hWR1 : ∑ j ∈ Finset.Ico mid r, pExt j ≤ ((r - mid : ℕ) : ℝ) := by
        calc ∑ j ∈ Finset.Ico mid r, pExt j ≤ ∑ _j ∈ Finset.Ico mid r, (1 : ℝ) :=
              Finset.sum_le_sum fun j hj => (hpR j hj).2
          _ = ((r - mid : ℕ) : ℝ) := by simp [Nat.card_Ico]
      have hWsum : (∑ j ∈ Finset.Ico l mid, pExt j) + (∑ j ∈ Finset.Ico mid r, pExt j) =
          ∑ j ∈ Finset.Ico l r, pExt j :=
        Finset.sum_Ico_consecutive pExt (le_of_lt hlmid) (le_of_lt hmidr)
      have hgood : 0 ≤ ∑ j ∈ Finset.Ico l mid, pExt j ∧
          ∑ j ∈ Finset.Ico l mid, pExt j ≤ ((mid - l : ℕ) : ℝ) ∧
          0 ≤ ∑ j ∈ Finset.Ico mid r, pExt j ∧
          ∑ j ∈ Finset.Ico mid r, pExt j ≤ ((r - mid : ℕ) : ℝ) ∧
          (∑ j ∈ Finset.Ico l mid, pExt j) + (∑ j ∈ Finset.Ico mid r, pExt j) =
            ∑ j ∈ Finset.Ico l r, pExt j :=
        ⟨hWL0, hWL1, hWR0, hWR1, hWsum⟩
      rw [ite_false_eq (not_not.2 hgood)]
      have hmL_pow : mid - l ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hmR_pow : r - mid ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih l mid hlmid hmL_pow hpL, ih mid r hmidr hmR_pow hpR]
      have hmL_ne : ((mid - l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hlmid).ne'
      have hmR_ne : ((r - mid : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hmidr).ne'
      have hlen_ne : ((r - l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hlr).ne'
      have hsplit_ind :
          (∑ j ∈ Finset.Ico l mid, if γ < |pExt j - vExt j| then (1 : ℝ) else 0) +
          (∑ j ∈ Finset.Ico mid r, if γ < |pExt j - vExt j| then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.Ico l r, if γ < |pExt j - vExt j| then (1 : ℝ) else 0 :=
        Finset.sum_Ico_consecutive _ (le_of_lt hlmid) (le_of_lt hmidr)
      rw [← hsplit_ind]
      field_simp [hmL_ne, hmR_ne, hlen_ne]

theorem treeDescentRejectProb_honest {m : ℕ} (p v : Fin m → ℝ) {γ : ℝ}
    (hm : 1 ≤ m) (hp : IsUnitValued p) (_hv : IsUnitValued v) (hγ0 : 0 ≤ γ) :
    treeDescentRejectProb m v γ (honestTreeProver m p) (∑ j : Fin m, p j) =
      ((Finset.univ.filter fun j : Fin m => γ < |p j - v j|).card : ℝ) / (m : ℝ) := by
  unfold treeDescentRejectProb honestTreeProver
  set pExt : ℕ → ℝ := fun j => if h : j < m then p ⟨j, h⟩ else 0
  set vExt : ℕ → ℝ := fun j => if h : j < m then v ⟨j, h⟩ else 0
  have hsum_p : ∑ j : Fin m, p j = ∑ j ∈ Finset.Ico 0 m, pExt j := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [pExt, j.isLt]
  rw [hsum_p]
  have haux := treeDescentRejectProbAux_honest pExt vExt γ hγ0 m 0 m
    (by omega) (by simpa using nat_le_two_pow m)
    (fun j hj => by
      have hjm : j < m := (Finset.mem_Ico.1 hj).2
      simpa [pExt, hjm] using hp ⟨j, hjm⟩)
  rw [haux]
  simp only [Nat.sub_zero]
  congr 1
  rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  have hcongr : (∑ j : Fin m, if γ < |pExt j.val - vExt j.val| then (1 : ℝ) else 0) =
      ∑ j : Fin m, if γ < |p j - v j| then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [pExt, vExt, j.isLt]
  rw [hcongr, Finset.sum_boole]

/-! ### 3. Uniform Leaf-Path Equivalence & Transcript Bridge (for Module 3) -/

/-- Fuel independence of `treeDescentRejectProbAux` whenever `r - l ≤ 2 ^ fuel`. -/
theorem treeDescentRejectProbAux_fuel_irrel (v : ℕ → ℝ) (γ : ℝ) (P : TreeProver) :
    ∀ (f1 f2 l r : ℕ) (W : ℝ),
      l < r → r - l ≤ 2 ^ f1 → r - l ≤ 2 ^ f2 →
      treeDescentRejectProbAux v γ P f1 l r W = treeDescentRejectProbAux v γ P f2 l r W := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 l r W hlr hf1 _hf2
    have hrl1 : r - l = 1 := by omega
    cases f2 with
    | zero => rfl
    | succ f2 =>
      unfold treeDescentRejectProbAux
      by_cases hW : 0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ)
      · rw [ite_false_eq (not_not.2 hW)]
        rw [ite_true_eq (show r - l ≤ 1 by omega)]
        by_cases hWv : |W - v l| ≤ γ <;> simp [hW.1, hW.2, hWv]
      · rw [ite_true_eq hW]
        have : ¬ (0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ) ∧ |W - v l| ≤ γ) := fun ⟨a, b, _⟩ => hW ⟨a, b⟩
        simp [this]
  | succ f1 ih =>
    intro f2 l r W hlr hf1 hf2
    cases f2 with
    | zero =>
      have hrl1 : r - l = 1 := by omega
      unfold treeDescentRejectProbAux
      by_cases hW : 0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ)
      · rw [ite_false_eq (not_not.2 hW)]
        rw [ite_true_eq (show r - l ≤ 1 by omega)]
        by_cases hWv : |W - v l| ≤ γ <;> simp [hW.1, hW.2, hWv]
      · rw [ite_true_eq hW]
        have : ¬ (0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ) ∧ |W - v l| ≤ γ) := fun ⟨a, b, _⟩ => hW ⟨a, b⟩
        simp [this]
    | succ f2 =>
      unfold treeDescentRejectProbAux
      by_cases hW : 0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ)
      · rw [ite_false_eq (not_not.2 hW), ite_false_eq (not_not.2 hW)]
        by_cases hleaf : r - l ≤ 1
        · rw [ite_true_eq hleaf, ite_true_eq hleaf]
        · rw [ite_false_eq hleaf, ite_false_eq hleaf]
          dsimp only
          set mid := l + (r - l) / 2
          rcases hP : P l r W with ⟨WL, WR⟩
          dsimp only
          by_cases hgood : 0 ≤ WL ∧ WL ≤ ((mid - l : ℕ) : ℝ) ∧
              0 ≤ WR ∧ WR ≤ ((r - mid : ℕ) : ℝ) ∧ WL + WR = W
          · rw [ite_false_eq (not_not.2 hgood), ite_false_eq (not_not.2 hgood)]
            have hpow1 : 2 ^ (f1 + 1) = 2 * 2 ^ f1 := by ring
            have hpow2 : 2 ^ (f2 + 1) = 2 * 2 ^ f2 := by ring
            have h1L : mid - l ≤ 2 ^ f1 := by omega
            have h2L : mid - l ≤ 2 ^ f2 := by omega
            have h1R : r - mid ≤ 2 ^ f1 := by omega
            have h2R : r - mid ≤ 2 ^ f2 := by omega
            rw [ih f2 l mid WL (by omega) h1L h2L, ih f2 mid r WR (by omega) h1R h2R]
          · rw [ite_true_eq hgood, ite_true_eq hgood]
      · rw [ite_true_eq hW, ite_true_eq hW]

/-- Interval membership & geometric length halving along `treeIntervalAt`. -/
theorem treeIntervalAt_mem (m j k : ℕ) (hjm : j < m) :
    (treeIntervalAt m j k).1 ≤ j ∧ j < (treeIntervalAt m j k).2 ∧ (treeIntervalAt m j k).2 ≤ m := by
  induction k with
  | zero => exact ⟨Nat.zero_le j, hjm, le_refl m⟩
  | succ k ih =>
    unfold treeIntervalAt
    rcases hI : treeIntervalAt m j k with ⟨l, r⟩
    rw [hI] at ih
    rcases ih with ⟨h1, h2, h3⟩
    dsimp only
    by_cases hleaf : r - l ≤ 1
    · rw [ite_true_eq hleaf]; exact ⟨h1, h2, h3⟩
    · rw [ite_false_eq hleaf]
      set mid := l + (r - l) / 2
      split_ifs with hlt
      · exact ⟨h1, hlt, by omega⟩
      · exact ⟨by omega, h2, h3⟩

theorem treeIntervalAt_length_bound (m j d k : ℕ) (hmd : m ≤ 2 ^ d) (hkd : k ≤ d) :
    (treeIntervalAt m j k).2 - (treeIntervalAt m j k).1 ≤ 2 ^ (d - k) := by
  induction k with
  | zero => simpa [treeIntervalAt] using hmd
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hkd)
    unfold treeIntervalAt
    rcases hI : treeIntervalAt m j k with ⟨l, r⟩
    rw [hI] at ihk
    dsimp only
    by_cases hleaf : r - l ≤ 1
    · rw [ite_true_eq hleaf]
      exact le_trans hleaf Nat.one_le_two_pow
    · rw [ite_false_eq hleaf]
      have hpow : 2 ^ (d - k) = 2 * 2 ^ (d - (k + 1)) := by
        have hsub : d - k = (d - (k + 1)) + 1 := by omega
        rw [hsub]; ring
      split_ifs <;> omega

theorem treeIntervalAt_leaf_at_clog (m j : ℕ) (hjm : j < m) :
    treeIntervalAt m j (Nat.clog 2 m) = (j, j + 1) := by
  have hmem := treeIntervalAt_mem m j (Nat.clog 2 m) hjm
  have hlen := treeIntervalAt_length_bound m j (Nat.clog 2 m) (Nat.clog 2 m)
    (Nat.le_pow_clog (by decide) m) (le_refl _)
  simp only [Nat.sub_self, pow_zero] at hlen
  rcases hI : treeIntervalAt m j (Nat.clog 2 m) with ⟨l, r⟩
  rw [hI] at hmem hlen
  have hl : l = j := by omega
  have hr : r = j + 1 := by omega
  rw [hl, hr]

/-- Two leaves inside the same depth-`k` interval share identical prefix intervals and branch bits. -/
theorem treeIntervalAt_eq_of_mem (m j₁ j₂ : ℕ) (hj₁ : j₁ < m) :
    ∀ k, (treeIntervalAt m j₁ k).1 ≤ j₂ → j₂ < (treeIntervalAt m j₁ k).2 →
      (∀ k' ≤ k, treeIntervalAt m j₂ k' = treeIntervalAt m j₁ k') ∧
      (∀ k' < k, treeBranchDir m j₂ k' = treeBranchDir m j₁ k') := by
  intro k
  induction k with
  | zero =>
    intro _ _
    refine ⟨fun k' hk' => ?_, fun k' hk' => by omega⟩
    have h0 : k' = 0 := by omega
    subst h0
    rfl
  | succ k ih =>
    intro hl hr
    have hmem_k := treeIntervalAt_mem m j₁ k hj₁
    rcases hI : treeIntervalAt m j₁ k with ⟨l, r⟩
    rw [hI] at hmem_k
    have hstep : treeIntervalAt m j₁ (k + 1) =
        if r - l ≤ 1 then (l, r)
        else if j₁ < l + (r - l) / 2 then (l, l + (r - l) / 2)
        else (l + (r - l) / 2, r) := by
      simp [treeIntervalAt, hI]
    have hsub : l ≤ (treeIntervalAt m j₁ (k + 1)).1 ∧
        (treeIntervalAt m j₁ (k + 1)).2 ≤ r := by
      rw [hstep]
      split_ifs <;> omega
    have ⟨ihI, ihB⟩ := ih (by rw [hI]; exact le_trans hsub.1 hl) (by rw [hI]; exact lt_of_lt_of_le hr hsub.2)
    have hIk : treeIntervalAt m j₂ k = (l, r) := (ihI k (le_refl k)).trans hI
    have hdir_k : treeBranchDir m j₂ k = treeBranchDir m j₁ k := by
      unfold treeBranchDir
      rw [hIk, hI]
      dsimp only
      set mid := l + (r - l) / 2
      rw [hstep] at hl hr
      by_cases hleaf : r - l ≤ 1
      · rw [ite_true_eq hleaf] at hl hr
        have hj12 : j₂ = j₁ := by omega
        subst hj12; rfl
      · rw [ite_false_eq hleaf] at hl hr
        by_cases hlt : j₁ < mid
        · rw [ite_true_eq hlt] at hl hr
          dsimp only at hl hr
          have h1 : ¬ (mid ≤ j₁) := by omega
          have h2 : ¬ (mid ≤ j₂) := by omega
          simp [h1, h2]
        · rw [ite_false_eq hlt] at hl hr
          dsimp only at hl hr
          have h1 : mid ≤ j₁ := by omega
          have h2 : mid ≤ j₂ := by omega
          simp [h1, h2]
    have hIsucc : treeIntervalAt m j₂ (k + 1) = treeIntervalAt m j₁ (k + 1) := by
      rw [hstep]
      have hstep2 : treeIntervalAt m j₂ (k + 1) =
          if r - l ≤ 1 then (l, r)
          else if j₂ < l + (r - l) / 2 then (l, l + (r - l) / 2)
          else (l + (r - l) / 2, r) := by
        simp [treeIntervalAt, hIk]
      rw [hstep2]
      set mid := l + (r - l) / 2
      by_cases hleaf : r - l ≤ 1
      · simp [hleaf]
      · simp only [hleaf, ↓reduceIte]
        have hdir' : decide (mid ≤ j₂) = decide (mid ≤ j₁) := by
          simpa [treeBranchDir, hIk, hI, mid] using hdir_k
        by_cases hlt : j₁ < mid
        · have h1 : decide (mid ≤ j₁) = false := decide_eq_false (by omega)
          have h2 : ¬ (mid ≤ j₂) := of_decide_eq_false (hdir'.trans h1)
          have hlt2 : j₂ < mid := by omega
          simp [hlt, hlt2]
        · have h1 : decide (mid ≤ j₁) = true := decide_eq_true (by omega)
          have h2 : mid ≤ j₂ := of_decide_eq_true (hdir'.trans h1)
          have hlt2 : ¬ (j₂ < mid) := by omega
          simp [hlt, hlt2]
    refine ⟨fun k' hk' => ?_, fun k' hk' => ?_⟩
    · by_cases heq : k' = k + 1
      · subst heq; exact hIsucc
      · exact ihI k' (by omega)
    · by_cases heq : k' = k
      · subst heq; exact hdir_k
      · exact ihB k' (by omega)

/-- Deterministic leaf-path evaluator corresponding to one length-proportional descent. -/
noncomputable def treeDescentLeafRejectAux (v : ℕ → ℝ) (γ : ℝ) (P : TreeProver) (leaf : ℕ) :
    ℕ → ℕ → ℕ → ℝ → Bool
  | 0, l, r, W => !decide (0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ) ∧ |W - v l| ≤ γ)
  | k + 1, l, r, W =>
    if !decide (0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ)) then true
    else if r - l ≤ 1 then !decide (|W - v l| ≤ γ)
    else
      let mid := l + (r - l) / 2
      let mL := mid - l
      let mR := r - mid
      let (WL, WR) := P l r W
      if !decide (0 ≤ WL ∧ WL ≤ (mL : ℝ) ∧ 0 ≤ WR ∧ WR ≤ (mR : ℝ) ∧ WL + WR = W) then true
      else if leaf < mid then treeDescentLeafRejectAux v γ P leaf k l mid WL
      else treeDescentLeafRejectAux v γ P leaf k mid r WR

/-- Exact uniform-leaf average equals `treeDescentRejectProbAux` for every interval of length `≤ 2 ^ k`. -/
theorem treeDescentLeafRejectAux_avg (v : ℕ → ℝ) (γ : ℝ) (P : TreeProver) :
    ∀ (k l r : ℕ) (W : ℝ),
      l < r → r - l ≤ 2 ^ k →
      (∑ j ∈ Finset.Ico l r,
          if treeDescentLeafRejectAux v γ P j k l r W then (1 : ℝ) else 0) / ((r - l : ℕ) : ℝ) =
        treeDescentRejectProbAux v γ P k l r W := by
  intro k
  induction k with
  | zero =>
    intro l r W hlr hlen
    have hrl1 : r - l = 1 := by omega
    have hr_eq : r = l + 1 := by omega
    subst hr_eq
    have hIco : Finset.Ico l (l + 1) = {l} := Nat.Ico_succ_singleton l
    simp only [treeDescentLeafRejectAux, treeDescentRejectProbAux, hrl1, Nat.cast_one, div_one,
      hIco, Finset.sum_singleton]
    by_cases h : 0 ≤ W ∧ W ≤ 1 ∧ |W - v l| ≤ γ <;> simp [h]
  | succ k ih =>
    intro l r W hlr hlen
    have hlen_ne : ((r - l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hlr).ne'
    unfold treeDescentLeafRejectAux treeDescentRejectProbAux
    by_cases hW : 0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ)
    · have hWf : (!decide (0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ))) = false := by simp [hW]
      simp only [hWf, Bool.false_eq_true, ↓reduceIte]
      rw [ite_false_eq (not_not.2 hW)]
      by_cases hleaf : r - l ≤ 1
      · simp only [hleaf, ↓reduceIte]
        have hrl1 : r - l = 1 := by omega
        have hr_eq : r = l + 1 := by omega
        subst hr_eq
        have hIco : Finset.Ico l (l + 1) = {l} := Nat.Ico_succ_singleton l
        simp only [hrl1, Nat.cast_one, div_one, hIco, Finset.sum_singleton]
        by_cases hWv : |W - v l| ≤ γ <;> simp [hWv]
      · simp only [hleaf, ↓reduceIte]
        set mid := l + (r - l) / 2
        rcases hP : P l r W with ⟨WL, WR⟩
        dsimp only
        by_cases hgood : 0 ≤ WL ∧ WL ≤ ((mid - l : ℕ) : ℝ) ∧
            0 ≤ WR ∧ WR ≤ ((r - mid : ℕ) : ℝ) ∧ WL + WR = W
        · have hgf : (!decide (0 ≤ WL ∧ WL ≤ ((mid - l : ℕ) : ℝ) ∧
              0 ≤ WR ∧ WR ≤ ((r - mid : ℕ) : ℝ) ∧ WL + WR = W)) = false := by simp [hgood]
          simp only [hgf, Bool.false_eq_true, ↓reduceIte]
          rw [ite_false_eq (not_not.2 hgood)]
          have hlmid : l < mid := by omega
          have hmidr : mid < r := by omega
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hmL_pow : mid - l ≤ 2 ^ k := by omega
          have hmR_pow : r - mid ≤ 2 ^ k := by omega
          rw [← ih l mid WL hlmid hmL_pow, ← ih mid r WR hmidr hmR_pow]
          have hsplit := (Finset.sum_Ico_consecutive
            (fun j => if (if j < mid then treeDescentLeafRejectAux v γ P j k l mid WL
              else treeDescentLeafRejectAux v γ P j k mid r WR) then (1 : ℝ) else 0)
            (le_of_lt hlmid) (le_of_lt hmidr)).symm
          rw [hsplit]
          have hL_congr :
              ∑ j ∈ Finset.Ico l mid,
                (if (if j < mid then treeDescentLeafRejectAux v γ P j k l mid WL
                  else treeDescentLeafRejectAux v γ P j k mid r WR) then (1 : ℝ) else 0) =
              ∑ j ∈ Finset.Ico l mid,
                (if treeDescentLeafRejectAux v γ P j k l mid WL then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j < mid := (Finset.mem_Ico.1 hj).2
            simp [hlt]
          have hR_congr :
              ∑ j ∈ Finset.Ico mid r,
                (if (if j < mid then treeDescentLeafRejectAux v γ P j k l mid WL
                  else treeDescentLeafRejectAux v γ P j k mid r WR) then (1 : ℝ) else 0) =
              ∑ j ∈ Finset.Ico mid r,
                (if treeDescentLeafRejectAux v γ P j k mid r WR then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hge : ¬ (j < mid) := not_lt.2 (Finset.mem_Ico.1 hj).1
            simp [hge]
          rw [hL_congr, hR_congr]
          have hmL_ne : ((mid - l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hlmid).ne'
          have hmR_ne : ((r - mid : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hmidr).ne'
          field_simp [hmL_ne, hmR_ne, hlen_ne]
        · have hgt : (!decide (0 ≤ WL ∧ WL ≤ ((mid - l : ℕ) : ℝ) ∧
              0 ≤ WR ∧ WR ≤ ((r - mid : ℕ) : ℝ) ∧ WL + WR = W)) = true := by simp [hgood]
          simp only [hgt, ↓reduceIte]
          rw [ite_true_eq hgood]
          simp [div_self hlen_ne]
    · have hWt : (!decide (0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ))) = true := by simp [hW]
      simp only [hWt, ↓reduceIte]
      rw [ite_true_eq hW]
      simp [div_self hlen_ne]

theorem treeDescentLeafReject_avg_root {m : ℕ} (v : Fin m → ℝ) (γ : ℝ) (P : TreeProver)
    (W : ℝ) (hm : 1 ≤ m) :
    (∑ j : Fin m,
        if treeDescentLeafRejectAux (fun k => if h : k < m then v ⟨k, h⟩ else 0) γ P
          j.val (Nat.clog 2 m) 0 m W then (1 : ℝ) else 0) / (m : ℝ) =
      treeDescentRejectProb m v γ P W := by
  set vExt : ℕ → ℝ := fun k => if h : k < m then v ⟨k, h⟩ else 0
  have hsum :
      ∑ j : Fin m, (if treeDescentLeafRejectAux vExt γ P j.val (Nat.clog 2 m) 0 m W then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.Ico 0 m,
        if treeDescentLeafRejectAux vExt γ P j (Nat.clog 2 m) 0 m W then (1 : ℝ) else 0 := by
    rw [Nat.Ico_zero_eq_range]
    exact Fin.sum_univ_eq_sum_range
      (fun j => if treeDescentLeafRejectAux vExt γ P j (Nat.clog 2 m) 0 m W then (1 : ℝ) else 0) m
  rw [hsum]
  have havg := treeDescentLeafRejectAux_avg vExt γ P (Nat.clog 2 m) 0 m W
    (by omega) (by simpa using Nat.le_pow_clog (by decide) m)
  rw [Nat.sub_zero] at havg
  rw [havg]
  exact treeDescentRejectProbAux_fuel_irrel vExt γ P (Nat.clog 2 m) m 0 m W
    (by omega) (by simpa using Nat.le_pow_clog (by decide) m) (by simpa using nat_le_two_pow m)

end

end SelectiveEval
