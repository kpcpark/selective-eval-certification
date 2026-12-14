module

public import SelectiveEval.Statement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certifiable Black-Box Selective Evaluation
## Module 4: Score-Free Robust Boundaries & Coupled-Oracle Lorenz–CVaR Duality

Proves **Main Theorem 2(a)–(2b)** from `SelectiveEval/Statement.lean`:
1. Exact 3-class mismatch hierarchy `SetFeasible → FracFeasible → CoupledFeasible`.
2. Exact coupled-oracle Lorenz–CVaR single-scalar Farkas `IFF` via constructive
   greedy quantile water-filling and piecewise-affine dual envelope analysis,
   plus exact ratio monotonicity `c ↦ S((c - ρ)_+) / c`.
3. Exact score-free robust feasibility boundaries across all three mismatch classes
   for both continuous (`B_cont`) and binary (`B_bin`) proxy losses, exact strict
   separations `B_bin < B_cont < B_naive`, and exact no-`(_)_+` answer-all splits
   `μ_V ≤ α - κ` vs. `μ_V ≤ (α - κ) / (1 - γ)`.
-/

namespace SelectiveEval

@[expose] public section

open Finset

/-! ### 1. Basic `FinitePMF` Helpers & 3-Class Mismatch Hierarchy (`Thm 2b-i`) -/

theorem expect_mono {X : Type} [Fintype X] (P : FinitePMF X) {f g : X → ℝ}
    (hP : P.Valid) (hfg : ∀ x, f x ≤ g x) :
    P.expect f ≤ P.expect g := by
  unfold FinitePMF.expect
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hP.1 x)

theorem setFeasible_imp_fracFeasible {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) (α β ρ γ : ℝ) (_hγ0 : 0 ≤ γ) :
    SetFeasible P fV α β ρ γ → FracFeasible P fV α β ρ γ := by
  classical
  rintro ⟨fP, φ, ⟨hfP, hfV, B, hBρ, hBoff⟩, hφ, hrisk⟩
  refine ⟨fP, φ, ⟨hfP, hfV, fun x => if x ∈ B then 1 else 0, ?_, ?_, ?_⟩, hφ, hrisk⟩
  · intro x
    by_cases hx : x ∈ B <;> simp [hx]
  · calc
      P.expect (fun x => if x ∈ B then (1 : ℝ) else 0)
        = ∑ x : X, if x ∈ B then P.prob x else 0 := by
          unfold FinitePMF.expect
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ B <;> simp [hx]
      _ = P.setProb B := by
          unfold FinitePMF.setProb
          rw [← Finset.sum_filter]
          congr 1
          ext x
          simp
      _ ≤ ρ := hBρ
  · intro x
    by_cases hx : x ∈ B
    · simp only [hx, ite_true]
      have h0 := (hfP x).1
      have h1 := (hfP x).2
      constructor <;> linarith
    · simp only [hx, ite_false]
      have habs := abs_le.mp (hBoff x hx)
      have h0 := (hfP x).1
      have h1 := (hfP x).2
      unfold uMinus uPlus
      constructor
      · simp only [sub_zero, one_mul, max_le_iff]
        exact ⟨h0, by linarith⟩
      · simp only [zero_mul, add_zero, le_min_iff]
        exact ⟨h1, by linarith⟩

theorem fracFeasible_imp_coupledFeasible {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) (α β ρ γ : ℝ) (hP : P.Valid) :
    FracFeasible P fV α β ρ γ → CoupledFeasible P fV α β ρ γ := by
  rintro ⟨fP, φ, ⟨_hfP, _hfV, w, hw, hwρ, hwbnd⟩, hφ, hrisk⟩
  refine ⟨φ, w, fun x => (1 - w x) * φ x, hφ, hw, hwρ, ?_, ?_, ?_⟩
  · intro x
    have h1 := hw x
    have h2 := hφ.1 x
    constructor
    · exact mul_nonneg (by linarith) h2.1
    · nlinarith
  · intro x
    have h1 := hw x
    have h2 := hφ.1 x
    unfold posPart
    rw [max_le_iff]
    constructor
    · exact mul_nonneg (by linarith) h2.1
    · nlinarith
  · calc
      P.expect (fun x => uMinus γ (fV x) * ((1 - w x) * φ x))
        = P.expect (fun x => ((1 - w x) * uMinus γ (fV x)) * φ x) := by
          unfold FinitePMF.expect
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ P.expect (fun x => fP x * φ x) := by
          exact expect_mono P hP fun x =>
            mul_le_mul_of_nonneg_right (hwbnd x).1 (hφ.1 x).1
      _ ≤ α * coverage P φ := hrisk

/-! ### 2. Lorenz–CVaR Dual Envelope, Ratio Monotonicity & Greedy Quantile Attainment (`Thm 2b-ii`) -/

theorem lorenzDualAt_le_lorenzTailVal {X : Type} [Fintype X] (P : FinitePMF X)
    (u : X → ℝ) {q : ℝ} (hP : P.Valid) (hu : ∀ x, 0 ≤ u x) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (t : ℝ) :
    lorenzDualAt P u q t ≤ lorenzTailVal P u q := by
  classical
  set S : Finset ℝ := insert (0 : ℝ) (Finset.univ.image u)
  have hS : S.Nonempty := Finset.insert_nonempty 0 _
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have huS : ∀ x : X, u x ∈ S := fun x =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_univ x))
  by_cases ht0 : t ≤ 0
  · have hpos0 : ∀ x : X, posPart (t - u x) = 0 := fun x => by
      unfold posPart
      exact max_eq_left (by linarith [hu x])
    have hpos0' : ∀ x : X, posPart ((0 : ℝ) - u x) = 0 := fun x => by
      unfold posPart
      exact max_eq_left (by linarith [hu x])
    have hle0 : lorenzDualAt P u q t ≤ lorenzDualAt P u q 0 := by
      unfold lorenzDualAt FinitePMF.expect
      simp only [hpos0, hpos0', mul_zero, Finset.sum_const_zero, sub_zero]
      nlinarith
    exact le_trans hle0 (Finset.le_sup' (fun s => lorenzDualAt P u q s) h0S)
  · push Not at ht0
    by_cases hgt : ∃ s ∈ S, t < s
    · set Sle := S.filter (fun s => s ≤ t)
      set Sgt := S.filter (fun s => t < s)
      have hSle : Sle.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0S, le_of_lt ht0⟩⟩
      have hSgt : Sgt.Nonempty := by
        rcases hgt with ⟨s, hsS, hts⟩
        exact ⟨s, Finset.mem_filter.mpr ⟨hsS, hts⟩⟩
      set a := Sle.max' hSle
      set b := Sgt.min' hSgt
      have ha_mem : a ∈ Sle := Finset.max'_mem Sle hSle
      have hb_mem : b ∈ Sgt := Finset.min'_mem Sgt hSgt
      have haS : a ∈ S := (Finset.mem_filter.mp ha_mem).1
      have hat : a ≤ t := (Finset.mem_filter.mp ha_mem).2
      have hbS : b ∈ S := (Finset.mem_filter.mp hb_mem).1
      have htb : t < b := (Finset.mem_filter.mp hb_mem).2
      have hba : 0 < b - a := by linarith
      set θ : ℝ := (t - a) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hba)
      have hθ1 : θ ≤ 1 := by
        rw [div_le_one hba]
        linarith
      have ht_comb : (1 - θ) * a + θ * b = t := by
        dsimp only [θ]
        field_simp [ne_of_gt hba]
        ring
      have hpos_aff : ∀ x : X,
          posPart (t - u x) = (1 - θ) * posPart (a - u x) + θ * posPart (b - u x) := by
        intro x
        by_cases hux : u x ≤ t
        · have hux_a : u x ≤ a := Finset.le_max' Sle (u x) (Finset.mem_filter.mpr ⟨huS x, hux⟩)
          have h1 : posPart (t - u x) = t - u x := max_eq_right (by linarith)
          have h2 : posPart (a - u x) = a - u x := max_eq_right (by linarith)
          have h3 : posPart (b - u x) = b - u x := max_eq_right (by linarith)
          rw [h1, h2, h3]
          linarith [ht_comb]
        · push Not at hux
          have hb_ux : b ≤ u x := Finset.min'_le Sgt (u x) (Finset.mem_filter.mpr ⟨huS x, hux⟩)
          have h1 : posPart (t - u x) = 0 := max_eq_left (by linarith)
          have h2 : posPart (a - u x) = 0 := max_eq_left (by linarith)
          have h3 : posPart (b - u x) = 0 := max_eq_left (by linarith)
          rw [h1, h2, h3]
          ring
      have hdual_aff : lorenzDualAt P u q t =
          (1 - θ) * lorenzDualAt P u q a + θ * lorenzDualAt P u q b := by
        unfold lorenzDualAt FinitePMF.expect
        have hsum : ∑ x : X, P.prob x * posPart (t - u x) =
            (1 - θ) * (∑ x : X, P.prob x * posPart (a - u x)) +
            θ * (∑ x : X, P.prob x * posPart (b - u x)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hpos_aff x]
          ring
        rw [hsum]
        calc
          q * t - ((1 - θ) * ∑ x, P.prob x * posPart (a - u x) +
              θ * ∑ x, P.prob x * posPart (b - u x))
            = q * ((1 - θ) * a + θ * b) - ((1 - θ) * ∑ x, P.prob x * posPart (a - u x) +
              θ * ∑ x, P.prob x * posPart (b - u x)) := by rw [ht_comb]
          _ = (1 - θ) * (q * a - ∑ x, P.prob x * posPart (a - u x)) +
              θ * (q * b - ∑ x, P.prob x * posPart (b - u x)) := by ring
      have ha_le : lorenzDualAt P u q a ≤ lorenzTailVal P u q :=
        Finset.le_sup' (fun s => lorenzDualAt P u q s) haS
      have hb_le : lorenzDualAt P u q b ≤ lorenzTailVal P u q :=
        Finset.le_sup' (fun s => lorenzDualAt P u q s) hbS
      rw [hdual_aff]
      nlinarith
    · push Not at hgt
      set M := S.max' hS
      have hMS : M ∈ S := Finset.max'_mem S hS
      have hMt : M ≤ t := hgt M hMS
      have hposM : ∀ x : X, posPart (M - u x) = M - u x := fun x =>
        max_eq_right (by linarith [Finset.le_max' S (u x) (huS x)])
      have hpost : ∀ x : X, posPart (t - u x) = t - u x := fun x =>
        max_eq_right (by linarith [Finset.le_max' S (u x) (huS x)])
      have hleM : lorenzDualAt P u q t ≤ lorenzDualAt P u q M := by
        unfold lorenzDualAt FinitePMF.expect
        have hdiff : (∑ x : X, P.prob x * posPart (t - u x)) -
            (∑ x : X, P.prob x * posPart (M - u x)) = t - M := by
          rw [← Finset.sum_sub_distrib]
          calc
            ∑ x : X, (P.prob x * posPart (t - u x) - P.prob x * posPart (M - u x))
              = ∑ x : X, P.prob x * (t - M) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [hpost x, hposM x]
                ring
            _ = (∑ x : X, P.prob x) * (t - M) := by rw [← Finset.sum_mul]
            _ = t - M := by rw [hP.2, one_mul]
        nlinarith
      exact le_trans hleM (Finset.le_sup' (fun s => lorenzDualAt P u q s) hMS)

theorem lorenzTailVal_div_mono {X : Type} [Fintype X] (P : FinitePMF X) (u : X → ℝ)
    {ρ c₁ c₂ : ℝ} (hP : P.Valid) (hu : ∀ x, 0 ≤ u x) (hρ : 0 ≤ ρ)
    (hc₁ : 0 < c₁) (hc12 : c₁ ≤ c₂) (_hc₂ : c₂ ≤ 1) :
    lorenzTailVal P u (posPart (c₁ - ρ)) / c₁ ≤
      lorenzTailVal P u (posPart (c₂ - ρ)) / c₂ := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc12
  unfold lorenzTailVal
  rw [div_le_iff₀ hc₁]
  refine Finset.sup'_le _ _ fun t ht => ?_
  have ht0 : 0 ≤ t := by
    rcases Finset.mem_insert.mp ht with rfl | ht_im
    · exact le_rfl
    · rcases Finset.mem_image.mp ht_im with ⟨x, _, rfl⟩
      exact hu x
  have hle_sup : lorenzDualAt P u (posPart (c₂ - ρ)) t ≤
      Finset.sup' (insert (0 : ℝ) (Finset.univ.image u)) (Finset.insert_nonempty 0 _)
        (fun s => lorenzDualAt P u (posPart (c₂ - ρ)) s) :=
    Finset.le_sup' (fun s => lorenzDualAt P u (posPart (c₂ - ρ)) s) ht
  have hE0 : 0 ≤ P.expect (fun x => posPart (t - u x)) := by
    unfold FinitePMF.expect
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x) (le_max_left 0 _)
  have hq_cross : c₂ * posPart (c₁ - ρ) ≤ c₁ * posPart (c₂ - ρ) := by
    unfold posPart
    by_cases h1 : c₁ - ρ ≤ 0
    · rw [max_eq_left h1, mul_zero]
      exact mul_nonneg (le_of_lt hc₁) (le_max_left 0 _)
    · push Not at h1
      have h2 : 0 < c₂ - ρ := by linarith
      rw [max_eq_right (le_of_lt h1), max_eq_right (le_of_lt h2)]
      nlinarith
  have hpt : lorenzDualAt P u (posPart (c₁ - ρ)) t * c₂ ≤
      lorenzDualAt P u (posPart (c₂ - ρ)) t * c₁ := by
    unfold lorenzDualAt
    nlinarith
  have hpt_div : lorenzDualAt P u (posPart (c₁ - ρ)) t ≤
      lorenzDualAt P u (posPart (c₂ - ρ)) t / c₂ * c₁ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₂_pos]
    exact hpt
  exact le_trans hpt_div (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hle_sup (le_of_lt hc₂_pos)) (le_of_lt hc₁))

theorem lorenzTailVal_attained {X : Type} [Fintype X] (P : FinitePMF X) (u : X → ℝ)
    {q : ℝ} (hP : P.Valid) (hu : ∀ x, 0 ≤ u x) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ z : X → ℝ, IsUnitValued z ∧ P.expect z = q ∧
      P.expect (fun x => u x * z x) ≤ lorenzTailVal P u q := by
  classical
  by_cases hq_eq : q = 0
  · subst hq_eq
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
    · unfold FinitePMF.expect; simp
    · have h0 : P.expect (fun x => u x * (0 : ℝ)) = lorenzDualAt P u 0 0 := by
        unfold lorenzDualAt FinitePMF.expect
        have hpos : ∀ x : X, posPart ((0 : ℝ) - u x) = 0 := fun x =>
          max_eq_left (by linarith [hu x])
        simp_rw [hpos]
        simp
      rw [h0]
      exact Finset.le_sup' (fun s => lorenzDualAt P u 0 s) (Finset.mem_insert_self 0 _)
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_eq)
    have hX_ne : (Finset.univ : Finset X).Nonempty := by
      by_contra h_emp
      rw [Finset.not_nonempty_iff_eq_empty] at h_emp
      have hsum : ∑ x : X, P.prob x = 0 := by rw [h_emp]; simp
      linarith [hP.2]
    set U : Finset ℝ := Finset.univ.image u
    have hU : U.Nonempty := hX_ne.image u
    let massLE : ℝ → ℝ := fun t => ∑ x ∈ Finset.univ.filter (fun x => u x ≤ t), P.prob x
    let massLT : ℝ → ℝ := fun t => ∑ x ∈ Finset.univ.filter (fun x => u x < t), P.prob x
    let massEQ : ℝ → ℝ := fun t => ∑ x ∈ Finset.univ.filter (fun x => u x = t), P.prob x
    set T : Finset ℝ := U.filter (fun t => q ≤ massLE t)
    have hT : T.Nonempty := by
      refine ⟨U.max' hU, Finset.mem_filter.mpr ⟨Finset.max'_mem U hU, ?_⟩⟩
      have hfilt : Finset.univ.filter (fun x => u x ≤ U.max' hU) = Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Finset.le_max' U (u x) (Finset.mem_image_of_mem u (Finset.mem_univ x))
      dsimp only [massLE]
      rw [hfilt, hP.2]
      exact hq1
    set tStar := T.min' hT
    have htStar_mem : tStar ∈ T := Finset.min'_mem T hT
    have htStar_U : tStar ∈ U := (Finset.mem_filter.mp htStar_mem).1
    have hq_le_LE : q ≤ massLE tStar := (Finset.mem_filter.mp htStar_mem).2
    have hLT_lt_q : massLT tStar < q := by
      by_contra hge
      push Not at hge
      have hLT_pos : 0 < massLT tStar := lt_of_lt_of_le hq_pos hge
      set Slt : Finset X := Finset.univ.filter (fun x => u x < tStar)
      have hSlt : Slt.Nonempty := by
        by_contra h_emp
        rw [Finset.not_nonempty_iff_eq_empty] at h_emp
        have : massLT tStar = 0 := by
          change ∑ x ∈ Slt, P.prob x = 0
          rw [h_emp]; simp
        linarith
      set t' := (Slt.image u).max' (hSlt.image u)
      have ht'_im : t' ∈ Slt.image u := Finset.max'_mem _ _
      rcases Finset.mem_image.mp ht'_im with ⟨x0, hx0, hux0⟩
      have hx0_lt : u x0 < tStar := (Finset.mem_filter.mp hx0).2
      have ht'_U : u x0 ∈ U := Finset.mem_image_of_mem u (Finset.mem_univ x0)
      have hsub : Slt ⊆ Finset.univ.filter (fun x => u x ≤ u x0) := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        rw [hux0]
        exact Finset.le_max' (Slt.image u) (u x) (Finset.mem_image_of_mem u hx)
      have hle_t' : massLT tStar ≤ massLE (u x0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hP.1 x
      have ht'_T : u x0 ∈ T := Finset.mem_filter.mpr ⟨ht'_U, le_trans hge hle_t'⟩
      have hmin : tStar ≤ u x0 := Finset.min'_le T (u x0) ht'_T
      linarith
    have hLE_split : massLE tStar = massLT tStar + massEQ tStar := by
      dsimp only [massLE, massLT, massEQ]
      rw [← Finset.sum_union]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact le_iff_lt_or_eq
      · rw [Finset.disjoint_filter]
        intro x _ hlt heq
        linarith
    have hEQ_pos : 0 < massEQ tStar := by linarith
    set θ : ℝ := (q - massLT tStar) / massEQ tStar
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hEQ_pos)
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hEQ_pos]
      linarith
    let z : X → ℝ := fun x => if u x < tStar then 1 else if u x = tStar then θ else 0
    refine ⟨z, ?_, ?_, ?_⟩
    · intro x
      dsimp only [z]
      by_cases h1 : u x < tStar
      · simp [h1]
      · by_cases h2 : u x = tStar
        · simp [h2, hθ0, hθ1]
        · simp [h1, h2]
    · have hexp : P.expect z = massLT tStar + θ * massEQ tStar := by
        unfold FinitePMF.expect
        have hpart : ∀ x : X, P.prob x * z x =
            (if u x < tStar then P.prob x else 0) +
            (if u x = tStar then θ * P.prob x else 0) := by
          intro x
          dsimp only [z]
          by_cases h1 : u x < tStar
          · have h2 : u x ≠ tStar := ne_of_lt h1
            simp [h1, h2]
          · by_cases h2 : u x = tStar
            · simp [h2, mul_comm]
            · simp [h1, h2]
        simp_rw [hpart]
        rw [Finset.sum_add_distrib]
        congr 1
        · dsimp only [massLT]
          rw [← Finset.sum_filter]
        · dsimp only [massEQ]
          rw [Finset.mul_sum, ← Finset.sum_filter]
      rw [hexp]
      dsimp only [θ]
      field_simp [ne_of_gt hEQ_pos]
      ring
    · have hpt : ∀ x : X, u x * z x = tStar * z x - posPart (tStar - u x) := by
        intro x
        dsimp only [z]
        unfold posPart
        by_cases h1 : u x < tStar
        · simp only [h1, ite_true]
          rw [max_eq_right (by linarith)]
          ring
        · simp only [h1, ite_false]
          by_cases h2 : u x = tStar
          · simp only [h2, ite_true, sub_self, max_eq_left le_rfl, sub_zero]
          · simp only [h2, ite_false]
            rw [max_eq_left (by
              have : tStar < u x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
              linarith)]
            ring
      have hEqDual : P.expect (fun x => u x * z x) = lorenzDualAt P u q tStar := by
        have hEz : P.expect z = q := by
          unfold FinitePMF.expect
          have hpart : ∀ x : X, P.prob x * z x =
              (if u x < tStar then P.prob x else 0) +
              (if u x = tStar then θ * P.prob x else 0) := by
            intro x
            dsimp only [z]
            by_cases h1 : u x < tStar
            · have h2 : u x ≠ tStar := ne_of_lt h1
              simp [h1, h2]
            · by_cases h2 : u x = tStar
              · simp [h2, mul_comm]
              · simp [h1, h2]
          simp_rw [hpart]
          rw [Finset.sum_add_distrib]
          have s1 : (∑ x : X, if u x < tStar then P.prob x else 0) = massLT tStar := by
            dsimp only [massLT]; rw [← Finset.sum_filter]
          have s2 : (∑ x : X, if u x = tStar then θ * P.prob x else 0) = θ * massEQ tStar := by
            dsimp only [massEQ]; rw [Finset.mul_sum, ← Finset.sum_filter]
          rw [s1, s2]
          dsimp only [θ]
          field_simp [ne_of_gt hEQ_pos]
          ring
        unfold lorenzDualAt
        unfold FinitePMF.expect at hEz ⊢
        calc
          ∑ x : X, P.prob x * (u x * z x)
            = ∑ x : X, (P.prob x * (tStar * z x) - P.prob x * posPart (tStar - u x)) := by
              refine Finset.sum_congr rfl fun x _ => by rw [hpt x]; ring
          _ = (∑ x : X, P.prob x * (tStar * z x)) -
              (∑ x : X, P.prob x * posPart (tStar - u x)) := Finset.sum_sub_distrib _ _
          _ = tStar * (∑ x : X, P.prob x * z x) -
              (∑ x : X, P.prob x * posPart (tStar - u x)) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = q * tStar - ∑ x : X, P.prob x * posPart (tStar - u x) := by
              rw [hEz, mul_comm]
      rw [hEqDual]
      exact Finset.le_sup' (fun s => lorenzDualAt P u q s) (Finset.mem_insert_of_mem htStar_U)

theorem coupledFeasible_imp_lorenzDual_le {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) {α β ρ γ : ℝ} (hP : P.Valid) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1)
    (hcf : CoupledFeasible P fV α β ρ γ) :
    ∀ t : ℝ, 0 ≤ t →
      lorenzDualAt P (fun x => uMinus γ (fV x)) (posPart (1 - β - ρ)) t ≤ α * (1 - β) := by
  rcases hcf with ⟨φ, w, z, hφ, hw, hwρ, hz, hφwz, hrisk⟩
  set u : X → ℝ := fun x => uMinus γ (fV x)
  have hu0 : ∀ x, 0 ≤ u x := fun x => le_max_left 0 _
  set c := coverage P φ
  have h1β : 0 < 1 - β := by linarith
  have hc_ge : 1 - β ≤ c := hφ.2
  have hc_pos : 0 < c := lt_of_lt_of_le h1β hc_ge
  have hc_le1 : c ≤ 1 := by
    calc
      c = P.expect φ := rfl
      _ ≤ P.expect (fun _ => (1 : ℝ)) := expect_mono P hP fun x => (hφ.1 x).2
      _ = 1 := by unfold FinitePMF.expect; simp [hP.2]
  have hEz_ge : posPart (c - ρ) ≤ P.expect z := by
    unfold posPart
    rw [max_le_iff]
    constructor
    · unfold FinitePMF.expect
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x) (hz x).1
    · have hsub : P.expect (fun x => φ x - w x) = c - P.expect w := by
        dsimp only [c]
        unfold coverage FinitePMF.expect
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hle : P.expect (fun x => φ x - w x) ≤ P.expect z :=
        expect_mono P hP fun x => le_trans (le_max_right 0 _) (hφwz x)
      linarith
  have htail_c : lorenzTailVal P u (posPart (c - ρ)) ≤ α * c := by
    unfold lorenzTailVal
    refine Finset.sup'_le _ _ fun t ht => ?_
    have ht0 : 0 ≤ t := by
      rcases Finset.mem_insert.mp ht with rfl | ht_im
      · exact le_rfl
      · rcases Finset.mem_image.mp ht_im with ⟨x, _, rfl⟩
        exact hu0 x
    have hpt : ∀ x : X, t * z x - posPart (t - u x) ≤ u x * z x := fun x => by
      have hz0 := (hz x).1
      have hz1 := (hz x).2
      have hpp1 : t - u x ≤ posPart (t - u x) := le_max_right 0 _
      have hpp0 : 0 ≤ posPart (t - u x) := le_max_left 0 _
      nlinarith
    have hstep1 : lorenzDualAt P u (posPart (c - ρ)) t ≤ P.expect (fun x => u x * z x) := by
      unfold lorenzDualAt
      have h1 : posPart (c - ρ) * t ≤ P.expect z * t :=
        mul_le_mul_of_nonneg_right hEz_ge ht0
      have h2 : P.expect z * t - P.expect (fun x => posPart (t - u x)) =
          P.expect (fun x => t * z x - posPart (t - u x)) := by
        unfold FinitePMF.expect
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have h3 : P.expect (fun x => t * z x - posPart (t - u x)) ≤
          P.expect (fun x => u x * z x) := expect_mono P hP hpt
      linarith
    exact le_trans hstep1 hrisk
  have hmono := lorenzTailVal_div_mono P u hP hu0 hρ0 h1β hc_ge hc_le1
  have htail_β : lorenzTailVal P u (posPart (1 - β - ρ)) ≤ α * (1 - β) := by
    have hdiv : lorenzTailVal P u (posPart (1 - β - ρ)) / (1 - β) ≤ α := by
      refine le_trans hmono ?_
      rw [div_le_iff₀ hc_pos]
      exact htail_c
    rwa [div_le_iff₀ h1β] at hdiv
  intro t _ht0
  have hq0 : 0 ≤ posPart (1 - β - ρ) := le_max_left 0 _
  have hq1 : posPart (1 - β - ρ) ≤ 1 := max_le (by norm_num) (by linarith)
  exact le_trans (lorenzDualAt_le_lorenzTailVal P u hP hu0 hq0 hq1 t) htail_β

theorem lorenzDual_le_imp_coupledFeasible {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) {α β ρ γ : ℝ} (hP : P.Valid) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1)
    (hdual : ∀ t : ℝ, 0 ≤ t →
      lorenzDualAt P (fun x => uMinus γ (fV x)) (posPart (1 - β - ρ)) t ≤ α * (1 - β)) :
    CoupledFeasible P fV α β ρ γ := by
  set u : X → ℝ := fun x => uMinus γ (fV x)
  have hu0 : ∀ x, 0 ≤ u x := fun x => le_max_left 0 _
  set q : ℝ := posPart (1 - β - ρ)
  have hq0 : 0 ≤ q := le_max_left 0 _
  have hq_le_c : q ≤ 1 - β := max_le (by linarith) (by linarith)
  have hq1 : q ≤ 1 := by linarith
  have htail_le : lorenzTailVal P u q ≤ α * (1 - β) := by
    unfold lorenzTailVal
    refine Finset.sup'_le _ _ fun t ht => ?_
    have ht0 : 0 ≤ t := by
      rcases Finset.mem_insert.mp ht with rfl | ht_im
      · exact le_rfl
      · rcases Finset.mem_image.mp ht_im with ⟨x, _, rfl⟩
        exact hu0 x
    exact hdual t ht0
  rcases lorenzTailVal_attained P u hP hu0 hq0 hq1 with ⟨z, hz, hEz, hEuz⟩
  by_cases hq_eq1 : q = 1
  · have hβ_eq0 : β = 0 := by linarith
    refine ⟨fun _ => 1, fun x => 1 - z x, z, ?_, ?_, ?_, hz, ?_, ?_⟩
    · refine ⟨fun _ => ⟨by norm_num, le_rfl⟩, ?_⟩
      unfold coverage FinitePMF.expect
      simp [hP.2, hβ_eq0]
    · intro x
      have := hz x
      constructor <;> linarith
    · have : P.expect (fun x => 1 - z x) = 0 := by
        unfold FinitePMF.expect at hEz ⊢
        have : ∑ x : X, P.prob x * (1 - z x) = (∑ x, P.prob x) - (∑ x, P.prob x * z x) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [this, hP.2, hEz, hq_eq1, sub_self]
      linarith
    · intro x
      unfold posPart
      have : (1 : ℝ) - (1 - z x) = z x := by ring
      rw [this, max_eq_right (hz x).1]
    · have hcov : coverage P (fun _ => (1 : ℝ)) = 1 - β := by
        unfold coverage FinitePMF.expect
        simp [hP.2, hβ_eq0]
      rw [hcov]
      exact le_trans hEuz htail_le
  · have hq_lt1 : q < 1 := lt_of_le_of_ne hq1 hq_eq1
    have h1q : 0 < 1 - q := by linarith
    set θ : ℝ := ((1 - β) - q) / (1 - q)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt h1q)
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one h1q]
      linarith
    let φ : X → ℝ := fun x => z x + θ * (1 - z x)
    let w : X → ℝ := fun x => θ * (1 - z x)
    have hcov : coverage P φ = 1 - β := by
      unfold coverage
      unfold FinitePMF.expect at hEz ⊢
      have hexp : ∑ x : X, P.prob x * φ x =
          (∑ x, P.prob x * z x) + θ * ((∑ x, P.prob x) - ∑ x, P.prob x * z x) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by dsimp only [φ]; ring
      rw [hexp, hP.2, hEz]
      dsimp only [θ]
      field_simp [ne_of_gt h1q]
      ring
    refine ⟨φ, w, z, ⟨?_, le_of_eq hcov.symm⟩, ?_, ?_, hz, ?_, ?_⟩
    · intro x
      have := hz x
      dsimp only [φ]
      constructor <;> nlinarith
    · intro x
      have := hz x
      dsimp only [w]
      constructor <;> nlinarith
    · have hEw : P.expect w = (1 - β) - q := by
        unfold FinitePMF.expect at hEz ⊢
        have hexp : ∑ x : X, P.prob x * w x =
            θ * ((∑ x, P.prob x) - ∑ x, P.prob x * z x) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by dsimp only [w]; ring
        rw [hexp, hP.2, hEz]
        dsimp only [θ]
        field_simp [ne_of_gt h1q]
      rw [hEw]
      have : 1 - β - ρ ≤ q := le_max_right 0 _
      linarith
    · intro x
      unfold posPart
      have hsub : φ x - w x = z x := by dsimp only [φ, w]; ring
      rw [hsub, max_eq_right (hz x).1]
    · rw [hcov]
      exact le_trans hEuz htail_le

theorem not_coupledFeasible_iff_lorenzDual {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) {α β ρ γ : ℝ} (hP : P.Valid) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ¬ CoupledFeasible P fV α β ρ γ ↔
      ∃ t : ℝ, 0 ≤ t ∧
        α * (1 - β) < lorenzDualAt P (fun x => uMinus γ (fV x)) (posPart (1 - β - ρ)) t := by
  constructor
  · intro hncf
    by_contra hno
    push Not at hno
    exact hncf (lorenzDual_le_imp_coupledFeasible P fV hP hβ0 hβ1 hρ0 hρ1 hno)
  · rintro ⟨t, ht0, hlt⟩ hcf
    have hle := coupledFeasible_imp_lorenzDual_le P fV hP hβ0 hβ1 hρ0 hρ1 hcf t ht0
    linarith

theorem mainTheorem2b_proved :
    (∀ (X : Type) [Fintype X] (P : FinitePMF X) (fV : X → ℝ) (α β ρ γ : ℝ),
      P.Valid → IsUnitValued fV → 0 ≤ α → α < 1 → 0 ≤ β → β < 1 → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ 1 →
      (SetFeasible P fV α β ρ γ → FracFeasible P fV α β ρ γ) ∧
      (FracFeasible P fV α β ρ γ → CoupledFeasible P fV α β ρ γ) ∧
      (¬ CoupledFeasible P fV α β ρ γ ↔
        ∃ t : ℝ, 0 ≤ t ∧
          α * (1 - β) < lorenzDualAt P (fun x => uMinus γ (fV x)) (posPart (1 - β - ρ)) t)) ∧
    (∀ (X : Type) [Fintype X] (P : FinitePMF X) (u : X → ℝ) (ρ c₁ c₂ : ℝ),
      P.Valid → (∀ x, 0 ≤ u x) → 0 ≤ ρ → 0 < c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
      lorenzTailVal P u (posPart (c₁ - ρ)) / c₁ ≤ lorenzTailVal P u (posPart (c₂ - ρ)) / c₂) := by
  refine ⟨?_, ?_⟩
  · intro X _ P fV α β ρ γ hP _ _ _ hβ0 hβ1 hρ0 hρ1 hγ0 _
    exact ⟨setFeasible_imp_fracFeasible P fV α β ρ γ hγ0,
      fracFeasible_imp_coupledFeasible P fV α β ρ γ hP,
      not_coupledFeasible_iff_lorenzDual P fV hP hβ0 hβ1 hρ0 hρ1⟩
  · intro X _ P u ρ c₁ c₂ hP hu hρ hc₁ hc12 hc₂
    exact lorenzTailVal_div_mono P u hP hu hρ hc₁ hc12 hc₂

/-! ### 3. Score-Free Robust Feasibility Boundaries & Answer-All Splits (`Thm 2a`) -/

theorem isBinaryValued_imp_unit {X : Type} {f : X → ℝ} (hf : IsBinaryValued f) :
    IsUnitValued f := fun x => by
  rcases hf x with h | h <;> rw [h] <;> constructor <;> norm_num

theorem coupledFeasible_expect_le_cont {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) {α β ρ γ : ℝ} (hP : P.Valid) (hfV : IsUnitValued fV)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hcf : CoupledFeasible P fV α β ρ γ) :
    P.expect fV ≤ robustBudgetCont α β ρ γ := by
  unfold robustBudgetCont
  have hle1 : P.expect fV ≤ 1 := by
    calc
      P.expect fV ≤ P.expect (fun _ => (1 : ℝ)) := expect_mono P hP fun x => (hfV x).2
      _ = 1 := by unfold FinitePMF.expect; simp [hP.2]
  rw [le_min_iff]
  refine ⟨hle1, ?_⟩
  by_cases hbr : 1 - β - ρ ≤ 0
  · have hpp : 0 ≤ posPart (1 - β - ρ) := le_max_left 0 _
    have : 0 ≤ α * (1 - β) := mul_nonneg hα0 (by linarith)
    nlinarith
  · push Not at hbr
    have hdual := coupledFeasible_imp_lorenzDual_le P fV hP hβ0 hβ1 hρ0 hρ1 hcf (1 - γ) (by linarith)
    have hpp_eq : posPart (1 - β - ρ) = 1 - β - ρ := max_eq_right (le_of_lt hbr)
    have hpt : ∀ x : X, posPart ((1 - γ) - uMinus γ (fV x)) ≤ 1 - fV x := fun x => by
      have hv1 := (hfV x).2
      unfold posPart uMinus
      rw [max_le_iff]
      constructor
      · linarith
      · have : fV x - γ ≤ max 0 (fV x - γ) := le_max_right 0 _
        linarith
    have hE_le : P.expect (fun x => posPart ((1 - γ) - uMinus γ (fV x))) ≤ 1 - P.expect fV := by
      calc
        P.expect (fun x => posPart ((1 - γ) - uMinus γ (fV x)))
          ≤ P.expect (fun x => 1 - fV x) := expect_mono P hP hpt
        _ = 1 - P.expect fV := by
            unfold FinitePMF.expect
            have : ∑ x : X, P.prob x * (1 - fV x) =
                (∑ x, P.prob x) - (∑ x, P.prob x * fV x) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [this, hP.2]
    unfold lorenzDualAt at hdual
    rw [hpp_eq] at hdual ⊢
    nlinarith

theorem coupledFeasible_expect_le_bin {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) {α β ρ γ : ℝ} (hP : P.Valid) (hfV : IsBinaryValued fV)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hcf : CoupledFeasible P fV α β ρ γ) :
    P.expect fV ≤ robustBudgetBin α β ρ γ := by
  unfold robustBudgetBin
  have hunit := isBinaryValued_imp_unit hfV
  have hle1 : P.expect fV ≤ 1 := by
    calc
      P.expect fV ≤ P.expect (fun _ => (1 : ℝ)) := expect_mono P hP fun x => (hunit x).2
      _ = 1 := by unfold FinitePMF.expect; simp [hP.2]
  have h1γ : 0 < 1 - γ := by linarith
  rw [le_min_iff]
  refine ⟨hle1, ?_⟩
  by_cases hbr : 1 - β - ρ ≤ 0
  · have hdiv : 0 ≤ α * (1 - β) / (1 - γ) :=
      div_nonneg (mul_nonneg hα0 (by linarith)) (le_of_lt h1γ)
    linarith
  · push Not at hbr
    have hdual := coupledFeasible_imp_lorenzDual_le P fV hP hβ0 hβ1 hρ0 hρ1 hcf (1 - γ) (le_of_lt h1γ)
    have hpp_eq : posPart (1 - β - ρ) = 1 - β - ρ := max_eq_right (le_of_lt hbr)
    have hpt : ∀ x : X, posPart ((1 - γ) - uMinus γ (fV x)) = (1 - γ) * (1 - fV x) := fun x => by
      unfold posPart uMinus
      rcases hfV x with hx | hx <;> rw [hx]
      · have hinner : max (0 : ℝ) (0 - γ) = 0 := max_eq_left (by linarith)
        rw [hinner, sub_zero, max_eq_right (le_of_lt h1γ)]
        ring
      · have hinner : max (0 : ℝ) (1 - γ) = 1 - γ := max_eq_right (le_of_lt h1γ)
        rw [hinner, sub_self, max_eq_left le_rfl]
        ring
    have hE_eq : P.expect (fun x => posPart ((1 - γ) - uMinus γ (fV x))) =
        (1 - γ) * (1 - P.expect fV) := by
      unfold FinitePMF.expect
      simp_rw [hpt]
      have : ∑ x : X, P.prob x * ((1 - γ) * (1 - fV x)) =
          (1 - γ) * ((∑ x, P.prob x) - ∑ x, P.prob x * fV x) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [this, hP.2]
    unfold lorenzDualAt at hdual
    rw [hpp_eq, hE_eq] at hdual
    have hlin : (1 - γ) * (P.expect fV - β - ρ) ≤ α * (1 - β) := by nlinarith
    have hdiv : P.expect fV - β - ρ ≤ α * (1 - β) / (1 - γ) := by
      rwa [le_div_iff₀' h1γ]
    linarith

theorem setFeasible_cont_attained {α β ρ γ μV : ℝ}
    (hα0 : 0 ≤ α) (_hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
    (hμ0 : 0 ≤ μV) (hμ_le : μV ≤ robustBudgetCont α β ρ γ) :
    ∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
      P.Valid ∧ IsUnitValued fV ∧ P.expect fV = μV ∧ SetFeasible P fV α β ρ γ := by
  set Bcont := robustBudgetCont α β ρ γ
  by_cases hB0 : Bcont = 0
  · have hμ_eq0 : μV = 0 := by linarith
    refine ⟨1, ⟨fun _ => 1⟩, fun _ => 0, ?_, fun _ => ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
    · exact ⟨fun _ => by norm_num, by simp⟩
    · unfold FinitePMF.expect; simp [hμ_eq0]
    · refine ⟨fun _ => 0, fun _ => 1, ⟨fun _ => ⟨le_rfl, by norm_num⟩,
        fun _ => ⟨le_rfl, by norm_num⟩, ∅, ?_, ?_⟩, ?_, ?_⟩
      · unfold FinitePMF.setProb; simp [hρ0]
      · intro x _; simpa using hγ0
      · refine ⟨fun _ => ⟨by norm_num, le_rfl⟩, ?_⟩
        unfold coverage FinitePMF.expect; simp [hβ0]
      · unfold coverage FinitePMF.expect; simp [hα0]
  · have hB_nn : 0 ≤ Bcont := le_trans hμ0 hμ_le
    have hB_pos : 0 < Bcont := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    set p0 : ℝ := β
    set p1 : ℝ := min ρ (1 - β)
    set p2 : ℝ := posPart (1 - β - ρ)
    have hp0 : 0 ≤ p0 := hβ0
    have hp1 : 0 ≤ p1 := le_min hρ0 (by linarith)
    have hp2 : 0 ≤ p2 := le_max_left 0 _
    have hp12 : p1 + p2 = 1 - β := by
      dsimp only [p1, p2]
      unfold posPart
      by_cases h : ρ ≤ 1 - β
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · push Not at h
        rw [min_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
    let P : FinitePMF (Fin 3) := ⟨fun i => match i with
      | ⟨0, _⟩ => p0
      | ⟨1, _⟩ => p1
      | ⟨2, _⟩ => p2⟩
    have hP_val : P.Valid := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> dsimp only [P] <;> assumption
      · rw [Fin.sum_univ_three]
        dsimp only [P]
        linarith [hp12]
    set v2max : ℝ := if p2 = 0 then 0 else min 1 (α * (1 - β) / p2 + γ)
    have hv2_unit : 0 ≤ v2max ∧ v2max ≤ 1 := by
      dsimp only [v2max]
      by_cases hp2z : p2 = 0
      · simp [hp2z]
      · simp only [hp2z, ite_false]
        have hp2_pos : 0 < p2 := lt_of_le_of_ne hp2 (Ne.symm hp2z)
        have harg : 0 ≤ α * (1 - β) / p2 + γ := by
          have : 0 ≤ α * (1 - β) / p2 := div_nonneg (mul_nonneg hα0 (by linarith)) (le_of_lt hp2_pos)
          linarith
        exact ⟨le_min (by norm_num) harg, min_le_left _ _⟩
    let fVmax : Fin 3 → ℝ := fun i => match i with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => v2max
    have hEmax : P.expect fVmax = Bcont := by
      unfold FinitePMF.expect
      rw [Fin.sum_univ_three]
      dsimp only [P, fVmax, Bcont]
      unfold robustBudgetCont
      by_cases hp2z : p2 = 0
      · have hbr : 1 - β - ρ ≤ 0 := by
          have : 1 - β - ρ ≤ p2 := le_max_right 0 _
          linarith
        have hpp0 : posPart (1 - β - ρ) = 0 := max_eq_left hbr
        have hge1 : 1 ≤ α * (1 - β) + β + ρ + posPart (1 - β - ρ) * γ := by
          rw [hpp0, zero_mul, add_zero]
          have : 0 ≤ α * (1 - β) := mul_nonneg hα0 (by linarith)
          linarith
        rw [min_eq_left hge1, hp2z, zero_mul, add_zero]
        linarith [hp12]
      · have hp2_pos : 0 < p2 := lt_of_le_of_ne hp2 (Ne.symm hp2z)
        have hbr : 0 < 1 - β - ρ := by
          by_contra hle
          push Not at hle
          exact hp2z (max_eq_left hle)
        have hp2_eq : p2 = 1 - β - ρ := max_eq_right (le_of_lt hbr)
        have hp1_eq : p1 = ρ := min_eq_left (by linarith)
        have hv2_eq : v2max = min 1 (α * (1 - β) / p2 + γ) := by
          dsimp only [v2max]; simp [hp2z]
        rw [hv2_eq, mul_one, mul_one, mul_min_of_nonneg _ _ hp2, mul_one]
        have hmul : p2 * (α * (1 - β) / p2 + γ) = α * (1 - β) + p2 * γ := by
          field_simp [ne_of_gt hp2_pos]
        rw [hmul, add_min]
        have h1 : p0 + p1 + p2 = 1 := by linarith [hp12]
        have h2 : p0 + p1 + (α * (1 - β) + p2 * γ) =
            α * (1 - β) + β + ρ + posPart (1 - β - ρ) * γ := by
          rw [hp1_eq]; dsimp only [p0, p2]; ring
        rw [h1, h2]
    set lam : ℝ := μV / Bcont
    have hlam0 : 0 ≤ lam := div_nonneg hμ0 (le_of_lt hB_pos)
    have hlam1 : lam ≤ 1 := by rwa [div_le_one hB_pos]
    let fV : Fin 3 → ℝ := fun i => lam * fVmax i
    let fP : Fin 3 → ℝ := fun i => if i = ⟨1, by decide⟩ then 0 else uMinus γ (fV i)
    let φ : Fin 3 → ℝ := fun i => match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 1
    have hfV_unit : IsUnitValued fV := fun i => by
      dsimp only [fV]
      have hfm : 0 ≤ fVmax i ∧ fVmax i ≤ 1 := by
        fin_cases i <;> dsimp only [fVmax]
        · exact ⟨by norm_num, le_rfl⟩
        · exact ⟨by norm_num, le_rfl⟩
        · exact hv2_unit
      exact ⟨mul_nonneg hlam0 hfm.1, by nlinarith⟩
    have hEfV : P.expect fV = μV := by
      have hlin : P.expect fV = lam * P.expect fVmax := by
        unfold FinitePMF.expect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [fV]; ring
      rw [hlin, hEmax]
      dsimp only [lam]
      field_simp [ne_of_gt hB_pos]
    have hcov : coverage P φ = 1 - β := by
      unfold coverage FinitePMF.expect
      rw [Fin.sum_univ_three]
      dsimp only [P, φ]
      linarith [hp12]
    refine ⟨3, P, fV, hP_val, hfV_unit, hEfV, fP, φ, ?_, ?_, ?_⟩
    · refine ⟨?_, hfV_unit, {⟨1, by decide⟩}, ?_, ?_⟩
      · intro i
        dsimp only [fP]
        by_cases hi : i = ⟨1, by decide⟩
        · simp [hi]
        · simp only [hi, ite_false]
          unfold uMinus
          exact ⟨le_max_left 0 _, max_le (by norm_num) (by linarith [(hfV_unit i).2])⟩
      · unfold FinitePMF.setProb
        simp only [Finset.sum_singleton]
        exact min_le_left _ _
      · intro i hi
        have hne : i ≠ ⟨1, by decide⟩ := by simpa using hi
        dsimp only [fP]
        simp only [hne, ite_false]
        unfold uMinus
        rw [abs_le]
        have hv0 := (hfV_unit i).1
        constructor
        · have : fV i - γ ≤ max 0 (fV i - γ) := le_max_right 0 _
          linarith
        · have : max 0 (fV i - γ) ≤ fV i := max_le hv0 (by linarith)
          linarith
    · refine ⟨fun i => ?_, le_of_eq hcov.symm⟩
      fin_cases i <;> dsimp only [φ] <;> constructor <;> norm_num
    · rw [hcov]
      have hrisk_eq : P.expect (fun i => fP i * φ i) = p2 * uMinus γ (lam * v2max) := by
        unfold FinitePMF.expect
        rw [Fin.sum_univ_three]
        dsimp only [P, fP, φ, fV, fVmax]
        simp
      rw [hrisk_eq]
      by_cases hp2z : p2 = 0
      · rw [hp2z, zero_mul]
        exact mul_nonneg hα0 (by linarith)
      · have hp2_pos : 0 < p2 := lt_of_le_of_ne hp2 (Ne.symm hp2z)
        have h1 : uMinus γ (lam * v2max) ≤ uMinus γ v2max := by
          unfold uMinus
          apply max_le_max_left
          nlinarith [hv2_unit.1]
        have h2 : uMinus γ v2max ≤ α * (1 - β) / p2 := by
          unfold uMinus
          rw [max_le_iff]
          refine ⟨div_nonneg (mul_nonneg hα0 (by linarith)) (le_of_lt hp2_pos), ?_⟩
          have hv2_le : v2max ≤ α * (1 - β) / p2 + γ := by
            dsimp only [v2max]
            simp only [hp2z, ite_false]
            exact min_le_right _ _
          linarith
        calc
          p2 * uMinus γ (lam * v2max) ≤ p2 * (α * (1 - β) / p2) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) hp2
          _ = α * (1 - β) := mul_div_cancel₀ _ (ne_of_gt hp2_pos)

theorem setFeasible_bin_attained {α β ρ γ μV : ℝ}
    (hα0 : 0 ≤ α) (_hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hμ0 : 0 ≤ μV) (hμ_le : μV ≤ robustBudgetBin α β ρ γ) :
    ∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
      P.Valid ∧ IsBinaryValued fV ∧ P.expect fV = μV ∧ SetFeasible P fV α β ρ γ := by
  have h1γ : 0 < 1 - γ := by linarith
  have hμ1 : μV ≤ 1 := le_trans hμ_le (min_le_left _ _)
  have hμ_bnd : μV ≤ β + ρ + α * (1 - β) / (1 - γ) := le_trans hμ_le (min_le_right _ _)
  set m0 : ℝ := min μV β
  set m1 : ℝ := min (μV - m0) (min ρ (1 - β))
  set m2 : ℝ := μV - m0 - m1
  set m3 : ℝ := 1 - μV
  have hm0 : 0 ≤ m0 := le_min hμ0 hβ0
  have hm0_le_μ : m0 ≤ μV := min_le_left _ _
  have hm0_le_β : m0 ≤ β := min_le_right _ _
  have hm1 : 0 ≤ m1 := le_min (by linarith) (le_min hρ0 (by linarith))
  have hm1_le : m1 ≤ μV - m0 := min_le_left _ _
  have hm2 : 0 ≤ m2 := by dsimp only [m2]; linarith
  have hm3 : 0 ≤ m3 := by dsimp only [m3]; linarith
  let P : FinitePMF (Fin 4) := ⟨fun i => match i with
    | ⟨0, _⟩ => m0
    | ⟨1, _⟩ => m1
    | ⟨2, _⟩ => m2
    | ⟨3, _⟩ => m3⟩
  let fV : Fin 4 → ℝ := fun i => match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 0
  let fP : Fin 4 → ℝ := fun i => match i with
    | ⟨0, _⟩ => 1 - γ
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1 - γ
    | ⟨3, _⟩ => 0
  let φ : Fin 4 → ℝ := fun i => match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 1
  have hP_val : P.Valid := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp only [P] <;> assumption
    · rw [Fin.sum_univ_four]
      dsimp only [P, m2, m3]
      ring
  have hfV_bin : IsBinaryValued fV := fun i => by
    fin_cases i <;> dsimp only [fV] <;> simp
  have hEfV : P.expect fV = μV := by
    unfold FinitePMF.expect
    rw [Fin.sum_univ_four]
    dsimp only [P, fV, m2]
    ring
  have hcov : coverage P φ = 1 - m0 := by
    unfold coverage FinitePMF.expect
    rw [Fin.sum_univ_four]
    dsimp only [P, φ, m2, m3]
    ring
  have hm2_bound : m2 * (1 - γ) ≤ α * (1 - β) := by
    by_cases h1 : μV ≤ β
    · have hm0_eq : m0 = μV := min_eq_left h1
      have hm1_eq : m1 = 0 := by
        dsimp only [m1]
        rw [hm0_eq, sub_self, min_eq_left (le_min hρ0 (by linarith))]
      have hm2_eq : m2 = 0 := by dsimp only [m2]; linarith
      rw [hm2_eq, zero_mul]
      exact mul_nonneg hα0 (by linarith)
    · push Not at h1
      have hm0_eq : m0 = β := min_eq_right (le_of_lt h1)
      by_cases h2 : μV - β ≤ min ρ (1 - β)
      · have hm1_eq : m1 = μV - β := by
          dsimp only [m1]; rw [hm0_eq]; exact min_eq_left h2
        have hm2_eq : m2 = 0 := by dsimp only [m2]; linarith
        rw [hm2_eq, zero_mul]
        exact mul_nonneg hα0 (by linarith)
      · push Not at h2
        have hρ_lt : ρ < 1 - β := by
          by_contra hge
          push Not at hge
          have : min ρ (1 - β) = 1 - β := min_eq_right hge
          linarith
        have hmin_eq : min ρ (1 - β) = ρ := min_eq_left (le_of_lt hρ_lt)
        have hm1_eq : m1 = ρ := by
          dsimp only [m1]; rw [hm0_eq, hmin_eq]; exact min_eq_right (le_of_lt (by linarith))
        have hm2_eq : m2 = μV - β - ρ := by dsimp only [m2]; linarith
        rw [hm2_eq]
        have hle_div : μV - β - ρ ≤ α * (1 - β) / (1 - γ) := by linarith
        rwa [le_div_iff₀ h1γ] at hle_div
  refine ⟨4, P, fV, hP_val, hfV_bin, hEfV, fP, φ, ?_, ?_, ?_⟩
  · refine ⟨?_, isBinaryValued_imp_unit hfV_bin, {⟨1, by decide⟩}, ?_, ?_⟩
    · intro i
      fin_cases i <;> dsimp only [fP] <;> constructor <;> linarith
    · unfold FinitePMF.setProb
      simp only [Finset.sum_singleton]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    · intro i hi
      have hne : i ≠ ⟨1, by decide⟩ := by simpa using hi
      fin_cases i
      · dsimp only [fP, fV]; rw [abs_le]; constructor <;> linarith
      · exact absurd rfl hne
      · dsimp only [fP, fV]; rw [abs_le]; constructor <;> linarith
      · dsimp only [fP, fV]; simpa using hγ0
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp only [φ] <;> constructor <;> norm_num
    · rw [hcov]; linarith
  · have hrisk_eq : P.expect (fun i => fP i * φ i) = m2 * (1 - γ) := by
      unfold FinitePMF.expect
      rw [Fin.sum_univ_four]
      dsimp only [P, fP, φ]
      ring
    rw [hrisk_eq, hcov]
    have : α * (1 - β) ≤ α * (1 - m0) := mul_le_mul_of_nonneg_left (by linarith) hα0
    linarith

theorem robustBudgetNaive_sub_cont {α β ρ γ : ℝ}
    (_hβ0 : 0 < β) (_hγ0 : 0 < γ) (hβρ : β + ρ < 1) (hcont : robustBudgetCont α β ρ γ < 1) :
    robustBudgetNaive α β ρ γ - robustBudgetCont α β ρ γ = β * γ := by
  unfold robustBudgetCont at hcont ⊢
  have hraw : α * (1 - β) + β + ρ + posPart (1 - β - ρ) * γ < 1 := by
    by_contra hge
    push Not at hge
    rw [min_eq_left hge] at hcont
    exact lt_irrefl 1 hcont
  rw [min_eq_right (le_of_lt hraw)]
  have hpp : posPart (1 - β - ρ) = 1 - β - ρ := max_eq_right (by linarith)
  rw [hpp]
  unfold robustBudgetNaive
  ring

theorem robustBudgetBin_lt_cont {α β ρ γ : ℝ}
    (hα0 : 0 ≤ α) (_hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hbin : robustBudgetBin α β ρ γ < 1) :
    robustBudgetBin α β ρ γ < robustBudgetCont α β ρ γ ∧
    robustBudgetCont α β ρ γ - robustBudgetBin α β ρ γ =
      γ * (1 - β - ρ - α * (1 - β) / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  unfold robustBudgetBin at hbin ⊢
  have hbin_raw : β + ρ + α * (1 - β) / (1 - γ) < 1 := by
    by_contra hge
    push Not at hge
    rw [min_eq_left hge] at hbin
    exact lt_irrefl 1 hbin
  rw [min_eq_right (le_of_lt hbin_raw)]
  have hΔ_pos : 0 < 1 - β - ρ - α * (1 - β) / (1 - γ) := by linarith
  have hbr_pos : 0 < 1 - β - ρ := by
    have : 0 ≤ α * (1 - β) / (1 - γ) :=
      div_nonneg (mul_nonneg hα0 (by linarith)) (le_of_lt h1γ)
    linarith
  have hpp : posPart (1 - β - ρ) = 1 - β - ρ := max_eq_right (le_of_lt hbr_pos)
  have h1_sub_cont : 1 - (α * (1 - β) + β + ρ + (1 - β - ρ) * γ) =
      (1 - γ) * (1 - β - ρ - α * (1 - β) / (1 - γ)) := by
    field_simp [ne_of_gt h1γ]
    ring
  have hcont_lt1 : α * (1 - β) + β + ρ + posPart (1 - β - ρ) * γ < 1 := by
    rw [hpp]
    nlinarith
  unfold robustBudgetCont
  rw [min_eq_right (le_of_lt hcont_lt1), hpp]
  have hdiff : (α * (1 - β) + β + ρ + (1 - β - ρ) * γ) -
      (β + ρ + α * (1 - β) / (1 - γ)) =
      γ * (1 - β - ρ - α * (1 - β) / (1 - γ)) := by
    field_simp [ne_of_gt h1γ]
    ring
  exact ⟨by nlinarith, hdiff⟩

theorem answerAll_cont_iff {α ρ γ μV : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ0 : 0 ≤ μV) (hμ1 : μV ≤ 1) :
    (∀ (n : ℕ) (P : FinitePMF (Fin n)) (fV fP : Fin n → ℝ),
      P.Valid → IsUnitValued fV → P.expect fV = μV → MismatchSet P ρ γ fP fV →
      P.expect fP ≤ α) ↔
    μV ≤ answerAllContThresh α ρ γ := by
  unfold answerAllContThresh kappa
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    let P : FinitePMF (Fin 2) := ⟨fun i => match i with | ⟨0, _⟩ => ρ | ⟨1, _⟩ => 1 - ρ⟩
    have hP : P.Valid := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> dsimp only [P] <;> linarith
      · rw [Fin.sum_univ_two]; dsimp only [P]; ring
    by_cases hμ_le : μV ≤ 1 - ρ
    · by_cases hρ_eq1 : ρ = 1
      · have hμ_eq0 : μV = 0 := by linarith
        let fV : Fin 2 → ℝ := fun _ => 0
        let fP : Fin 2 → ℝ := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
        have hmis : MismatchSet P ρ γ fP fV := by
          refine ⟨fun i => ?_, fun _ => ⟨le_rfl, by norm_num⟩, {⟨0, by decide⟩}, ?_, ?_⟩
          · fin_cases i <;> dsimp only [fP] <;> constructor <;> norm_num
          · unfold FinitePMF.setProb; simp [P]
          · intro i hi
            have hne : i ≠ ⟨0, by decide⟩ := by simpa using hi
            fin_cases i
            · exact absurd rfl hne
            · dsimp only [fP, fV]; simpa using hγ0
        have hEfV : P.expect fV = μV := by unfold FinitePMF.expect; simp [fV, hμ_eq0]
        have hEfP : P.expect fP = 1 := by
          unfold FinitePMF.expect; rw [Fin.sum_univ_two]; dsimp only [P, fP]; linarith
        have := hall 2 P fV fP hP (fun _ => ⟨le_rfl, by norm_num⟩) hEfV hmis
        linarith
      · have h1ρ : 0 < 1 - ρ := by
          have : ρ < 1 := lt_of_le_of_ne hρ1 hρ_eq1
          linarith
        set v1 : ℝ := μV / (1 - ρ)
        have hv1_0 : 0 ≤ v1 := div_nonneg hμ0 (le_of_lt h1ρ)
        have hv1_1 : v1 ≤ 1 := by rwa [div_le_one h1ρ]
        let fV : Fin 2 → ℝ := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => v1
        let fP : Fin 2 → ℝ := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => min 1 (v1 + γ)
        have hfV_u : IsUnitValued fV := fun i => by
          fin_cases i <;> dsimp only [fV]
          · exact ⟨le_rfl, by norm_num⟩
          · exact ⟨hv1_0, hv1_1⟩
        have hEfV : P.expect fV = μV := by
          unfold FinitePMF.expect; rw [Fin.sum_univ_two]; dsimp only [P, fV, v1]
          field_simp [ne_of_gt h1ρ]
          ring
        have hmis : MismatchSet P ρ γ fP fV := by
          refine ⟨fun i => ?_, hfV_u, {⟨0, by decide⟩}, ?_, ?_⟩
          · fin_cases i <;> dsimp only [fP]
            · exact ⟨by norm_num, le_rfl⟩
            · exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
          · unfold FinitePMF.setProb; simp [P]
          · intro i hi
            have hne : i ≠ ⟨0, by decide⟩ := by simpa using hi
            fin_cases i
            · exact absurd rfl hne
            · dsimp only [fP, fV]
              rw [abs_le]
              constructor
              · have : v1 ≤ min 1 (v1 + γ) := le_min hv1_1 (by linarith)
                linarith
              · have : min 1 (v1 + γ) ≤ v1 + γ := min_le_right _ _
                linarith
        have hEfP : P.expect fP = min 1 (μV + (ρ + (1 - ρ) * γ)) := by
          unfold FinitePMF.expect; rw [Fin.sum_univ_two]; dsimp only [P, fP]
          rw [mul_one, mul_min_of_nonneg _ _ (le_of_lt h1ρ), mul_one, add_min]
          have hmul : (1 - ρ) * (v1 + γ) = μV + (1 - ρ) * γ := by
            dsimp only [v1]; field_simp [ne_of_gt h1ρ]
          rw [hmul]
          congr 1 <;> ring
        have := hall 2 P fV fP hP hfV_u hEfV hmis
        rw [hEfP] at this
        have : α < min 1 (μV + (ρ + (1 - ρ) * γ)) := lt_min hα1 (by linarith)
        linarith
    · push Not at hμ_le
      have hρ_pos : 0 < ρ := by linarith
      set v0 : ℝ := (μV - (1 - ρ)) / ρ
      have hv0_0 : 0 ≤ v0 := div_nonneg (by linarith) (le_of_lt hρ_pos)
      have hv0_1 : v0 ≤ 1 := by rw [div_le_one hρ_pos]; linarith
      let fV : Fin 2 → ℝ := fun i => match i with | ⟨0, _⟩ => v0 | ⟨1, _⟩ => 1
      let fP : Fin 2 → ℝ := fun _ => 1
      have hfV_u : IsUnitValued fV := fun i => by
        fin_cases i <;> dsimp only [fV]
        · exact ⟨hv0_0, hv0_1⟩
        · exact ⟨by norm_num, le_rfl⟩
      have hEfV : P.expect fV = μV := by
        unfold FinitePMF.expect; rw [Fin.sum_univ_two]; dsimp only [P, fV, v0]
        field_simp [ne_of_gt hρ_pos]
        ring
      have hmis : MismatchSet P ρ γ fP fV := by
        refine ⟨fun _ => ⟨by norm_num, le_rfl⟩, hfV_u, {⟨0, by decide⟩}, ?_, ?_⟩
        · unfold FinitePMF.setProb; simp [P]
        · intro i hi
          have hne : i ≠ ⟨0, by decide⟩ := by simpa using hi
          fin_cases i
          · exact absurd rfl hne
          · dsimp only [fP, fV]; simpa using hγ0
      have hEfP : P.expect fP = 1 := by
        unfold FinitePMF.expect; rw [Fin.sum_univ_two]; dsimp only [P, fP]; ring
      have := hall 2 P fV fP hP hfV_u hEfV hmis
      linarith
  · intro hμ_le n P fV fP hP hfV hEfV hmis
    classical
    rcases hmis with ⟨hfP, _, B, hBρ, hBoff⟩
    have hpt : ∀ x : Fin n, fP x ≤ fV x + (if x ∈ B then (1 : ℝ) else γ) := fun x => by
      by_cases hx : x ∈ B
      · simp only [hx, ite_true]
        linarith [(hfP x).2, (hfV x).1]
      · simp only [hx, ite_false]
        have := (abs_le.mp (hBoff x hx)).2
        linarith
    have hE_ind : P.expect (fun x => if x ∈ B then (1 : ℝ) else γ) =
        γ + P.setProb B * (1 - γ) := by
      unfold FinitePMF.expect FinitePMF.setProb
      have hsplit : ∑ x : Fin n, P.prob x * (if x ∈ B then (1 : ℝ) else γ) =
          ∑ x : Fin n, (P.prob x * γ + if x ∈ B then P.prob x * (1 - γ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ B
        · simp [hx]; ring
        · simp [hx]
      rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hP.2, one_mul]
      congr 1
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 2
      ext x
      simp
    have hle := expect_mono P hP hpt
    have hsum : P.expect (fun x => fV x + (if x ∈ B then (1 : ℝ) else γ)) =
        P.expect fV + P.expect (fun x => if x ∈ B then (1 : ℝ) else γ) := by
      unfold FinitePMF.expect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum, hEfV, hE_ind] at hle
    nlinarith

theorem answerAll_bin_iff {α ρ γ μV : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hμ0 : 0 ≤ μV) (hμ1 : μV ≤ 1) :
    (∀ (n : ℕ) (P : FinitePMF (Fin n)) (fV fP : Fin n → ℝ),
      P.Valid → IsBinaryValued fV → P.expect fV = μV → MismatchSet P ρ γ fP fV →
      P.expect fP ≤ α) ↔
    μV ≤ answerAllBinThresh α ρ γ := by
  have h1γ : 0 < 1 - γ := by linarith
  unfold answerAllBinThresh kappa
  rw [le_div_iff₀ h1γ]
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    set p0 : ℝ := min ρ (1 - μV)
    set p1 : ℝ := ρ - p0
    set p2 : ℝ := μV - p1
    set p3 : ℝ := (1 - μV) - p0
    have hp0 : 0 ≤ p0 := le_min hρ0 (by linarith)
    have hp1 : 0 ≤ p1 := by dsimp only [p1]; linarith [min_le_left ρ (1 - μV)]
    have hp3 : 0 ≤ p3 := by dsimp only [p3]; linarith [min_le_right ρ (1 - μV)]
    have hp2 : 0 ≤ p2 := by
      dsimp only [p2, p1, p0]
      by_cases h : ρ ≤ 1 - μV
      · rw [min_eq_left h]; linarith
      · push Not at h; rw [min_eq_right (le_of_lt h)]; linarith
    let P : FinitePMF (Fin 4) := ⟨fun i => match i with
      | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2 | ⟨3, _⟩ => p3⟩
    let fV : Fin 4 → ℝ := fun i => match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
    let fP : Fin 4 → ℝ := fun i => match i with
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => γ
    have hP : P.Valid := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> dsimp only [P] <;> assumption
      · rw [Fin.sum_univ_four]; dsimp only [P, p1, p2, p3]; ring
    have hfV_bin : IsBinaryValued fV := fun i => by fin_cases i <;> dsimp only [fV] <;> simp
    have hEfV : P.expect fV = μV := by
      unfold FinitePMF.expect; rw [Fin.sum_univ_four]; dsimp only [P, fV, p2]; ring
    have hmis : MismatchSet P ρ γ fP fV := by
      refine ⟨fun i => ?_, isBinaryValued_imp_unit hfV_bin,
        {⟨0, by decide⟩, ⟨1, by decide⟩}, ?_, ?_⟩
      · fin_cases i <;> dsimp only [fP] <;> constructor <;> linarith
      · unfold FinitePMF.setProb
        rw [Finset.sum_pair (by decide)]
        dsimp only [P, p1]; linarith
      · intro i hi
        fin_cases i
        · exfalso; exact hi (by simp)
        · exfalso; exact hi (by simp)
        · dsimp only [fP, fV]; simpa using hγ0
        · dsimp only [fP, fV]; simp [abs_of_nonneg hγ0]
    have hle := hall 4 P fV fP hP hfV_bin hEfV hmis
    have hEfP : P.expect fP = p0 + p1 + p2 + p3 * γ := by
      unfold FinitePMF.expect; rw [Fin.sum_univ_four]; dsimp only [P, fP]; ring
    rw [hEfP] at hle
    by_cases h : ρ ≤ 1 - μV
    · have hp0_eq : p0 = ρ := min_eq_left h
      have : p0 + p1 + p2 + p3 * γ = μV * (1 - γ) + (ρ + (1 - ρ) * γ) := by
        dsimp only [p1, p2, p3]; rw [hp0_eq]; ring
      linarith
    · push Not at h
      have hp0_eq : p0 = 1 - μV := min_eq_right (le_of_lt h)
      have : p0 + p1 + p2 + p3 * γ = 1 := by
        dsimp only [p1, p2, p3]; rw [hp0_eq]; ring
      linarith
  · intro hμ_le n P fV fP hP hfV hEfV hmis
    classical
    rcases hmis with ⟨hfP, _, B, hBρ, hBoff⟩
    have hpt : ∀ x : Fin n, fP x ≤ (1 - γ) * fV x + (if x ∈ B then (1 : ℝ) else γ) := fun x => by
      by_cases hx : x ∈ B
      · simp only [hx, ite_true]
        have hv0 := (isBinaryValued_imp_unit hfV x).1
        have := (hfP x).2
        nlinarith
      · simp only [hx, ite_false]
        have habs := (abs_le.mp (hBoff x hx)).2
        have h1 := (hfP x).2
        rcases hfV x with hv | hv <;> rw [hv] at habs ⊢ <;> linarith
    have hE_ind : P.expect (fun x => if x ∈ B then (1 : ℝ) else γ) =
        γ + P.setProb B * (1 - γ) := by
      unfold FinitePMF.expect FinitePMF.setProb
      have hsplit : ∑ x : Fin n, P.prob x * (if x ∈ B then (1 : ℝ) else γ) =
          ∑ x : Fin n, (P.prob x * γ + if x ∈ B then P.prob x * (1 - γ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ B
        · simp [hx]; ring
        · simp [hx]
      rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hP.2, one_mul]
      congr 1
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 2
      ext x
      simp
    have hle := expect_mono P hP hpt
    have hsum : P.expect (fun x => (1 - γ) * fV x + (if x ∈ B then (1 : ℝ) else γ)) =
        (1 - γ) * P.expect fV + P.expect (fun x => if x ∈ B then (1 : ℝ) else γ) := by
      unfold FinitePMF.expect
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum, hEfV, hE_ind] at hle
    nlinarith

theorem mainTheorem2a_proved :
    ∀ α β ρ γ μV : ℝ,
      0 ≤ α → α < 1 → 0 ≤ β → β < 1 → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ 1 → 0 ≤ μV → μV ≤ 1 →
      ((∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
          P.Valid ∧ IsUnitValued fV ∧ P.expect fV = μV ∧ SetFeasible P fV α β ρ γ) ↔
        μV ≤ robustBudgetCont α β ρ γ) ∧
      ((∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
          P.Valid ∧ IsUnitValued fV ∧ P.expect fV = μV ∧ FracFeasible P fV α β ρ γ) ↔
        μV ≤ robustBudgetCont α β ρ γ) ∧
      ((∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
          P.Valid ∧ IsUnitValued fV ∧ P.expect fV = μV ∧ CoupledFeasible P fV α β ρ γ) ↔
        μV ≤ robustBudgetCont α β ρ γ) ∧
      (γ < 1 →
        ((∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
            P.Valid ∧ IsBinaryValued fV ∧ P.expect fV = μV ∧ SetFeasible P fV α β ρ γ) ↔
          μV ≤ robustBudgetBin α β ρ γ) ∧
        ((∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
            P.Valid ∧ IsBinaryValued fV ∧ P.expect fV = μV ∧ FracFeasible P fV α β ρ γ) ↔
          μV ≤ robustBudgetBin α β ρ γ) ∧
        ((∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
            P.Valid ∧ IsBinaryValued fV ∧ P.expect fV = μV ∧ CoupledFeasible P fV α β ρ γ) ↔
          μV ≤ robustBudgetBin α β ρ γ)) ∧
      (0 < β → 0 < γ → β + ρ < 1 → robustBudgetCont α β ρ γ < 1 →
        robustBudgetNaive α β ρ γ - robustBudgetCont α β ρ γ = β * γ) ∧
      (0 < γ → γ < 1 → robustBudgetBin α β ρ γ < 1 →
        robustBudgetBin α β ρ γ < robustBudgetCont α β ρ γ ∧
        robustBudgetCont α β ρ γ - robustBudgetBin α β ρ γ =
          γ * (1 - β - ρ - α * (1 - β) / (1 - γ))) ∧
      ((∀ (n : ℕ) (P : FinitePMF (Fin n)) (fV fP : Fin n → ℝ),
          P.Valid → IsUnitValued fV → P.expect fV = μV → MismatchSet P ρ γ fP fV → P.expect fP ≤ α) ↔
        μV ≤ answerAllContThresh α ρ γ) ∧
      (γ < 1 →
        ((∀ (n : ℕ) (P : FinitePMF (Fin n)) (fV fP : Fin n → ℝ),
            P.Valid → IsBinaryValued fV → P.expect fV = μV → MismatchSet P ρ γ fP fV → P.expect fP ≤ α) ↔
          μV ≤ answerAllBinThresh α ρ γ)) := by
  intro α β ρ γ μV hα0 hα1 hβ0 hβ1 hρ0 hρ1 hγ0 hγ1 hμ0 hμ1
  have hcont_c :
      (∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
        P.Valid ∧ IsUnitValued fV ∧ P.expect fV = μV ∧ CoupledFeasible P fV α β ρ γ) →
      μV ≤ robustBudgetCont α β ρ γ := by
    rintro ⟨n, P, fV, hP, hfV, rfl, hcf⟩
    exact coupledFeasible_expect_le_cont P fV hP hfV hα0 hβ0 hβ1 hρ0 hρ1 hγ0 hγ1 hcf
  have hcont_s :
      μV ≤ robustBudgetCont α β ρ γ →
      ∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
        P.Valid ∧ IsUnitValued fV ∧ P.expect fV = μV ∧ SetFeasible P fV α β ρ γ :=
    setFeasible_cont_attained hα0 hα1 hβ0 hβ1 hρ0 hρ1 hγ0 hγ1 hμ0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun ⟨n, P, fV, hP, hfV, hE, hs⟩ =>
      hcont_c ⟨n, P, fV, hP, hfV, hE,
        fracFeasible_imp_coupledFeasible P fV α β ρ γ hP
          (setFeasible_imp_fracFeasible P fV α β ρ γ hγ0 hs)⟩, hcont_s⟩
  · exact ⟨fun ⟨n, P, fV, hP, hfV, hE, hf⟩ =>
      hcont_c ⟨n, P, fV, hP, hfV, hE, fracFeasible_imp_coupledFeasible P fV α β ρ γ hP hf⟩,
      fun h => let ⟨n, P, fV, hP, hfV, hE, hs⟩ := hcont_s h
        ⟨n, P, fV, hP, hfV, hE, setFeasible_imp_fracFeasible P fV α β ρ γ hγ0 hs⟩⟩
  · exact ⟨hcont_c, fun h => let ⟨n, P, fV, hP, hfV, hE, hs⟩ := hcont_s h
      ⟨n, P, fV, hP, hfV, hE, fracFeasible_imp_coupledFeasible P fV α β ρ γ hP
        (setFeasible_imp_fracFeasible P fV α β ρ γ hγ0 hs)⟩⟩
  · intro hγlt
    have hbin_c :
        (∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
          P.Valid ∧ IsBinaryValued fV ∧ P.expect fV = μV ∧ CoupledFeasible P fV α β ρ γ) →
        μV ≤ robustBudgetBin α β ρ γ := by
      rintro ⟨n, P, fV, hP, hfV, rfl, hcf⟩
      exact coupledFeasible_expect_le_bin P fV hP hfV hα0 hβ0 hβ1 hρ0 hρ1 hγ0 hγlt hcf
    have hbin_s :
        μV ≤ robustBudgetBin α β ρ γ →
        ∃ (n : ℕ) (P : FinitePMF (Fin n)) (fV : Fin n → ℝ),
          P.Valid ∧ IsBinaryValued fV ∧ P.expect fV = μV ∧ SetFeasible P fV α β ρ γ :=
      setFeasible_bin_attained hα0 hα1 hβ0 hβ1 hρ0 hρ1 hγ0 hγlt hμ0
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun ⟨n, P, fV, hP, hfV, hE, hs⟩ =>
        hbin_c ⟨n, P, fV, hP, hfV, hE,
          fracFeasible_imp_coupledFeasible P fV α β ρ γ hP
            (setFeasible_imp_fracFeasible P fV α β ρ γ hγ0 hs)⟩, hbin_s⟩
    · exact ⟨fun ⟨n, P, fV, hP, hfV, hE, hf⟩ =>
        hbin_c ⟨n, P, fV, hP, hfV, hE, fracFeasible_imp_coupledFeasible P fV α β ρ γ hP hf⟩,
        fun h => let ⟨n, P, fV, hP, hfV, hE, hs⟩ := hbin_s h
          ⟨n, P, fV, hP, hfV, hE, setFeasible_imp_fracFeasible P fV α β ρ γ hγ0 hs⟩⟩
    · exact ⟨hbin_c, fun h => let ⟨n, P, fV, hP, hfV, hE, hs⟩ := hbin_s h
        ⟨n, P, fV, hP, hfV, hE, fracFeasible_imp_coupledFeasible P fV α β ρ γ hP
          (setFeasible_imp_fracFeasible P fV α β ρ γ hγ0 hs)⟩⟩
  · intro hβp hγp hβρ hcont
    exact robustBudgetNaive_sub_cont hβp hγp hβρ hcont
  · intro hγp hγlt hbin
    exact robustBudgetBin_lt_cont hα0 hβ0 hβ1 hγp hγlt hbin
  · exact answerAll_cont_iff hα0 hα1 hρ0 hρ1 hγ0 hγ1 hμ0 hμ1
  · intro hγlt
    exact answerAll_bin_iff hα0 hα1 hρ0 hρ1 hγ0 hγlt hμ0 hμ1

end

end SelectiveEval
