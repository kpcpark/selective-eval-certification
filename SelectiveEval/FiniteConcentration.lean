module

public import SelectiveEval.Statement
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certifiable Black-Box Selective Evaluation
## Module 2: Self-Contained Finite-PMF Concentration & Information Engine

Provides a zero-measure-theory, purely finite-sum concentration and information
toolkit over `FinitePMF`:
1. Product PMFs (`prodPMF`), independence factorization, and exponential Markov.
2. Exact Finite Hoeffding inequality on `[0, 1]` (via `convexOn_exp` + 2nd-derivative
   monotonicity of `log(1 - μ + μ e^t) - t μ - t^2 / 8`).
3. Adaptive martingale conditional-dominance Lower-Chernoff and Upper-Bernstein
   inequalities by induction on rounds `q`.
4. Finite TV distance, data-processing variational inequality, KL divergence,
   KL tensorization `KL(P^⊗s ‖ Q^⊗s) = s · KL(P ‖ Q)`, exact finite Pinsker
   `2 · TV(P, Q)^2 ≤ KL(P ‖ Q)`, and the binary KL chi-squared upper bound.
-/

namespace SelectiveEval

@[expose] public section

open Finset

/-! ### 1. Finite Product PMFs, Independence Factorization & Exponential Markov -/

/-- `s`-fold i.i.d. product `FinitePMF` on `Fin s → X`. -/
noncomputable def prodPMF {X : Type} [Fintype X] (P : FinitePMF X) (s : ℕ) :
    FinitePMF (Fin s → X) :=
  ⟨P.prodProb s⟩

theorem prodProb_nonneg {X : Type} [Fintype X] (P : FinitePMF X) (hP : P.Valid)
    (s : ℕ) (xs : Fin s → X) : 0 ≤ P.prodProb s xs :=
  Finset.prod_nonneg fun i _ => hP.1 (xs i)

theorem prodProb_sum_eq_one {X : Type} [Fintype X] (P : FinitePMF X) (hP : P.Valid) (s : ℕ) :
    ∑ xs : Fin s → X, P.prodProb s xs = 1 := by
  unfold FinitePMF.prodProb
  rw [← Fintype.prod_sum (fun (_ : Fin s) (x : X) => P.prob x)]
  simp [hP.2]

theorem prodPMF_valid {X : Type} [Fintype X] (P : FinitePMF X) (hP : P.Valid) (s : ℕ) :
    (prodPMF P s).Valid :=
  ⟨prodProb_nonneg P hP s, prodProb_sum_eq_one P hP s⟩

theorem prodProb_expect_prod {X : Type} [Fintype X] (P : FinitePMF X) (s : ℕ)
    (g : Fin s → X → ℝ) :
    (∑ xs : Fin s → X, P.prodProb s xs * ∏ i : Fin s, g i (xs i)) =
      ∏ i : Fin s, P.expect (g i) := by
  unfold FinitePMF.prodProb FinitePMF.expect
  have h1 : ∀ xs : Fin s → X,
      (∏ i : Fin s, P.prob (xs i)) * (∏ i : Fin s, g i (xs i)) =
        ∏ i : Fin s, (P.prob (xs i) * g i (xs i)) :=
    fun xs => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun i x => P.prob x * g i x)).symm

theorem finite_markov_exp_le {Y : Type} [Fintype Y] (Q : FinitePMF Y) (hQ : Q.Valid)
    (f : Y → ℝ) {t a : ℝ} (ht : 0 ≤ t) :
    (∑ y : Y, if a ≤ f y then Q.prob y else 0) ≤
      Real.exp (-t * a) * ∑ y : Y, Q.prob y * Real.exp (t * f y) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : a ≤ f y
  · simp only [h, ↓reduceIte]
    have hexp : 1 ≤ Real.exp (-t * a) * Real.exp (t * f y) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc Q.prob y = Q.prob y * 1 := (mul_one _).symm
      _ ≤ Q.prob y * (Real.exp (-t * a) * Real.exp (t * f y)) :=
            mul_le_mul_of_nonneg_left hexp (hQ.1 y)
      _ = Real.exp (-t * a) * (Q.prob y * Real.exp (t * f y)) := by ring
  · simp only [h, ↓reduceIte]
    positivity [hQ.1 y, Real.exp_pos (-t * a), Real.exp_pos (t * f y)]

theorem finite_markov_exp_lt {Y : Type} [Fintype Y] (Q : FinitePMF Y) (hQ : Q.Valid)
    (f : Y → ℝ) {t a : ℝ} (ht : 0 ≤ t) :
    (∑ y : Y, if a < f y then Q.prob y else 0) ≤
      Real.exp (-t * a) * ∑ y : Y, Q.prob y * Real.exp (t * f y) := by
  calc (∑ y : Y, if a < f y then Q.prob y else 0)
      ≤ ∑ y : Y, if a ≤ f y then Q.prob y else 0 := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases h1 : a < f y
          · simp [h1, le_of_lt h1]
          · by_cases h2 : a ≤ f y <;> simp [h1, h2, hQ.1 y]
    _ ≤ Real.exp (-t * a) * ∑ y : Y, Q.prob y * Real.exp (t * f y) :=
          finite_markov_exp_le Q hQ f ht

/-! ### 2. Exact Finite Hoeffding Inequality on `[0, 1]` -/

/-- Scalar Hoeffding MGF bound: `1 - μ + μ * exp t ≤ exp (t * μ + t ^ 2 / 8)` for `μ ∈ [0, 1]`. -/
theorem hoeffding_scalar_mgf {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (t : ℝ) :
    1 - μ + μ * Real.exp t ≤ Real.exp (t * μ + t ^ 2 / 8) := by
  by_cases h0 : μ = 0
  · subst h0
    simp only [sub_zero, zero_mul, add_zero, mul_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : μ = 1
  · subst h1
    simp only [sub_self, zero_add, one_mul, mul_one]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm h0)
  have h1μ_pos : 0 < 1 - μ := sub_pos.2 (lt_of_le_of_ne hμ1 h1)
  have hden_pos : ∀ s : ℝ, 0 < 1 - μ + μ * Real.exp s := fun s => by
    have := Real.exp_pos s
    nlinarith
  set φ : ℝ → ℝ := fun s => Real.log (1 - μ + μ * Real.exp s) - s * μ - s ^ 2 / 8
  set ψ : ℝ → ℝ := fun s => (μ * Real.exp s) / (1 - μ + μ * Real.exp s) - μ - s / 4
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (ψ s) s := by
    intro s
    have hd1 : HasDerivAt (fun x => 1 - μ + μ * Real.exp x) (μ * Real.exp s) s := by
      have h := (Real.hasDerivAt_exp s).const_mul μ
      simpa using h.const_add (1 - μ)
    have hdlog : HasDerivAt (fun x => Real.log (1 - μ + μ * Real.exp x))
        ((μ * Real.exp s) / (1 - μ + μ * Real.exp s)) s :=
      hd1.log (ne_of_gt (hden_pos s))
    have hdlin : HasDerivAt (fun x => x * μ) μ s := by
      simpa using (hasDerivAt_id s).mul_const μ
    have hdsq : HasDerivAt (fun x => x ^ 2 / 8) (s / 4) s := by
      have h := (hasDerivAt_pow 2 s).div_const (8 : ℝ)
      convert h using 1
      ring
    exact (hdlog.sub hdlin).sub hdsq
  have hψ_deriv : ∀ s : ℝ,
      HasDerivAt ψ
        (((1 - μ) * (μ * Real.exp s)) / (1 - μ + μ * Real.exp s) ^ 2 - 1 / 4) s := by
    intro s
    have hnum : HasDerivAt (fun x => μ * Real.exp x) (μ * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul μ
    have hden : HasDerivAt (fun x => 1 - μ + μ * Real.exp x) (μ * Real.exp s) s := by
      simpa using hnum.const_add (1 - μ)
    have hq := hnum.div hden (ne_of_gt (hden_pos s))
    have hq' : HasDerivAt (fun x => (μ * Real.exp x) / (1 - μ + μ * Real.exp x))
        (((1 - μ) * (μ * Real.exp s)) / (1 - μ + μ * Real.exp s) ^ 2) s := by
      convert hq using 1
      field_simp [ne_of_gt (hden_pos s)]
      ring
    have hlin : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) s := by
      simpa using (hasDerivAt_id s).div_const (4 : ℝ)
    exact (hq'.sub_const μ).sub hlin
  have hψ_anti : Antitone ψ := by
    apply antitone_of_deriv_nonpos (fun s => (hψ_deriv s).differentiableAt)
    intro s
    rw [(hψ_deriv s).deriv]
    have hd := hden_pos s
    have hsq : 0 ≤ ((1 - μ) - μ * Real.exp s) ^ 2 := sq_nonneg _
    rw [sub_nonpos, div_le_div_iff₀ (sq_pos_of_pos hd) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, Real.exp_zero, mul_one, sub_add_cancel, div_one, sub_self, zero_div]
  have hφ0 : φ 0 = 0 := by
    simp only [φ, Real.exp_zero, mul_one, sub_add_cancel, Real.log_one, zero_mul, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.2 fun s => (hφ_deriv s).differentiableAt.continuousAt
  have hφ_le : φ t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have hanti : AntitoneOn φ (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hφ_cont.continuousOn
        · exact fun s _ => (hφ_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [(hφ_deriv s).deriv]
          have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
          simpa [hψ0] using hψ_anti hs0
      simpa [hφ0] using hanti (Set.mem_Ici.2 (le_refl 0)) ht ht
    · have hmono : MonotoneOn φ (Set.Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0) hφ_cont.continuousOn
        · exact fun s _ => (hφ_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [(hφ_deriv s).deriv]
          have hs0 : s ≤ 0 := le_of_lt (by simpa [interior_Iic] using hs)
          simpa [hψ0] using hψ_anti hs0
      simpa [hφ0] using hmono ht (Set.mem_Iic.2 (le_refl 0)) ht
  have hlog_le : Real.log (1 - μ + μ * Real.exp t) ≤ t * μ + t ^ 2 / 8 := by
    have : Real.log (1 - μ + μ * Real.exp t) - t * μ - t ^ 2 / 8 ≤ 0 := hφ_le
    linarith
  calc 1 - μ + μ * Real.exp t = Real.exp (Real.log (1 - μ + μ * Real.exp t)) :=
        (Real.exp_log (hden_pos t)).symm
    _ ≤ Real.exp (t * μ + t ^ 2 / 8) := Real.exp_le_exp.2 hlog_le

/-- Pointwise convexity bound `exp (t * x) ≤ (1 - x) + x * exp t` for `x ∈ [0, 1]`. -/
theorem exp_mul_le_linear {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    Real.exp (t * x) ≤ 1 - x + x * Real.exp t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.2 hx1) hx0 (by ring : (1 - x) + x = 1)
  simpa [smul_eq_mul, mul_comm, Real.exp_zero] using hconv

/-- Single-variable Hoeffding MGF lemma for `f : X → [0, 1]`. -/
theorem hoeffding_mgf_unit {X : Type} [Fintype X] (P : FinitePMF X) (hP : P.Valid)
    {f : X → ℝ} (hf : IsUnitValued f) (t : ℝ) :
    P.expect (fun x => Real.exp (t * (f x - P.expect f))) ≤ Real.exp (t ^ 2 / 8) := by
  set μ := P.expect f
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x) (hf x).1
  have hμ1 : μ ≤ 1 := by
    calc μ = ∑ x : X, P.prob x * f x := rfl
      _ ≤ ∑ x : X, P.prob x * 1 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x).2 (hP.1 x)
      _ = 1 := by simp [hP.2]
  have h1 : P.expect (fun x => Real.exp (t * f x)) ≤ 1 - μ + μ * Real.exp t := by
    calc P.expect (fun x => Real.exp (t * f x))
        ≤ ∑ x : X, P.prob x * (1 - f x + f x * Real.exp t) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (exp_mul_le_linear (hf x).1 (hf x).2 t) (hP.1 x)
      _ = (∑ x : X, P.prob x) - (∑ x : X, P.prob x * f x) +
            (∑ x : X, P.prob x * f x) * Real.exp t := by
            have hrew : ∀ x : X, P.prob x * (1 - f x + f x * Real.exp t) =
                P.prob x - P.prob x * f x + (P.prob x * f x) * Real.exp t := fun x => by ring
            simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 1 - μ + μ * Real.exp t := by rw [hP.2]; rfl
  have hfactor : P.expect (fun x => Real.exp (t * (f x - μ))) =
      Real.exp (-(t * μ)) * P.expect (fun x => Real.exp (t * f x)) := by
    unfold FinitePMF.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    have : t * (f x - μ) = -(t * μ) + t * f x := by ring
    rw [this, Real.exp_add]
    ring
  rw [hfactor]
  calc Real.exp (-(t * μ)) * P.expect (fun x => Real.exp (t * f x))
      ≤ Real.exp (-(t * μ)) * (1 - μ + μ * Real.exp t) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    _ ≤ Real.exp (-(t * μ)) * Real.exp (t * μ + t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (hoeffding_scalar_mgf hμ0 hμ1 t) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (t ^ 2 / 8) := by
          rw [← Real.exp_add]; congr 1; ring

/-- One-sided upper finite Hoeffding inequality on `[0, 1]`. -/
theorem finite_hoeffding_upper {X : Type} [Fintype X] (P : FinitePMF X) (hP : P.Valid)
    {f : X → ℝ} (hf : IsUnitValued f) {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    (∑ xs : Fin m → X,
        if P.expect f + a < (∑ i : Fin m, f (xs i)) / (m : ℝ) then P.prodProb m xs else 0) ≤
      Real.exp (-2 * (m : ℝ) * a ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set t : ℝ := 4 * a
  have ht : 0 ≤ t := by positivity
  have hcond : ∀ xs : Fin m → X,
      (P.expect f + a < (∑ i : Fin m, f (xs i)) / (m : ℝ)) ↔
      (m : ℝ) * a < ∑ i : Fin m, (f (xs i) - P.expect f) := by
    intro xs
    rw [lt_div_iff₀ hm_pos, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  have hrew : (∑ xs : Fin m → X,
      if P.expect f + a < (∑ i : Fin m, f (xs i)) / (m : ℝ) then P.prodProb m xs else 0) =
      ∑ xs : Fin m → X,
        if (m : ℝ) * a < ∑ i : Fin m, (f (xs i) - P.expect f) then P.prodProb m xs else 0 := by
    refine Finset.sum_congr rfl fun xs _ => ?_
    simp only [hcond xs]
  rw [hrew]
  have hmk := finite_markov_exp_lt (prodPMF P m) (prodPMF_valid P hP m)
    (fun xs => ∑ i : Fin m, (f (xs i) - P.expect f)) (a := (m : ℝ) * a) ht
  have hmgf :
      (∑ xs : Fin m → X, P.prodProb m xs * Real.exp (t * ∑ i : Fin m, (f (xs i) - P.expect f))) ≤
        Real.exp ((m : ℝ) * (t ^ 2 / 8)) := by
    have hprod_eq : ∀ xs : Fin m → X,
        Real.exp (t * ∑ i : Fin m, (f (xs i) - P.expect f)) =
          ∏ i : Fin m, Real.exp (t * (f (xs i) - P.expect f)) := by
      intro xs
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod_eq]
    rw [prodProb_expect_prod P m (fun _ x => Real.exp (t * (f x - P.expect f)))]
    calc ∏ _i : Fin m, P.expect (fun x => Real.exp (t * (f x - P.expect f)))
        ≤ ∏ _i : Fin m, Real.exp (t ^ 2 / 8) := by
            refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simp) ?_
            intro a s ha ihs
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have h1 : 0 ≤ P.expect (fun x => Real.exp (t * (f x - P.expect f))) :=
              Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x) (le_of_lt (Real.exp_pos _))
            have h2 : P.expect (fun x => Real.exp (t * (f x - P.expect f))) ≤ Real.exp (t ^ 2 / 8) :=
              hoeffding_mgf_unit P hP hf t
            have h3 : 0 ≤ ∏ _i ∈ s, P.expect (fun x => Real.exp (t * (f x - P.expect f))) :=
              Finset.prod_nonneg fun _ _ => h1
            exact mul_le_mul h2 ihs h3 (le_of_lt (Real.exp_pos _))
      _ = (Real.exp (t ^ 2 / 8)) ^ m := by simp
      _ = Real.exp ((m : ℝ) * (t ^ 2 / 8)) := by rw [← Real.exp_nat_mul]
  calc (∑ xs : Fin m → X,
          if (m : ℝ) * a < ∑ i : Fin m, (f (xs i) - P.expect f) then P.prodProb m xs else 0)
      ≤ Real.exp (-t * ((m : ℝ) * a)) *
          ∑ xs : Fin m → X, P.prodProb m xs * Real.exp (t * ∑ i : Fin m, (f (xs i) - P.expect f)) := hmk
    _ ≤ Real.exp (-t * ((m : ℝ) * a)) * Real.exp ((m : ℝ) * (t ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-2 * (m : ℝ) * a ^ 2) := by
          rw [← Real.exp_add]; congr 1; dsimp only [t]; ring

/-- One-sided lower finite Hoeffding inequality on `[0, 1]` (via `x ↦ 1 - f x`). -/
theorem finite_hoeffding_lower {X : Type} [Fintype X] (P : FinitePMF X) (hP : P.Valid)
    {f : X → ℝ} (hf : IsUnitValued f) {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    (∑ xs : Fin m → X,
        if (∑ i : Fin m, f (xs i)) / (m : ℝ) < P.expect f - a then P.prodProb m xs else 0) ≤
      Real.exp (-2 * (m : ℝ) * a ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set g : X → ℝ := fun x => 1 - f x
  have hg : IsUnitValued g := fun x => ⟨by linarith [(hf x).2], by linarith [(hf x).1]⟩
  have hEg : P.expect g = 1 - P.expect f := by
    unfold FinitePMF.expect
    have : ∀ x, P.prob x * (1 - f x) = P.prob x - P.prob x * f x := fun x => by ring
    simp_rw [g, this, Finset.sum_sub_distrib, hP.2]
  have hcond : ∀ xs : Fin m → X,
      ((∑ i : Fin m, f (xs i)) / (m : ℝ) < P.expect f - a) ↔
      (P.expect g + a < (∑ i : Fin m, g (xs i)) / (m : ℝ)) := by
    intro xs
    have hsum_g : (∑ i : Fin m, g (xs i)) / (m : ℝ) = 1 - (∑ i : Fin m, f (xs i)) / (m : ℝ) := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sub_div, div_self (ne_of_gt hm_pos)]
    rw [hEg, hsum_g]
    constructor <;> intro h <;> linarith
  have hrew : (∑ xs : Fin m → X,
      if (∑ i : Fin m, f (xs i)) / (m : ℝ) < P.expect f - a then P.prodProb m xs else 0) =
      ∑ xs : Fin m → X,
        if P.expect g + a < (∑ i : Fin m, g (xs i)) / (m : ℝ) then P.prodProb m xs else 0 := by
    refine Finset.sum_congr rfl fun xs _ => ?_
    simp only [hcond xs]
  rw [hrew]
  exact finite_hoeffding_upper P hP hg hm ha

/-- Two-sided finite Hoeffding inequality on `[0, 1]`. -/
theorem finite_hoeffding_two_sided {X : Type} [Fintype X] (P : FinitePMF X) (hP : P.Valid)
    {f : X → ℝ} (hf : IsUnitValued f) {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    (∑ xs : Fin m → X,
        if a < |(∑ i : Fin m, f (xs i)) / (m : ℝ) - P.expect f| then P.prodProb m xs else 0) ≤
      2 * Real.exp (-2 * (m : ℝ) * a ^ 2) := by
  have hsplit : (∑ xs : Fin m → X,
      if a < |(∑ i : Fin m, f (xs i)) / (m : ℝ) - P.expect f| then P.prodProb m xs else 0) ≤
      (∑ xs : Fin m → X,
        if P.expect f + a < (∑ i : Fin m, f (xs i)) / (m : ℝ) then P.prodProb m xs else 0) +
      (∑ xs : Fin m → X,
        if (∑ i : Fin m, f (xs i)) / (m : ℝ) < P.expect f - a then P.prodProb m xs else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun xs _ => ?_
    have hnn := prodProb_nonneg P hP m xs
    by_cases habs : a < |(∑ i : Fin m, f (xs i)) / (m : ℝ) - P.expect f|
    · rw [lt_abs] at habs
      rcases habs with hhi | hlo
      · have h1 : P.expect f + a < (∑ i : Fin m, f (xs i)) / (m : ℝ) := by linarith
        by_cases h2 : (∑ i : Fin m, f (xs i)) / (m : ℝ) < P.expect f - a <;>
          simp [h1, h2, lt_abs.2 (Or.inl hhi), hnn]
      · have h2 : (∑ i : Fin m, f (xs i)) / (m : ℝ) < P.expect f - a := by linarith
        by_cases h1 : P.expect f + a < (∑ i : Fin m, f (xs i)) / (m : ℝ) <;>
          simp [h1, h2, lt_abs.2 (Or.inr hlo), hnn]
    · simp only [habs, ↓reduceIte]
      split_ifs <;> linarith
  have hu := finite_hoeffding_upper P hP hf hm ha
  have hl := finite_hoeffding_lower P hP hf hm ha
  linarith

/-! ### 3. Adaptive Martingale Lower-Chernoff & Upper-Bernstein Bounds -/

/-- Elementary lower-Chernoff bound: `exp (-t) ≤ 1 - t + t ^ 2 / 2` for all `t ≥ 0`. -/
theorem exp_neg_le_one_sub_add_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  set g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun y : ℝ => 1 - y) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert h using 1; ring
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hfun : (Real.exp ∘ Neg.neg) = (fun y : ℝ => Real.exp (-y)) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    convert (h1.add h2).sub h3 using 1; ring
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.2 fun x => (hg_deriv x).differentiableAt.continuousAt
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont.continuousOn
    · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hg_deriv x).deriv]
      have := Real.add_one_le_exp (-x)
      linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : 0 ≤ g t := by
    simpa [hg0] using hg_mono (Set.mem_Ici.2 (le_refl 0)) ht ht
  dsimp only [g] at hgt
  linarith

/-- Elementary Bernstein MGF bound: `exp t - 1 - t ≤ t ^ 2 / (2 * (1 - t / 3))` for `0 ≤ t < 3`. -/
theorem bernstein_exp_bound {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t < 3) :
    Real.exp t - 1 - t ≤ t ^ 2 / (2 * (1 - t / 3)) := by
  set h0 : ℝ → ℝ := fun x => x ^ 2 / 2 - (1 - x / 3) * (Real.exp x - 1 - x)
  set h1 : ℝ → ℝ := fun x => (x / 3 - 2 / 3) * Real.exp x + 1 / 3 * x + 2 / 3
  set h2 : ℝ → ℝ := fun x => (x / 3 - 1 / 3) * Real.exp x + 1 / 3
  have hd2 : ∀ x : ℝ, HasDerivAt h2 (x / 3 * Real.exp x) x := by
    intro x
    have ha : HasDerivAt (fun y : ℝ => y / 3 - 1 / 3) (1 / 3) x := by
      simpa using ((hasDerivAt_id x).div_const (3 : ℝ)).sub_const (1 / 3 : ℝ)
    have hb : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    convert (ha.mul hb).add_const (1 / 3 : ℝ) using 1; ring
  have hd1 : ∀ x : ℝ, HasDerivAt h1 (h2 x) x := by
    intro x
    have ha : HasDerivAt (fun y : ℝ => y / 3 - 2 / 3) (1 / 3) x := by
      simpa using ((hasDerivAt_id x).div_const (3 : ℝ)).sub_const (2 / 3 : ℝ)
    have hb : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have hc : HasDerivAt (fun y : ℝ => 1 / 3 * y) (1 / 3) x := by
      simpa using (hasDerivAt_id x).const_mul (1 / 3 : ℝ)
    convert ((ha.mul hb).add hc).add_const (2 / 3 : ℝ) using 1; dsimp only [h2]; ring
  have hd0 : ∀ x : ℝ, HasDerivAt h0 (h1 x) x := by
    intro x
    have ha : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert h using 1; ring
    have hb : HasDerivAt (fun y : ℝ => 1 - y / 3) (-(1 / 3)) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const (3 : ℝ))
      have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => id y / 3) = (fun y : ℝ => 1 - y / 3) := rfl
      rw [hfun] at h
      convert h using 1
      ring
    have hc : HasDerivAt (fun y : ℝ => Real.exp y - 1 - y) (Real.exp x - 1) x := by
      have h := ((Real.hasDerivAt_exp x).sub_const (1 : ℝ)).sub (hasDerivAt_id x)
      have hfun : ((fun y : ℝ => Real.exp y - 1) - id) = (fun y : ℝ => Real.exp y - 1 - y) := rfl
      rw [hfun] at h
      exact h
    convert ha.sub (hb.mul hc) using 1; dsimp only [h1]; ring
  have hh2_mono : MonotoneOn h2 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun x => (hd2 x).differentiableAt.continuousAt).continuousOn
      (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd2 x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    positivity [Real.exp_pos x]
  have hh1_mono : MonotoneOn h1 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun x => (hd1 x).differentiableAt.continuousAt).continuousOn
      (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd1 x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    have h2_0 : h2 0 = 0 := by simp [h2]
    have := hh2_mono (Set.mem_Ici.2 (le_refl 0)) hx0 hx0
    linarith
  have hh0_mono : MonotoneOn h0 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun x => (hd0 x).differentiableAt.continuousAt).continuousOn
      (fun x _ => (hd0 x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd0 x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    have h1_0 : h1 0 = 0 := by simp [h1]
    have := hh1_mono (Set.mem_Ici.2 (le_refl 0)) hx0 hx0
    linarith
  have h0_0 : h0 0 = 0 := by simp [h0]
  have h0_t : 0 ≤ h0 t := by
    simpa [h0_0] using hh0_mono (Set.mem_Ici.2 (le_refl 0)) ht0 ht0
  dsimp only [h0] at h0_t
  have hden : 0 < 2 * (1 - t / 3) := by linarith
  rw [le_div_iff₀ hden]
  linarith

/-- Prefix projection `c ↦ (c 0, ..., c (t - 1))` for an adapted martingale process on `Fin q → Ω`. -/
def adaptedPrefix {Ω : Type} {q : ℕ} (c : Fin q → Ω) (t : Fin q) : Fin t.val → Ω :=
  fun i => c ⟨i.val, lt_trans i.isLt t.isLt⟩

/-- Splitting equivalence `(Fin q → Ω) × Ω ≃ (Fin (q + 1) → Ω)` via `Fin.snoc`. -/
def piSnocEquiv (Ω : Type) (q : ℕ) : (Fin q → Ω) × Ω ≃ (Fin (q + 1) → Ω) where
  toFun p := Fin.snoc p.1 p.2
  invFun c := (Fin.init c, c (Fin.last q))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv c := Fin.snoc_init_self c

theorem adaptedPrefix_snoc_castSucc {Ω : Type} {q : ℕ} (pref : Fin q → Ω) (last : Ω)
    (t : Fin q) :
    adaptedPrefix (Fin.snoc pref last) t.castSucc = adaptedPrefix pref t := by
  ext i
  have hlt : i.val < q := lt_trans i.isLt t.isLt
  have hfin : (⟨i.val, lt_trans i.isLt t.castSucc.isLt⟩ : Fin (q + 1)) =
      (⟨i.val, hlt⟩ : Fin q).castSucc := rfl
  simp only [adaptedPrefix, hfin, Fin.snoc_castSucc]

theorem adaptedPrefix_snoc_last {Ω : Type} {q : ℕ} (pref : Fin q → Ω) (last : Ω) :
    adaptedPrefix (Fin.snoc pref last) (Fin.last q) = pref := by
  ext i
  have hfin : (⟨i.val, lt_trans i.isLt (Fin.last q).isLt⟩ : Fin (q + 1)) = i.castSucc := rfl
  simp only [adaptedPrefix, hfin, Fin.snoc_castSucc]

/-- Adaptive martingale lower-tail MGF bound by induction on rounds `q`. -/
theorem martingale_lower_mgf {Ω : Type} [Fintype Ω] (P : FinitePMF Ω) (hP : P.Valid)
    {pStar lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (q : ℕ) (Z : (t : Fin q) → (Fin t.val → Ω) → Ω → Bool),
      (∀ (t : Fin q) (pref : Fin t.val → Ω),
        pStar ≤ ∑ ω : Ω, if Z t pref ω then P.prob ω else 0) →
      (∑ c : Fin q → Ω, P.prodProb q c *
        Real.exp (-lam * ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ))) ≤
      Real.exp (-(q : ℝ) * pStar * (1 - Real.exp (-lam))) := by
  intro q
  induction q with
  | zero =>
    intro Z _
    simp [FinitePMF.prodProb]
  | succ q ih =>
    intro Z hcond
    rw [← Equiv.sum_comp (piSnocEquiv Ω q), Fintype.sum_prod_type]
    have hsplit_term : ∀ (pref : Fin q → Ω) (last : Ω),
        P.prodProb (q + 1) (Fin.snoc pref last) *
          Real.exp (-lam * ((Finset.univ.filter fun t : Fin (q + 1) =>
            Z t (adaptedPrefix (Fin.snoc pref last) t) ((Fin.snoc pref last : Fin (q + 1) → Ω) t)).card : ℝ)) =
        (P.prodProb q pref *
          Real.exp (-lam * ((Finset.univ.filter fun t : Fin q =>
            Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
        (P.prob last *
          Real.exp (-lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))) := by
      intro pref last
      have hprod : P.prodProb (q + 1) (Fin.snoc pref last) = P.prodProb q pref * P.prob last := by
        unfold FinitePMF.prodProb
        rw [Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hcard :
          ((Finset.univ.filter fun t : Fin (q + 1) =>
            Z t (adaptedPrefix (Fin.snoc pref last) t) ((Fin.snoc pref last : Fin (q + 1) → Ω) t)).card : ℝ) =
          ((Finset.univ.filter fun t : Fin q =>
            Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ) +
          (if Z (Fin.last q) pref last then (1 : ℝ) else 0) := by
        rw [← Finset.sum_boole, ← Finset.sum_boole, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [adaptedPrefix_snoc_castSucc, Fin.snoc_castSucc]
        · rw [adaptedPrefix_snoc_last, Fin.snoc_last]
      rw [hprod, hcard, mul_add, Real.exp_add]
      ring
    have houter :
        (∑ p : Fin q → Ω, ∑ last : Ω,
          P.prodProb (q + 1) ((piSnocEquiv Ω q) (p, last)) *
            Real.exp (-lam * ((Finset.univ.filter fun t : Fin (q + 1) =>
              Z t (adaptedPrefix ((piSnocEquiv Ω q) (p, last)) t)
                (((piSnocEquiv Ω q) (p, last)) t)).card : ℝ))) =
        ∑ pref : Fin q → Ω,
          (P.prodProb q pref *
            Real.exp (-lam * ((Finset.univ.filter fun t : Fin q =>
              Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
          (∑ last : Ω, P.prob last *
            Real.exp (-lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))) := by
      refine Finset.sum_congr rfl fun pref _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun last _ => ?_
      exact hsplit_term pref last
    rw [houter]
    have hstep : ∀ pref : Fin q → Ω,
        (∑ last : Ω, P.prob last *
          Real.exp (-lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))) ≤
        Real.exp (-pStar * (1 - Real.exp (-lam))) := by
      intro pref
      have hsum_eq :
          (∑ last : Ω, P.prob last *
            Real.exp (-lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))) =
          1 - (∑ last : Ω, if Z (Fin.last q) pref last then P.prob last else 0) *
            (1 - Real.exp (-lam)) := by
        have hrew : ∀ last : Ω,
            P.prob last * Real.exp (-lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0)) =
            P.prob last - (if Z (Fin.last q) pref last then P.prob last else 0) *
              (1 - Real.exp (-lam)) := by
          intro last
          by_cases h : Z (Fin.last q) pref last = true <;> simp [h]
          ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2]
      rw [hsum_eq]
      have h1e : 0 ≤ 1 - Real.exp (-lam) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
      have hp := hcond (Fin.last q) pref
      have hle1 : 1 - (∑ last : Ω, if Z (Fin.last q) pref last then P.prob last else 0) *
            (1 - Real.exp (-lam)) ≤ 1 - pStar * (1 - Real.exp (-lam)) := by nlinarith
      have hle2 : 1 - pStar * (1 - Real.exp (-lam)) ≤ Real.exp (-pStar * (1 - Real.exp (-lam))) := by
        have := Real.add_one_le_exp (-pStar * (1 - Real.exp (-lam)))
        linarith
      exact le_trans hle1 hle2
    calc (∑ pref : Fin q → Ω,
            (P.prodProb q pref *
              Real.exp (-lam * ((Finset.univ.filter fun t : Fin q =>
                Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
            (∑ last : Ω, P.prob last *
              Real.exp (-lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))))
        ≤ ∑ pref : Fin q → Ω,
            (P.prodProb q pref *
              Real.exp (-lam * ((Finset.univ.filter fun t : Fin q =>
                Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
            Real.exp (-pStar * (1 - Real.exp (-lam))) := by
              refine Finset.sum_le_sum fun pref _ => mul_le_mul_of_nonneg_left (hstep pref) ?_
              exact mul_nonneg (prodProb_nonneg P hP q pref) (le_of_lt (Real.exp_pos _))
      _ = (∑ pref : Fin q → Ω,
            P.prodProb q pref *
              Real.exp (-lam * ((Finset.univ.filter fun t : Fin q =>
                Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
            Real.exp (-pStar * (1 - Real.exp (-lam))) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp (-(q : ℝ) * pStar * (1 - Real.exp (-lam))) *
            Real.exp (-pStar * (1 - Real.exp (-lam))) := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
              exact ih (fun t pref ω => Z t.castSucc pref ω) (fun t pref => hcond t.castSucc pref)
      _ = Real.exp (-((q + 1 : ℕ) : ℝ) * pStar * (1 - Real.exp (-lam))) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Adaptive martingale lower-Chernoff inequality:
if every round rejects with conditional prob `≥ pStar`, then `Pr[∑ Z_t ≤ (pStar - d) q] ≤ exp(-q d^2 / (2 pStar))`. -/
theorem martingale_lower_chernoff {Ω : Type} [Fintype Ω] (P : FinitePMF Ω) (hP : P.Valid)
    {q : ℕ} (Z : (t : Fin q) → (Fin t.val → Ω) → Ω → Bool)
    {pStar d : ℝ} (hp : 0 < pStar) (hd : 0 ≤ d)
    (hcond : ∀ (t : Fin q) (pref : Fin t.val → Ω),
      pStar ≤ ∑ ω : Ω, if Z t pref ω then P.prob ω else 0) :
    (∑ c : Fin q → Ω,
        if ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ) ≤
            (pStar - d) * (q : ℝ)
        then P.prodProb q c else 0) ≤
      Real.exp (-(q : ℝ) * d ^ 2 / (2 * pStar)) := by
  set lam : ℝ := d / pStar
  have hlam : 0 ≤ lam := div_nonneg hd (le_of_lt hp)
  have hrew : ∀ c : Fin q → Ω,
      (((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ) ≤
          (pStar - d) * (q : ℝ)) ↔
      (-((pStar - d) * (q : ℝ)) ≤
        -((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ)) :=
    fun _ => neg_le_neg_iff.symm
  have hsum_eq :
      (∑ c : Fin q → Ω,
        if ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ) ≤
            (pStar - d) * (q : ℝ)
        then P.prodProb q c else 0) =
      ∑ c : Fin q → Ω,
        if -((pStar - d) * (q : ℝ)) ≤
            -((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ)
        then P.prodProb q c else 0 := by
    refine Finset.sum_congr rfl fun c _ => by simp only [hrew c]
  rw [hsum_eq]
  have hmk := finite_markov_exp_le (prodPMF P q) (prodPMF_valid P hP q)
    (fun c => -((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ))
    (a := -((pStar - d) * (q : ℝ))) hlam
  have hmgf := martingale_lower_mgf P hP hlam q Z hcond
  have hexp_eq : ∀ c : Fin q → Ω,
      lam * -((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ) =
      -lam * ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ) :=
    fun _ => by ring
  simp_rw [prodPMF, hexp_eq] at hmk
  calc (∑ c : Fin q → Ω,
          if -((pStar - d) * (q : ℝ)) ≤
              -((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ)
          then P.prodProb q c else 0)
      ≤ Real.exp (-lam * -((pStar - d) * (q : ℝ))) *
          Real.exp (-(q : ℝ) * pStar * (1 - Real.exp (-lam))) :=
        le_trans hmk (mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (lam * (pStar - d) * (q : ℝ) - (q : ℝ) * pStar * (1 - Real.exp (-lam))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(q : ℝ) * d ^ 2 / (2 * pStar)) := by
        apply Real.exp_le_exp.2
        have h1e : lam - lam ^ 2 / 2 ≤ 1 - Real.exp (-lam) := by
          have := exp_neg_le_one_sub_add_half_sq hlam; linarith
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have halg : lam * (pStar - d) * (q : ℝ) - (q : ℝ) * pStar * (lam - lam ^ 2 / 2) =
            -(q : ℝ) * d ^ 2 / (2 * pStar) := by
          dsimp only [lam]
          field_simp [ne_of_gt hp]
          ring
        have hmul : (q : ℝ) * pStar * (lam - lam ^ 2 / 2) ≤ (q : ℝ) * pStar * (1 - Real.exp (-lam)) :=
          mul_le_mul_of_nonneg_left h1e (mul_nonneg hq0 (le_of_lt hp))
        linarith

/-- Adaptive martingale upper-tail MGF bound by induction on rounds `q`. -/
theorem martingale_upper_mgf {Ω : Type} [Fintype Ω] (P : FinitePMF Ω) (hP : P.Valid)
    {p0 lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (q : ℕ) (Z : (t : Fin q) → (Fin t.val → Ω) → Ω → Bool),
      (∀ (t : Fin q) (pref : Fin t.val → Ω),
        (∑ ω : Ω, if Z t pref ω then P.prob ω else 0) ≤ p0) →
      (∑ c : Fin q → Ω, P.prodProb q c *
        Real.exp (lam * ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ))) ≤
      Real.exp ((q : ℝ) * p0 * (Real.exp lam - 1)) := by
  intro q
  induction q with
  | zero =>
    intro Z _
    simp [FinitePMF.prodProb]
  | succ q ih =>
    intro Z hcond
    rw [← Equiv.sum_comp (piSnocEquiv Ω q), Fintype.sum_prod_type]
    have hsplit_term : ∀ (pref : Fin q → Ω) (last : Ω),
        P.prodProb (q + 1) (Fin.snoc pref last) *
          Real.exp (lam * ((Finset.univ.filter fun t : Fin (q + 1) =>
            Z t (adaptedPrefix (Fin.snoc pref last) t) ((Fin.snoc pref last : Fin (q + 1) → Ω) t)).card : ℝ)) =
        (P.prodProb q pref *
          Real.exp (lam * ((Finset.univ.filter fun t : Fin q =>
            Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
        (P.prob last *
          Real.exp (lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))) := by
      intro pref last
      have hprod : P.prodProb (q + 1) (Fin.snoc pref last) = P.prodProb q pref * P.prob last := by
        unfold FinitePMF.prodProb
        rw [Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hcard :
          ((Finset.univ.filter fun t : Fin (q + 1) =>
            Z t (adaptedPrefix (Fin.snoc pref last) t) ((Fin.snoc pref last : Fin (q + 1) → Ω) t)).card : ℝ) =
          ((Finset.univ.filter fun t : Fin q =>
            Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ) +
          (if Z (Fin.last q) pref last then (1 : ℝ) else 0) := by
        rw [← Finset.sum_boole, ← Finset.sum_boole, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [adaptedPrefix_snoc_castSucc, Fin.snoc_castSucc]
        · rw [adaptedPrefix_snoc_last, Fin.snoc_last]
      rw [hprod, hcard, mul_add, Real.exp_add]
      ring
    have houter :
        (∑ p : Fin q → Ω, ∑ last : Ω,
          P.prodProb (q + 1) ((piSnocEquiv Ω q) (p, last)) *
            Real.exp (lam * ((Finset.univ.filter fun t : Fin (q + 1) =>
              Z t (adaptedPrefix ((piSnocEquiv Ω q) (p, last)) t)
                (((piSnocEquiv Ω q) (p, last)) t)).card : ℝ))) =
        ∑ pref : Fin q → Ω,
          (P.prodProb q pref *
            Real.exp (lam * ((Finset.univ.filter fun t : Fin q =>
              Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
          (∑ last : Ω, P.prob last *
            Real.exp (lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))) := by
      refine Finset.sum_congr rfl fun pref _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun last _ => ?_
      exact hsplit_term pref last
    rw [houter]
    have hstep : ∀ pref : Fin q → Ω,
        (∑ last : Ω, P.prob last *
          Real.exp (lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))) ≤
        Real.exp (p0 * (Real.exp lam - 1)) := by
      intro pref
      have hsum_eq :
          (∑ last : Ω, P.prob last *
            Real.exp (lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))) =
          1 + (∑ last : Ω, if Z (Fin.last q) pref last then P.prob last else 0) *
            (Real.exp lam - 1) := by
        have hrew : ∀ last : Ω,
            P.prob last * Real.exp (lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0)) =
            P.prob last + (if Z (Fin.last q) pref last then P.prob last else 0) *
              (Real.exp lam - 1) := by
          intro last
          by_cases h : Z (Fin.last q) pref last = true <;> simp [h]
          ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hP.2]
      rw [hsum_eq]
      have he1 : 0 ≤ Real.exp lam - 1 := sub_nonneg.2 (Real.one_le_exp hlam)
      have hp := hcond (Fin.last q) pref
      have hle1 : 1 + (∑ last : Ω, if Z (Fin.last q) pref last then P.prob last else 0) *
            (Real.exp lam - 1) ≤ 1 + p0 * (Real.exp lam - 1) := by nlinarith
      exact le_trans hle1 (by simpa [add_comm] using Real.add_one_le_exp (p0 * (Real.exp lam - 1)))
    calc (∑ pref : Fin q → Ω,
            (P.prodProb q pref *
              Real.exp (lam * ((Finset.univ.filter fun t : Fin q =>
                Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
            (∑ last : Ω, P.prob last *
              Real.exp (lam * (if Z (Fin.last q) pref last then (1 : ℝ) else 0))))
        ≤ ∑ pref : Fin q → Ω,
            (P.prodProb q pref *
              Real.exp (lam * ((Finset.univ.filter fun t : Fin q =>
                Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
            Real.exp (p0 * (Real.exp lam - 1)) := by
              refine Finset.sum_le_sum fun pref _ => mul_le_mul_of_nonneg_left (hstep pref) ?_
              exact mul_nonneg (prodProb_nonneg P hP q pref) (le_of_lt (Real.exp_pos _))
      _ = (∑ pref : Fin q → Ω,
            P.prodProb q pref *
              Real.exp (lam * ((Finset.univ.filter fun t : Fin q =>
                Z t.castSucc (adaptedPrefix pref t) (pref t)).card : ℝ))) *
            Real.exp (p0 * (Real.exp lam - 1)) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp ((q : ℝ) * p0 * (Real.exp lam - 1)) *
            Real.exp (p0 * (Real.exp lam - 1)) := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
              exact ih (fun t pref ω => Z t.castSucc pref ω) (fun t pref => hcond t.castSucc pref)
      _ = Real.exp (((q + 1 : ℕ) : ℝ) * p0 * (Real.exp lam - 1)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Adaptive martingale upper-Bernstein inequality:
if every round rejects with conditional prob `≤ p0`, then `Pr[∑ Z_t > (p0 + d) q] ≤ exp(-q d^2 / (2 (p0 + d / 3)))`. -/
theorem martingale_upper_bernstein {Ω : Type} [Fintype Ω] (P : FinitePMF Ω) (hP : P.Valid)
    {q : ℕ} (Z : (t : Fin q) → (Fin t.val → Ω) → Ω → Bool)
    {p0 d : ℝ} (hp0 : 0 ≤ p0) (hd : 0 < d)
    (hcond : ∀ (t : Fin q) (pref : Fin t.val → Ω),
      (∑ ω : Ω, if Z t pref ω then P.prob ω else 0) ≤ p0) :
    (∑ c : Fin q → Ω,
        if (p0 + d) * (q : ℝ) <
            ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ)
        then P.prodProb q c else 0) ≤
      Real.exp (-(q : ℝ) * d ^ 2 / (2 * (p0 + d / 3))) := by
  by_cases hp0_zero : p0 = 0
  · subst hp0_zero
    have hzero : ∀ c : Fin q → Ω,
        (if (0 + d) * (q : ℝ) <
            ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ)
          then P.prodProb q c else 0) = 0 := by
      intro c
      by_cases hgt : (0 + d) * (q : ℝ) <
          ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ)
      · simp only [hgt, ↓reduceIte]
        have hpos_card : 0 < (Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card := by
          have : (0 : ℝ) < ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ) :=
            lt_of_le_of_lt (mul_nonneg (by linarith) (Nat.cast_nonneg q)) hgt
          exact_mod_cast this
        rcases Finset.card_pos.1 hpos_card with ⟨t0, ht0⟩
        have hZt0 : Z t0 (adaptedPrefix c t0) (c t0) = true := (Finset.mem_filter.1 ht0).2
        have hprob0 : P.prob (c t0) = 0 := by
          have hle := hcond t0 (adaptedPrefix c t0)
          have hmem : P.prob (c t0) ≤ ∑ ω : Ω, if Z t0 (adaptedPrefix c t0) ω then P.prob ω else 0 := by
            have := Finset.single_le_sum
              (f := fun ω : Ω => if Z t0 (adaptedPrefix c t0) ω then P.prob ω else 0)
              (fun ω _ => by split_ifs <;> [exact hP.1 ω; exact le_refl 0])
              (Finset.mem_univ (c t0))
            simpa [hZt0] using this
          linarith [hP.1 (c t0)]
        unfold FinitePMF.prodProb
        exact Finset.prod_eq_zero (Finset.mem_univ t0) hprob0
      · simp only [hgt, ↓reduceIte]
    simp_rw [hzero, Finset.sum_const_zero]
    exact le_of_lt (Real.exp_pos _)
  · have hp_pos : 0 < p0 := lt_of_le_of_ne hp0 (Ne.symm hp0_zero)
    have hden_pos : 0 < p0 + d / 3 := by linarith
    set lam : ℝ := d / (p0 + d / 3)
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hd) (le_of_lt hden_pos)
    have hlam3 : lam < 3 := by
      dsimp only [lam]
      rw [div_lt_iff₀ hden_pos]
      linarith
    have hmk := finite_markov_exp_lt (prodPMF P q) (prodPMF_valid P hP q)
      (fun c => ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ))
      (a := (p0 + d) * (q : ℝ)) hlam0
    have hmgf := martingale_upper_mgf P hP hlam0 q Z hcond
    calc (∑ c : Fin q → Ω,
            if (p0 + d) * (q : ℝ) <
                ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ)
            then P.prodProb q c else 0)
        ≤ Real.exp (-lam * ((p0 + d) * (q : ℝ))) *
            Real.exp ((q : ℝ) * p0 * (Real.exp lam - 1)) :=
          le_trans hmk (mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _)))
      _ = Real.exp ((q : ℝ) * (p0 * (Real.exp lam - 1) - lam * (p0 + d))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(q : ℝ) * d ^ 2 / (2 * (p0 + d / 3))) := by
          apply Real.exp_le_exp.2
          have hb := bernstein_exp_bound hlam0 hlam3
          have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          have h1l : 0 < 1 - lam / 3 := by linarith
          have hinner : p0 * (Real.exp lam - 1) - lam * (p0 + d) ≤ -d ^ 2 / (2 * (p0 + d / 3)) := by
            have h1 : p0 * (Real.exp lam - 1 - lam) ≤ p0 * (lam ^ 2 / (2 * (1 - lam / 3))) :=
              mul_le_mul_of_nonneg_left hb (le_of_lt hp_pos)
            have halg : p0 * (lam ^ 2 / (2 * (1 - lam / 3))) + p0 * lam - lam * (p0 + d) =
                -d ^ 2 / (2 * (p0 + d / 3)) := by
              have hne1 : 1 - lam / 3 ≠ 0 := ne_of_gt h1l
              have hne2 : p0 + d / 3 ≠ 0 := ne_of_gt hden_pos
              have hsub : 1 - lam / 3 = p0 / (p0 + d / 3) := by
                dsimp only [lam]; field_simp [hne2]; ring
              rw [hsub]
              dsimp only [lam]
              field_simp [ne_of_gt hp_pos, hne2]
              ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left hinner hq0
          linarith [show (q : ℝ) * (-d ^ 2 / (2 * (p0 + d / 3))) =
            -(q : ℝ) * d ^ 2 / (2 * (p0 + d / 3)) by ring]

/-! ### 4. Finite Information Theory: TV, Data Processing, KL Tensorization & Finite Pinsker -/

/-- Total variation distance `TV(P, Q) = (1 / 2) ∑ |P(x) - Q(x)|`. -/
noncomputable def tvDist {X : Type} [Fintype X] (P Q : FinitePMF X) : ℝ :=
  (1 / 2) * ∑ x : X, |P.prob x - Q.prob x|

/-- Kullback–Leibler divergence `KL(P ‖ Q) = ∑_{P(x) ≠ 0} P(x) log (P(x) / Q(x))`. -/
noncomputable def klDiv {X : Type} [Fintype X] (P Q : FinitePMF X) : ℝ :=
  ∑ x : X, if P.prob x = 0 then 0 else P.prob x * Real.log (P.prob x / Q.prob x)

/-- Absolute continuity `P ≪ Q` on a finite domain. -/
def AbsCont {X : Type} (P Q : FinitePMF X) : Prop :=
  ∀ x, P.prob x ≠ 0 → Q.prob x ≠ 0

theorem tvDist_nonneg {X : Type} [Fintype X] (P Q : FinitePMF X) : 0 ≤ tvDist P Q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Variational data-processing bound for `[0, 1]`-valued test functions:
`|𝔼_P[f] - 𝔼_Q[f]| ≤ TV(P, Q)`. -/
theorem abs_expect_sub_le_tvDist {X : Type} [Fintype X] (P Q : FinitePMF X)
    (hP : P.Valid) (hQ : Q.Valid) {f : X → ℝ} (hf : IsUnitValued f) :
    |P.expect f - Q.expect f| ≤ tvDist P Q := by
  have hdiff : P.expect f - Q.expect f = ∑ x : X, (P.prob x - Q.prob x) * (f x - 1 / 2) := by
    unfold FinitePMF.expect
    have hzero : (∑ x : X, (P.prob x - Q.prob x) * (1 / 2 : ℝ)) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hP.2, hQ.2]
      ring
    have hrew : ∀ x : X, (P.prob x - Q.prob x) * (f x - 1 / 2) =
        (P.prob x * f x - Q.prob x * f x) - (P.prob x - Q.prob x) * (1 / 2) := fun x => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, hzero, sub_zero]
  rw [hdiff]
  calc |∑ x : X, (P.prob x - Q.prob x) * (f x - 1 / 2)|
      ≤ ∑ x : X, |(P.prob x - Q.prob x) * (f x - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, |P.prob x - Q.prob x| * (1 / 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_le]
          constructor <;> linarith [(hf x).1, (hf x).2]
    _ = tvDist P Q := by
          unfold tvDist
          rw [← Finset.sum_mul, mul_comm]

/-- KL tensorization on `s`-fold i.i.d. product distributions: `KL(P^⊗s ‖ Q^⊗s) = s · KL(P ‖ Q)`. -/
theorem klDiv_prod {X : Type} [Fintype X] (P Q : FinitePMF X)
    (hP : P.Valid) (hQ : Q.Valid) (hac : AbsCont P Q) :
    ∀ s : ℕ, klDiv (prodPMF P s) (prodPMF Q s) = (s : ℝ) * klDiv P Q := by
  intro s
  induction s with
  | zero =>
    unfold klDiv prodPMF FinitePMF.prodProb
    simp
  | succ s ih =>
    have hsplit_kl : klDiv (prodPMF P (s + 1)) (prodPMF Q (s + 1)) =
        ∑ p : (Fin s → X) × X,
          if (prodPMF P (s + 1)).prob ((piSnocEquiv X s) p) = 0 then (0 : ℝ)
          else (prodPMF P (s + 1)).prob ((piSnocEquiv X s) p) *
            Real.log ((prodPMF P (s + 1)).prob ((piSnocEquiv X s) p) /
              (prodPMF Q (s + 1)).prob ((piSnocEquiv X s) p)) := by
      unfold klDiv
      exact (Equiv.sum_comp (piSnocEquiv X s) _).symm
    rw [hsplit_kl, Fintype.sum_prod_type]
    have hterm : ∀ (pref : Fin s → X) (last : X),
        (if P.prodProb (s + 1) ((piSnocEquiv X s) (pref, last)) = 0 then (0 : ℝ)
          else P.prodProb (s + 1) ((piSnocEquiv X s) (pref, last)) *
            Real.log (P.prodProb (s + 1) ((piSnocEquiv X s) (pref, last)) /
              Q.prodProb (s + 1) ((piSnocEquiv X s) (pref, last)))) =
        (if P.prodProb s pref = 0 then (0 : ℝ)
          else P.prodProb s pref * Real.log (P.prodProb s pref / Q.prodProb s pref)) * P.prob last +
        P.prodProb s pref *
          (if P.prob last = 0 then (0 : ℝ)
            else P.prob last * Real.log (P.prob last / Q.prob last)) := by
      intro pref last
      have hPp : P.prodProb (s + 1) ((piSnocEquiv X s) (pref, last)) = P.prodProb s pref * P.prob last := by
        unfold FinitePMF.prodProb piSnocEquiv
        dsimp only [Equiv.coe_fn_mk]
        rw [Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have hQp : Q.prodProb (s + 1) ((piSnocEquiv X s) (pref, last)) = Q.prodProb s pref * Q.prob last := by
        unfold FinitePMF.prodProb piSnocEquiv
        dsimp only [Equiv.coe_fn_mk]
        rw [Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hPp, hQp]
      by_cases hp1 : P.prodProb s pref = 0
      · simp [hp1]
      · by_cases hp2 : P.prob last = 0
        · simp [hp2]
        · have hne : P.prodProb s pref * P.prob last ≠ 0 := mul_ne_zero hp1 hp2
          simp only [hp1, hp2, hne, ↓reduceIte]
          have hq1 : Q.prodProb s pref ≠ 0 := by
            have hp1' : ∏ i : Fin s, P.prob (pref i) ≠ 0 := hp1
            rw [Finset.prod_ne_zero_iff] at hp1'
            unfold FinitePMF.prodProb
            rw [Finset.prod_ne_zero_iff]
            exact fun i hi => hac (pref i) (hp1' i hi)
          have hq2 : Q.prob last ≠ 0 := hac last hp2
          have hp1_pos : 0 < P.prodProb s pref := lt_of_le_of_ne (prodProb_nonneg P hP s pref) (Ne.symm hp1)
          have hp2_pos : 0 < P.prob last := lt_of_le_of_ne (hP.1 last) (Ne.symm hp2)
          have hq1_pos : 0 < Q.prodProb s pref := lt_of_le_of_ne (prodProb_nonneg Q hQ s pref) (Ne.symm hq1)
          have hq2_pos : 0 < Q.prob last := lt_of_le_of_ne (hQ.1 last) (Ne.symm hq2)
          have hdiv : (P.prodProb s pref * P.prob last) / (Q.prodProb s pref * Q.prob last) =
              (P.prodProb s pref / Q.prodProb s pref) * (P.prob last / Q.prob last) := by ring
          rw [hdiv, Real.log_mul (ne_of_gt (div_pos hp1_pos hq1_pos)) (ne_of_gt (div_pos hp2_pos hq2_pos))]
          ring
    have hsum_eq :
        (∑ pref : Fin s → X, ∑ last : X,
          if (prodPMF P (s + 1)).prob ((piSnocEquiv X s) (pref, last)) = 0 then (0 : ℝ)
          else (prodPMF P (s + 1)).prob ((piSnocEquiv X s) (pref, last)) *
            Real.log ((prodPMF P (s + 1)).prob ((piSnocEquiv X s) (pref, last)) /
              (prodPMF Q (s + 1)).prob ((piSnocEquiv X s) (pref, last)))) =
        klDiv (prodPMF P s) (prodPMF Q s) + klDiv P Q := by
      have hinner : ∀ pref : Fin s → X,
          (∑ last : X,
            if (prodPMF P (s + 1)).prob ((piSnocEquiv X s) (pref, last)) = 0 then (0 : ℝ)
            else (prodPMF P (s + 1)).prob ((piSnocEquiv X s) (pref, last)) *
              Real.log ((prodPMF P (s + 1)).prob ((piSnocEquiv X s) (pref, last)) /
                (prodPMF Q (s + 1)).prob ((piSnocEquiv X s) (pref, last)))) =
          (if P.prodProb s pref = 0 then (0 : ℝ)
            else P.prodProb s pref * Real.log (P.prodProb s pref / Q.prodProb s pref)) +
          P.prodProb s pref * klDiv P Q := by
        intro pref
        have hc : ∀ last : X,
            (if (prodPMF P (s + 1)).prob ((piSnocEquiv X s) (pref, last)) = 0 then (0 : ℝ)
            else (prodPMF P (s + 1)).prob ((piSnocEquiv X s) (pref, last)) *
              Real.log ((prodPMF P (s + 1)).prob ((piSnocEquiv X s) (pref, last)) /
                (prodPMF Q (s + 1)).prob ((piSnocEquiv X s) (pref, last)))) =
            (if P.prodProb s pref = 0 then (0 : ℝ)
              else P.prodProb s pref * Real.log (P.prodProb s pref / Q.prodProb s pref)) * P.prob last +
            P.prodProb s pref *
              (if P.prob last = 0 then (0 : ℝ)
                else P.prob last * Real.log (P.prob last / Q.prob last)) := hterm pref
        simp_rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, hP.2, mul_one]
        rfl
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, prodProb_sum_eq_one P hP s, one_mul]
      rfl
    rw [hsum_eq, ih]
    push_cast
    ring

/-- Finite Log-Sum Inequality on a subset `S`:
`P(S) log (P(S) / Q(S)) ≤ ∑_{x ∈ S} P(x) log (P(x) / Q(x))`. -/
theorem kl_subset_ge {X : Type} [Fintype X] (P Q : FinitePMF X)
    (hP : P.Valid) (hQ : Q.Valid) (hac : AbsCont P Q) (S : Finset X) :
    (if P.setProb S = 0 then (0 : ℝ) else P.setProb S * Real.log (P.setProb S / Q.setProb S)) ≤
      ∑ x ∈ S, if P.prob x = 0 then 0 else P.prob x * Real.log (P.prob x / Q.prob x) := by
  by_cases hPS : P.setProb S = 0
  · simp only [hPS, ↓reduceIte]
    have hall0 : ∀ x ∈ S, P.prob x = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hP.1 x)).1 hPS
    have : (∑ x ∈ S, if P.prob x = 0 then (0 : ℝ) else P.prob x * Real.log (P.prob x / Q.prob x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp [hall0 x hx]
    rw [this]
  · simp only [hPS, ↓reduceIte]
    have hPS_pos : 0 < P.setProb S :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hP.1 x) (Ne.symm hPS)
    have hQS_ne : Q.setProb S ≠ 0 := by
      intro hQS0
      have hallQ := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hQ.1 x)).1 hQS0
      apply hPS
      exact Finset.sum_eq_zero fun x hx => by
        by_contra hpx
        exact hac x hpx (hallQ x hx)
    have hQS_pos : 0 < Q.setProb S :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hQ.1 x) (Ne.symm hQS_ne)
    have hpt : ∀ x ∈ S,
        P.prob x * Real.log (P.setProb S / Q.setProb S) + P.prob x -
          (P.setProb S / Q.setProb S) * Q.prob x ≤
        if P.prob x = 0 then 0 else P.prob x * Real.log (P.prob x / Q.prob x) := by
      intro x _
      by_cases hpx : P.prob x = 0
      · simp only [hpx, zero_mul, zero_add, ↓reduceIte, zero_sub]
        have : 0 ≤ (P.setProb S / Q.setProb S) * Q.prob x :=
          mul_nonneg (div_nonneg (le_of_lt hPS_pos) (le_of_lt hQS_pos)) (hQ.1 x)
        linarith
      · simp only [hpx, ↓reduceIte]
        have hpx_pos : 0 < P.prob x := lt_of_le_of_ne (hP.1 x) (Ne.symm hpx)
        have hqx_pos : 0 < Q.prob x := lt_of_le_of_ne (hQ.1 x) (Ne.symm (hac x hpx))
        set u : ℝ := (Q.prob x * P.setProb S) / (P.prob x * Q.setProb S)
        have hu_pos : 0 < u := div_pos (mul_pos hqx_pos hPS_pos) (mul_pos hpx_pos hQS_pos)
        have hlog := Real.log_le_sub_one_of_pos hu_pos
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpx_pos)
        have hu_mul : P.prob x * (u - 1) = (P.setProb S / Q.setProb S) * Q.prob x - P.prob x := by
          dsimp only [u]; field_simp [ne_of_gt hpx_pos, ne_of_gt hQS_pos]
        have hu_log : Real.log u =
            Real.log (P.setProb S / Q.setProb S) - Real.log (P.prob x / Q.prob x) := by
          have heq : u = (P.setProb S / Q.setProb S) / (P.prob x / Q.prob x) := by
            dsimp only [u]; field_simp [ne_of_gt hpx_pos, ne_of_gt hqx_pos, ne_of_gt hQS_pos]
          rw [heq, Real.log_div (ne_of_gt (div_pos hPS_pos hQS_pos)) (ne_of_gt (div_pos hpx_pos hqx_pos))]
        rw [hu_mul, hu_log] at hmul
        linarith
    have hsum := Finset.sum_le_sum hpt
    have hlhs :
        (∑ x ∈ S, (P.prob x * Real.log (P.setProb S / Q.setProb S) + P.prob x -
          (P.setProb S / Q.setProb S) * Q.prob x)) =
        P.setProb S * Real.log (P.setProb S / Q.setProb S) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      change P.setProb S * Real.log (P.setProb S / Q.setProb S) + P.setProb S -
          (P.setProb S / Q.setProb S) * Q.setProb S = _
      field_simp [ne_of_gt hQS_pos]
      ring
    linarith

/-- Binary Pinsker inequality: `2 (p - q)^2 ≤ p log(p/q) + (1-p) log((1-p)/(1-q))` for `0 < q ≤ p ≤ 1`. -/
theorem binary_pinsker {p q : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) (hp1 : p ≤ 1) :
    2 * (p - q) ^ 2 ≤
      p * Real.log (p / q) +
      (if p = 1 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q))) := by
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    simp only [↓reduceIte, add_zero, one_mul]
    set g : ℝ → ℝ := fun x => -Real.log x - 2 * (1 - x) ^ 2
    have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (-(1 - 2 * x) ^ 2 / x) x := by
      intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt hx.1
      have h1 : HasDerivAt (fun y : ℝ => -Real.log y) (-(x⁻¹)) x := (Real.hasDerivAt_log hx_ne).neg
      have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have hf : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun y : ℝ => 1 - y) := rfl
        rw [hf] at h; convert h using 1; ring
      have h3 : HasDerivAt (fun y : ℝ => 2 * (1 - y) ^ 2) (-4 * (1 - x)) x := by
        have h := ((hasDerivAt_pow 2 (1 - x)).comp x h2).const_mul (2 : ℝ)
        have hf : (fun y : ℝ => 2 * ((fun z : ℝ => z ^ 2) ∘ fun y => 1 - y) y) =
            (fun y : ℝ => 2 * (1 - y) ^ 2) := rfl
        rw [hf] at h; convert h using 1; ring
      convert h1.sub h3 using 1
      field_simp [hx_ne]
      ring
    have hg_cont : ContinuousOn g (Set.Ioc 0 1) := by
      intro x hx
      exact ((Real.continuousAt_log (ne_of_gt hx.1)).neg.sub
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousAt).continuousWithinAt
    have hg_anti : AntitoneOn g (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hg_cont
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hg_deriv x hx).deriv]
        have hx_pos : 0 < x := hx.1
        have hsq : 0 ≤ (1 - 2 * x) ^ 2 := sq_nonneg _
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hx_pos)
    have hg1 : g 1 = 0 := by simp [g]
    have hgq : 0 ≤ g q := by
      simpa [hg1] using hg_anti (Set.mem_Ioc.2 ⟨hq0, hqp⟩) (Set.mem_Ioc.2 ⟨by norm_num, le_refl 1⟩) hqp
    dsimp only [g] at hgq
    rw [Real.log_div (by norm_num) (ne_of_gt hq0), Real.log_one, zero_sub]
    linarith
  · simp only [hp_eq1, ↓reduceIte]
    have hp_lt1 : p < 1 := lt_of_le_of_ne hp1 hp_eq1
    have hp_pos : 0 < p := lt_of_lt_of_le hq0 hqp
    have h1p_pos : 0 < 1 - p := sub_pos.2 hp_lt1
    have h1q_pos : 0 < 1 - q := by linarith
    set g : ℝ → ℝ := fun x =>
      p * (Real.log p - Real.log x) + (1 - p) * (Real.log (1 - p) - Real.log (1 - x)) - 2 * (p - x) ^ 2
    have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) p,
        HasDerivAt g (-(p - x) * (1 - 2 * x) ^ 2 / (x * (1 - x))) x := by
      intro x hx
      have hx_pos : 0 < x := hx.1
      have h1x_pos : 0 < 1 - x := by linarith [hx.2]
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x_pos
      have h1 : HasDerivAt (fun y : ℝ => p * (Real.log p - Real.log y)) (-(p / x)) x := by
        have h := ((hasDerivAt_const x (Real.log p)).sub (Real.hasDerivAt_log hx_ne)).const_mul p
        have hf : (fun y : ℝ => p * ((fun _ : ℝ => Real.log p) - Real.log) y) =
            (fun y : ℝ => p * (Real.log p - Real.log y)) := rfl
        rw [hf] at h; convert h using 1; field_simp [hx_ne]; ring
      have hsub1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have hf : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun y : ℝ => 1 - y) := rfl
        rw [hf] at h; convert h using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => (1 - p) * (Real.log (1 - p) - Real.log (1 - y)))
          ((1 - p) / (1 - x)) x := by
        have hlog1 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
          have h := (Real.hasDerivAt_log h1x_ne).comp x hsub1
          have hf : (Real.log ∘ fun y : ℝ => 1 - y) = (fun y : ℝ => Real.log (1 - y)) := rfl
          rw [hf] at h; convert h using 1; ring
        have h := ((hasDerivAt_const x (Real.log (1 - p))).sub hlog1).const_mul (1 - p)
        have hf : (fun y : ℝ => (1 - p) * ((fun _ : ℝ => Real.log (1 - p)) - fun y => Real.log (1 - y)) y) =
            (fun y : ℝ => (1 - p) * (Real.log (1 - p) - Real.log (1 - y))) := rfl
        rw [hf] at h; convert h using 1; field_simp [h1x_ne]; ring
      have hsubp : HasDerivAt (fun y : ℝ => p - y) (-1) x := by
        have h := (hasDerivAt_const x p).sub (hasDerivAt_id x)
        have hf : ((fun _ : ℝ => p) - id) = (fun y : ℝ => p - y) := rfl
        rw [hf] at h; convert h using 1; ring
      have h3 : HasDerivAt (fun y : ℝ => 2 * (p - y) ^ 2) (-4 * (p - x)) x := by
        have h := ((hasDerivAt_pow 2 (p - x)).comp x hsubp).const_mul (2 : ℝ)
        have hf : (fun y : ℝ => 2 * ((fun z : ℝ => z ^ 2) ∘ fun y => p - y) y) =
            (fun y : ℝ => 2 * (p - y) ^ 2) := rfl
        rw [hf] at h; convert h using 1; ring
      convert (h1.add h2).sub h3 using 1
      field_simp [hx_ne, h1x_ne]
      ring
    have hg_cont : ContinuousOn g (Set.Ioc 0 p) := by
      intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt hx.1
      have h1x_ne : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2])
      have hc1 : ContinuousAt (fun y : ℝ => p * (Real.log p - Real.log y)) x :=
        continuousAt_const.mul (continuousAt_const.sub (Real.continuousAt_log hx_ne))
      have hc2 : ContinuousAt (fun y : ℝ => (1 - p) * (Real.log (1 - p) - Real.log (1 - y))) x :=
        continuousAt_const.mul (continuousAt_const.sub
          ((Real.continuousAt_log h1x_ne).comp (continuousAt_const.sub continuousAt_id)))
      have hc3 : ContinuousAt (fun y : ℝ => 2 * (p - y) ^ 2) x :=
        continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)
      exact ((hc1.add hc2).sub hc3).continuousWithinAt
    have hg_anti : AntitoneOn g (Set.Ioc 0 p) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 p) hg_cont
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hg_deriv x hx).deriv]
        have hden : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
        have hnum : -(p - x) * (1 - 2 * x) ^ 2 ≤ 0 := by
          have : 0 ≤ (p - x) * (1 - 2 * x) ^ 2 := mul_nonneg (by linarith [hx.2]) (sq_nonneg _)
          linarith
        exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
    have hgp : g p = 0 := by simp [g]
    have hgq : 0 ≤ g q := by
      simpa [hgp] using hg_anti (Set.mem_Ioc.2 ⟨hq0, hqp⟩) (Set.mem_Ioc.2 ⟨hp_pos, le_refl p⟩) hqp
    dsimp only [g] at hgq
    rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq0),
        Real.log_div (ne_of_gt h1p_pos) (ne_of_gt h1q_pos)]
    linarith

/-- Exact Finite Pinsker's Inequality: `2 · TV(P, Q)^2 ≤ KL(P ‖ Q)` whenever `P ≪ Q`. -/
theorem two_mul_tvDist_sq_le_klDiv {X : Type} [Fintype X] (P Q : FinitePMF X)
    (hP : P.Valid) (hQ : Q.Valid) (hac : AbsCont P Q) :
    2 * (tvDist P Q) ^ 2 ≤ klDiv P Q := by
  classical
  set A : Finset X := Finset.univ.filter fun x => Q.prob x ≤ P.prob x
  set Ac : Finset X := Finset.univ \ A
  set p : ℝ := P.setProb A
  set q : ℝ := Q.setProb A
  have hAc_compl : P.setProb Ac = 1 - p ∧ Q.setProb Ac = 1 - q := by
    have hdisj : Disjoint A Ac := Finset.disjoint_sdiff
    have hunion : A ∪ Ac = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    have hPs : P.setProb A + P.setProb Ac = 1 := by
      unfold FinitePMF.setProb
      rw [← Finset.sum_union hdisj, hunion, hP.2]
    have hQs : Q.setProb A + Q.setProb Ac = 1 := by
      unfold FinitePMF.setProb
      rw [← Finset.sum_union hdisj, hunion, hQ.2]
    exact ⟨by linarith, by linarith⟩
  have htv_eq : tvDist P Q = p - q := by
    unfold tvDist
    have hdisj : Disjoint A Ac := Finset.disjoint_sdiff
    have hunion : A ∪ Ac = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ x ∈ A, |P.prob x - Q.prob x| = p - q := by
      have : ∀ x ∈ A, |P.prob x - Q.prob x| = P.prob x - Q.prob x := fun x hx =>
        abs_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 hx).2)
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
      rfl
    have h2 : ∑ x ∈ Ac, |P.prob x - Q.prob x| = (1 - q) - (1 - p) := by
      have : ∀ x ∈ Ac, |P.prob x - Q.prob x| = Q.prob x - P.prob x := by
        intro x hx
        have hnotA : ¬ (Q.prob x ≤ P.prob x) := by
          intro hle
          exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, hle⟩)
        rw [abs_of_neg (by linarith)]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
      change Q.setProb Ac - P.setProb Ac = _
      rw [hAc_compl.1, hAc_compl.2]
    rw [h1, h2]; ring
  have hkl_split : klDiv P Q =
      (∑ x ∈ A, if P.prob x = 0 then 0 else P.prob x * Real.log (P.prob x / Q.prob x)) +
      (∑ x ∈ Ac, if P.prob x = 0 then 0 else P.prob x * Real.log (P.prob x / Q.prob x)) := by
    unfold klDiv
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
  have hge1 := kl_subset_ge P Q hP hQ hac A
  have hge2 := kl_subset_ge P Q hP hQ hac Ac
  rw [hAc_compl.1, hAc_compl.2] at hge2
  have hqp : q ≤ p := by
    unfold FinitePMF.setProb at *
    exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
  have hp1 : p ≤ 1 := by
    have : 0 ≤ P.setProb Ac := Finset.sum_nonneg fun x _ => hP.1 x
    linarith [hAc_compl.1]
  have hq0_nn : 0 ≤ q := Finset.sum_nonneg fun x _ => hQ.1 x
  rw [htv_eq]
  by_cases hp0 : p = 0
  · have hq0 : q = 0 := le_antisymm (by linarith) hq0_nn
    rw [hp0, hq0, sub_self, sq, mul_zero, mul_zero]
    rw [hkl_split]
    have h0_ge1 : (0 : ℝ) ≤ ∑ x ∈ A, if P.prob x = 0 then 0 else P.prob x * Real.log (P.prob x / Q.prob x) := by
      simpa [p, hp0] using hge1
    have h0_ge2 : (0 : ℝ) ≤ ∑ x ∈ Ac, if P.prob x = 0 then 0 else P.prob x * Real.log (P.prob x / Q.prob x) := by
      simpa [p, q, hp0, hq0] using hge2
    linarith
  · have hq_ne0 : q ≠ 0 := by
      intro hq0
      have hallQ := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hQ.1 x)).1 hq0
      apply hp0
      exact Finset.sum_eq_zero fun x hx => by
        by_contra hpx
        exact hac x hpx (hallQ x hx)
    have hq_pos : 0 < q := lt_of_le_of_ne hq0_nn (Ne.symm hq_ne0)
    have hbin := binary_pinsker hq_pos hqp hp1
    have hge1' : p * Real.log (p / q) ≤
        ∑ x ∈ A, if P.prob x = 0 then 0 else P.prob x * Real.log (P.prob x / Q.prob x) := by
      simpa [p, q, hp0] using hge1
    have hge2' : (if p = 1 then (0 : ℝ) else (1 - p) * Real.log ((1 - p) / (1 - q))) ≤
        ∑ x ∈ Ac, if P.prob x = 0 then 0 else P.prob x * Real.log (P.prob x / Q.prob x) := by
      by_cases hp1_eq : p = 1
      · have h1p : 1 - p = 0 := by linarith
        simpa [hp1_eq, h1p] using hge2
      · have h1p : 1 - p ≠ 0 := by intro h; exact hp1_eq (by linarith)
        simpa [hp1_eq, h1p] using hge2
    linarith

/-- Binary KL chi-squared upper bound:
`p log(p/q) + (1 - p) log((1 - p)/(1 - q)) ≤ (p - q)^2 / (q (1 - q))` for `p, q ∈ (0, 1)`. -/
theorem binaryKL_le_chiSq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ≤
      (p - q) ^ 2 / (q * (1 - q)) := by
  have h1 : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  have h2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hp1) (sub_pos.2 hq1))
  have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)
  have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt (sub_pos.2 hp1))
  have halg : p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) =
      (p - q) ^ 2 / (q * (1 - q)) := by
    field_simp [ne_of_gt hq0, ne_of_gt (sub_pos.2 hq1)]
    ring
  linarith

end

end SelectiveEval
