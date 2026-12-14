module

public import SelectiveEval.Statement
public import SelectiveEval.RobustBoundaries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certifiable Black-Box Selective Evaluation
## Module 5: Algebraic Fourier–Motzkin Farkas Duality, $K$-Bin Robust LP & 2-Bin Refutation

Proves **Main Theorem 2(c)** and assembles full `MainTheorem2Spec` from
`SelectiveEval/Statement.lean`:
1. Pure algebraic **Fourier–Motzkin elimination** proof of Strong Farkas Duality
   (`¬ LinearSysFeasible A b ↔ FarkasRefuted A b`, zero topology / cone axioms).
2. Exact upper-tail water-filling characterization of `worstExcessMass` and exact
   $O(N + K)$ linear-program equivalence `KBinRobustAlphaValid ↔ KBinRobustLPFeasible`.
3. $0$-homogeneity and universal randomized dilution bound for `worstSelectiveRiskFrac`.
4. Universal `∀` 2-bin parametric refutation of `A3 Prop. 5(c)` establishing both
   Robust Score-Order Reversal (`r01 < r10`) and Headroom-Equalized Fractional
   Dominance (`rHE < min (r10, r01, r11)`).
-/

namespace SelectiveEval

@[expose] public section

open Finset

/-! ### 1. Pure Algebraic Fourier–Motzkin Strong Farkas Lemma (`Thm 2c-i`) -/

private theorem sum_dite_subtype {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (g : {a : α // P a} → ℝ) :
    ∑ a : α, (if h : P a then g ⟨a, h⟩ else 0) = ∑ u : {a : α // P a}, g u := by
  have h1 : (∑ a : α, if h : P a then g ⟨a, h⟩ else 0) =
      ∑ a ∈ Finset.univ.filter P, if h : P a then g ⟨a, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : P a <;> simp [h]
  rw [h1]
  refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro u _; exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩
  · intro a ha; simp [(Finset.mem_filter.mp ha).2]

theorem farkas_weak {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    FarkasRefuted A b → ¬ LinearSysFeasible A b := by
  rintro ⟨y, hy0, hyA, hyb⟩ ⟨x, hx⟩
  have hle : ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j) ≤ ∑ i : Fin m, y i * b i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy0 i)
  have hswap : ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j) =
      ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
    calc
      ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j)
        = ∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, ∑ i : Fin m, y i * A i j * x j := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  rw [hswap] at hle
  have hzero : ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j = 0 := by
    simp [hyA]
  linarith

theorem farkas_strong_zero {m : ℕ} (A : Fin m → Fin 0 → ℝ) (b : Fin m → ℝ)
    (hinf : ¬ LinearSysFeasible A b) :
    FarkasRefuted A b := by
  classical
  have hex : ∃ i : Fin m, b i < 0 := by
    by_contra hno
    push Not at hno
    exact hinf ⟨Fin.elim0, fun i => by simpa using hno i⟩
  rcases hex with ⟨i0, hi0⟩
  refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = i0 <;> simp [h]
  · intro j; exact Fin.elim0 j
  · simp [hi0]

theorem farkas_strong_succ {n : ℕ}
    (ih : ∀ (m : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      ¬ LinearSysFeasible A b → FarkasRefuted A b) :
    ∀ (m : ℕ) (A : Fin m → Fin (n + 1) → ℝ) (b : Fin m → ℝ),
      ¬ LinearSysFeasible A b → FarkasRefuted A b := by
  classical
  intro m A b hinf
  let E := {i : Fin m // A i 0 = 0} ⊕ ({i : Fin m // 0 < A i 0} × {k : Fin m // A k 0 < 0})
  let m' : ℕ := Fintype.card E
  let e : Fin m' ≃ E := (Fintype.equivFin E).symm
  let Aelim : Fin m' → Fin n → ℝ := fun idx j =>
    match e idx with
    | Sum.inl ⟨i, _⟩ => A i j.succ
    | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * A i j.succ + A i 0 * A k j.succ
  let belim : Fin m' → ℝ := fun idx =>
    match e idx with
    | Sum.inl ⟨i, _⟩ => b i
    | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * b i + A i 0 * b k
  have helim_inf : ¬ LinearSysFeasible Aelim belim := by
    rintro ⟨x', hx'⟩
    let res : Fin m → ℝ := fun i => b i - ∑ j : Fin n, A i j.succ * x' j
    have hzero_ok : ∀ i : Fin m, A i 0 = 0 → 0 ≤ res i := by
      intro i hi
      have h := hx' (e.symm (Sum.inl ⟨i, hi⟩))
      dsimp only [Aelim, belim] at h
      rw [Equiv.apply_symm_apply] at h
      dsimp only [res]
      linarith
    have hpair_ok : ∀ i k : Fin m, 0 < A i 0 → A k 0 < 0 → res k / A k 0 ≤ res i / A i 0 := by
      intro i k hi hk
      have h := hx' (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩)))
      dsimp only [Aelim, belim] at h
      rw [Equiv.apply_symm_apply] at h
      have hlin : (-A k 0) * (∑ j : Fin n, A i j.succ * x' j) +
          A i 0 * (∑ j : Fin n, A k j.succ * x' j) ≤ (-A k 0) * b i + A i 0 * b k := by
        have hsum : ∑ j : Fin n, ((-A k 0) * A i j.succ + A i 0 * A k j.succ) * x' j =
            (-A k 0) * (∑ j : Fin n, A i j.succ * x' j) +
            A i 0 * (∑ j : Fin n, A k j.succ * x' j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rwa [← hsum]
      have hcross : (-res k) * A i 0 ≤ res i * (-A k 0) := by
        dsimp only [res]; linarith
      have hneg : 0 < -A k 0 := by linarith
      have hrew : res k / A k 0 = (-res k) / (-A k 0) := by
        rw [neg_div_neg_eq]
      rw [hrew, div_le_div_iff₀ hneg hi]
      exact hcross
    set Ipos := Finset.univ.filter (fun i : Fin m => 0 < A i 0)
    set Ineg := Finset.univ.filter (fun k : Fin m => A k 0 < 0)
    have hx0_exists : ∃ x0 : ℝ,
        (∀ i : Fin m, 0 < A i 0 → x0 ≤ res i / A i 0) ∧
        (∀ k : Fin m, A k 0 < 0 → res k / A k 0 ≤ x0) := by
      by_cases hne : Ineg.Nonempty
      · refine ⟨Ineg.sup' hne (fun k => res k / A k 0), ?_, ?_⟩
        · intro i hi
          refine Finset.sup'_le hne _ fun k hk => ?_
          exact hpair_ok i k hi (Finset.mem_filter.mp hk).2
        · intro k hk
          exact Finset.le_sup' (fun k => res k / A k 0) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      · by_cases hpe : Ipos.Nonempty
        · refine ⟨Ipos.inf' hpe (fun i => res i / A i 0), ?_, ?_⟩
          · intro i hi
            exact Finset.inf'_le (fun i => res i / A i 0)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          · intro k hk
            exfalso
            exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        · refine ⟨0, ?_, ?_⟩
          · intro i hi
            exfalso
            exact hpe ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          · intro k hk
            exfalso
            exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    rcases hx0_exists with ⟨x0, hup, hlo⟩
    apply hinf
    refine ⟨Fin.cons x0 x', fun i => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases lt_trichotomy (A i 0) 0 with hlt | heq | hgt
    · have hk := hlo i hlt
      have hneg : 0 < -A i 0 := by linarith
      have hrew : res i / A i 0 = (-res i) / (-A i 0) := by rw [neg_div_neg_eq]
      rw [hrew, div_le_iff₀ hneg] at hk
      dsimp only [res] at hk
      linarith
    · have hz := hzero_ok i heq
      dsimp only [res] at hz
      rw [heq, zero_mul, zero_add]
      linarith
    · have hi := hup i hgt
      rw [le_div_iff₀ hgt] at hi
      dsimp only [res] at hi
      linarith
  rcases ih m' Aelim belim helim_inf with ⟨yelim, hy0, hyA, hyb⟩
  let yZ : Fin m → ℝ := fun i =>
    if h : A i 0 = 0 then yelim (e.symm (Sum.inl ⟨i, h⟩)) else 0
  let yP : Fin m → Fin m → ℝ := fun i k =>
    if hi : 0 < A i 0 then
      if hk : A k 0 < 0 then yelim (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩))) else 0
    else 0
  let y : Fin m → ℝ := fun i =>
    yZ i + (∑ k : Fin m, yP i k * (-A k 0)) + (∑ r : Fin m, yP r i * A r 0)
  have hlin_id : ∀ f : Fin m → ℝ,
      ∑ i : Fin m, y i * f i =
        ∑ idx : Fin m', yelim idx * (match e idx with
          | Sum.inl ⟨i, _⟩ => f i
          | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * f i + A i 0 * f k) := by
    intro f
    have h1 : ∑ i : Fin m, y i * f i =
        (∑ i : Fin m, yZ i * f i) +
        ∑ i : Fin m, ∑ k : Fin m, yP i k * ((-A k 0) * f i + A i 0 * f k) := by
      have hsplit : ∑ i : Fin m, y i * f i =
          (∑ i : Fin m, yZ i * f i) +
          (∑ i : Fin m, (∑ k : Fin m, yP i k * (-A k 0)) * f i) +
          (∑ i : Fin m, (∑ r : Fin m, yP r i * A r 0) * f i) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [y]; ring
      rw [hsplit, add_assoc]
      congr 1
      have h2 : ∑ i : Fin m, (∑ k : Fin m, yP i k * (-A k 0)) * f i =
          ∑ i : Fin m, ∑ k : Fin m, yP i k * ((-A k 0) * f i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h3 : ∑ i : Fin m, (∑ r : Fin m, yP r i * A r 0) * f i =
          ∑ i : Fin m, ∑ k : Fin m, yP i k * (A i 0 * f k) := by
        calc
          ∑ i : Fin m, (∑ r : Fin m, yP r i * A r 0) * f i
            = ∑ i : Fin m, ∑ r : Fin m, yP r i * (A r 0 * f i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ r : Fin m, ∑ i : Fin m, yP r i * (A r 0 * f i) := Finset.sum_comm
      rw [h2, h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    have hE : (∑ idx : Fin m', yelim idx * (match e idx with
          | Sum.inl ⟨i, _⟩ => f i
          | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * f i + A i 0 * f k)) =
        (∑ u : {i : Fin m // A i 0 = 0}, yelim (e.symm (Sum.inl u)) * f u.1) +
        (∑ u : {i : Fin m // 0 < A i 0}, ∑ v : {k : Fin m // A k 0 < 0},
          yelim (e.symm (Sum.inr (u, v))) * ((-A v.1 0) * f u.1 + A u.1 0 * f v.1)) := by
      have hcomp := Equiv.sum_comp e (fun w : E =>
        yelim (e.symm w) * (match w with
          | Sum.inl ⟨i, _⟩ => f i
          | Sum.inr (⟨i, _⟩, ⟨k, _⟩) => (-A k 0) * f i + A i 0 * f k))
      simp only [Equiv.symm_apply_apply] at hcomp
      rw [hcomp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hE]
    congr 1
    · have hZ : (∑ i : Fin m, yZ i * f i) =
          ∑ i : Fin m, (if h : A i 0 = 0 then yelim (e.symm (Sum.inl ⟨i, h⟩)) * f i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [yZ]
        split_ifs <;> ring
      rw [hZ]
      exact sum_dite_subtype (fun i : Fin m => A i 0 = 0)
        (fun u => yelim (e.symm (Sum.inl u)) * f u.1)
    · have hP1 : (∑ i : Fin m, ∑ k : Fin m, yP i k * ((-A k 0) * f i + A i 0 * f k)) =
          ∑ i : Fin m, (if hi : 0 < A i 0 then
            ∑ k : Fin m, (if hk : A k 0 < 0 then
              yelim (e.symm (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩))) * ((-A k 0) * f i + A i 0 * f k)
            else 0)
          else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : 0 < A i 0
        · simp only [hi, dite_true]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [yP]
          simp only [hi, dite_true]
          split_ifs <;> ring
        · simp only [hi, dite_false]
          refine Finset.sum_eq_zero fun k _ => ?_
          dsimp only [yP]
          simp [hi]
      rw [hP1]
      rw [sum_dite_subtype (fun i : Fin m => 0 < A i 0)
        (fun u => ∑ k : Fin m, if hk : A k 0 < 0 then
          yelim (e.symm (Sum.inr (u, ⟨k, hk⟩))) * ((-A k 0) * f u.1 + A u.1 0 * f k) else 0)]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact sum_dite_subtype (fun k : Fin m => A k 0 < 0)
        (fun v => yelim (e.symm (Sum.inr (u, v))) * ((-A v.1 0) * f u.1 + A u.1 0 * f v.1))
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    dsimp only [y]
    have h1 : 0 ≤ yZ i := by
      dsimp only [yZ]
      split_ifs
      · exact hy0 _
      · exact le_rfl
    have h2 : 0 ≤ ∑ k : Fin m, yP i k * (-A k 0) := by
      refine Finset.sum_nonneg fun k _ => ?_
      dsimp only [yP]
      by_cases hi : 0 < A i 0
      · by_cases hk : A k 0 < 0
        · simp only [hi, hk, dite_true]
          exact mul_nonneg (hy0 _) (by linarith)
        · simp [hi, hk]
      · simp [hi]
    have h3 : 0 ≤ ∑ r : Fin m, yP r i * A r 0 := by
      refine Finset.sum_nonneg fun r _ => ?_
      dsimp only [yP]
      by_cases hr : 0 < A r 0
      · by_cases hi : A i 0 < 0
        · simp only [hr, hi, dite_true]
          exact mul_nonneg (hy0 _) (le_of_lt hr)
        · simp [hr, hi]
      · simp [hr]
    linarith
  · intro j
    refine Fin.cases ?_ ?_ j
    · rw [hlin_id (fun i => A i 0)]
      refine Finset.sum_eq_zero fun idx _ => ?_
      cases he : e idx with
      | inl u => simp [u.2]
      | inr p => ring
    · intro j'
      rw [hlin_id (fun i => A i j'.succ)]
      exact hyA j'
  · rw [hlin_id b]
    exact hyb

theorem farkas_strong_iff (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    ¬ LinearSysFeasible A b ↔ FarkasRefuted A b := by
  constructor
  · revert m
    induction n with
    | zero => intro m A b; exact farkas_strong_zero A b
    | succ n ih => exact farkas_strong_succ ih
  · exact farkas_weak A b

/-! ### 2. Upper-Tail Water-Filling & $K$-Bin Robust Certification LP IFF (`Thm 2c-ii`) -/

theorem uPlus_unit {γ v : ℝ} (hv0 : 0 ≤ v) (_hv1 : v ≤ 1) (hγ0 : 0 ≤ γ) :
    0 ≤ uPlus γ v ∧ uPlus γ v ≤ 1 := by
  unfold uPlus
  exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

theorem uMinus_le_uPlus {γ v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hγ0 : 0 ≤ γ) :
    uMinus γ v ≤ uPlus γ v := by
  unfold uMinus uPlus
  rw [max_le_iff, le_min_iff, le_min_iff]
  exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem worstExcessMass_ge_primal {X : Type} [Fintype X] (P : FinitePMF X)
    (fV φ w : X → ℝ) {ρ γ : ℝ} (hP : P.Valid) (hfV : IsUnitValued fV) (hφ : IsUnitValued φ)
    (hw : IsUnitValued w) (hwρ : P.expect w ≤ ρ) (hγ0 : 0 ≤ γ) :
    P.expect (fun x => (φ x * (1 - uPlus γ (fV x))) * w x) ≤ worstExcessMass P fV φ ρ γ := by
  set g : X → ℝ := fun x => φ x * (1 - uPlus γ (fV x))
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (hφ x).1 (by linarith [(uPlus_unit (hfV x).1 (hfV x).2 hγ0).2])
  unfold worstExcessMass
  refine Finset.le_inf' _ _ fun lam hlam => ?_
  have hlam0 : 0 ≤ lam := by
    rcases Finset.mem_insert.mp hlam with rfl | h_im
    · exact le_rfl
    · rcases Finset.mem_image.mp h_im with ⟨x, _, rfl⟩
      exact hg0 x
  have hpt : ∀ x : X, g x * w x ≤ lam * w x + posPart (g x - lam) := fun x => by
    have hw0 := (hw x).1
    have hw1 := (hw x).2
    have hpp0 : 0 ≤ posPart (g x - lam) := le_max_left 0 _
    have hpp1 : g x - lam ≤ posPart (g x - lam) := le_max_right 0 _
    nlinarith
  have h1 : P.expect (fun x => g x * w x) ≤
      lam * P.expect w + P.expect (fun x => posPart (g x - lam)) := by
    have hsum : P.expect (fun x => lam * w x + posPart (g x - lam)) =
        lam * P.expect w + P.expect (fun x => posPart (g x - lam)) := by
      unfold FinitePMF.expect
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [← hsum]
    exact expect_mono P hP hpt
  have h2 : lam * P.expect w ≤ ρ * lam := by nlinarith
  linarith

theorem worstExcessMass_attained {X : Type} [Fintype X] (P : FinitePMF X)
    (fV φ : X → ℝ) {ρ γ : ℝ} (hP : P.Valid) (hfV : IsUnitValued fV) (hφ : IsUnitValued φ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) :
    ∃ w : X → ℝ, IsUnitValued w ∧ P.expect w ≤ ρ ∧
      worstExcessMass P fV φ ρ γ ≤ P.expect (fun x => (φ x * (1 - uPlus γ (fV x))) * w x) := by
  classical
  set g : X → ℝ := fun x => φ x * (1 - uPlus γ (fV x))
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (hφ x).1 (by linarith [(uPlus_unit (hfV x).1 (hfV x).2 hγ0).2])
  have hX_ne : (Finset.univ : Finset X).Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    have hsum : ∑ x : X, P.prob x = 0 := by rw [h_emp]; simp
    linarith [hP.2]
  set G : Finset ℝ := Finset.univ.image g
  have hG : G.Nonempty := hX_ne.image g
  by_cases hρ_eq0 : ρ = 0
  · subst hρ_eq0
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
    · unfold FinitePMF.expect; simp
    · set M := G.max' hG
      have hM_mem : M ∈ insert (0 : ℝ) G := Finset.mem_insert_of_mem (Finset.max'_mem G hG)
      have hpos0 : ∀ x : X, posPart (g x - M) = 0 := fun x =>
        max_eq_left (by linarith [Finset.le_max' G (g x) (Finset.mem_image_of_mem g (Finset.mem_univ x))])
      have hle : worstExcessMass P fV φ 0 γ ≤
          0 * M + P.expect (fun x => posPart (g x - M)) :=
        Finset.inf'_le _ hM_mem
      have hzero : 0 * M + P.expect (fun x => posPart (g x - M)) = 0 := by
        unfold FinitePMF.expect; simp_rw [hpos0]; simp
      have hE0 : P.expect (fun x => g x * (0 : ℝ)) = 0 := by unfold FinitePMF.expect; simp
      linarith
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ_eq0)
    let massGE : ℝ → ℝ := fun t => ∑ x ∈ Finset.univ.filter (fun x => t ≤ g x), P.prob x
    let massGT : ℝ → ℝ := fun t => ∑ x ∈ Finset.univ.filter (fun x => t < g x), P.prob x
    let massEQ : ℝ → ℝ := fun t => ∑ x ∈ Finset.univ.filter (fun x => g x = t), P.prob x
    set T : Finset ℝ := G.filter (fun t => ρ ≤ massGE t)
    have hT : T.Nonempty := by
      refine ⟨G.min' hG, Finset.mem_filter.mpr ⟨Finset.min'_mem G hG, ?_⟩⟩
      have hfilt : Finset.univ.filter (fun x => G.min' hG ≤ g x) = Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Finset.min'_le G (g x) (Finset.mem_image_of_mem g (Finset.mem_univ x))
      dsimp only [massGE]
      rw [hfilt, hP.2]
      exact hρ1
    set lamStar := T.max' hT
    have hlam_mem : lamStar ∈ T := Finset.max'_mem T hT
    have hlam_G : lamStar ∈ G := (Finset.mem_filter.mp hlam_mem).1
    have hρ_le_GE : ρ ≤ massGE lamStar := (Finset.mem_filter.mp hlam_mem).2
    have hGT_lt_ρ : massGT lamStar < ρ := by
      by_contra hge
      push Not at hge
      have hGT_pos : 0 < massGT lamStar := lt_of_lt_of_le hρ_pos hge
      set Sgt : Finset X := Finset.univ.filter (fun x => lamStar < g x)
      have hSgt : Sgt.Nonempty := by
        by_contra h_emp
        rw [Finset.not_nonempty_iff_eq_empty] at h_emp
        have : massGT lamStar = 0 := by change ∑ x ∈ Sgt, P.prob x = 0; rw [h_emp]; simp
        linarith
      set t' := (Sgt.image g).min' (hSgt.image g)
      have ht'_im : t' ∈ Sgt.image g := Finset.min'_mem _ _
      rcases Finset.mem_image.mp ht'_im with ⟨x0, hx0, hgx0⟩
      have hx0_gt : lamStar < g x0 := (Finset.mem_filter.mp hx0).2
      have ht'_G : g x0 ∈ G := Finset.mem_image_of_mem g (Finset.mem_univ x0)
      have hsub : Sgt ⊆ Finset.univ.filter (fun x => g x0 ≤ g x) := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        rw [hgx0]
        exact Finset.min'_le (Sgt.image g) (g x) (Finset.mem_image_of_mem g hx)
      have hle_t' : massGT lamStar ≤ massGE (g x0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hP.1 x
      have ht'_T : g x0 ∈ T := Finset.mem_filter.mpr ⟨ht'_G, le_trans hge hle_t'⟩
      have hmax : g x0 ≤ lamStar := Finset.le_max' T (g x0) ht'_T
      linarith
    have hGE_split : massGE lamStar = massGT lamStar + massEQ lamStar := by
      dsimp only [massGE, massGT, massEQ]
      rw [← Finset.sum_union]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h; rcases lt_or_eq_of_le h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2.symm
        · rintro (h1 | h2)
          · exact le_of_lt h1
          · exact le_of_eq h2.symm
      · rw [Finset.disjoint_filter]
        intro x _ hgt heq
        linarith
    have hEQ_pos : 0 < massEQ lamStar := by linarith
    set θ : ℝ := (ρ - massGT lamStar) / massEQ lamStar
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hEQ_pos)
    have hθ1 : θ ≤ 1 := by rw [div_le_one hEQ_pos]; linarith
    let w : X → ℝ := fun x => if lamStar < g x then 1 else if g x = lamStar then θ else 0
    have hEw : P.expect w = ρ := by
      unfold FinitePMF.expect
      have hpart : ∀ x : X, P.prob x * w x =
          (if lamStar < g x then P.prob x else 0) +
          (if g x = lamStar then θ * P.prob x else 0) := by
        intro x
        dsimp only [w]
        by_cases h1 : lamStar < g x
        · have h2 : g x ≠ lamStar := ne_of_gt h1
          simp [h1, h2]
        · by_cases h2 : g x = lamStar
          · simp [h2, mul_comm]
          · simp [h1, h2]
      simp_rw [hpart]
      rw [Finset.sum_add_distrib]
      have s1 : (∑ x : X, if lamStar < g x then P.prob x else 0) = massGT lamStar := by
        dsimp only [massGT]; rw [← Finset.sum_filter]
      have s2 : (∑ x : X, if g x = lamStar then θ * P.prob x else 0) = θ * massEQ lamStar := by
        dsimp only [massEQ]; rw [Finset.mul_sum, ← Finset.sum_filter]
      rw [s1, s2]
      dsimp only [θ]
      field_simp [ne_of_gt hEQ_pos]
      ring
    refine ⟨w, ?_, le_of_eq hEw, ?_⟩
    · intro x
      dsimp only [w]
      by_cases h1 : lamStar < g x
      · simp [h1]
      · by_cases h2 : g x = lamStar
        · simp [h2, hθ0, hθ1]
        · simp [h1, h2]
    · have hpt : ∀ x : X, g x * w x = lamStar * w x + posPart (g x - lamStar) := by
        intro x
        dsimp only [w]
        unfold posPart
        by_cases h1 : lamStar < g x
        · simp only [h1, ite_true]
          rw [max_eq_right (by linarith)]
          ring
        · simp only [h1, ite_false]
          by_cases h2 : g x = lamStar
          · simp only [h2, ite_true, sub_self, max_eq_left le_rfl, add_zero]
          · simp only [h2, ite_false]
            have hlt : g x < lamStar := lt_of_le_of_ne (not_lt.mp h1) h2
            rw [max_eq_left (by linarith)]
            ring
      have hEqDual : P.expect (fun x => g x * w x) =
          ρ * lamStar + P.expect (fun x => posPart (g x - lamStar)) := by
        unfold FinitePMF.expect at hEw ⊢
        calc
          ∑ x : X, P.prob x * (g x * w x)
            = ∑ x : X, (P.prob x * (lamStar * w x) + P.prob x * posPart (g x - lamStar)) := by
              refine Finset.sum_congr rfl fun x _ => by rw [hpt x]; ring
          _ = (∑ x : X, P.prob x * (lamStar * w x)) +
              (∑ x : X, P.prob x * posPart (g x - lamStar)) := Finset.sum_add_distrib
          _ = lamStar * (∑ x : X, P.prob x * w x) +
              (∑ x : X, P.prob x * posPart (g x - lamStar)) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = ρ * lamStar + ∑ x : X, P.prob x * posPart (g x - lamStar) := by
              rw [hEw, mul_comm]
      rw [hEqDual]
      exact Finset.inf'_le _ (Finset.mem_insert_of_mem hlam_G)

theorem kBinRobustAlphaValid_iff_lpFeasible {X : Type} [Fintype X] {K : ℕ}
    (P : FinitePMF X) (fV : X → ℝ) (bin : X → Fin K)
    {α β ρ γ : ℝ} (φBin : Fin K → ℝ)
    (hP : P.Valid) (hfV : IsUnitValued fV) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) :
    KBinRobustAlphaValid P fV bin α β ρ γ φBin ↔
      KBinRobustLPFeasible P fV bin α β ρ γ φBin := by
  set φ : X → ℝ := fun x => φBin (bin x)
  constructor
  · rintro ⟨hφ, hval⟩
    refine ⟨hφ, ?_⟩
    rcases worstExcessMass_attained P fV φ hP hfV hφ.1 hρ0 hρ1 hγ0 with ⟨w, hw, hwρ, hwe⟩
    let fP : X → ℝ := fun x => uPlus γ (fV x) + w x * (1 - uPlus γ (fV x))
    have hmis : MismatchFrac P ρ γ fP fV := by
      refine ⟨?_, hfV, w, hw, hwρ, ?_⟩
      · intro x
        have hu := uPlus_unit (hfV x).1 (hfV x).2 hγ0
        have hw' := hw x
        dsimp only [fP]
        constructor <;> nlinarith
      · intro x
        have hu := uPlus_unit (hfV x).1 (hfV x).2 hγ0
        have hmu := uMinus_le_uPlus (hfV x).1 (hfV x).2 hγ0
        have hw' := hw x
        have hum0 : 0 ≤ uMinus γ (fV x) := le_max_left 0 _
        dsimp only [fP]
        constructor
        · nlinarith
        · exact le_rfl
    have hrisk := hval fP hmis
    set S : Finset ℝ := insert (0 : ℝ) (Finset.univ.image (fun x => φ x * (1 - uPlus γ (fV x))))
    have hS : S.Nonempty := Finset.insert_nonempty 0 _
    rcases Finset.exists_mem_eq_inf' hS
      (fun lam => ρ * lam + P.expect (fun x => posPart (φ x * (1 - uPlus γ (fV x)) - lam))) with
      ⟨lam, hlamS, hlam_eq⟩
    have hlam0 : 0 ≤ lam := by
      rcases Finset.mem_insert.mp hlamS with rfl | h_im
      · exact le_rfl
      · rcases Finset.mem_image.mp h_im with ⟨x, _, rfl⟩
        exact mul_nonneg (hφ.1 x).1 (by linarith [(uPlus_unit (hfV x).1 (hfV x).2 hγ0).2])
    refine ⟨lam, fun x => posPart (φ x * (1 - uPlus γ (fV x)) - lam), hlam0,
      fun x => le_max_left 0 _, fun x => le_max_right 0 _, ?_⟩
    have hsplit_risk : P.expect (fun x => fP x * φ x) =
        P.expect (fun x => uPlus γ (fV x) * φ x) +
        P.expect (fun x => (φ x * (1 - uPlus γ (fV x))) * w x) := by
      unfold FinitePMF.expect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [fP]; ring
    have hsplit_lp : P.expect (fun x => (uPlus γ (fV x) - α) * φ x +
        posPart (φ x * (1 - uPlus γ (fV x)) - lam)) =
        P.expect (fun x => uPlus γ (fV x) * φ x) - α * coverage P φ +
        P.expect (fun x => posPart (φ x * (1 - uPlus γ (fV x)) - lam)) := by
      unfold coverage FinitePMF.expect
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    change ρ * lam + P.expect (fun x => (uPlus γ (fV x) - α) * φ x +
      posPart (φ x * (1 - uPlus γ (fV x)) - lam)) ≤ 0
    rw [hsplit_lp]
    have hwe' : ρ * lam + P.expect (fun x => posPart (φ x * (1 - uPlus γ (fV x)) - lam)) ≤
        P.expect (fun x => (φ x * (1 - uPlus γ (fV x))) * w x) := by
      have : worstExcessMass P fV φ ρ γ =
          ρ * lam + P.expect (fun x => posPart (φ x * (1 - uPlus γ (fV x)) - lam)) := hlam_eq
      linarith
    linarith
  · rintro ⟨hφ, lam, s, hlam0, hs0, hsbnd, hlp⟩
    refine ⟨hφ, fun fP hmis => ?_⟩
    rcases hmis with ⟨_, _, w, hw, hwρ, hwbnd⟩
    have hpt : ∀ x : X, fP x * φ x - α * φ x ≤
        (uPlus γ (fV x) - α) * φ x + lam * w x + s x := fun x => by
      have hφ0 := (hφ.1 x).1
      have hw0 := (hw x).1
      have hw1 := (hw x).2
      have hup := (hwbnd x).2
      have hsx := hsbnd x
      have hsx0 := hs0 x
      have h1 : fP x * φ x ≤ (uPlus γ (fV x) + w x * (1 - uPlus γ (fV x))) * φ x :=
        mul_le_mul_of_nonneg_right hup hφ0
      have h2 : (φ x * (1 - uPlus γ (fV x)) - lam) * w x ≤ s x * w x :=
        mul_le_mul_of_nonneg_right hsx hw0
      have h3 : s x * w x ≤ s x := by nlinarith
      nlinarith
    have hE := expect_mono P hP hpt
    have hL : P.expect (fun x => fP x * φ x - α * φ x) =
        P.expect (fun x => fP x * φ x) - α * coverage P φ := by
      unfold coverage FinitePMF.expect
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hR : P.expect (fun x => (uPlus γ (fV x) - α) * φ x + lam * w x + s x) =
        P.expect (fun x => (uPlus γ (fV x) - α) * φ x + s x) + lam * P.expect w := by
      unfold FinitePMF.expect
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hL, hR] at hE
    have hlamw : lam * P.expect w ≤ ρ * lam := by nlinarith
    linarith

theorem kBinRobustAlphaValid_iff_worstSelectiveRiskFrac {X : Type} [Fintype X] {K : ℕ}
    (P : FinitePMF X) (fV : X → ℝ) (bin : X → Fin K)
    {α β ρ γ : ℝ} (φBin : Fin K → ℝ)
    (hP : P.Valid) (hfV : IsUnitValued fV) (hβ1 : β < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) :
    KBinRobustAlphaValid P fV bin α β ρ γ φBin ↔
      IsValidGate P β (fun x => φBin (bin x)) ∧
      worstSelectiveRiskFrac P fV (fun x => φBin (bin x)) ρ γ ≤ α := by
  set φ : X → ℝ := fun x => φBin (bin x)
  constructor
  · rintro ⟨hφ, hval⟩
    refine ⟨hφ, ?_⟩
    have hcov_pos : 0 < coverage P φ := lt_of_lt_of_le (by linarith) hφ.2
    unfold worstSelectiveRiskFrac
    rw [div_le_iff₀ hcov_pos]
    rcases worstExcessMass_attained P fV φ hP hfV hφ.1 hρ0 hρ1 hγ0 with ⟨w, hw, hwρ, hwe⟩
    let fP : X → ℝ := fun x => uPlus γ (fV x) + w x * (1 - uPlus γ (fV x))
    have hmis : MismatchFrac P ρ γ fP fV := by
      refine ⟨?_, hfV, w, hw, hwρ, ?_⟩
      · intro x
        have hu := uPlus_unit (hfV x).1 (hfV x).2 hγ0
        have hw' := hw x
        dsimp only [fP]
        constructor <;> nlinarith
      · intro x
        have hu := uPlus_unit (hfV x).1 (hfV x).2 hγ0
        have hmu := uMinus_le_uPlus (hfV x).1 (hfV x).2 hγ0
        have hw' := hw x
        have hum0 : 0 ≤ uMinus γ (fV x) := le_max_left 0 _
        dsimp only [fP]
        exact ⟨by nlinarith, le_rfl⟩
    have hrisk := hval fP hmis
    have hsplit : P.expect (fun x => fP x * φ x) =
        P.expect (fun x => uPlus γ (fV x) * φ x) +
        P.expect (fun x => (φ x * (1 - uPlus γ (fV x))) * w x) := by
      unfold FinitePMF.expect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [fP]; ring
    linarith
  · rintro ⟨hφ, hle⟩
    have hcov_pos : 0 < coverage P φ := lt_of_lt_of_le (by linarith) hφ.2
    unfold worstSelectiveRiskFrac at hle
    rw [div_le_iff₀ hcov_pos] at hle
    refine ⟨hφ, fun fP hmis => ?_⟩
    rcases hmis with ⟨_, _, w, hw, hwρ, hwbnd⟩
    have hpt : ∀ x : X, fP x * φ x ≤
        uPlus γ (fV x) * φ x + (φ x * (1 - uPlus γ (fV x))) * w x := fun x => by
      have h1 := mul_le_mul_of_nonneg_right (hwbnd x).2 (hφ.1 x).1
      linarith
    have hE := expect_mono P hP hpt
    have hsplit : P.expect (fun x => uPlus γ (fV x) * φ x + (φ x * (1 - uPlus γ (fV x))) * w x) =
        P.expect (fun x => uPlus γ (fV x) * φ x) +
        P.expect (fun x => (φ x * (1 - uPlus γ (fV x))) * w x) := by
      unfold FinitePMF.expect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hwe := worstExcessMass_ge_primal P fV φ w hP hfV hφ.1 hw hwρ hγ0
    linarith

/-! ### 3. Universal Randomized Dilution Law (`Thm 2c-iii`) -/

theorem worstSelectiveRiskFrac_dilution {X : Type} [Fintype X] (P : FinitePMF X)
    (fV φ : X → ℝ) {ρ γ t M_inf : ℝ}
    (hP : P.Valid) (hfV : IsUnitValued fV) (hφ : IsUnitValued φ) (hcov : 0 < coverage P φ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ht : 0 < t) (hM : ∀ x, φ x ≤ M_inf) :
    worstSelectiveRiskFrac P fV (fun x => t * φ x) ρ γ = worstSelectiveRiskFrac P fV φ ρ γ ∧
    worstExcessMass P fV φ ρ γ / coverage P φ ≤ (M_inf / coverage P φ) * ρ * (1 - γ) := by
  have hpos_mul : ∀ y : ℝ, posPart (t * y) = t * posPart y := fun y => by
    unfold posPart
    rw [mul_max_of_nonneg _ _ (le_of_lt ht), mul_zero]
  have hexcess_scale : worstExcessMass P fV (fun x => t * φ x) ρ γ =
      t * worstExcessMass P fV φ ρ γ := by
    set g : X → ℝ := fun x => φ x * (1 - uPlus γ (fV x))
    set gt : X → ℝ := fun x => (t * φ x) * (1 - uPlus γ (fV x))
    have hgt : ∀ x, gt x = t * g x := fun x => by dsimp only [g, gt]; ring
    have hobj : ∀ lam : ℝ,
        ρ * (t * lam) + P.expect (fun x => posPart (gt x - t * lam)) =
        t * (ρ * lam + P.expect (fun x => posPart (g x - lam))) := fun lam => by
      unfold FinitePMF.expect
      have hsum : ∑ x : X, P.prob x * posPart (gt x - t * lam) =
          t * ∑ x : X, P.prob x * posPart (g x - lam) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have : gt x - t * lam = t * (g x - lam) := by rw [hgt x]; ring
        rw [this, hpos_mul]
        ring
      rw [hsum]
      ring
    apply le_antisymm
    · rw [← div_le_iff₀' ht]
      unfold worstExcessMass
      refine Finset.le_inf' _ _ fun lam hlam => ?_
      rw [div_le_iff₀' ht, ← hobj lam]
      have htlam : t * lam ∈ insert (0 : ℝ) (Finset.univ.image gt) := by
        rcases Finset.mem_insert.mp hlam with rfl | h_im
        · rw [mul_zero]; exact Finset.mem_insert_self 0 _
        · rcases Finset.mem_image.mp h_im with ⟨x, hx, rfl⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, hgt x⟩)
      exact Finset.inf'_le _ htlam
    · unfold worstExcessMass
      refine Finset.le_inf' _ _ fun mu hmu => ?_
      have hex : ∃ lam ∈ insert (0 : ℝ) (Finset.univ.image g), mu = t * lam := by
        rcases Finset.mem_insert.mp hmu with rfl | h_im
        · exact ⟨0, Finset.mem_insert_self 0 _, by ring⟩
        · rcases Finset.mem_image.mp h_im with ⟨x, hx, rfl⟩
          exact ⟨g x, Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hx), hgt x⟩
      rcases hex with ⟨lam, hlam, rfl⟩
      rw [hobj lam]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hlam) (le_of_lt ht)
  constructor
  · unfold worstSelectiveRiskFrac
    have hcov_t : coverage P (fun x => t * φ x) = t * coverage P φ := by
      unfold coverage FinitePMF.expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hexp_t : P.expect (fun x => uPlus γ (fV x) * (t * φ x)) =
        t * P.expect (fun x => uPlus γ (fV x) * φ x) := by
      unfold FinitePMF.expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hcov_t, hexp_t, hexcess_scale, ← mul_add, mul_div_mul_left _ _ (ne_of_gt ht)]
  · rcases worstExcessMass_attained P fV φ hP hfV hφ hρ0 hρ1 hγ0 with ⟨w, hw, hwρ, hwe⟩
    have hX_ne : (Finset.univ : Finset X).Nonempty := by
      by_contra h_emp
      rw [Finset.not_nonempty_iff_eq_empty] at h_emp
      have : ∑ x : X, P.prob x = 0 := by rw [h_emp]; simp
      linarith [hP.2]
    rcases hX_ne with ⟨x0, _⟩
    have hM0 : 0 ≤ M_inf := le_trans (hφ x0).1 (hM x0)
    have hpt : ∀ x : X, (φ x * (1 - uPlus γ (fV x))) * w x ≤ M_inf * (1 - γ) * w x := fun x => by
      have hu_ge : γ ≤ uPlus γ (fV x) := le_min hγ1 (by linarith [(hfV x).1])
      have hu_le : uPlus γ (fV x) ≤ 1 := min_le_left _ _
      have hφ0 := (hφ x).1
      have hφM := hM x
      have hw0 := (hw x).1
      have h1 : φ x * (1 - uPlus γ (fV x)) ≤ M_inf * (1 - γ) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 hw0
    have hEw_ub : P.expect (fun x => (φ x * (1 - uPlus γ (fV x))) * w x) ≤
        M_inf * (1 - γ) * ρ := by
      calc
        P.expect (fun x => (φ x * (1 - uPlus γ (fV x))) * w x)
          ≤ P.expect (fun x => M_inf * (1 - γ) * w x) := expect_mono P hP hpt
        _ = M_inf * (1 - γ) * P.expect w := by
            unfold FinitePMF.expect
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ M_inf * (1 - γ) * ρ :=
            mul_le_mul_of_nonneg_left hwρ (mul_nonneg hM0 (by linarith))
    have hnum : worstExcessMass P fV φ ρ γ ≤ M_inf * ρ * (1 - γ) := by linarith
    have hdiv : worstExcessMass P fV φ ρ γ / coverage P φ ≤
        (M_inf * ρ * (1 - γ)) / coverage P φ :=
      div_le_div_of_nonneg_right hnum (le_of_lt hcov)
    have hrhs : (M_inf * ρ * (1 - γ)) / coverage P φ = (M_inf / coverage P φ) * ρ * (1 - γ) := by
      ring
    linarith

/-! ### 4. Universal 2-Bin Refutation of `A3 Prop. 5(c)` (`Thm 2c-iv`) -/

theorem twoBin_refutation {p v2 ρ : ℝ}
    (hp0 : 0 < p) (hpv : p < v2) (hv2 : v2 < 1)
    (hρ_lo : (v2 - p) / (2 * v2) < ρ) (hρ_hi : ρ ≤ (1 - p) / 2) :
    ∃ P : FinitePMF (Fin 3), P.Valid ∧ P.prob = twoBinProbFun p ∧
      let fV := twoBinValFun v2
      let φ10 := fun x => gate2 1 0 (twoBinAssign x)
      let φ01 := fun x => gate2 0 1 (twoBinAssign x)
      let φ11 := fun x => gate2 1 1 (twoBinAssign x)
      let φHE := fun x => gate2 (1 - v2) 1 (twoBinAssign x)
      IsValidGate P (1 / 2) φ10 ∧ IsValidGate P (1 / 2) φ01 ∧
      IsValidGate P (1 / 2) φ11 ∧ IsValidGate P (1 / 2) φHE ∧
      let r10 := worstSelectiveRiskFrac P fV φ10 ρ 0
      let r01 := worstSelectiveRiskFrac P fV φ01 ρ 0
      let r11 := worstSelectiveRiskFrac P fV φ11 ρ 0
      let rHE := worstSelectiveRiskFrac P fV φHE ρ 0
      r10 = p + 2 * ρ ∧
      r01 = v2 + 2 * ρ * (1 - v2) ∧
      r11 = (p + v2) / 2 + ρ ∧
      rHE = ((1 - v2) * p + v2 + 2 * ρ * (1 - v2)) / (2 - v2) ∧
      rHE < r01 ∧ r01 < r10 ∧ rHE < r11 := by
  have hv2_pos : 0 < v2 := lt_trans hp0 hpv
  have hρ_pos : 0 < ρ := lt_trans (div_pos (by linarith) (by linarith)) hρ_lo
  have h2ρv : v2 - p < 2 * ρ * v2 := by
    have h2v : 0 < 2 * v2 := by linarith
    have h := (div_lt_iff₀ h2v).mp hρ_lo
    linarith
  let P : FinitePMF (Fin 3) := ⟨twoBinProbFun p⟩
  have hP_val : P.Valid := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp only [P, twoBinProbFun] <;> linarith
    · rw [Fin.sum_univ_three]; dsimp only [P, twoBinProbFun]; ring
  set fV : Fin 3 → ℝ := twoBinValFun v2
  have huPlus_eq : ∀ x : Fin 3, uPlus 0 (fV x) = fV x := fun x => by
    fin_cases x <;> dsimp only [fV, twoBinValFun] <;> unfold uPlus
    · rw [add_zero]; exact min_eq_right (by norm_num)
    · rw [add_zero]; exact min_eq_left le_rfl
    · rw [add_zero]; exact min_eq_right (le_of_lt hv2)
  have hr10 : worstSelectiveRiskFrac P fV (fun x => gate2 1 0 (twoBinAssign x)) ρ 0 = p + 2 * ρ := by
    set φ : Fin 3 → ℝ := fun x => gate2 1 0 (twoBinAssign x)
    have hcov : coverage P φ = 1 / 2 := by
      unfold coverage FinitePMF.expect; rw [Fin.sum_univ_three]
      dsimp only [P, φ, twoBinProbFun, gate2, twoBinAssign]; ring
    have hbase : P.expect (fun x => uPlus 0 (fV x) * φ x) = p / 2 := by
      unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
      dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]; ring
    have hexcess : worstExcessMass P fV φ ρ 0 = ρ := by
      apply le_antisymm
      · have h1mem : (1 : ℝ) ∈ insert (0 : ℝ)
            (Finset.univ.image (fun x => φ x * (1 - uPlus 0 (fV x)))) := by
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩)
          rw [huPlus_eq]; dsimp only [φ, fV, twoBinValFun, gate2, twoBinAssign]; ring
        have hle := Finset.inf'_le (f := fun lam => ρ * lam +
          P.expect (fun x => posPart (φ x * (1 - uPlus 0 (fV x)) - lam))) h1mem
        have heval : ρ * 1 + P.expect (fun x => posPart (φ x * (1 - uPlus 0 (fV x)) - 1)) = ρ := by
          unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
          dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]
          unfold posPart
          norm_num
        unfold worstExcessMass
        linarith
      · unfold worstExcessMass
        refine Finset.le_inf' _ _ fun lam hlam => ?_
        have hlam_cases : lam = 0 ∨ lam = 1 := by
          rcases Finset.mem_insert.mp hlam with rfl | h_im
          · exact Or.inl rfl
          · rcases Finset.mem_image.mp h_im with ⟨x, _, rfl⟩
            rw [huPlus_eq]
            fin_cases x <;> dsimp only [φ, fV, twoBinValFun, gate2, twoBinAssign]
            · right; ring
            · left; ring
            · left; ring
        unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
        dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]
        unfold posPart
        rcases hlam_cases with rfl | rfl
        · norm_num; linarith
        · norm_num
    unfold worstSelectiveRiskFrac
    rw [hbase, hexcess, hcov]
    ring
  have hr01 : worstSelectiveRiskFrac P fV (fun x => gate2 0 1 (twoBinAssign x)) ρ 0 =
      v2 + 2 * ρ * (1 - v2) := by
    set φ : Fin 3 → ℝ := fun x => gate2 0 1 (twoBinAssign x)
    have hcov : coverage P φ = 1 / 2 := by
      unfold coverage FinitePMF.expect; rw [Fin.sum_univ_three]
      dsimp only [P, φ, twoBinProbFun, gate2, twoBinAssign]; ring
    have hbase : P.expect (fun x => uPlus 0 (fV x) * φ x) = v2 / 2 := by
      unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
      dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]; ring
    have hexcess : worstExcessMass P fV φ ρ 0 = ρ * (1 - v2) := by
      apply le_antisymm
      · have hmem : (1 - v2 : ℝ) ∈ insert (0 : ℝ)
            (Finset.univ.image (fun x => φ x * (1 - uPlus 0 (fV x)))) := by
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, ?_⟩)
          rw [huPlus_eq]; dsimp only [φ, fV, twoBinValFun, gate2, twoBinAssign]; ring
        have hle := Finset.inf'_le (f := fun lam => ρ * lam +
          P.expect (fun x => posPart (φ x * (1 - uPlus 0 (fV x)) - lam))) hmem
        have heval : ρ * (1 - v2) +
            P.expect (fun x => posPart (φ x * (1 - uPlus 0 (fV x)) - (1 - v2))) = ρ * (1 - v2) := by
          unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
          dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]
          unfold posPart
          have h1 : max (0 : ℝ) (0 * (1 - 0) - (1 - v2)) = 0 := max_eq_left (by linarith)
          have h2 : max (0 : ℝ) (0 * (1 - 1) - (1 - v2)) = 0 := max_eq_left (by linarith)
          have h3 : max (0 : ℝ) (1 * (1 - v2) - (1 - v2)) = 0 := max_eq_left (by linarith)
          rw [h1, h2, h3]; ring
        unfold worstExcessMass
        linarith
      · unfold worstExcessMass
        refine Finset.le_inf' _ _ fun lam hlam => ?_
        have hlam_cases : lam = 0 ∨ lam = 1 - v2 := by
          rcases Finset.mem_insert.mp hlam with rfl | h_im
          · exact Or.inl rfl
          · rcases Finset.mem_image.mp h_im with ⟨x, _, rfl⟩
            rw [huPlus_eq]
            fin_cases x <;> dsimp only [φ, fV, twoBinValFun, gate2, twoBinAssign]
            · left; ring
            · left; ring
            · right; ring
        unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
        dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]
        unfold posPart
        rcases hlam_cases with rfl | rfl
        · have h3 : max (0 : ℝ) (1 * (1 - v2) - 0) = 1 - v2 := by rw [max_eq_right (by linarith)]; ring
          have h1 : max (0 : ℝ) (0 * (1 - 0) - 0) = 0 := by norm_num
          have h2 : max (0 : ℝ) (0 * (1 - 1) - 0) = 0 := by norm_num
          rw [h1, h2, h3]; nlinarith
        · have h1 : max (0 : ℝ) (0 * (1 - 0) - (1 - v2)) = 0 := max_eq_left (by linarith)
          have h2 : max (0 : ℝ) (0 * (1 - 1) - (1 - v2)) = 0 := max_eq_left (by linarith)
          have h3 : max (0 : ℝ) (1 * (1 - v2) - (1 - v2)) = 0 := max_eq_left (by linarith)
          rw [h1, h2, h3]; linarith
    unfold worstSelectiveRiskFrac
    rw [hbase, hexcess, hcov]
    ring
  have hr11 : worstSelectiveRiskFrac P fV (fun x => gate2 1 1 (twoBinAssign x)) ρ 0 =
      (p + v2) / 2 + ρ := by
    set φ : Fin 3 → ℝ := fun x => gate2 1 1 (twoBinAssign x)
    have hcov : coverage P φ = 1 := by
      unfold coverage FinitePMF.expect; rw [Fin.sum_univ_three]
      dsimp only [P, φ, twoBinProbFun, gate2, twoBinAssign]; ring
    have hbase : P.expect (fun x => uPlus 0 (fV x) * φ x) = (p + v2) / 2 := by
      unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
      dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]; ring
    have hexcess : worstExcessMass P fV φ ρ 0 = ρ := by
      apply le_antisymm
      · have h1mem : (1 : ℝ) ∈ insert (0 : ℝ)
            (Finset.univ.image (fun x => φ x * (1 - uPlus 0 (fV x)))) := by
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩)
          rw [huPlus_eq]; dsimp only [φ, fV, twoBinValFun, gate2, twoBinAssign]; ring
        have hle := Finset.inf'_le (f := fun lam => ρ * lam +
          P.expect (fun x => posPart (φ x * (1 - uPlus 0 (fV x)) - lam))) h1mem
        have heval : ρ * 1 + P.expect (fun x => posPart (φ x * (1 - uPlus 0 (fV x)) - 1)) = ρ := by
          unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
          dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]
          unfold posPart
          have h1 : max (0 : ℝ) (1 * (1 - 0) - 1) = 0 := max_eq_left (by norm_num)
          have h2 : max (0 : ℝ) (1 * (1 - 1) - 1) = 0 := max_eq_left (by norm_num)
          have h3 : max (0 : ℝ) (1 * (1 - v2) - 1) = 0 := max_eq_left (by linarith)
          rw [h1, h2, h3]; ring
        unfold worstExcessMass
        linarith
      · unfold worstExcessMass
        refine Finset.le_inf' _ _ fun lam hlam => ?_
        have hlam_cases : lam = 0 ∨ lam = 1 ∨ lam = 1 - v2 := by
          rcases Finset.mem_insert.mp hlam with rfl | h_im
          · exact Or.inl rfl
          · rcases Finset.mem_image.mp h_im with ⟨x, _, rfl⟩
            rw [huPlus_eq]
            fin_cases x <;> dsimp only [φ, fV, twoBinValFun, gate2, twoBinAssign]
            · right; left; ring
            · left; ring
            · right; right; ring
        unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
        dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]
        unfold posPart
        rcases hlam_cases with rfl | rfl | rfl
        · have h1 : max (0 : ℝ) (1 * (1 - 0) - 0) = 1 := by norm_num
          have h2 : max (0 : ℝ) (1 * (1 - 1) - 0) = 0 := by norm_num
          have h3 : max (0 : ℝ) (1 * (1 - v2) - 0) = 1 - v2 := by rw [max_eq_right (by linarith)]; ring
          rw [h1, h2, h3]; linarith
        · have h1 : max (0 : ℝ) (1 * (1 - 0) - 1) = 0 := by norm_num
          have h2 : max (0 : ℝ) (1 * (1 - 1) - 1) = 0 := by norm_num
          have h3 : max (0 : ℝ) (1 * (1 - v2) - 1) = 0 := max_eq_left (by linarith)
          rw [h1, h2, h3]; linarith
        · have h1 : max (0 : ℝ) (1 * (1 - 0) - (1 - v2)) = v2 := by rw [max_eq_right (by linarith)]; ring
          have h2 : max (0 : ℝ) (1 * (1 - 1) - (1 - v2)) = 0 := max_eq_left (by linarith)
          have h3 : max (0 : ℝ) (1 * (1 - v2) - (1 - v2)) = 0 := max_eq_left (by linarith)
          rw [h1, h2, h3]; nlinarith
    unfold worstSelectiveRiskFrac
    rw [hbase, hexcess, hcov, div_one]
  have hrHE : worstSelectiveRiskFrac P fV (fun x => gate2 (1 - v2) 1 (twoBinAssign x)) ρ 0 =
      ((1 - v2) * p + v2 + 2 * ρ * (1 - v2)) / (2 - v2) := by
    set φ : Fin 3 → ℝ := fun x => gate2 (1 - v2) 1 (twoBinAssign x)
    have hcov : coverage P φ = (2 - v2) / 2 := by
      unfold coverage FinitePMF.expect; rw [Fin.sum_univ_three]
      dsimp only [P, φ, twoBinProbFun, gate2, twoBinAssign]; ring
    have hbase : P.expect (fun x => uPlus 0 (fV x) * φ x) = ((1 - v2) * p + v2) / 2 := by
      unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
      dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]; ring
    have hexcess : worstExcessMass P fV φ ρ 0 = ρ * (1 - v2) := by
      apply le_antisymm
      · have hmem : (1 - v2 : ℝ) ∈ insert (0 : ℝ)
            (Finset.univ.image (fun x => φ x * (1 - uPlus 0 (fV x)))) := by
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, ?_⟩)
          rw [huPlus_eq]; dsimp only [φ, fV, twoBinValFun, gate2, twoBinAssign]; ring
        have hle := Finset.inf'_le (f := fun lam => ρ * lam +
          P.expect (fun x => posPart (φ x * (1 - uPlus 0 (fV x)) - lam))) hmem
        have heval : ρ * (1 - v2) +
            P.expect (fun x => posPart (φ x * (1 - uPlus 0 (fV x)) - (1 - v2))) = ρ * (1 - v2) := by
          unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
          dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]
          unfold posPart
          have h1 : max (0 : ℝ) ((1 - v2) * (1 - 0) - (1 - v2)) = 0 := max_eq_left (by linarith)
          have h2 : max (0 : ℝ) ((1 - v2) * (1 - 1) - (1 - v2)) = 0 := max_eq_left (by linarith)
          have h3 : max (0 : ℝ) (1 * (1 - v2) - (1 - v2)) = 0 := max_eq_left (by linarith)
          rw [h1, h2, h3]; ring
        unfold worstExcessMass
        linarith
      · unfold worstExcessMass
        refine Finset.le_inf' _ _ fun lam hlam => ?_
        have hlam_cases : lam = 0 ∨ lam = 1 - v2 := by
          rcases Finset.mem_insert.mp hlam with rfl | h_im
          · exact Or.inl rfl
          · rcases Finset.mem_image.mp h_im with ⟨x, _, rfl⟩
            rw [huPlus_eq]
            fin_cases x <;> dsimp only [φ, fV, twoBinValFun, gate2, twoBinAssign]
            · right; ring
            · left; ring
            · right; ring
        unfold FinitePMF.expect; simp_rw [huPlus_eq]; rw [Fin.sum_univ_three]
        dsimp only [P, φ, fV, twoBinProbFun, twoBinValFun, gate2, twoBinAssign]
        unfold posPart
        rcases hlam_cases with rfl | rfl
        · have h1 : max (0 : ℝ) ((1 - v2) * (1 - 0) - 0) = 1 - v2 := by rw [max_eq_right (by linarith)]; ring
          have h2 : max (0 : ℝ) ((1 - v2) * (1 - 1) - 0) = 0 := by simp
          have h3 : max (0 : ℝ) (1 * (1 - v2) - 0) = 1 - v2 := by rw [max_eq_right (by linarith)]; ring
          rw [h1, h2, h3]; nlinarith
        · have h1 : max (0 : ℝ) ((1 - v2) * (1 - 0) - (1 - v2)) = 0 := max_eq_left (by linarith)
          have h2 : max (0 : ℝ) ((1 - v2) * (1 - 1) - (1 - v2)) = 0 := max_eq_left (by linarith)
          have h3 : max (0 : ℝ) (1 * (1 - v2) - (1 - v2)) = 0 := max_eq_left (by linarith)
          rw [h1, h2, h3]; linarith
    unfold worstSelectiveRiskFrac
    rw [hbase, hexcess, hcov]
    have h2v : (2 - v2 : ℝ) ≠ 0 := by linarith
    field_simp [h2v]
  have hg10 : IsValidGate P (1 / 2) (fun x => gate2 1 0 (twoBinAssign x)) := by
    refine ⟨fun i => by fin_cases i <;> dsimp only [gate2, twoBinAssign] <;> norm_num, ?_⟩
    unfold coverage FinitePMF.expect; rw [Fin.sum_univ_three]
    dsimp only [P, twoBinProbFun, gate2, twoBinAssign]; linarith
  have hg01 : IsValidGate P (1 / 2) (fun x => gate2 0 1 (twoBinAssign x)) := by
    refine ⟨fun i => by fin_cases i <;> dsimp only [gate2, twoBinAssign] <;> norm_num, ?_⟩
    unfold coverage FinitePMF.expect; rw [Fin.sum_univ_three]
    dsimp only [P, twoBinProbFun, gate2, twoBinAssign]; linarith
  have hg11 : IsValidGate P (1 / 2) (fun x => gate2 1 1 (twoBinAssign x)) := by
    refine ⟨fun i => by fin_cases i <;> dsimp only [gate2, twoBinAssign] <;> norm_num, ?_⟩
    unfold coverage FinitePMF.expect; rw [Fin.sum_univ_three]
    dsimp only [P, twoBinProbFun, gate2, twoBinAssign]; linarith
  have hgHE : IsValidGate P (1 / 2) (fun x => gate2 (1 - v2) 1 (twoBinAssign x)) := by
    refine ⟨fun i => by fin_cases i <;> dsimp only [gate2, twoBinAssign] <;> constructor <;> linarith, ?_⟩
    unfold coverage FinitePMF.expect; rw [Fin.sum_univ_three]
    dsimp only [P, twoBinProbFun, gate2, twoBinAssign]; linarith
  refine ⟨P, hP_val, rfl, hg10, hg01, hg11, hgHE, hr10, hr01, hr11, hrHE, ?_, ?_, ?_⟩
  · rw [hrHE, hr01]
    have h2v : 0 < 2 - v2 := by linarith
    rw [div_lt_iff₀ h2v]
    have hpos1 : 0 < (1 - v2) * (v2 - p) := mul_pos (by linarith) (by linarith)
    have hpos2 : 0 < 2 * ρ * (1 - v2) ^ 2 := by positivity
    nlinarith
  · rw [hr01, hr10]
    linarith
  · rw [hrHE, hr11]
    have h2v : 0 < 2 - v2 := by linarith
    rw [div_lt_iff₀ h2v]
    have h2ρ_gt : v2 - p < 2 * ρ := by nlinarith
    nlinarith

/-! ### 5. Complete Assembly of `MainTheorem2Spec` -/

/-- Full proof of **Main Theorem 2** (`MainTheorem2Spec` from `SelectiveEval/Statement.lean`). -/
theorem mainTheorem2_proved : MainTheorem2Spec := by
  refine ⟨mainTheorem2a_proved, mainTheorem2b_proved.1, mainTheorem2b_proved.2,
    farkas_strong_iff, ?_, ?_, ?_⟩
  · intro X _ K P fV bin α β ρ γ φBin hP hfV _ _ _ hβ1 hρ0 hρ1 hγ0 _
    exact ⟨kBinRobustAlphaValid_iff_lpFeasible P fV bin φBin hP hfV hρ0 hρ1 hγ0,
      kBinRobustAlphaValid_iff_worstSelectiveRiskFrac P fV bin φBin hP hfV hβ1 hρ0 hρ1 hγ0⟩
  · intro X _ P fV φ ρ γ t M_inf hP hfV hφ hcov hρ0 hρ1 hγ0 hγ1 ht hM
    exact worstSelectiveRiskFrac_dilution P fV φ hP hfV hφ hcov hρ0 hρ1 hγ0 hγ1 ht hM
  · intro p v2 ρ hp0 hpv hv2 hρ_lo hρ_hi
    exact twoBin_refutation hp0 hpv hv2 hρ_lo hρ_hi

end

end SelectiveEval
