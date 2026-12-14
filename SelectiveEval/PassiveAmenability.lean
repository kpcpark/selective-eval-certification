module

public import SelectiveEval.Statement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certifiable Black-Box Selective Evaluation
## Module 6: Contaminated Passive Selective Amenability & Unseen-Tail Sensitivity

Proves **Main Theorem 3(a)** from `SelectiveEval/Statement.lean`:
1. Exact product-distribution simplex lemmas (`passive_prodProb_nonneg`, `passive_prodProb_sum_eq_one`)
   and seen/unseen probability mass decomposition (`setProb_add_unseenTailMass`).
2. Constructive fractional abstention coupling (`tailCouplingGate`) on `sampleSupport S`
   proving the exact `1 / (1 - β)` passive contaminated selective amenability tightening
   extending Talwar (`arXiv:2611.10996v1`, `Thm. 9`).
3. Matching unseen-tail selective-risk sensitivity upper bound `min 1 (t(U) / (1 - β))`
   with zero `0 / 0` edge cases.
-/

namespace SelectiveEval

@[expose] public section

open Finset

/-! ### 1. Product Mass, Unseen Tail Mass & Selective Indicator-Loss Bounds -/

theorem passive_prodProb_nonneg {X : Type} [Fintype X] (D : FinitePMF X) (k : ℕ)
    (hD : D.Valid) (S : Fin k → X) :
    0 ≤ D.prodProb k S := by
  unfold FinitePMF.prodProb
  exact Finset.prod_nonneg fun i _ => hD.1 (S i)

theorem passive_prodProb_sum_eq_one {X : Type} [Fintype X] (D : FinitePMF X) (k : ℕ)
    (hD : D.Valid) :
    ∑ S : Fin k → X, D.prodProb k S = 1 := by
  unfold FinitePMF.prodProb
  rw [← Fintype.prod_sum (fun (_ : Fin k) (x : X) => D.prob x)]
  simp [hD.2]

theorem setProb_add_unseenTailMass {X : Type} [Fintype X] [DecidableEq X]
    (D : FinitePMF X) (U : Finset X) (hD : D.Valid) :
    D.setProb U + unseenTailMass D U = 1 ∧
    0 ≤ D.setProb U ∧ 0 ≤ unseenTailMass D U ∧ unseenTailMass D U ≤ 1 := by
  have hsum : D.setProb U + unseenTailMass D U = 1 := by
    unfold unseenTailMass FinitePMF.setProb
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    have hunion : U ∪ (Finset.univ \ U) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U)
    rw [hunion, hD.2]
  have hU0 : 0 ≤ D.setProb U := Finset.sum_nonneg fun x _ => hD.1 x
  have ht0 : 0 ≤ unseenTailMass D U := Finset.sum_nonneg fun x _ => hD.1 x
  exact ⟨hsum, hU0, ht0, by linarith⟩

theorem indLoss_unit {X : Type} (c f : X → Bool) (x : X) :
    0 ≤ indLoss c f x ∧ indLoss c f x ≤ 1 := by
  unfold indLoss
  split_ifs <;> constructor <;> norm_num

theorem selectiveRisk_unit {X : Type} [Fintype X] (D : FinitePMF X) (c f : X → Bool)
    (φ : X → ℝ) {β : ℝ} (hD : D.Valid) (_hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hφ : IsValidGate D β φ) :
    0 ≤ selectiveRisk D (indLoss c f) φ ∧ selectiveRisk D (indLoss c f) φ ≤ 1 := by
  have hcov_pos : 0 < coverage D φ := lt_of_lt_of_le (by linarith) hφ.2
  unfold selectiveRisk
  constructor
  · refine div_nonneg ?_ (le_of_lt hcov_pos)
    refine Finset.sum_nonneg fun x _ => ?_
    exact mul_nonneg (mul_nonneg (hD.1 x) (indLoss_unit c f x).1) (hφ.1 x).1
  · rw [div_le_one hcov_pos]
    unfold coverage FinitePMF.expect
    refine Finset.sum_le_sum fun x _ => ?_
    have hpx : 0 ≤ D.prob x := hD.1 x
    have hφx : 0 ≤ φ x := (hφ.1 x).1
    have hloss : indLoss c f x ≤ 1 := (indLoss_unit c f x).2
    have h1 : D.prob x * indLoss c f x ≤ D.prob x := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hφx

/-! ### 2. Constructive Fractional Abstention Coupling & Passive Amenability Tightening (`Thm 3a-i`) -/

/-- Explicit fractional abstention gate placing full mass `1` on unseen points `univ \ U`
and uniform compensating weight on `U` so total coverage is `max (1 - β) (unseenTailMass D U)`. -/
noncomputable def tailCouplingGate {X : Type} [Fintype X] [DecidableEq X]
    (D : FinitePMF X) (β : ℝ) (U : Finset X) : X → ℝ :=
  let t := unseenTailMass D U
  fun x => if x ∈ U then (if 1 - β ≤ t then 0 else ((1 - β) - t) / (1 - t)) else 1

theorem tailCouplingGate_props {X : Type} [Fintype X] [DecidableEq X]
    (D : FinitePMF X) (c : X → Bool) (U : Finset X) {β : ℝ}
    (hD : D.Valid) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let φ := tailCouplingGate D β U
    let f1 : X → Bool := fun x => if x ∈ U then c x else !(c x)
    IsValidGate D β φ ∧
    selectiveRisk D (indLoss c c) φ = 0 ∧
    selectiveRisk D (indLoss c f1) φ = min 1 (unseenTailMass D U / (1 - β)) := by
  dsimp only
  set t := unseenTailMass D U
  set φ := tailCouplingGate D β U
  set f1 : X → Bool := fun x => if x ∈ U then c x else !(c x)
  have ⟨hUt, hU0, ht0, ht1⟩ := setProb_add_unseenTailMass D U hD
  have h1β : 0 < 1 - β := by linarith
  have hnum_f1 : ∑ x : X, D.prob x * indLoss c f1 x * φ x = t := by
    have hsplit : ∑ x : X, D.prob x * indLoss c f1 x * φ x =
        (∑ x ∈ U, D.prob x * indLoss c f1 x * φ x) +
        (∑ x ∈ Finset.univ \ U, D.prob x * indLoss c f1 x * φ x) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    rw [hsplit]
    have hUzero : ∑ x ∈ U, D.prob x * indLoss c f1 x * φ x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hloss : indLoss c f1 x = 0 := by
        unfold indLoss; dsimp only [f1]; simp [hx]
      rw [hloss]; ring
    have hCeq : ∑ x ∈ Finset.univ \ U, D.prob x * indLoss c f1 x * φ x = t := by
      have hcongr : ∑ x ∈ Finset.univ \ U, D.prob x * indLoss c f1 x * φ x =
          ∑ x ∈ Finset.univ \ U, D.prob x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hnotU : x ∉ U := (Finset.mem_sdiff.mp hx).2
        have hloss : indLoss c f1 x = 1 := by
          unfold indLoss; dsimp only [f1]
          simp only [hnotU, ite_false, Bool.not_eq_self, ite_false]
        have hφ1 : φ x = 1 := by
          dsimp only [φ, tailCouplingGate]
          simp [hnotU]
        rw [hloss, hφ1]; ring
      rw [hcongr]
      rfl
    rw [hUzero, zero_add, hCeq]
  have hrisk_c : selectiveRisk D (indLoss c c) φ = 0 := by
    unfold selectiveRisk
    have hzero : ∑ x : X, D.prob x * indLoss c c x * φ x = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      unfold indLoss; simp
    rw [hzero, zero_div]
  by_cases hcase : 1 - β ≤ unseenTailMass D U
  · have hφ_unit : IsUnitValued φ := fun x => by
      dsimp only [φ, tailCouplingGate]
      by_cases hx : x ∈ U
      · simp [hx, hcase]
      · simp [hx]
    have hcov : coverage D φ = t := by
      unfold coverage FinitePMF.expect
      rw [← Finset.union_sdiff_of_subset (Finset.subset_univ U),
        Finset.sum_union Finset.disjoint_sdiff]
      have h1 : ∑ x ∈ U, D.prob x * φ x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        dsimp only [φ, tailCouplingGate]; simp [hx, hcase]
      have h2 : ∑ x ∈ Finset.univ \ U, D.prob x * φ x = t := by
        have hcongr : ∑ x ∈ Finset.univ \ U, D.prob x * φ x = ∑ x ∈ Finset.univ \ U, D.prob x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hnotU : x ∉ U := (Finset.mem_sdiff.mp hx).2
          dsimp only [φ, tailCouplingGate]; simp [hnotU]
        rw [hcongr]; rfl
      rw [h1, zero_add, h2]
    refine ⟨⟨hφ_unit, by linarith⟩, hrisk_c, ?_⟩
    unfold selectiveRisk
    rw [hnum_f1, hcov]
    have ht_pos : 0 < t := lt_of_lt_of_le h1β hcase
    rw [div_self (ne_of_gt ht_pos)]
    symm
    exact min_eq_left (by rwa [one_le_div h1β])
  · push Not at hcase
    have h1t_pos : 0 < 1 - t := by linarith
    set θ : ℝ := ((1 - β) - t) / (1 - t)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt h1t_pos)
    have hθ1 : θ ≤ 1 := by rw [div_le_one h1t_pos]; linarith
    have hnot : ¬ (1 - β ≤ unseenTailMass D U) := not_le.mpr hcase
    have hφ_unit : IsUnitValued φ := fun x => by
      dsimp only [φ, tailCouplingGate]
      by_cases hx : x ∈ U
      · simp only [hx, ite_true, hnot, ite_false]
        exact ⟨hθ0, hθ1⟩
      · simp [hx]
    have hcov : coverage D φ = 1 - β := by
      unfold coverage FinitePMF.expect
      rw [← Finset.union_sdiff_of_subset (Finset.subset_univ U),
        Finset.sum_union Finset.disjoint_sdiff]
      have h1 : ∑ x ∈ U, D.prob x * φ x = D.setProb U * θ := by
        unfold FinitePMF.setProb
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        dsimp only [φ, tailCouplingGate, θ, t]
        simp only [hx, ite_true, hnot, ite_false]
      have h2 : ∑ x ∈ Finset.univ \ U, D.prob x * φ x = t := by
        have hcongr : ∑ x ∈ Finset.univ \ U, D.prob x * φ x = ∑ x ∈ Finset.univ \ U, D.prob x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hnotU : x ∉ U := (Finset.mem_sdiff.mp hx).2
          dsimp only [φ, tailCouplingGate]; simp [hnotU]
        rw [hcongr]; rfl
      rw [h1, h2]
      have hDU : D.setProb U = 1 - t := by linarith
      rw [hDU]
      dsimp only [θ]
      field_simp [ne_of_gt h1t_pos]
      ring
    refine ⟨⟨hφ_unit, le_of_eq hcov.symm⟩, hrisk_c, ?_⟩
    unfold selectiveRisk
    rw [hnum_f1, hcov]
    symm
    exact min_eq_right (le_of_lt ((div_lt_one h1β).mpr hcase))

theorem passive_selective_amenability_tightening {X : Type} [Fintype X] [DecidableEq X]
    (D : FinitePMF X) (c : X → Bool) (k : ℕ) {β err : ℝ}
    (E : (Fin k → X) → (Fin k → Bool) → (X → ℝ) → ℝ)
    (hD : D.Valid) (_hk : 1 ≤ k) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hE : ∀ (fAdv : (Fin k → X) → X → Bool) (φAdv : (Fin k → X) → X → ℝ),
      (∀ S, IsValidGate D β (φAdv S)) →
      (∑ S : Fin k → X, D.prodProb k S *
        |E S (fun i => fAdv S (S i)) (φAdv S) - selectiveRisk D (indLoss c (fAdv S)) (φAdv S)|) ≤ err) :
    (∑ S : Fin k → X, D.prodProb k S *
      min 1 (unseenTailMass D (sampleSupport S) / (1 - β))) ≤ 2 * err ∧
    (err < 1 / 2 → ∃ U : Finset X, U.card ≤ k ∧ unseenTailMass D U ≤ 2 * (1 - β) * err) := by
  let φAdv : (Fin k → X) → X → ℝ := fun S => tailCouplingGate D β (sampleSupport S)
  let fAdv0 : (Fin k → X) → X → Bool := fun _ => c
  let fAdv1 : (Fin k → X) → X → Bool := fun S x => if x ∈ sampleSupport S then c x else !(c x)
  have hvalid : ∀ S, IsValidGate D β (φAdv S) := fun S =>
    (tailCouplingGate_props D c (sampleSupport S) hD hβ0 hβ1).1
  have hE0 := hE fAdv0 φAdv hvalid
  have hE1 := hE fAdv1 φAdv hvalid
  have hsame_obs : ∀ S : Fin k → X, (fun i => fAdv1 S (S i)) = (fun i => fAdv0 S (S i)) := by
    intro S
    funext i
    dsimp only [fAdv1, fAdv0]
    have hmem : S i ∈ sampleSupport S :=
      Finset.mem_image_of_mem S (Finset.mem_univ i)
    simp [hmem]
  have havg : (∑ S : Fin k → X, D.prodProb k S *
      min 1 (unseenTailMass D (sampleSupport S) / (1 - β))) ≤ 2 * err := by
    have hpt : ∀ S : Fin k → X,
        D.prodProb k S * min 1 (unseenTailMass D (sampleSupport S) / (1 - β)) ≤
        D.prodProb k S * |E S (fun i => fAdv0 S (S i)) (φAdv S) -
          selectiveRisk D (indLoss c (fAdv0 S)) (φAdv S)| +
        D.prodProb k S * |E S (fun i => fAdv1 S (S i)) (φAdv S) -
          selectiveRisk D (indLoss c (fAdv1 S)) (φAdv S)| := by
      intro S
      have hpr := tailCouplingGate_props D c (sampleSupport S) hD hβ0 hβ1
      have h0 : selectiveRisk D (indLoss c (fAdv0 S)) (φAdv S) = 0 := hpr.2.1
      have h1 : selectiveRisk D (indLoss c (fAdv1 S)) (φAdv S) =
          min 1 (unseenTailMass D (sampleSupport S) / (1 - β)) := hpr.2.2
      have hm_nn : 0 ≤ min 1 (unseenTailMass D (sampleSupport S) / (1 - β)) := by
        refine le_min (by norm_num) (div_nonneg ?_ (by linarith))
        exact (setProb_add_unseenTailMass D (sampleSupport S) hD).2.2.1
      have htri : min 1 (unseenTailMass D (sampleSupport S) / (1 - β)) ≤
          |E S (fun i => fAdv0 S (S i)) (φAdv S) - selectiveRisk D (indLoss c (fAdv0 S)) (φAdv S)| +
          |E S (fun i => fAdv1 S (S i)) (φAdv S) - selectiveRisk D (indLoss c (fAdv1 S)) (φAdv S)| := by
        rw [h0, h1, hsame_obs S, sub_zero]
        have htri2 := abs_sub_le (min 1 (unseenTailMass D (sampleSupport S) / (1 - β)))
          (E S (fun i => fAdv0 S (S i)) (φAdv S)) 0
        rw [sub_zero, sub_zero, abs_of_nonneg hm_nn, abs_sub_comm (min 1 _) (E S _ _)] at htri2
        linarith
      have hpp := passive_prodProb_nonneg D k hD S
      nlinarith
    calc
      ∑ S : Fin k → X, D.prodProb k S * min 1 (unseenTailMass D (sampleSupport S) / (1 - β))
        ≤ ∑ S : Fin k → X,
            (D.prodProb k S * |E S (fun i => fAdv0 S (S i)) (φAdv S) -
              selectiveRisk D (indLoss c (fAdv0 S)) (φAdv S)| +
             D.prodProb k S * |E S (fun i => fAdv1 S (S i)) (φAdv S) -
              selectiveRisk D (indLoss c (fAdv1 S)) (φAdv S)|) :=
          Finset.sum_le_sum fun S _ => hpt S
      _ = (∑ S : Fin k → X, D.prodProb k S * |E S (fun i => fAdv0 S (S i)) (φAdv S) -
            selectiveRisk D (indLoss c (fAdv0 S)) (φAdv S)|) +
          (∑ S : Fin k → X, D.prodProb k S * |E S (fun i => fAdv1 S (S i)) (φAdv S) -
            selectiveRisk D (indLoss c (fAdv1 S)) (φAdv S)|) := Finset.sum_add_distrib
      _ ≤ err + err := add_le_add hE0 hE1
      _ = 2 * err := by ring
  refine ⟨havg, fun herr => ?_⟩
  have hex_S : ∃ S0 : Fin k → X,
      min 1 (unseenTailMass D (sampleSupport S0) / (1 - β)) ≤ 2 * err := by
    by_contra hall
    push Not at hall
    have hsum1 := passive_prodProb_sum_eq_one D k hD
    have hex_pos : ∃ S_pos : Fin k → X, 0 < D.prodProb k S_pos := by
      by_contra hno
      push Not at hno
      have hzero : ∑ S : Fin k → X, D.prodProb k S = 0 :=
        Finset.sum_eq_zero fun S _ => le_antisymm (hno S) (passive_prodProb_nonneg D k hD S)
      linarith
    rcases hex_pos with ⟨S_pos, hS_pos⟩
    have hlt : ∑ S : Fin k → X, D.prodProb k S * (2 * err) <
        ∑ S : Fin k → X, D.prodProb k S *
          min 1 (unseenTailMass D (sampleSupport S) / (1 - β)) := by
      refine Finset.sum_lt_sum ?_ ⟨S_pos, Finset.mem_univ S_pos, ?_⟩
      · intro S _
        exact mul_le_mul_of_nonneg_left (le_of_lt (hall S)) (passive_prodProb_nonneg D k hD S)
      · exact mul_lt_mul_of_pos_left (hall S_pos) hS_pos
    have hlhs : ∑ S : Fin k → X, D.prodProb k S * (2 * err) = 2 * err := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    linarith
  rcases hex_S with ⟨S0, hS0⟩
  refine ⟨sampleSupport S0, ?_, ?_⟩
  · unfold sampleSupport
    exact le_trans Finset.card_image_le (by simp)
  · have hlt1 : min 1 (unseenTailMass D (sampleSupport S0) / (1 - β)) < 1 := by linarith
    have hdiv_le : unseenTailMass D (sampleSupport S0) / (1 - β) ≤ 2 * err := by
      by_cases h1 : 1 ≤ unseenTailMass D (sampleSupport S0) / (1 - β)
      · rw [min_eq_left h1] at hlt1
        exact absurd hlt1 (lt_irrefl 1)
      · push Not at h1
        rwa [min_eq_right (le_of_lt h1)] at hS0
    have h1β : 0 < 1 - β := by linarith
    have hmul := (div_le_iff₀ h1β).mp hdiv_le
    linarith

/-! ### 3. Matching Unseen-Tail Sensitivity Upper Bound (`Thm 3a-ii`) -/

theorem selectiveRisk_unseen_tail_sensitivity {X : Type} [Fintype X] [DecidableEq X]
    (D : FinitePMF X) (c f f' : X → Bool) (φ : X → ℝ) (U : Finset X) {β : ℝ}
    (hD : D.Valid) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hφ : IsValidGate D β φ)
    (hagree : ∀ x ∈ U, f x = f' x) :
    |selectiveRisk D (indLoss c f) φ - selectiveRisk D (indLoss c f') φ| ≤
      min 1 (unseenTailMass D U / (1 - β)) := by
  have h1β : 0 < 1 - β := by linarith
  have hcov_pos : 0 < coverage D φ := lt_of_lt_of_le h1β hφ.2
  rw [le_min_iff]
  constructor
  · have hr1 := selectiveRisk_unit D c f φ hD hβ0 hβ1 hφ
    have hr2 := selectiveRisk_unit D c f' φ hD hβ0 hβ1 hφ
    rw [abs_le]
    constructor <;> linarith
  · unfold selectiveRisk
    rw [← sub_div, abs_div, abs_of_pos hcov_pos]
    have hnum_eq : (∑ x : X, D.prob x * indLoss c f x * φ x) -
        (∑ x : X, D.prob x * indLoss c f' x * φ x) =
        ∑ x : X, D.prob x * (indLoss c f x - indLoss c f' x) * φ x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hnum_eq]
    have hnum_le : |∑ x : X, D.prob x * (indLoss c f x - indLoss c f' x) * φ x| ≤
        unseenTailMass D U := by
      calc
        |∑ x : X, D.prob x * (indLoss c f x - indLoss c f' x) * φ x|
          ≤ ∑ x : X, |D.prob x * (indLoss c f x - indLoss c f' x) * φ x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = (∑ x ∈ U, |D.prob x * (indLoss c f x - indLoss c f' x) * φ x|) +
            (∑ x ∈ Finset.univ \ U, |D.prob x * (indLoss c f x - indLoss c f' x) * φ x|) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.subset_univ U)]
        _ = ∑ x ∈ Finset.univ \ U, |D.prob x * (indLoss c f x - indLoss c f' x) * φ x| := by
            have hU0 : ∑ x ∈ U, |D.prob x * (indLoss c f x - indLoss c f' x) * φ x| = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have heq : indLoss c f x = indLoss c f' x := by
                unfold indLoss; rw [hagree x hx]
              rw [heq, sub_self, mul_zero, zero_mul, abs_zero]
            rw [hU0, zero_add]
        _ ≤ ∑ x ∈ Finset.univ \ U, D.prob x := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hD.1 x), abs_of_nonneg (hφ.1 x).1]
            have hdiff1 : |indLoss c f x - indLoss c f' x| ≤ 1 := by
              have h1 := indLoss_unit c f x
              have h2 := indLoss_unit c f' x
              rw [abs_le]; constructor <;> linarith
            have hφ1 := (hφ.1 x).2
            have hpx := hD.1 x
            have habs0 : 0 ≤ |indLoss c f x - indLoss c f' x| := abs_nonneg _
            have h1 : D.prob x * |indLoss c f x - indLoss c f' x| ≤ D.prob x := by nlinarith
            exact le_trans (mul_le_mul_of_nonneg_left hφ1 (mul_nonneg hpx habs0)) (by linarith)
        _ = unseenTailMass D U := rfl
    have ht0 : 0 ≤ unseenTailMass D U := (setProb_add_unseenTailMass D U hD).2.2.1
    calc
      |∑ x : X, D.prob x * (indLoss c f x - indLoss c f' x) * φ x| / coverage D φ
        ≤ unseenTailMass D U / coverage D φ :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hcov_pos)
      _ ≤ unseenTailMass D U / (1 - β) :=
          div_le_div_of_nonneg_left ht0 h1β hφ.2

/-! ### 4. Assembly of Main Theorem 3(a) -/

/-- Complete proof of **Main Theorem 3(a)** (`MainTheorem3Spec` first two conjuncts). -/
theorem mainTheorem3a_proved :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (D : FinitePMF X) (c : X → Bool)
      (k : ℕ) (β err : ℝ) (E : (Fin k → X) → (Fin k → Bool) → (X → ℝ) → ℝ),
      D.Valid → 1 ≤ k → 0 ≤ β → β < 1 →
      (∀ (fAdv : (Fin k → X) → X → Bool) (φAdv : (Fin k → X) → X → ℝ),
        (∀ S, IsValidGate D β (φAdv S)) →
        (∑ S : Fin k → X, D.prodProb k S *
          |E S (fun i => fAdv S (S i)) (φAdv S) - selectiveRisk D (indLoss c (fAdv S)) (φAdv S)|) ≤ err) →
      (∑ S : Fin k → X, D.prodProb k S *
        min 1 (unseenTailMass D (sampleSupport S) / (1 - β))) ≤ 2 * err ∧
      (err < 1 / 2 → ∃ U : Finset X, U.card ≤ k ∧ unseenTailMass D U ≤ 2 * (1 - β) * err)) ∧
    (∀ (X : Type) [Fintype X] [DecidableEq X] (D : FinitePMF X) (c f f' : X → Bool)
      (φ : X → ℝ) (U : Finset X) (β : ℝ),
      D.Valid → 0 ≤ β → β < 1 → IsValidGate D β φ → (∀ x ∈ U, f x = f' x) →
      |selectiveRisk D (indLoss c f) φ - selectiveRisk D (indLoss c f') φ| ≤
        min 1 (unseenTailMass D U / (1 - β))) := by
  refine ⟨?_, ?_⟩
  · intro X _ _ D c k β err E hD hk hβ0 hβ1 hE
    exact passive_selective_amenability_tightening D c k E hD hk hβ0 hβ1 hE
  · intro X _ _ D c f f' φ U β hD hβ0 hβ1 hφ hagree
    exact selectiveRisk_unseen_tail_sensitivity D c f f' φ U hD hβ0 hβ1 hφ hagree

end

end SelectiveEval
