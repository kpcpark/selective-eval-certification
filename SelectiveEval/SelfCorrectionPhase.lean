module

public import SelectiveEval.Statement
public import SelectiveEval.PassiveAmenability
public import SelectiveEval.F2FourierCore
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certifiable Black-Box Selective Evaluation
## Module 8: Even–Odd Active Self-Correction Phase Transition on $\mathbb{F}_2^d$

Proves **Main Theorem 3(b)–(3c)** and assembles full **`mainTheorem3_proved : MainTheorem3Spec`**:
1. Pointwise valid-pair density `(1 - 2β)_+`, global 3-tuple BLR density
   `T_3(A) ≥ (1 - β)(1 - 2β)_+`, and exact selective BLR error tolerance
   `2(1 - β) ε_sel / (1 - 2β)` for `β < 1 / 2`.
2. Exact subspace-complement sharpness `T_3(F_2^d \ V_m) = (1 - 2^{-m})(1 - 2^{1-m})`
   for every `1 ≤ m ≤ d`.
3. Total even-query (`2k`-query) blackout on `H_1`, universal 4th-moment additive
   energy lower bound `E_4(A) ≥ (1 - β)^4 + (1 - β)^2 β^2 / (2^d - 1)`, 3-query
   affine coset recovery (`≤ 3 ε_sel`), and exact codim-1 vs. codim-`≥ 2` coset
   blindness (via Parseval subspace-annihilator duality).
-/

namespace SelectiveEval

@[expose] public section

open Finset

/-! ### 1. Valid Pairs, Global `T_3(A)` Lower Bound & Selective BLR Tolerance (`Thm 3b-i`) -/

theorem translate_image_card {d : ℕ} (A : Finset (F2Vec d)) (x : F2Vec d) :
    (A.image (fun y => x + y)).card = A.card := by
  refine Finset.card_image_of_injective A fun y₁ y₂ h => ?_
  calc
    y₁ = x + (x + y₁) := (f2Vec_add_cancel_left x y₁).symm
    _ = x + (x + y₂) := by rw [h]
    _ = y₂ := f2Vec_add_cancel_left x y₂

theorem validPairs_eq_inter {d : ℕ} (A : Finset (F2Vec d)) (x : F2Vec d) :
    validPairs A x = A ∩ A.image (fun z => x + z) := by
  ext y
  simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨hy, hxy⟩
    exact ⟨hy, ⟨x + y, hxy, f2Vec_add_cancel_left x y⟩⟩
  · rintro ⟨hy, ⟨z, hz, rfl⟩⟩
    exact ⟨hy, by rwa [f2Vec_add_cancel_left]⟩

theorem validPairs_density_ge {d : ℕ} (A : Finset (F2Vec d)) (x : F2Vec d) :
    let β := 1 - (A.card : ℝ) / (2 ^ d : ℝ)
    posPart (1 - 2 * β) ≤ ((validPairs A x).card : ℝ) / (2 ^ d : ℝ) := by
  dsimp only
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have h2d_ne : (2 ^ d : ℝ) ≠ 0 := ne_of_gt h2d_pos
  unfold posPart
  rw [max_le_iff]
  constructor
  · positivity
  · have hIE := Finset.card_union_add_card_inter A (A.image (fun z => x + z))
    rw [translate_image_card, ← validPairs_eq_inter] at hIE
    have hunion_le : (A ∪ A.image (fun z => x + z)).card ≤ 2 ^ d := by
      calc
        (A ∪ A.image (fun z => x + z)).card ≤ (Finset.univ : Finset (F2Vec d)).card :=
          Finset.card_le_univ _
        _ = 2 ^ d := by rw [Finset.card_univ, f2Vec_card]
    have hIE_r : ((A ∪ A.image (fun z => x + z)).card : ℝ) + ((validPairs A x).card : ℝ) =
        2 * (A.card : ℝ) := by
      exact_mod_cast (by omega : (A ∪ A.image (fun z => x + z)).card + (validPairs A x).card =
        2 * A.card)
    have hunion_r : ((A ∪ A.image (fun z => x + z)).card : ℝ) ≤ (2 ^ d : ℝ) := by
      exact_mod_cast hunion_le
    have hcard_ge : 2 * (A.card : ℝ) - (2 ^ d : ℝ) ≤ ((validPairs A x).card : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hcard_ge (le_of_lt h2d_pos)
    have hlhs : (2 * (A.card : ℝ) - (2 ^ d : ℝ)) / (2 ^ d : ℝ) =
        1 - 2 * (1 - (A.card : ℝ) / (2 ^ d : ℝ)) := by
      field_simp [h2d_ne]; ring
    linarith

theorem blrTripleDensity_ge {d : ℕ} (A : Finset (F2Vec d)) :
    let β := 1 - (A.card : ℝ) / (2 ^ d : ℝ)
    (1 - β) * posPart (1 - 2 * β) ≤ blrTripleDensity A := by
  dsimp only
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have h2d_ne : (2 ^ d : ℝ) ≠ 0 := ne_of_gt h2d_pos
  rw [blrTripleDensity_eq_sum_validPairs]
  have hterm : ∀ x ∈ A,
      (2 ^ d : ℝ) * posPart (1 - 2 * (1 - (A.card : ℝ) / (2 ^ d : ℝ))) ≤
        ((validPairs A x).card : ℝ) := fun x _ => by
    have h := validPairs_density_ge A x
    dsimp only at h
    exact (le_div_iff₀ h2d_pos).mp h |>.trans_eq rfl |> fun h' => by linarith
  have hsum : (A.card : ℝ) * ((2 ^ d : ℝ) * posPart (1 - 2 * (1 - (A.card : ℝ) / (2 ^ d : ℝ)))) ≤
      ∑ x ∈ A, ((validPairs A x).card : ℝ) := by
    calc
      (A.card : ℝ) * ((2 ^ d : ℝ) * posPart (1 - 2 * (1 - (A.card : ℝ) / (2 ^ d : ℝ))))
          = ∑ _x ∈ A, ((2 ^ d : ℝ) * posPart (1 - 2 * (1 - (A.card : ℝ) / (2 ^ d : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ A, ((validPairs A x).card : ℝ) := Finset.sum_le_sum hterm
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (2 ^ d : ℝ) ^ 2)
  have hlhs : (A.card : ℝ) * ((2 ^ d : ℝ) * posPart (1 - 2 * (1 - (A.card : ℝ) / (2 ^ d : ℝ)))) /
      (2 ^ d : ℝ) ^ 2 =
      (1 - (1 - (A.card : ℝ) / (2 ^ d : ℝ))) * posPart (1 - 2 * (1 - (A.card : ℝ) / (2 ^ d : ℝ))) := by
    field_simp [h2d_ne]; ring
  linarith

theorem selective_blr_tolerance {d : ℕ} (A : Finset (F2Vec d))
    (hβ : 1 - (A.card : ℝ) / (2 ^ d : ℝ) < 1 / 2)
    (a : F2Vec d) (f : F2Vec d → ZMod 2) (x : F2Vec d) :
    let β := 1 - (A.card : ℝ) / (2 ^ d : ℝ)
    0 < (validPairs A x).card ∧
    (((validPairs A x).filter fun y => f y + f (x + y) ≠ f2Dot a x).card : ℝ) /
      ((validPairs A x).card : ℝ) ≤
      2 * (1 - β) * selectiveParityErr A a f / (1 - 2 * β) := by
  dsimp only
  set β := 1 - (A.card : ℝ) / (2 ^ d : ℝ)
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have h12β_pos : 0 < 1 - 2 * β := by linarith
  have hvp_ge : (1 - 2 * β) * (2 ^ d : ℝ) ≤ ((validPairs A x).card : ℝ) := by
    have h := validPairs_density_ge A x
    dsimp only at h
    have hpos : 1 - 2 * β ≤ posPart (1 - 2 * β) := le_max_right _ _
    have hle : 1 - 2 * β ≤ ((validPairs A x).card : ℝ) / (2 ^ d : ℝ) := le_trans hpos h
    exact (le_div_iff₀ h2d_pos).mp hle
  have hvp_pos_r : (0 : ℝ) < ((validPairs A x).card : ℝ) :=
    lt_of_lt_of_le (mul_pos h12β_pos h2d_pos) hvp_ge
  have hvp_pos : 0 < (validPairs A x).card := by exact_mod_cast hvp_pos_r
  have hA_pos_r : (0 : ℝ) < (A.card : ℝ) := by
    have h1 : (1 / 2 : ℝ) < (A.card : ℝ) / (2 ^ d : ℝ) := by linarith
    have h2 := (lt_div_iff₀ h2d_pos).mp h1
    linarith
  refine ⟨hvp_pos, ?_⟩
  set E := A.filter (fun z => f z ≠ f2Dot a z)
  set Bad := (validPairs A x).filter (fun y => f y + f (x + y) ≠ f2Dot a x)
  have hsub : Bad ⊆ E ∪ E.image (fun z => x + z) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rcases hy with ⟨hvp_y, hneq⟩
    rw [validPairs, Finset.mem_filter] at hvp_y
    rcases hvp_y with ⟨_, hyA, hxyA⟩
    rw [Finset.mem_union]
    by_cases h1 : f y = f2Dot a y
    · right
      rw [Finset.mem_image]
      refine ⟨x + y, ?_, f2Vec_add_cancel_left x y⟩
      rw [Finset.mem_filter]
      refine ⟨hxyA, ?_⟩
      intro h2
      apply hneq
      rw [h1, h2, ← f2Dot_add_right]
      have hyxy : y + (x + y) = x := by
        rw [add_comm x y, ← add_assoc, f2Vec_add_self, zero_add]
      rw [hyxy]
    · left
      rw [Finset.mem_filter]
      exact ⟨hyA, h1⟩
  have hBad_card : Bad.card ≤ 2 * E.card := by
    calc
      Bad.card ≤ (E ∪ E.image (fun z => x + z)).card := Finset.card_le_card hsub
      _ ≤ E.card + (E.image (fun z => x + z)).card := Finset.card_union_le _ _
      _ = E.card + E.card := by rw [translate_image_card]
      _ = 2 * E.card := by omega
  have hBad_r : (Bad.card : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hBad_card
  have hden_pos : 0 < (1 - 2 * β) * (2 ^ d : ℝ) := mul_pos h12β_pos h2d_pos
  have hrhs_eq : 2 * (1 - β) * selectiveParityErr A a f / (1 - 2 * β) =
      2 * (E.card : ℝ) / ((1 - 2 * β) * (2 ^ d : ℝ)) := by
    unfold selectiveParityErr
    have hA_ne : (A.card : ℝ) ≠ 0 := ne_of_gt hA_pos_r
    have h2d_ne : (2 ^ d : ℝ) ≠ 0 := ne_of_gt h2d_pos
    have h12β_ne : (1 - 2 * β) ≠ 0 := ne_of_gt h12β_pos
    change 2 * (1 - (1 - (A.card : ℝ) / (2 ^ d : ℝ))) * ((E.card : ℝ) / (A.card : ℝ)) / (1 - 2 * β) =
      2 * (E.card : ℝ) / ((1 - 2 * β) * (2 ^ d : ℝ))
    field_simp [hA_ne, h2d_ne, h12β_ne]
    ring
  rw [hrhs_eq]
  calc
    (Bad.card : ℝ) / ((validPairs A x).card : ℝ)
        ≤ (2 * (E.card : ℝ)) / ((validPairs A x).card : ℝ) :=
          div_le_div_of_nonneg_right hBad_r (le_of_lt hvp_pos_r)
    _ ≤ (2 * (E.card : ℝ)) / ((1 - 2 * β) * (2 ^ d : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hvp_ge

/-! ### 2. Exact Subspace-Complement Sharpness (`Thm 3b-ii`) -/

/-- Canonical codimension-`m` coordinate subspace `V_m = {x : ∀ i < m, x i = 0}`. -/
def coordZeroSubspace (d m : ℕ) : Finset (F2Vec d) :=
  Finset.univ.filter fun x => ∀ i : Fin d, i.val < m → x i = 0

theorem coordZeroSubspace_isSubspace (d m : ℕ) : IsF2Subspace (coordZeroSubspace d m) := by
  refine ⟨?_, ?_⟩
  · simp [coordZeroSubspace]
  · intro u hu v hv
    simp only [coordZeroSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    intro i hi
    change u i + v i = 0
    rw [hu i hi, hv i hi, add_zero]

theorem coordZeroSubspace_card (d m : ℕ) (hmd : m ≤ d) :
    (coordZeroSubspace d m).card = 2 ^ (d - m) := by
  have hbij : (coordZeroSubspace d m).card = (Finset.univ : Finset (F2Vec (d - m))).card := by
    refine Finset.card_bij
      (fun x _ => fun j : Fin (d - m) => x ⟨m + j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_
    · intro x hx y hy hxy
      simp only [coordZeroSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      funext k
      by_cases hkm : k.val < m
      · rw [hx k hkm, hy k hkm]
      · have hval := congrFun hxy ⟨k.val - m, by omega⟩
        have hidx : (⟨m + (k.val - m), by omega⟩ : Fin d) = k := Fin.ext (by dsimp; omega)
        simpa [hidx] using hval
    · intro z _
      let x : F2Vec d := fun k => if h : k.val < m then 0 else z ⟨k.val - m, by omega⟩
      refine ⟨x, ?_, ?_⟩
      · simp only [coordZeroSubspace, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        simp [x, hi]
      · funext j
        have hnot : ¬ (m + j.val < m) := by omega
        have hidx : (⟨m + j.val - m, by omega⟩ : Fin (d - m)) = j := Fin.ext (by dsimp; omega)
        simp only [x, hnot, ↓reduceDIte]
        exact congrArg z hidx
  rw [hbij, Finset.card_univ, f2Vec_card]

theorem blrTripleDensity_subspaceComplement (d m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    blrTripleDensity (subspaceComplement d m) =
      (1 - 1 / (2 ^ m : ℝ)) * (1 - 2 / (2 ^ m : ℝ)) := by
  set V := coordZeroSubspace d m
  set A := subspaceComplement d m
  have hVsub := coordZeroSubspace_isSubspace d m
  have hVcard : V.card = 2 ^ (d - m) := coordZeroSubspace_card d m hmd
  have hA_eq : A = Finset.univ \ V := by
    ext x
    simp only [A, V, subspaceComplement, coordZeroSubspace, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and, not_forall, exists_prop]
  have hV_le_univ : V.card ≤ 2 ^ d := by
    calc
      V.card ≤ (Finset.univ : Finset (F2Vec d)).card := Finset.card_le_univ V
      _ = 2 ^ d := by rw [Finset.card_univ, f2Vec_card]
  have hAcard : A.card = 2 ^ d - 2 ^ (d - m) := by
    rw [hA_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, f2Vec_card, hVcard]
  have hpow_split : 2 ^ d = 2 ^ m * 2 ^ (d - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmd]
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa using this
  have h2V_le : 2 * 2 ^ (d - m) ≤ 2 ^ d := by
    rw [hpow_split]
    exact Nat.mul_le_mul_right _ h2m_ge2
  have hvp_card : ∀ x ∈ A, (validPairs A x).card = 2 ^ d - 2 * 2 ^ (d - m) := by
    intro x hxA
    have hxnotV : x ∉ V := by
      rw [hA_eq, Finset.mem_sdiff] at hxA
      exact hxA.2
    have hdisj : Disjoint V (V.image (fun v => x + v)) := by
      rw [Finset.disjoint_left]
      intro y hyV hyxV
      rw [Finset.mem_image] at hyxV
      rcases hyxV with ⟨v, hvV, rfl⟩
      apply hxnotV
      have hxv : (x + v) + v = x := f2Vec_add_cancel_right x v
      rw [← hxv]
      exact hVsub.2 (x + v) hyV v hvV
    have hvp_sdiff : validPairs A x = Finset.univ \ (V ∪ V.image (fun v => x + v)) := by
      ext y
      simp only [validPairs, hA_eq, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_union, Finset.mem_image, not_or]
      constructor
      · rintro ⟨hyV, hxyV⟩
        refine ⟨hyV, ?_⟩
        rintro ⟨v, hvV, rfl⟩
        exact hxyV (by rwa [f2Vec_add_cancel_left])
      · rintro ⟨hyV, hnotIm⟩
        refine ⟨hyV, ?_⟩
        intro hxyV
        exact hnotIm ⟨x + y, hxyV, f2Vec_add_cancel_left x y⟩
    rw [hvp_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, f2Vec_card,
      Finset.card_union_of_disjoint hdisj, translate_image_card, hVcard]
    omega
  rw [blrTripleDensity_eq_sum_validPairs]
  have hsum : ∑ x ∈ A, ((validPairs A x).card : ℝ) =
      (A.card : ℝ) * ((2 ^ d - 2 * 2 ^ (d - m) : ℕ) : ℝ) := by
    calc
      ∑ x ∈ A, ((validPairs A x).card : ℝ)
          = ∑ _x ∈ A, ((2 ^ d - 2 * 2 ^ (d - m) : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [hvp_card x hx]
      _ = (A.card : ℝ) * ((2 ^ d - 2 * 2 ^ (d - m) : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hAcard]
  have h1_le : 2 ^ (d - m) ≤ 2 ^ d := by omega
  have hcast1 : ((2 ^ d - 2 ^ (d - m) : ℕ) : ℝ) = (2 ^ d : ℝ) - (2 ^ (d - m) : ℝ) := by
    rw [Nat.cast_sub h1_le]; push_cast; rfl
  have hcast2 : ((2 ^ d - 2 * 2 ^ (d - m) : ℕ) : ℝ) = (2 ^ d : ℝ) - 2 * (2 ^ (d - m) : ℝ) := by
    rw [Nat.cast_sub h2V_le]; push_cast; rfl
  rw [hcast1, hcast2]
  have hpow_r : (2 ^ d : ℝ) = (2 ^ m : ℝ) * (2 ^ (d - m) : ℝ) := by
    exact_mod_cast hpow_split
  rw [hpow_r]
  have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
  have h2dm_ne : (2 ^ (d - m) : ℝ) ≠ 0 := by positivity
  field_simp [h2m_ne, h2dm_ne]

/-! ### 3. Even-Query Blackout, Universal `E_4(A)`, 3-Query Affine Recovery & Coset Blindness (`Thm 3c`) -/

theorem even_query_blackout_H1 (d k : ℕ) (hd : 1 ≤ d) (_hk : 1 ≤ k)
    (x : F2Vec d) (hx : x ∈ affineHyperplane1 d hd)
    (ys : Fin (2 * k) → F2Vec d) (hys : ∀ i, ys i ∈ affineHyperplane1 d hd) :
    (∑ i : Fin (2 * k), ys i) ≠ x := by
  intro hsum
  have hx1 : x ⟨0, hd⟩ = 1 := (Finset.mem_filter.mp hx).2
  have hcoord : (∑ i : Fin (2 * k), ys i) ⟨0, hd⟩ = x ⟨0, hd⟩ := congrFun hsum ⟨0, hd⟩
  rw [Finset.sum_apply] at hcoord
  have hall1 : ∀ i : Fin (2 * k), ys i ⟨0, hd⟩ = 1 := fun i => (Finset.mem_filter.mp (hys i)).2
  simp_rw [hall1] at hcoord
  rw [hx1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_mul] at hcoord
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul] at hcoord
  exact absurd hcoord (by decide)

theorem additiveEnergy4_universal_lb (d : ℕ) (A : Finset (F2Vec d)) (hd : 1 ≤ d) (_hA : A.Nonempty) :
    let β := 1 - (A.card : ℝ) / (2 ^ d : ℝ)
    (1 - β) ^ 4 + (1 - β) ^ 2 * β ^ 2 / ((2 ^ d : ℝ) - 1) ≤ additiveEnergy4 A := by
  dsimp only
  set c : ℝ := (A.card : ℝ) / (2 ^ d : ℝ)
  set T : Finset (F2Vec d) := Finset.univ.erase (0 : F2Vec d)
  have hsplit : (f2FourierCoeff (setIndicator A) 0) ^ 4 +
      ∑ S ∈ T, (f2FourierCoeff (setIndicator A) S) ^ 4 = additiveEnergy4 A :=
    Finset.add_sum_erase Finset.univ (fun S => (f2FourierCoeff (setIndicator A) S) ^ 4)
      (Finset.mem_univ (0 : F2Vec d))
  have h0 : f2FourierCoeff (setIndicator A) 0 = c := f2FourierCoeff_indicator_zero A
  have hTcard_nat : T.card = 2 ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F2Vec d)), Finset.card_univ, f2Vec_card]
  have h2d_ge2 : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    simpa using this
  have hTcard_r : (T.card : ℝ) = (2 ^ d : ℝ) - 1 := by
    rw [hTcard_nat, Nat.cast_sub (by omega : 1 ≤ 2 ^ d)]
    push_cast; rfl
  have hden_pos : 0 < (2 ^ d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast h2d_ge2
    linarith
  have hcs := finset_sq_sum_le_card_mul_sum_sq T (fun S => (f2FourierCoeff (setIndicator A) S) ^ 2)
  rw [hTcard_r, f2Fourier_parseval_nonempty] at hcs
  have hpow4 : ∑ S ∈ T, ((f2FourierCoeff (setIndicator A) S) ^ 2) ^ 2 =
      ∑ S ∈ T, (f2FourierCoeff (setIndicator A) S) ^ 4 := by
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hpow4] at hcs
  have htail : (c * (1 - c)) ^ 2 / ((2 ^ d : ℝ) - 1) ≤
      ∑ S ∈ T, (f2FourierCoeff (setIndicator A) S) ^ 4 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hbeta : 1 - (1 - c) = c := by ring
  have hnum : (1 - (1 - c)) ^ 2 * (1 - c) ^ 2 = (c * (1 - c)) ^ 2 := by ring
  rw [hnum, hbeta]
  rw [h0] at hsplit
  linarith

theorem affine_coset_three_query_recovery (d : ℕ) (W : Finset (F2Vec d)) (x0 a : F2Vec d)
    (f : F2Vec d → ZMod 2) (hW : IsF2Subspace W) :
    let A := W.image (fun w => x0 + w)
    (∀ x ∈ A, ∀ y1 ∈ A, ∀ y2 ∈ A, x + y1 + y2 ∈ A) ∧
    (∀ x ∈ A,
      (((A ×ˢ A).filter fun p => f p.1 + f p.2 + f (x + p.1 + p.2) ≠ f2Dot a x).card : ℝ) /
        ((A.card : ℝ) ^ 2) ≤ 3 * selectiveParityErr A a f) := by
  dsimp only
  set A := W.image (fun w => x0 + w)
  have hclos : ∀ x ∈ A, ∀ y1 ∈ A, ∀ y2 ∈ A, x + y1 + y2 ∈ A := by
    intro x hx y1 hy1 y2 hy2
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hy1 with ⟨w1, hw1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨w2, hw2, rfl⟩
    rw [Finset.mem_image]
    refine ⟨w + (w1 + w2), hW.2 w hw (w1 + w2) (hW.2 w1 hw1 w2 hw2), ?_⟩
    calc
      x0 + (w + (w1 + w2)) = (w + w1) + (x0 + w2) := by abel
      _ = ((x0 + x0) + (w + w1)) + (x0 + w2) := by rw [f2Vec_add_self, zero_add]
      _ = (x0 + w) + (x0 + w1) + (x0 + w2) := by abel
  refine ⟨hclos, ?_⟩
  intro x hxA
  have hA_ne : A.Nonempty := ⟨x, hxA⟩
  have hA_pos_r : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_ne.card_pos
  have hA_ne_r : (A.card : ℝ) ≠ 0 := ne_of_gt hA_pos_r
  set E := A.filter (fun z => f z ≠ f2Dot a z)
  set Bad := (A ×ˢ A).filter (fun p => f p.1 + f p.2 + f (x + p.1 + p.2) ≠ f2Dot a x)
  set S3 := (A ×ˢ E).image (fun q => (q.1, x + q.1 + q.2))
  have hsub : Bad ⊆ (E ×ˢ A) ∪ (A ×ˢ E) ∪ S3 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hneq⟩
    by_cases h1 : f p.1 = f2Dot a p.1
    · by_cases h2 : f p.2 = f2Dot a p.2
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_image]
        refine ⟨(p.1, x + p.1 + p.2), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_filter]
          refine ⟨hp1, hclos x hxA p.1 hp1 p.2 hp2, ?_⟩
          intro h3
          apply hneq
          rw [h1, h2, h3, ← f2Dot_add_right, ← f2Dot_add_right]
          have hsum : p.1 + p.2 + (x + p.1 + p.2) = x := by
            calc
              p.1 + p.2 + (x + p.1 + p.2) = x + (p.1 + p.1) + (p.2 + p.2) := by abel
              _ = x := by rw [f2Vec_add_self, f2Vec_add_self, add_zero, add_zero]
          rw [hsum]
        · refine Prod.ext rfl ?_
          dsimp only
          calc
            x + p.1 + (x + p.1 + p.2) = (x + x) + (p.1 + p.1) + p.2 := by abel
            _ = p.2 := by rw [f2Vec_add_self, f2Vec_add_self, zero_add, zero_add]
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_product, Finset.mem_filter]
        exact ⟨hp1, hp2, h2⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨hp1, h1⟩, hp2⟩
  have hBad_card : Bad.card ≤ 3 * E.card * A.card := by
    calc
      Bad.card ≤ ((E ×ˢ A) ∪ (A ×ˢ E) ∪ S3).card := Finset.card_le_card hsub
      _ ≤ ((E ×ˢ A) ∪ (A ×ˢ E)).card + S3.card := Finset.card_union_le _ _
      _ ≤ (E ×ˢ A).card + (A ×ˢ E).card + (A ×ˢ E).card :=
          Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ = E.card * A.card + A.card * E.card + A.card * E.card := by
          simp [Finset.card_product]
      _ = 3 * E.card * A.card := by ring
  have hBad_r : (Bad.card : ℝ) ≤ 3 * (E.card : ℝ) * (A.card : ℝ) := by exact_mod_cast hBad_card
  have hdiv := div_le_div_of_nonneg_right hBad_r (by positivity : (0 : ℝ) ≤ (A.card : ℝ) ^ 2)
  have hrhs : 3 * (E.card : ℝ) * (A.card : ℝ) / (A.card : ℝ) ^ 2 = 3 * selectiveParityErr A a f := by
    unfold selectiveParityErr
    change 3 * (E.card : ℝ) * (A.card : ℝ) / (A.card : ℝ) ^ 2 = 3 * ((E.card : ℝ) / (A.card : ℝ))
    field_simp [hA_ne_r]
  linarith

theorem hyperplane1_codim1_extrap_and_blindness (d : ℕ) (hd : 1 ≤ d) :
    let e0 : F2Vec d := Pi.single ⟨0, hd⟩ (1 : ZMod 2)
    (∀ x, x ∉ affineHyperplane1 d hd → ∀ y ∈ affineHyperplane1 d hd,
      x + y ∈ affineHyperplane1 d hd) ∧
    (∀ a x, x ∉ affineHyperplane1 d hd → f2Dot a x = f2Dot (a + e0) x) ∧
    (∀ a x, x ∈ affineHyperplane1 d hd → f2Dot a x ≠ f2Dot (a + e0) x) := by
  dsimp only
  set e0 : F2Vec d := Pi.single ⟨0, hd⟩ (1 : ZMod 2)
  have hnotH1 : ∀ x : F2Vec d, x ∉ affineHyperplane1 d hd → x ⟨0, hd⟩ = 0 := fun x hx => by
    have hneq : x ⟨0, hd⟩ ≠ 1 := by
      intro h1
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    rcases zmod2_eq_zero_or_one (x ⟨0, hd⟩) with h0 | h1
    · exact h0
    · exact absurd h1 hneq
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    have hx0 := hnotH1 x hx
    have hy1 : y ⟨0, hd⟩ = 1 := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change x ⟨0, hd⟩ + y ⟨0, hd⟩ = 1
    rw [hx0, hy1, zero_add]
  · intro a x hx
    rw [f2Dot_add_left, f2Dot_single_left, hnotH1 x hx, add_zero]
  · intro a x hx
    have hx1 : x ⟨0, hd⟩ = 1 := (Finset.mem_filter.mp hx).2
    rw [f2Dot_add_left, f2Dot_single_left, hx1]
    intro h
    have h01 : (0 : ZMod 2) = 1 := by
      calc
        (0 : ZMod 2) = f2Dot a x + f2Dot a x := (zmod2_add_self _).symm
        _ = f2Dot a x + (f2Dot a x + 1) := by conv_rhs => rw [← h]
        _ = (f2Dot a x + f2Dot a x) + 1 := (add_assoc _ _ _).symm
        _ = 1 := by rw [zmod2_add_self, zero_add]
    exact absurd h01 (by decide)

/-- Orthogonal annihilator cardinality `|W^⊥| * |W| = 2^d` proved directly via Parseval. -/
theorem f2Subspace_orth_card {d : ℕ} (W : Finset (F2Vec d)) (hW : IsF2Subspace W) :
    (Finset.univ.filter fun v : F2Vec d => ∀ w ∈ W, f2Dot v w = 0).card * W.card = 2 ^ d := by
  set Wperp := Finset.univ.filter fun v : F2Vec d => ∀ w ∈ W, f2Dot v w = 0
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have h2d_ne : (2 ^ d : ℝ) ≠ 0 := ne_of_gt h2d_pos
  have hW_pos : 0 < W.card := Finset.Nonempty.card_pos ⟨0, hW.1⟩
  have hW_ne_r : (W.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hW_pos)
  have hcoeff : ∀ v : F2Vec d, f2FourierCoeff (setIndicator W) v =
      if v ∈ Wperp then (W.card : ℝ) / (2 ^ d : ℝ) else 0 := by
    intro v
    have hsumW : ∑ x : F2Vec d, setIndicator W x * walshChar v x = ∑ w ∈ W, walshChar v w := by
      have hpt : ∀ x : F2Vec d, setIndicator W x * walshChar v x =
          if x ∈ W then walshChar v x else 0 := fun x => by
        unfold setIndicator; split_ifs <;> ring
      simp_rw [hpt]
      simp
    unfold f2FourierCoeff
    rw [hsumW]
    by_cases hv : v ∈ Wperp
    · simp only [hv, ↓reduceIte]
      have hall : ∀ w ∈ W, walshChar v w = 1 := fun w hw => by
        unfold walshChar
        have hdot := (Finset.mem_filter.mp hv).2 w hw
        simp [hdot]
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
    · simp only [hv, ↓reduceIte]
      have hex : ∃ w0 ∈ W, f2Dot v w0 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      rcases hex with ⟨w0, hw0, hdot0⟩
      have hdot1 : f2Dot v w0 = 1 := by
        rcases zmod2_eq_zero_or_one (f2Dot v w0) with h0 | h1
        · exact absurd h0 hdot0
        · exact h1
      have hchar : walshChar v w0 = -1 := by
        unfold walshChar; rw [hdot1]; simp
      have hshift : ∑ w ∈ W, walshChar v w = ∑ w ∈ W, walshChar v (w0 + w) := by
        refine Finset.sum_bij (fun w _ => w0 + w)
          (fun w hw => hW.2 w0 hw0 w hw)
          (fun w₁ _ w₂ _ h => by
            calc
              w₁ = w0 + (w0 + w₁) := (f2Vec_add_cancel_left w0 w₁).symm
              _ = w0 + (w0 + w₂) := by rw [h]
              _ = w₂ := f2Vec_add_cancel_left w0 w₂)
          (fun w hw => ⟨w0 + w, hW.2 w0 hw0 w hw, f2Vec_add_cancel_left w0 w⟩)
          (fun w _ => by rw [f2Vec_add_cancel_left])
      have hneg : ∑ w ∈ W, walshChar v w = - ∑ w ∈ W, walshChar v w := by
        calc
          ∑ w ∈ W, walshChar v w = ∑ w ∈ W, walshChar v (w0 + w) := hshift
          _ = ∑ w ∈ W, walshChar v w0 * walshChar v w := by
                refine Finset.sum_congr rfl fun w _ => walshChar_mul_right v w0 w
          _ = walshChar v w0 * ∑ w ∈ W, walshChar v w := (Finset.mul_sum _ _ _).symm
          _ = - ∑ w ∈ W, walshChar v w := by rw [hchar]; ring
      have hzero : ∑ w ∈ W, walshChar v w = 0 := by linarith
      rw [hzero, zero_div]
  have hparse := f2Fourier_parseval_indicator W
  simp_rw [hcoeff] at hparse
  have hsum_sq : ∑ v : F2Vec d, (if v ∈ Wperp then (W.card : ℝ) / (2 ^ d : ℝ) else 0) ^ 2 =
      (Wperp.card : ℝ) * ((W.card : ℝ) / (2 ^ d : ℝ)) ^ 2 := by
    have hpt : ∀ v : F2Vec d, (if v ∈ Wperp then (W.card : ℝ) / (2 ^ d : ℝ) else 0) ^ 2 =
        if v ∈ Wperp then ((W.card : ℝ) / (2 ^ d : ℝ)) ^ 2 else 0 := fun v => by
      split_ifs <;> ring
    simp_rw [hpt]
    simp [nsmul_eq_mul]
  rw [hsum_sq] at hparse
  have heq_r : (Wperp.card : ℝ) * (W.card : ℝ) = (2 ^ d : ℝ) := by
    have hmul : (Wperp.card : ℝ) * ((W.card : ℝ) / (2 ^ d : ℝ)) ^ 2 * ((2 ^ d : ℝ) ^ 2) =
        ((W.card : ℝ) / (2 ^ d : ℝ)) * ((2 ^ d : ℝ) ^ 2) := congrArg (· * (2 ^ d : ℝ) ^ 2) hparse
    have hsimp : (Wperp.card : ℝ) * (W.card : ℝ) * (W.card : ℝ) = (2 ^ d : ℝ) * (W.card : ℝ) := by
      have h1 : (Wperp.card : ℝ) * ((W.card : ℝ) / (2 ^ d : ℝ)) ^ 2 * (2 ^ d : ℝ) ^ 2 =
          (Wperp.card : ℝ) * (W.card : ℝ) * (W.card : ℝ) := by field_simp [h2d_ne]
      have h2 : ((W.card : ℝ) / (2 ^ d : ℝ)) * (2 ^ d : ℝ) ^ 2 =
          (2 ^ d : ℝ) * (W.card : ℝ) := by field_simp [h2d_ne]
      linarith
    exact mul_right_cancel₀ hW_ne_r hsimp
  exact_mod_cast heq_r

theorem affine_coset_codim_ge2_blindness (d : ℕ) (W : Finset (F2Vec d)) (x0 : F2Vec d)
    (_hd : 2 ≤ d) (hW : IsF2Subspace W) (hcodim : 4 * W.card ≤ 2 ^ d) :
    let A := W.image (fun w => x0 + w)
    ∃ v : F2Vec d, v ≠ 0 ∧
      (∀ a x, x ∈ A → f2Dot a x = f2Dot (a + v) x) ∧
      (∀ a, ∃ x : F2Vec d, f2Dot a x ≠ f2Dot (a + v) x) := by
  dsimp only
  set Wperp := Finset.univ.filter fun v : F2Vec d => ∀ w ∈ W, f2Dot v w = 0
  have horth : Wperp.card * W.card = 2 ^ d := f2Subspace_orth_card W hW
  have hW_pos : 0 < W.card := Finset.Nonempty.card_pos ⟨0, hW.1⟩
  have hWperp_ge4 : 4 ≤ Wperp.card := by
    have hmul : 4 * W.card ≤ Wperp.card * W.card := by omega
    exact Nat.le_of_mul_le_mul_right hmul hW_pos
  have hWperp_add : ∀ u ∈ Wperp, ∀ v ∈ Wperp, u + v ∈ Wperp := by
    intro u hu v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩
    rw [f2Dot_add_left, (Finset.mem_filter.mp hu).2 w hw, (Finset.mem_filter.mp hv).2 w hw, add_zero]
  set W0 := Wperp.filter fun v => f2Dot v x0 = 0
  set W1 := Wperp.filter fun v => f2Dot v x0 = 1
  have hdisj : Disjoint W0 W1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    have h0 := (Finset.mem_filter.mp hv0).2
    have h1 := (Finset.mem_filter.mp hv1).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : W0 ∪ W1 = Wperp := by
    ext v
    simp only [W0, W1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases zmod2_eq_zero_or_one (f2Dot v x0) with h0 | h1
      · exact Or.inl ⟨hv, h0⟩
      · exact Or.inr ⟨hv, h1⟩
  have hcard_sum : W0.card + W1.card = Wperp.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hW0_ge2 : 2 ≤ W0.card := by
    by_cases h1ne : W1.Nonempty
    · rcases h1ne with ⟨u, hu⟩
      have hu_perp : u ∈ Wperp := (Finset.mem_filter.mp hu).1
      have hu_dot : f2Dot u x0 = 1 := (Finset.mem_filter.mp hu).2
      have hsub : W1.image (fun v => u + v) ⊆ W0 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
        have hv_perp : v ∈ Wperp := (Finset.mem_filter.mp hv).1
        have hv_dot : f2Dot v x0 = 1 := (Finset.mem_filter.mp hv).2
        refine Finset.mem_filter.mpr ⟨hWperp_add u hu_perp v hv_perp, ?_⟩
        rw [f2Dot_add_left, hu_dot, hv_dot]
        decide
      have hle : W1.card ≤ W0.card := by
        rw [← translate_image_card W1 u]
        exact Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h1ne
      rw [h1ne, Finset.card_empty] at hcard_sum
      omega
  have hW0_erase_ne : (W0.erase 0).Nonempty := by
    rw [← Finset.card_pos]
    have hle : W0.card ≤ (W0.erase 0).card + 1 := by
      by_cases h0 : (0 : F2Vec d) ∈ W0
      · have := Finset.card_erase_add_one h0; omega
      · rw [Finset.erase_eq_of_notMem h0]; omega
    omega
  rcases hW0_erase_ne with ⟨v, hv⟩
  have hv_ne0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
  have hv_W0 : v ∈ W0 := (Finset.mem_erase.mp hv).2
  have hv_perp : v ∈ Wperp := (Finset.mem_filter.mp hv_W0).1
  have hv_x0 : f2Dot v x0 = 0 := (Finset.mem_filter.mp hv_W0).2
  refine ⟨v, hv_ne0, ?_, ?_⟩
  · intro a x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    rw [f2Dot_add_left, f2Dot_add_right v x0 w, hv_x0, (Finset.mem_filter.mp hv_perp).2 w hw,
      add_zero, add_zero]
  · intro a
    have hex : ∃ i : Fin d, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv_ne0
      funext i
      exact hall i
    rcases hex with ⟨i, hi⟩
    have hvi : v i = 1 := by
      rcases zmod2_eq_zero_or_one (v i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    refine ⟨Pi.single i (1 : ZMod 2), ?_⟩
    rw [f2Dot_add_left, f2Dot_single_right v i, hvi]
    intro h
    have h01 : (0 : ZMod 2) = 1 := by
      calc
        (0 : ZMod 2) = f2Dot a (Pi.single i 1) + f2Dot a (Pi.single i 1) := (zmod2_add_self _).symm
        _ = f2Dot a (Pi.single i 1) + (f2Dot a (Pi.single i 1) + 1) := by conv_rhs => rw [← h]
        _ = (f2Dot a (Pi.single i 1) + f2Dot a (Pi.single i 1)) + 1 := (add_assoc _ _ _).symm
        _ = 1 := by rw [zmod2_add_self, zero_add]
    exact absurd h01 (by decide)

/-! ### 4. Complete Assembly of `MainTheorem3Spec` -/

/-- Full proof of **Main Theorem 3** (`MainTheorem3Spec` from `SelectiveEval/Statement.lean`). -/
theorem mainTheorem3_proved : MainTheorem3Spec := by
  refine ⟨mainTheorem3a_proved.1, mainTheorem3a_proved.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d A _hd
    refine ⟨fun x => validPairs_density_ge A x, blrTripleDensity_eq_card A,
      blrTripleDensity_ge A, fun hβ a f x => selective_blr_tolerance A hβ a f x⟩
  · exact blrTripleDensity_subspaceComplement
  · intro d k hd hk x hx ys hys
    exact even_query_blackout_H1 d k hd hk x hx ys hys
  · intro d A hd hAne
    exact ⟨additiveEnergy4_eq_card A, additiveEnergy4_universal_lb d A hd hAne⟩
  · exact affine_coset_three_query_recovery
  · exact hyperplane1_codim1_extrap_and_blindness
  · exact affine_coset_codim_ge2_blindness

end

end SelectiveEval
