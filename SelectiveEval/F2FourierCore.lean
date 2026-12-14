module

public import SelectiveEval.Statement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certifiable Black-Box Selective Evaluation
## Module 7: Self-Contained Discrete Fourier Engine on $\mathbb{F}_2^d$

Provides a completely self-contained, zero-axiom discrete Fourier analysis engine
over `F2Vec d := Fin d → ZMod 2` supporting **Main Theorem 3(b)–(3c)** and `NV4`:
1. Exact characteristic-2 vector arithmetic, inner-product bilinearity (`f2Dot`),
   and Walsh character (`walshChar`) multiplicative & orthogonality identities.
2. Exact Fourier inversion, Plancherel, and Parseval identities on `F2Vec d`.
3. Exact 3-tuple convolution (`T_3(A) = blrTripleDensity A`) and 4-tuple additive
   energy (`E_4(A) = additiveEnergy4 A`) identities, sharp non-empty Fourier
   coefficient bound `|f̂_A(S)| ≤ min(c, 1 - c)`, and finite Cauchy–Schwarz.
-/

namespace SelectiveEval

@[expose] public section

open Finset

/-! ### 1. Characteristic-2 Vector Arithmetic, `f2Dot` Bilinearity & Walsh Characters -/

theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  match z with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

theorem f2Vec_add_self {d : ℕ} (x : F2Vec d) : x + x = 0 := by
  funext i
  exact zmod2_add_self (x i)

theorem f2Vec_add_cancel_left {d : ℕ} (x y : F2Vec d) : x + (x + y) = y := by
  rw [← add_assoc, f2Vec_add_self, zero_add]

theorem f2Vec_add_cancel_right {d : ℕ} (x y : F2Vec d) : x + y + y = x := by
  rw [add_assoc, f2Vec_add_self, add_zero]

theorem f2Vec_add_eq_zero_iff {d : ℕ} (x y : F2Vec d) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + (x + y) := by rw [h, add_zero]
      _ = y := f2Vec_add_cancel_left x y
  · rintro rfl
    exact f2Vec_add_self x

theorem f2Vec_card (d : ℕ) : Fintype.card (F2Vec d) = 2 ^ d := by
  simp [F2Vec, Fintype.card_fin, ZMod.card]

theorem f2Vec_sum_translate {d : ℕ} {α : Type*} [AddCommMonoid α]
    (a : F2Vec d) (g : F2Vec d → α) :
    ∑ x : F2Vec d, g (a + x) = ∑ x : F2Vec d, g x := by
  exact Fintype.sum_equiv (Equiv.addLeft a) (fun x => g (a + x)) g (fun _ => rfl)

theorem f2Dot_comm {d : ℕ} (a x : F2Vec d) : f2Dot a x = f2Dot x a := by
  unfold f2Dot
  refine Finset.sum_congr rfl fun i _ => mul_comm (a i) (x i)

theorem f2Dot_zero_left {d : ℕ} (x : F2Vec d) : f2Dot 0 x = 0 := by
  unfold f2Dot
  simp

theorem f2Dot_zero_right {d : ℕ} (a : F2Vec d) : f2Dot a 0 = 0 := by
  rw [f2Dot_comm]
  exact f2Dot_zero_left a

theorem f2Dot_add_left {d : ℕ} (a b x : F2Vec d) :
    f2Dot (a + b) x = f2Dot a x + f2Dot b x := by
  unfold f2Dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (a i + b i) * x i = a i * x i + b i * x i
  ring

theorem f2Dot_add_right {d : ℕ} (a x y : F2Vec d) :
    f2Dot a (x + y) = f2Dot a x + f2Dot a y := by
  rw [f2Dot_comm, f2Dot_add_left, f2Dot_comm x a, f2Dot_comm y a]

theorem f2Dot_single_left {d : ℕ} (i : Fin d) (x : F2Vec d) :
    f2Dot (Pi.single i (1 : ZMod 2)) x = x i := by
  unfold f2Dot
  have hterm : ∀ j : Fin d,
      (Pi.single i (1 : ZMod 2) : F2Vec d) j * x j = if j = i then x j else 0 := fun j => by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp_rw [hterm]
  simp

theorem f2Dot_single_right {d : ℕ} (a : F2Vec d) (i : Fin d) :
    f2Dot a (Pi.single i (1 : ZMod 2)) = a i := by
  rw [f2Dot_comm]
  exact f2Dot_single_left i a

/-! ### 2. Walsh Character Orthogonality, Inversion & Plancherel/Parseval -/

theorem walshChar_comm {d : ℕ} (S x : F2Vec d) : walshChar S x = walshChar x S := by
  unfold walshChar
  rw [f2Dot_comm]

theorem walshChar_zero_left {d : ℕ} (x : F2Vec d) : walshChar 0 x = 1 := by
  unfold walshChar
  simp [f2Dot_zero_left]

theorem walshChar_zero_right {d : ℕ} (S : F2Vec d) : walshChar S 0 = 1 := by
  rw [walshChar_comm]
  exact walshChar_zero_left S

theorem walshChar_mul_right {d : ℕ} (S x y : F2Vec d) :
    walshChar S (x + y) = walshChar S x * walshChar S y := by
  unfold walshChar
  rw [f2Dot_add_right]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one (f2Dot S x) with hx | hx <;>
  rcases zmod2_eq_zero_or_one (f2Dot S y) with hy | hy <;>
  simp [hx, hy, h11]

theorem walshChar_mul_left {d : ℕ} (S T x : F2Vec d) :
    walshChar (S + T) x = walshChar S x * walshChar T x := by
  rw [walshChar_comm, walshChar_mul_right, walshChar_comm x S, walshChar_comm x T]

theorem walshChar_sq {d : ℕ} (S x : F2Vec d) : walshChar S x * walshChar S x = 1 := by
  unfold walshChar
  split_ifs <;> norm_num

theorem walshChar_abs {d : ℕ} (S x : F2Vec d) : |walshChar S x| = 1 := by
  unfold walshChar
  split_ifs <;> norm_num

theorem sum_walshChar {d : ℕ} (S : F2Vec d) :
    ∑ x : F2Vec d, walshChar S x = if S = 0 then (2 ^ d : ℝ) else 0 := by
  by_cases hS : S = 0
  · subst hS
    simp only [↓reduceIte, walshChar_zero_left, Finset.sum_const, Finset.card_univ,
      f2Vec_card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hS, ↓reduceIte]
    have hex : ∃ i : Fin d, S i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hS
      funext i
      exact hall i
    rcases hex with ⟨i, hi⟩
    have hSi : S i = 1 := by
      rcases zmod2_eq_zero_or_one (S i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    let e : F2Vec d := Pi.single i (1 : ZMod 2)
    have hSe : walshChar S e = -1 := by
      unfold walshChar
      have hdot : f2Dot S e = 1 := by
        dsimp only [e]
        rw [f2Dot_single_right, hSi]
      rw [hdot]
      simp
    have hshift : ∑ x : F2Vec d, walshChar S x = - ∑ x : F2Vec d, walshChar S x := by
      calc
        ∑ x : F2Vec d, walshChar S x
            = ∑ x : F2Vec d, walshChar S (e + x) := (f2Vec_sum_translate e _).symm
        _ = ∑ x : F2Vec d, walshChar S e * walshChar S x := by
              refine Finset.sum_congr rfl fun x _ => walshChar_mul_right S e x
        _ = walshChar S e * ∑ x : F2Vec d, walshChar S x := (Finset.mul_sum _ _ _).symm
        _ = - ∑ x : F2Vec d, walshChar S x := by rw [hSe]; ring
    linarith

theorem sum_walshChar_mul {d : ℕ} (S T : F2Vec d) :
    ∑ x : F2Vec d, walshChar S x * walshChar T x = if S = T then (2 ^ d : ℝ) else 0 := by
  have hcongr : ∑ x : F2Vec d, walshChar S x * walshChar T x =
      ∑ x : F2Vec d, walshChar (S + T) x := by
    refine Finset.sum_congr rfl fun x _ => (walshChar_mul_left S T x).symm
  rw [hcongr, sum_walshChar]
  simp only [f2Vec_add_eq_zero_iff]

theorem sum_walshChar_dual {d : ℕ} (x y : F2Vec d) :
    ∑ S : F2Vec d, walshChar S x * walshChar S y = if x = y then (2 ^ d : ℝ) else 0 := by
  have hcongr : ∑ S : F2Vec d, walshChar S x * walshChar S y =
      ∑ S : F2Vec d, walshChar x S * walshChar y S := by
    refine Finset.sum_congr rfl fun S _ => by rw [walshChar_comm S x, walshChar_comm S y]
  rw [hcongr]
  exact sum_walshChar_mul x y

theorem f2FourierCoeff_zero {d : ℕ} (f : F2Vec d → ℝ) :
    f2FourierCoeff f 0 = (∑ x : F2Vec d, f x) / (2 ^ d : ℝ) := by
  unfold f2FourierCoeff
  simp [walshChar_zero_left]

theorem f2Fourier_inversion {d : ℕ} (f : F2Vec d → ℝ) (x : F2Vec d) :
    ∑ S : F2Vec d, f2FourierCoeff f S * walshChar S x = f x := by
  have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
  unfold f2FourierCoeff
  calc
    ∑ S : F2Vec d, ((∑ y : F2Vec d, f y * walshChar S y) / (2 ^ d : ℝ)) * walshChar S x
        = ∑ S : F2Vec d, (∑ y : F2Vec d, f y * (walshChar S y * walshChar S x)) * (2 ^ d : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [div_eq_mul_inv, mul_right_comm, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ S : F2Vec d, ∑ y : F2Vec d, f y * (walshChar S y * walshChar S x)) / (2 ^ d : ℝ) := by
            rw [← Finset.sum_mul, div_eq_mul_inv]
    _ = (∑ y : F2Vec d, f y * ∑ S : F2Vec d, walshChar S y * walshChar S x) / (2 ^ d : ℝ) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ y : F2Vec d, f y * (if y = x then (2 ^ d : ℝ) else 0)) / (2 ^ d : ℝ) := by
            simp_rw [sum_walshChar_dual]
    _ = (∑ y : F2Vec d, if y = x then f y * (2 ^ d : ℝ) else 0) / (2 ^ d : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    _ = (f x * (2 ^ d : ℝ)) / (2 ^ d : ℝ) := by
            simp
    _ = f x := by field_simp [h2d]

theorem f2Fourier_plancherel {d : ℕ} (f g : F2Vec d → ℝ) :
    ∑ S : F2Vec d, f2FourierCoeff f S * f2FourierCoeff g S =
      (∑ x : F2Vec d, f x * g x) / (2 ^ d : ℝ) := by
  calc
    ∑ S : F2Vec d, f2FourierCoeff f S * f2FourierCoeff g S
        = ∑ S : F2Vec d, f2FourierCoeff f S * ((∑ x : F2Vec d, g x * walshChar S x) * (2 ^ d : ℝ)⁻¹) := by
          unfold f2FourierCoeff
          simp_rw [div_eq_mul_inv]
    _ = (∑ S : F2Vec d, ∑ x : F2Vec d, g x * (f2FourierCoeff f S * walshChar S x)) / (2 ^ d : ℝ) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = (∑ x : F2Vec d, g x * ∑ S : F2Vec d, f2FourierCoeff f S * walshChar S x) / (2 ^ d : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ x : F2Vec d, g x * f x) / (2 ^ d : ℝ) := by
          simp_rw [f2Fourier_inversion]
    _ = (∑ x : F2Vec d, f x * g x) / (2 ^ d : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem f2Fourier_parseval {d : ℕ} (f : F2Vec d → ℝ) :
    ∑ S : F2Vec d, (f2FourierCoeff f S) ^ 2 = (∑ x : F2Vec d, (f x) ^ 2) / (2 ^ d : ℝ) := by
  have h := f2Fourier_plancherel f f
  simp_rw [sq]
  exact h

/-! ### 3. 3-Tuple & 4-Tuple Convolution Identities, Indicator Bounds & Cauchy–Schwarz -/

theorem sum_mul_walshChar_eq {d : ℕ} (f : F2Vec d → ℝ) (S : F2Vec d) :
    ∑ x : F2Vec d, f x * walshChar S x = (2 ^ d : ℝ) * f2FourierCoeff f S := by
  unfold f2FourierCoeff
  have h2d : (2 ^ d : ℝ) ≠ 0 := by positivity
  field_simp [h2d]

theorem f2Fourier_triple_conv {d : ℕ} (f : F2Vec d → ℝ) :
    ∑ S : F2Vec d, (f2FourierCoeff f S) ^ 3 =
      (∑ x : F2Vec d, ∑ y : F2Vec d, f x * f y * f (x + y)) / ((2 ^ d : ℝ) ^ 2) := by
  have h2d2 : ((2 ^ d : ℝ) ^ 2) ≠ 0 := by positivity
  rw [eq_div_iff h2d2]
  have hrhs : ∑ x : F2Vec d, ∑ y : F2Vec d, f x * f y * f (x + y) =
      ∑ S : F2Vec d, f2FourierCoeff f S *
        (∑ x : F2Vec d, f x * walshChar S x) * (∑ y : F2Vec d, f y * walshChar S y) := by
    calc
      ∑ x : F2Vec d, ∑ y : F2Vec d, f x * f y * f (x + y)
          = ∑ x : F2Vec d, ∑ y : F2Vec d,
              f x * f y * (∑ S : F2Vec d, f2FourierCoeff f S * walshChar S (x + y)) := by
              simp_rw [f2Fourier_inversion]
      _ = ∑ x : F2Vec d, ∑ y : F2Vec d, ∑ S : F2Vec d,
            f2FourierCoeff f S * (f x * walshChar S x) * (f y * walshChar S y) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [walshChar_mul_right]; ring
      _ = ∑ x : F2Vec d, ∑ S : F2Vec d, ∑ y : F2Vec d,
            f2FourierCoeff f S * (f x * walshChar S x) * (f y * walshChar S y) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ S : F2Vec d, ∑ x : F2Vec d, ∑ y : F2Vec d,
            f2FourierCoeff f S * (f x * walshChar S x) * (f y * walshChar S y) := Finset.sum_comm
      _ = ∑ S : F2Vec d, f2FourierCoeff f S *
            (∑ x : F2Vec d, f x * walshChar S x) * (∑ y : F2Vec d, f y * walshChar S y) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              simp_rw [← Finset.mul_sum]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hrhs]
  simp_rw [sum_mul_walshChar_eq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem f2Fourier_energy4_conv {d : ℕ} (f : F2Vec d → ℝ) :
    ∑ S : F2Vec d, (f2FourierCoeff f S) ^ 4 =
      (∑ x : F2Vec d, ∑ y : F2Vec d, ∑ z : F2Vec d,
        f x * f y * f z * f (x + y + z)) / ((2 ^ d : ℝ) ^ 3) := by
  have h2d3 : ((2 ^ d : ℝ) ^ 3) ≠ 0 := by positivity
  rw [eq_div_iff h2d3]
  have hrhs : ∑ x : F2Vec d, ∑ y : F2Vec d, ∑ z : F2Vec d,
        f x * f y * f z * f (x + y + z) =
      ∑ S : F2Vec d, f2FourierCoeff f S *
        (∑ x : F2Vec d, f x * walshChar S x) *
        (∑ y : F2Vec d, f y * walshChar S y) *
        (∑ z : F2Vec d, f z * walshChar S z) := by
    calc
      ∑ x : F2Vec d, ∑ y : F2Vec d, ∑ z : F2Vec d, f x * f y * f z * f (x + y + z)
          = ∑ x : F2Vec d, ∑ y : F2Vec d, ∑ z : F2Vec d,
              f x * f y * f z * (∑ S : F2Vec d, f2FourierCoeff f S * walshChar S (x + y + z)) := by
              simp_rw [f2Fourier_inversion]
      _ = ∑ x : F2Vec d, ∑ y : F2Vec d, ∑ z : F2Vec d, ∑ S : F2Vec d,
            f2FourierCoeff f S * (f x * walshChar S x) *
              (f y * walshChar S y) * (f z * walshChar S z) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [walshChar_mul_right, walshChar_mul_right]; ring
      _ = ∑ x : F2Vec d, ∑ y : F2Vec d, ∑ S : F2Vec d, ∑ z : F2Vec d,
            f2FourierCoeff f S * (f x * walshChar S x) *
              (f y * walshChar S y) * (f z * walshChar S z) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ x : F2Vec d, ∑ S : F2Vec d, ∑ y : F2Vec d, ∑ z : F2Vec d,
            f2FourierCoeff f S * (f x * walshChar S x) *
              (f y * walshChar S y) * (f z * walshChar S z) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ S : F2Vec d, ∑ x : F2Vec d, ∑ y : F2Vec d, ∑ z : F2Vec d,
            f2FourierCoeff f S * (f x * walshChar S x) *
              (f y * walshChar S y) * (f z * walshChar S z) := Finset.sum_comm
      _ = ∑ S : F2Vec d, f2FourierCoeff f S *
            (∑ x : F2Vec d, f x * walshChar S x) *
            (∑ y : F2Vec d, f y * walshChar S y) *
            (∑ z : F2Vec d, f z * walshChar S z) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              simp_rw [← Finset.mul_sum]
              simp_rw [← Finset.sum_mul]
              simp_rw [← Finset.mul_sum]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hrhs]
  simp_rw [sum_mul_walshChar_eq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => by ring

theorem sum_setIndicator {d : ℕ} (A : Finset (F2Vec d)) :
    ∑ x : F2Vec d, setIndicator A x = (A.card : ℝ) := by
  unfold setIndicator
  simp

theorem f2FourierCoeff_indicator_zero {d : ℕ} (A : Finset (F2Vec d)) :
    f2FourierCoeff (setIndicator A) 0 = (A.card : ℝ) / (2 ^ d : ℝ) := by
  rw [f2FourierCoeff_zero, sum_setIndicator]

theorem f2Fourier_parseval_indicator {d : ℕ} (A : Finset (F2Vec d)) :
    ∑ S : F2Vec d, (f2FourierCoeff (setIndicator A) S) ^ 2 = (A.card : ℝ) / (2 ^ d : ℝ) := by
  rw [f2Fourier_parseval]
  have hsq : ∑ x : F2Vec d, (setIndicator A x) ^ 2 = (A.card : ℝ) := by
    have hpt : ∀ x : F2Vec d, (setIndicator A x) ^ 2 = setIndicator A x := fun x => by
      unfold setIndicator; split_ifs <;> norm_num
    simp_rw [hpt]
    exact sum_setIndicator A
  rw [hsq]

theorem f2Fourier_parseval_nonempty {d : ℕ} (A : Finset (F2Vec d)) :
    ∑ S ∈ Finset.univ.erase (0 : F2Vec d), (f2FourierCoeff (setIndicator A) S) ^ 2 =
      ((A.card : ℝ) / (2 ^ d : ℝ)) * (1 - (A.card : ℝ) / (2 ^ d : ℝ)) := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun S : F2Vec d => (f2FourierCoeff (setIndicator A) S) ^ 2) (Finset.mem_univ (0 : F2Vec d))
  rw [f2Fourier_parseval_indicator, f2FourierCoeff_indicator_zero] at hsplit
  linarith

theorem f2FourierCoeff_indicator_abs_le {d : ℕ} (A : Finset (F2Vec d))
    {S : F2Vec d} (hS : S ≠ 0) :
    |f2FourierCoeff (setIndicator A) S| ≤
      min ((A.card : ℝ) / (2 ^ d : ℝ)) (1 - (A.card : ℝ) / (2 ^ d : ℝ)) := by
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  rw [le_min_iff]
  constructor
  · unfold f2FourierCoeff
    rw [abs_div, abs_of_pos h2d_pos]
    apply div_le_div_of_nonneg_right _ (le_of_lt h2d_pos)
    calc
      |∑ x : F2Vec d, setIndicator A x * walshChar S x|
          ≤ ∑ x : F2Vec d, |setIndicator A x * walshChar S x| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : F2Vec d, setIndicator A x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [abs_mul, walshChar_abs, mul_one]
            unfold setIndicator; split_ifs <;> norm_num
      _ = (A.card : ℝ) := sum_setIndicator A
  · unfold f2FourierCoeff
    rw [abs_div, abs_of_pos h2d_pos]
    have hcomp : ∑ x : F2Vec d, (1 - setIndicator A x) * walshChar S x =
        - ∑ x : F2Vec d, setIndicator A x * walshChar S x := by
      have h1 : ∑ x : F2Vec d, (1 - setIndicator A x) * walshChar S x =
          (∑ x : F2Vec d, walshChar S x) - ∑ x : F2Vec d, setIndicator A x * walshChar S x := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, sum_walshChar]
      simp [hS]
    have habs_eq : |∑ x : F2Vec d, setIndicator A x * walshChar S x| =
        |∑ x : F2Vec d, (1 - setIndicator A x) * walshChar S x| := by
      rw [hcomp, abs_neg]
    rw [habs_eq]
    have hle_num : |∑ x : F2Vec d, (1 - setIndicator A x) * walshChar S x| ≤
        (2 ^ d : ℝ) - (A.card : ℝ) := by
      calc
        |∑ x : F2Vec d, (1 - setIndicator A x) * walshChar S x|
            ≤ ∑ x : F2Vec d, |(1 - setIndicator A x) * walshChar S x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : F2Vec d, (1 - setIndicator A x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [abs_mul, walshChar_abs, mul_one]
              unfold setIndicator; split_ifs <;> norm_num
        _ = (2 ^ d : ℝ) - (A.card : ℝ) := by
              rw [Finset.sum_sub_distrib, sum_setIndicator]
              simp
    calc
      |∑ x : F2Vec d, (1 - setIndicator A x) * walshChar S x| / (2 ^ d : ℝ)
          ≤ ((2 ^ d : ℝ) - (A.card : ℝ)) / (2 ^ d : ℝ) :=
            div_le_div_of_nonneg_right hle_num (le_of_lt h2d_pos)
      _ = 1 - (A.card : ℝ) / (2 ^ d : ℝ) := by
            have h2d_ne : (2 ^ d : ℝ) ≠ 0 := ne_of_gt h2d_pos
            field_simp [h2d_ne]

theorem blrTripleDensity_eq_card {d : ℕ} (A : Finset (F2Vec d)) :
    blrTripleDensity A =
      ((Finset.univ.filter fun p : F2Vec d × F2Vec d =>
        p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ∈ A).card : ℝ) / ((2 ^ d : ℝ) ^ 2) := by
  unfold blrTripleDensity
  rw [f2Fourier_triple_conv]
  congr 1
  have hprod : ∑ x : F2Vec d, ∑ y : F2Vec d,
      setIndicator A x * setIndicator A y * setIndicator A (x + y) =
      ∑ p : F2Vec d × F2Vec d,
        if p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ∈ A then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    unfold setIndicator
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hxy : x + y ∈ A <;>
      simp [hx, hy, hxy]
  rw [hprod]
  simp

theorem blrTripleDensity_eq_sum_validPairs {d : ℕ} (A : Finset (F2Vec d)) :
    blrTripleDensity A = (∑ x ∈ A, ((validPairs A x).card : ℝ)) / ((2 ^ d : ℝ) ^ 2) := by
  unfold blrTripleDensity
  rw [f2Fourier_triple_conv]
  congr 1
  have hinner : ∀ x : F2Vec d,
      ∑ y : F2Vec d, setIndicator A x * setIndicator A y * setIndicator A (x + y) =
        if x ∈ A then ((validPairs A x).card : ℝ) else 0 := fun x => by
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte]
      have hterm : ∀ y : F2Vec d,
          setIndicator A x * setIndicator A y * setIndicator A (x + y) =
            if y ∈ A ∧ x + y ∈ A then (1 : ℝ) else 0 := fun y => by
        unfold setIndicator
        by_cases hy : y ∈ A <;> by_cases hxy : x + y ∈ A <;> simp [hx, hy, hxy]
      simp_rw [hterm]
      unfold validPairs
      simp
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      unfold setIndicator
      simp [hx]
  simp_rw [hinner]
  simp

theorem additiveEnergy4_eq_card {d : ℕ} (A : Finset (F2Vec d)) :
    additiveEnergy4 A =
      ((Finset.univ.filter fun q : F2Vec d × F2Vec d × F2Vec d =>
        q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2 ∈ A ∧ q.1 + q.2.1 + q.2.2 ∈ A).card : ℝ) /
      ((2 ^ d : ℝ) ^ 3) := by
  unfold additiveEnergy4
  rw [f2Fourier_energy4_conv]
  congr 1
  have hprod : ∑ x : F2Vec d, ∑ y : F2Vec d, ∑ z : F2Vec d,
      setIndicator A x * setIndicator A y * setIndicator A z * setIndicator A (x + y + z) =
      ∑ q : F2Vec d × F2Vec d × F2Vec d,
        if q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2 ∈ A ∧ q.1 + q.2.1 + q.2.2 ∈ A then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    unfold setIndicator
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
      by_cases hxyz : x + y + z ∈ A <;> simp [hx, hy, hz, hxyz]
  rw [hprod]
  simp

/-- Self-contained Cauchy–Schwarz inequality on a finite set. -/
theorem finset_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, (g i) ^ 2) - 2 * (∑ i ∈ s, g i) ^ 2 := by
    have hpt : ∀ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
        (s.card : ℝ) * (g i) ^ 2 - 2 * g i * (∑ j ∈ s, g j) + ∑ j ∈ s, (g j) ^ 2 := fun i _ => by
      have h1 : ∀ j ∈ s, (g i - g j) ^ 2 = (g i) ^ 2 - 2 * g i * g j + (g j) ^ 2 :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ s, 2 * g i * (∑ j ∈ s, g j) = 2 * (∑ i ∈ s, g i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  linarith

end

end SelectiveEval
