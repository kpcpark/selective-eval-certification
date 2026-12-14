module

public import SelectiveEval.Statement
public import SelectiveEval.ClampedDescent
public import SelectiveEval.FiniteConcentration
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Certifiable Black-Box Selective Evaluation
## Module 3: 3-Regime Selective Interactive Phase Transition & Sample Lower Bound

Proves **Main Theorem 1(b)** (and assembles full `MainTheorem1Spec`) from
`SelectiveEval/Statement.lean`:
1. Exact transcript-to-tree soundness & completeness bridge for `selectiveClampedBBProto`
   against arbitrary sample-aware adaptive `BBProver`s (reusing Module 1's clamped
   balanced binary-tree martingale and Module 2's adaptive Chernoff/Bernstein bounds).
2. Exact first-`mEff` emitted truncation factorization (`selective_truncation_expect`),
   yielding both Regime 1 ($\beta = 0$, directly resolving `A2 App. B.1`'s open range
   $2\kappa^\star < g \le 2\kappa$) and Regime 2 ($0 < \beta < 1 - 2\rho$).
3. Regime 3 total selective-hiding impossibility on `Fin 4` (both strict and closed
   soundness, including total blackout at $\beta \ge 1 - 2\rho$ or $\gamma \ge 1/2$).
4. Matching finite-Pinsker selective sample lower bound on `Fin 5` under explicit
   interior hypotheses.
-/

namespace SelectiveEval

@[expose] public section

open Finset

/-! ### 1. Protocol Validity, Query Locality & Transcript-to-Tree Bridge -/

theorem selectiveClampedBBProto_valid (X : Type) (M mEff q : ℕ) (εc γ a τAcc : ℝ)
    (hm : 1 ≤ mEff) :
    (selectiveClampedBBProto X M mEff q εc γ a τAcc).Valid := by
  have hm0 : mEff ≠ 0 := by omega
  have hpow_pos : (0 : ℝ) < (mEff : ℝ) ^ q := by
    have : (0 : ℝ) < (mEff : ℝ) := by exact_mod_cast (by omega : 0 < mEff)
    positivity
  refine ⟨fun _ => ?_, ?_⟩
  · simp only [selectiveClampedBBProto, hm0, ↓reduceIte]
    positivity
  · change (∑ _c : Fin q → Fin mEff, if mEff = 0 then (0 : ℝ) else 1 / (mEff : ℝ) ^ q) = 1
    simp only [hm0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact mul_one_div_cancel (ne_of_gt hpow_pos)

theorem selectiveClampedBBProto_query_local (X : Type) (M mEff q : ℕ) (εc γ a τAcc : ℝ)
    (c : Fin q → Fin mEff) (xs : Fin M → X × Bool) (fV fV' φ : X → ℝ) (σ : ℝ)
    (hist : List ((ℝ × ℝ) × Bool))
    (hagree : ∀ t : Fin q, clampedLeafEval xs fV (c t).val = clampedLeafEval xs fV' (c t).val) :
    (selectiveClampedBBProto X M mEff q εc γ a τAcc).vAccept c xs fV φ σ hist =
      (selectiveClampedBBProto X M mEff q εc γ a τAcc).vAccept c xs fV' φ σ hist := by
  simp only [selectiveClampedBBProto]
  congr 2
  have hfilt :
      (Finset.univ.filter fun t : Fin q =>
        evalTranscriptDescentReject mEff (c t).val (1 + t.val * Nat.clog 2 mEff) γ
          (clampedLeafEval xs fV (c t).val) (((hist.reverse[0]?).map (·.1.1)).getD 0)
          hist.reverse = true) =
      (Finset.univ.filter fun t : Fin q =>
        evalTranscriptDescentReject mEff (c t).val (1 + t.val * Nat.clog 2 mEff) γ
          (clampedLeafEval xs fV' (c t).val) (((hist.reverse[0]?).map (·.1.1)).getD 0)
          hist.reverse = true) := by
    refine Finset.filter_congr fun t _ => ?_
    rw [hagree t]
  rw [hfilt]

/-- Length and chronological lookup of `runTranscript`. -/
theorem runTranscript_length {X : Type} {s : ℕ} (proto : BBInteractiveProto X s)
    (P : BBProver X s proto.VMsg proto.PMsg) (c : proto.Coin) (xs : Fin s → X × Bool)
    (fV φ : X → ℝ) (σ : ℝ) :
    ∀ r : ℕ, (runTranscript proto P c xs fV φ σ r).length = r := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih => simp [runTranscript, ih]

theorem runTranscript_reverse_getElem? {X : Type} {s : ℕ} (proto : BBInteractiveProto X s)
    (P : BBProver X s proto.VMsg proto.PMsg) (c : proto.Coin) (xs : Fin s → X × Bool)
    (fV φ : X → ℝ) (σ : ℝ) :
    ∀ {r N : ℕ}, r < N →
      (runTranscript proto P c xs fV φ σ N).reverse[r]? =
        some (P r xs (runTranscript proto P c xs fV φ σ r),
          proto.vMsg r c xs fV φ σ (runTranscript proto P c xs fV φ σ r)
            (P r xs (runTranscript proto P c xs fV φ σ r))) := by
  intro r N hrN
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [runTranscript, List.reverse_cons]
    have hlen : (runTranscript proto P c xs fV φ σ N).reverse.length = N := by
      rw [List.length_reverse, runTranscript_length]
    by_cases hlt : r < N
    · rw [List.getElem?_append_left (by omega)]
      exact ih hlt
    · have heq : r = N := by omega
      subst heq
      rw [List.getElem?_append_right (by omega)]
      simp [hlen]

/-- Transcript prefix locality for `selectiveClampedBBProto`:
the transcript up to round `1 + t * d + k` depends only on `c 0 .. c (t - 1)` and the
first `k` branch bits of `c t`. -/
theorem clamped_transcript_prefix_eq {X : Type} {M mEff q : ℕ} {εc γ a τAcc : ℝ}
    (P : BBProver X M Bool (ℝ × ℝ)) (xs : Fin M → X × Bool) (fV φ : X → ℝ) (σ : ℝ)
    (c₁ c₂ : Fin q → Fin mEff) (t : Fin q) (k : ℕ) (hk : k ≤ Nat.clog 2 mEff)
    (hprev : ∀ t' : Fin q, t'.val < t.val → c₁ t' = c₂ t')
    (hbits : ∀ k' < k, treeBranchDir mEff (c₁ t).val k' = treeBranchDir mEff (c₂ t).val k') :
    ∀ r ≤ 1 + t.val * Nat.clog 2 mEff + k,
      runTranscript (selectiveClampedBBProto X M mEff q εc γ a τAcc) P c₁ xs fV φ σ r =
        runTranscript (selectiveClampedBBProto X M mEff q εc γ a τAcc) P c₂ xs fV φ σ r := by
  intro r hr
  induction r with
  | zero => rfl
  | succ r ih =>
    have hih := ih (Nat.le_of_succ_le hr)
    simp only [runTranscript]
    rw [hih]
    congr 2
    simp only [selectiveClampedBBProto]
    set d := Nat.clog 2 mEff
    by_cases hr0 : r = 0 ∨ d = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]
      have hr_pos : 0 < r := by omega
      have hd_pos : 0 < d := by omega
      set idx := r - 1
      have hidx_lt : idx < t.val * d + k := by omega
      have hdiv_le : idx / d ≤ t.val := by
        have hlt_td : idx < (t.val + 1) * d := by nlinarith
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hd_pos).2 hlt_td)
      have hdiv_lt_q : idx / d < q := lt_of_le_of_lt hdiv_le t.isLt
      simp only [hdiv_lt_q, ↓reduceDIte]
      by_cases hlt_t : idx / d < t.val
      · rw [hprev ⟨idx / d, hdiv_lt_q⟩ hlt_t]
      · have heq_t : idx / d = t.val := by omega
        have hfin : (⟨idx / d, hdiv_lt_q⟩ : Fin q) = t := Fin.ext heq_t
        rw [hfin]
        have hmod_lt : idx % d < k := by
          have hdm := Nat.div_add_mod idx d
          rw [heq_t] at hdm
          nlinarith
        exact hbits (idx % d) hmod_lt

/-- Explicit transcript wrapper with concrete `List ((ℝ × ℝ) × Bool)` return type to avoid
dependent `BBInteractiveProto.PMsg` unification overhead. -/
noncomputable def clampedTranscript {X : Type} {M mEff q : ℕ} {εc γ a τAcc : ℝ}
    (P : BBProver X M Bool (ℝ × ℝ)) (c : Fin q → Fin mEff) (xs : Fin M → X × Bool)
    (fV φ : X → ℝ) (σ : ℝ) (r : ℕ) : List ((ℝ × ℝ) × Bool) :=
  runTranscript (selectiveClampedBBProto X M mEff q εc γ a τAcc) P c xs fV φ σ r

theorem clampedTranscript_prefix_eq {X : Type} {M mEff q : ℕ} {εc γ a τAcc : ℝ}
    (P : BBProver X M Bool (ℝ × ℝ)) (xs : Fin M → X × Bool) (fV φ : X → ℝ) (σ : ℝ)
    (c₁ c₂ : Fin q → Fin mEff) (t : Fin q) (k : ℕ) (hk : k ≤ Nat.clog 2 mEff)
    (hprev : ∀ t' : Fin q, t'.val < t.val → c₁ t' = c₂ t')
    (hbits : ∀ k' < k, treeBranchDir mEff (c₁ t).val k' = treeBranchDir mEff (c₂ t).val k')
    {r : ℕ} (hr : r ≤ 1 + t.val * Nat.clog 2 mEff + k) :
    clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) P c₁ xs fV φ σ r =
      clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) P c₂ xs fV φ σ r :=
  clamped_transcript_prefix_eq P xs fV φ σ c₁ c₂ t k hk hprev hbits r hr

theorem clampedTranscript_reverse_getElem? {X : Type} {M mEff q : ℕ} {εc γ a τAcc : ℝ}
    (P : BBProver X M Bool (ℝ × ℝ)) (c : Fin q → Fin mEff) (xs : Fin M → X × Bool)
    (fV φ : X → ℝ) (σ : ℝ) {r N : ℕ} (hrN : r < N) :
    (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) P c xs fV φ σ N).reverse[r]? =
      some (P r xs (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) P c xs fV φ σ r),
        (selectiveClampedBBProto X M mEff q εc γ a τAcc).vMsg r c xs fV φ σ
          (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) P c xs fV φ σ r)
          (P r xs (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) P c xs fV φ σ r))) :=
  runTranscript_reverse_getElem? (selectiveClampedBBProto X M mEff q εc γ a τAcc) P c xs fV φ σ hrN

theorem clampedTranscript_W0 {X : Type} {M mEff q : ℕ} {εc γ a τAcc : ℝ}
    (P : BBProver X M Bool (ℝ × ℝ)) (c : Fin q → Fin mEff) (xs : Fin M → X × Bool)
    (fV φ : X → ℝ) (σ : ℝ) :
    (((clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
      P c xs fV φ σ (1 + q * Nat.clog 2 mEff)).reverse[0]?).map (·.1.1)).getD (0 : ℝ) =
      (P 0 xs []).1 := by
  have hr0 : 0 < 1 + q * Nat.clog 2 mEff := by omega
  rw [clampedTranscript_reverse_getElem? P c xs fV φ σ hr0]
  rfl

theorem clamped_vAccept_eq {X : Type} {M mEff q : ℕ} {εc γ a τAcc : ℝ}
    (c : Fin q → Fin mEff) (xs : Fin M → X × Bool) (fV φ : X → ℝ) (σ : ℝ)
    (hist : List ((ℝ × ℝ) × Bool)) :
    (selectiveClampedBBProto X M mEff q εc γ a τAcc).vAccept c xs fV φ σ hist =
      (decide (mEff ≤ (emittedList xs).length) &&
       decide ((0 : ℝ) ≤ ((hist.reverse[0]?).map (·.1.1)).getD (0 : ℝ) ∧
         ((hist.reverse[0]?).map (·.1.1)).getD (0 : ℝ) ≤ (mEff : ℝ) ∧
         |((hist.reverse[0]?).map (·.1.1)).getD (0 : ℝ) / (mEff : ℝ) - σ| ≤ εc + a) &&
       decide (((Finset.univ.filter fun t : Fin q =>
         evalTranscriptDescentReject mEff (c t).val (1 + t.val * Nat.clog 2 mEff) γ
           (clampedLeafEval xs fV (c t).val)
           (((hist.reverse[0]?).map (·.1.1)).getD (0 : ℝ))
           hist.reverse = true).card : ℝ) ≤ τAcc * (q : ℝ))) := rfl

theorem clamped_acceptKernel_eq {X : Type} {M mEff q : ℕ} {εc γ a τAcc : ℝ}
    (P : BBProver X M Bool (ℝ × ℝ)) (xs : Fin M → X × Bool) (fV φ : X → ℝ) (σ : ℝ) :
    acceptKernel (selectiveClampedBBProto X M mEff q εc γ a τAcc) P xs fV φ σ =
      ∑ c : Fin q → Fin mEff,
        if (selectiveClampedBBProto X M mEff q εc γ a τAcc).vAccept c xs fV φ σ
            (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
              P c xs fV φ σ (1 + q * Nat.clog 2 mEff)) = true
        then (if mEff = 0 then (0 : ℝ) else 1 / (mEff : ℝ) ^ q) else 0 := rfl

/-- Exact depth `k < Nat.clog 2 mEff` where internal interval `(l, r)` appears along leaf `l`. -/
def treeNodeDepth (mEff l r : ℕ) : ℕ :=
  ((List.range (Nat.clog 2 mEff)).find? fun k => decide (treeIntervalAt mEff l k = (l, r))).getD 0

theorem treeIntervalAt_len_strict_drop (m j k : ℕ)
    (hge : 2 ≤ (treeIntervalAt m j k).2 - (treeIntervalAt m j k).1) :
    (treeIntervalAt m j (k + 1)).2 - (treeIntervalAt m j (k + 1)).1 <
      (treeIntervalAt m j k).2 - (treeIntervalAt m j k).1 := by
  rcases hI : treeIntervalAt m j k with ⟨l, r⟩
  rw [hI] at hge
  have hstep : treeIntervalAt m j (k + 1) =
      if r - l ≤ 1 then (l, r)
      else if j < l + (r - l) / 2 then (l, l + (r - l) / 2)
      else (l + (r - l) / 2, r) := by
    simp [treeIntervalAt, hI]
  rw [hstep]
  have hn : ¬ (r - l ≤ 1) := by omega
  simp only [hn, ↓reduceIte]
  split_ifs <;> dsimp only <;> omega

theorem treeIntervalAt_len_antitone (m j : ℕ) :
    ∀ k₁ k₂, k₁ ≤ k₂ →
      (treeIntervalAt m j k₂).2 - (treeIntervalAt m j k₂).1 ≤
        (treeIntervalAt m j k₁).2 - (treeIntervalAt m j k₁).1 := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact le_refl _
  | @step k _ ih =>
    refine le_trans ?_ ih
    rcases hI : treeIntervalAt m j k with ⟨l, r⟩
    have hstep : treeIntervalAt m j (k + 1) =
        if r - l ≤ 1 then (l, r)
        else if j < l + (r - l) / 2 then (l, l + (r - l) / 2)
        else (l + (r - l) / 2, r) := by
      simp [treeIntervalAt, hI]
    rw [hstep]
    split_ifs <;> dsimp only <;> omega

theorem treeNodeDepth_eq {mEff j k : ℕ} (hjm : j < mEff) (hk : k < Nat.clog 2 mEff)
    (hge : 2 ≤ (treeIntervalAt mEff j k).2 - (treeIntervalAt mEff j k).1) :
    treeNodeDepth mEff (treeIntervalAt mEff j k).1 (treeIntervalAt mEff j k).2 = k := by
  rcases hI : treeIntervalAt mEff j k with ⟨l, r⟩
  rw [hI] at hge
  have hmem := treeIntervalAt_mem mEff j k hjm
  rw [hI] at hmem
  have hl_eq := (treeIntervalAt_eq_of_mem mEff j l hjm k
    (by rw [hI]) (by rw [hI]; change l < r; change 2 ≤ r - l at hge; omega)).1
  have huniq : ∀ k' < Nat.clog 2 mEff, treeIntervalAt mEff l k' = (l, r) ↔ k' = k := by
    intro k' hk'
    constructor
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlen_eq : (treeIntervalAt mEff l k').2 - (treeIntervalAt mEff l k').1 = r - l := by
          rw [heq]
        have hdrop : (treeIntervalAt mEff l (k' + 1)).2 - (treeIntervalAt mEff l (k' + 1)).1 <
            (treeIntervalAt mEff l k').2 - (treeIntervalAt mEff l k').1 :=
          treeIntervalAt_len_strict_drop mEff l k' (by dsimp only at hge; omega)
        have hanti := treeIntervalAt_len_antitone mEff l (k' + 1) k (by omega)
        have hIk : treeIntervalAt mEff l k = (l, r) := (hl_eq k (le_refl k)).trans hI
        rw [hIk] at hanti
        dsimp only at hanti
        omega
      · have hIk : treeIntervalAt mEff l k = (l, r) := (hl_eq k (le_refl k)).trans hI
        have hdrop : (treeIntervalAt mEff l (k + 1)).2 - (treeIntervalAt mEff l (k + 1)).1 <
            (treeIntervalAt mEff l k).2 - (treeIntervalAt mEff l k).1 :=
          treeIntervalAt_len_strict_drop mEff l k (by rw [hIk]; exact hge)
        have hanti := treeIntervalAt_len_antitone mEff l (k + 1) k' (by omega)
        rw [heq] at hanti
        rw [hIk] at hdrop
        dsimp only at hanti hdrop
        omega
    · intro heq
      rw [heq]
      exact (hl_eq k (le_refl k)).trans hI
  unfold treeNodeDepth
  have hfind :
      ((List.range (Nat.clog 2 mEff)).find? fun k' => decide (treeIntervalAt mEff l k' = (l, r))) =
        some k := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨decide_eq_true ((huniq k hk).2 rfl),
      List.range k, (List.range (Nat.clog 2 mEff)).drop (k + 1), ?_, ?_⟩
    · have hlt_len : k < (List.range (Nat.clog 2 mEff)).length := by simp [hk]
      have hdrop : (List.range (Nat.clog 2 mEff)).drop k =
          k :: (List.range (Nat.clog 2 mEff)).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hlt_len, List.getElem_range]
      have htake : (List.range (Nat.clog 2 mEff)).take k = List.range k := by
        rw [List.take_range, Nat.min_eq_left (le_of_lt hk)]
      rw [← htake, ← hdrop, List.take_append_drop]
    · intro k' hk'
      have hlt : k' < k := List.mem_range.1 hk'
      simp [decide_eq_false (mt (huniq k' (lt_trans hlt hk)).1 (ne_of_lt hlt))]
  rw [hfind]
  rfl

/-- Extend prefix `pref : Fin t.val → Fin mEff` with leaf `leaf : Fin mEff` at coordinate `t`
and `defaultLeaf` on slots `> t`. -/
def extendCoin {mEff q : ℕ} (t : Fin q) (pref : Fin t.val → Fin mEff)
    (leaf defaultLeaf : Fin mEff) : Fin q → Fin mEff :=
  fun i =>
    if hlt : i.val < t.val then pref ⟨i.val, hlt⟩
    else if i = t then leaf
    else defaultLeaf

/-- Induced `TreeProver` for descent `t` and fixed coin prefix `pref` of an arbitrary `BBProver`. -/
noncomputable def inducedTreeProver {X : Type} {M mEff q : ℕ} {εc γ a τAcc : ℝ}
    (hm : 1 ≤ mEff) (P : BBProver X M Bool (ℝ × ℝ)) (xs : Fin M → X × Bool)
    (fV φ : X → ℝ) (σ : ℝ) (t : Fin q) (pref : Fin t.val → Fin mEff) : TreeProver :=
  fun l r _ =>
    let d := Nat.clog 2 mEff
    let k := treeNodeDepth mEff l r
    let leaf0 : Fin mEff := if hl : l < mEff then ⟨l, hl⟩ else ⟨0, hm⟩
    let c := extendCoin t pref leaf0 ⟨0, hm⟩
    let rIdx := 1 + t.val * d + k
    P rIdx xs (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) P c xs fV φ σ rIdx)

/-- Exact equivalence between transcript descent evaluation and `treeDescentLeafRejectAux`
for `inducedTreeProver`, for every leaf `j : Fin mEff` and root claim `W ∈ [0, mEff]`. -/
theorem evalTranscriptDescent_eq_leafReject {X : Type} {M mEff q : ℕ} {εc γ a τAcc : ℝ}
    (hm : 1 ≤ mEff) (P : BBProver X M Bool (ℝ × ℝ)) (xs : Fin M → X × Bool)
    (fV φ : X → ℝ) (σ : ℝ) (c : Fin q → Fin mEff) (t : Fin q)
    (hW0 : (0 : ℝ) ≤ (P 0 xs []).1)
    (hW1 : (P 0 xs []).1 ≤ (mEff : ℝ)) :
    let tr := (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
      P c xs fV φ σ (1 + q * Nat.clog 2 mEff)).reverse
    let P_ind := inducedTreeProver (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
      hm P xs fV φ σ t (adaptedPrefix c t)
    evalTranscriptDescentReject mEff (c t).val (1 + t.val * Nat.clog 2 mEff) γ
      (clampedLeafEval xs fV (c t).val) (P 0 xs []).1 tr =
    treeDescentLeafRejectAux (clampedLeafEval xs fV) γ P_ind (c t).val (Nat.clog 2 mEff) 0 mEff
      (P 0 xs []).1 := by
  intro tr P_ind
  set d := Nat.clog 2 mEff
  set j := (c t).val
  have hjm : j < mEff := (c t).isLt
  have haux : ∀ (kRem : ℕ) (hk : kRem ≤ d) (curW : ℝ),
      0 ≤ curW →
      curW ≤ (((treeIntervalAt mEff j (d - kRem)).2 - (treeIntervalAt mEff j (d - kRem)).1 : ℕ) : ℝ) →
      let (l, r) := treeIntervalAt mEff j (d - kRem)
      let res := evalTranscriptDescentAux mEff j (1 + t.val * d) tr kRem l r curW false
      (res.2 || !decide (|res.1 - clampedLeafEval xs fV j| ≤ γ)) =
        treeDescentLeafRejectAux (clampedLeafEval xs fV) γ P_ind j kRem l r curW := by
    intro kRem
    induction kRem with
    | zero =>
      intro _ curW hc0 hc1
      have hleaf := treeIntervalAt_leaf_at_clog mEff j hjm
      rw [Nat.sub_zero] at hc1 ⊢
      change curW ≤ (((treeIntervalAt mEff j (Nat.clog 2 mEff)).2 -
        (treeIntervalAt mEff j (Nat.clog 2 mEff)).1 : ℕ) : ℝ) at hc1
      rw [hleaf] at hc1
      have hlen1 : j + 1 - j = 1 := by omega
      have hW1' : curW ≤ 1 := by simpa [hlen1] using hc1
      change let (l, r) := treeIntervalAt mEff j (Nat.clog 2 mEff)
        ((evalTranscriptDescentAux mEff j (1 + t.val * d) tr 0 l r curW false).2 ||
          !decide (|(evalTranscriptDescentAux mEff j (1 + t.val * d) tr 0 l r curW false).1 -
            clampedLeafEval xs fV j| ≤ γ)) =
        treeDescentLeafRejectAux (clampedLeafEval xs fV) γ P_ind j 0 l r curW
      rw [hleaf]
      simp only [evalTranscriptDescentAux, treeDescentLeafRejectAux, hlen1, Nat.cast_one,
        Bool.false_or]
      by_cases hband : |curW - clampedLeafEval xs fV j| ≤ γ <;> simp [hc0, hW1', hband]
    | succ kRem ih =>
      intro hk curW hc0 hc1
      set step := d - (kRem + 1)
      rcases hI : treeIntervalAt mEff j step with ⟨l, r⟩
      rw [hI] at hc1
      dsimp only at hc1 ⊢
      have hmem := treeIntervalAt_mem mEff j step hjm
      rw [hI] at hmem
      have hWrange : 0 ≤ curW ∧ curW ≤ ((r - l : ℕ) : ℝ) := ⟨hc0, hc1⟩
      simp only [evalTranscriptDescentAux, treeDescentLeafRejectAux, hWrange, and_self,
        decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hleaf : r - l ≤ 1
      · simp only [hleaf, ↓reduceIte, Bool.false_or]
        have hlj : l = j := by omega
        rw [hlj]
      · simp only [hleaf, ↓reduceIte]
        have hge2 : 2 ≤ r - l := by omega
        have hstep_lt : step < d := by omega
        have hdepth : treeNodeDepth mEff l r = step := by
          have := treeNodeDepth_eq hjm hstep_lt (by rw [hI]; exact hge2)
          simpa [hI] using this
        have hround_lt : 1 + t.val * d + step < 1 + q * d := by
          have : t.val * d + d ≤ q * d := by
            have ht1 : t.val + 1 ≤ q := t.isLt
            calc t.val * d + d = (t.val + 1) * d := by ring
              _ ≤ q * d := Nat.mul_le_mul_right d ht1
          omega
        have htr_get :
            ((tr[1 + t.val * d + step]?).map (·.1)).getD (0, 0) = P_ind l r curW := by
          change (((clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
            P c xs fV φ σ (1 + q * d)).reverse[1 + t.val * d + step]?).map (·.1)).getD (0, 0) = _
          rw [clampedTranscript_reverse_getElem? P c xs fV φ σ hround_lt]
          simp only [P_ind, inducedTreeProver, hdepth]
          have hlm : l < mEff := by omega
          simp only [hlm, ↓reduceDIte]
          set c2 := extendCoin t (adaptedPrefix c t) ⟨l, hlm⟩ ⟨0, hm⟩
          have hprev : ∀ t' : Fin q, t'.val < t.val → c t' = c2 t' := by
            intro t' ht'
            simp [c2, extendCoin, adaptedPrefix, ht']
          have hbits : ∀ k' < step, treeBranchDir mEff (c t).val k' = treeBranchDir mEff (c2 t).val k' := by
            intro k' hk'
            have hc2t : (c2 t).val = l := by simp [c2, extendCoin]
            rw [hc2t]
            exact ((treeIntervalAt_eq_of_mem mEff j l hjm step (by rw [hI])
              (by rw [hI]; change l < r; omega)).2 k' hk').symm
          rw [clampedTranscript_prefix_eq P xs fV φ σ c c2 t step (le_of_lt hstep_lt) hprev hbits
            (le_refl _)]
          rfl
        have hidx_eq : Nat.clog 2 mEff - (kRem + 1) = step := rfl
        rw [hidx_eq, htr_get]
        rcases hPval : P_ind l r curW with ⟨WL, WR⟩
        dsimp only
        set mid := l + (r - l) / 2
        by_cases hgood : 0 ≤ WL ∧ WL ≤ ((mid - l : ℕ) : ℝ) ∧
            0 ≤ WR ∧ WR ≤ ((r - mid : ℕ) : ℝ) ∧ WL + WR = curW
        · simp only [hgood, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hnext_eq : d - kRem = step + 1 := by omega
          have hstep_next : treeIntervalAt mEff j (d - kRem) =
              if j < mid then (l, mid) else (mid, r) := by
            rw [hnext_eq]
            simp [treeIntervalAt, hI, hleaf, mid]
          by_cases hlt : j < mid
          · simp only [hlt, ↓reduceIte]
            have ih_res := ih (Nat.le_of_succ_le hk) WL hgood.1
              (by rw [hstep_next]; simp [hlt, hgood.2.1])
            simpa [hstep_next, hlt] using ih_res
          · simp only [hlt, ↓reduceIte]
            have ih_res := ih (Nat.le_of_succ_le hk) WR hgood.2.2.1
              (by rw [hstep_next]; simp [hlt, hgood.2.2.2.1])
            simpa [hstep_next, hlt] using ih_res
        · simp only [hgood, decide_false, Bool.not_false, ↓reduceIte, Bool.true_or]
  have hroot := haux d (le_refl d) (P 0 xs []).1 hW0 (by simpa [Nat.sub_self, treeIntervalAt] using hW1)
  simpa [evalTranscriptDescentReject, Nat.sub_self, treeIntervalAt, j, d] using hroot

/-- Soundness error bound conditioned on a fixed sample `xs` with `mEff ≤ (emittedList xs).length`
whose empirical clamped-potential mean is separated from `σ` enough to force `pStar` per round. -/
theorem clamped_soundness_given_sample {X : Type} {M mEff q : ℕ} {εc γ a τAcc pStar d_gap : ℝ}
    (hm : 1 ≤ mEff) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hpStar : 0 < pStar) (hd_gap : 0 ≤ d_gap) (hτ : τAcc = pStar - d_gap)
    (xs : Fin M → X × Bool) (fV φ : X → ℝ) (σ : ℝ) (hfV : IsUnitValued fV)
    (hem : mEff ≤ (emittedList xs).length)
    (hsep : ∀ W : ℝ, 0 ≤ W → W ≤ (mEff : ℝ) → |W / (mEff : ℝ) - σ| ≤ εc + a →
      pStar ≤ posPart (|W / (mEff : ℝ) -
        (∑ j : Fin mEff, clampedPotential γ (clampedLeafEval xs fV j.val)) / (mEff : ℝ)| - γ) /
          (1 - 2 * γ))
    (P : BBProver X M Bool (ℝ × ℝ)) :
    acceptKernel (selectiveClampedBBProto X M mEff q εc γ a τAcc) P xs fV φ σ ≤
      Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * pStar)) := by
  set W0 : ℝ := (P 0 xs []).1
  have hm0 : mEff ≠ 0 := by omega
  by_cases hclaim : 0 ≤ W0 ∧ W0 ≤ (mEff : ℝ) ∧ |W0 / (mEff : ℝ) - σ| ≤ εc + a
  · set unifM : FinitePMF (Fin mEff) := ⟨fun _ => (1 : ℝ) / (mEff : ℝ)⟩
    have hunif_valid : unifM.Valid := by
      have hm_pos : (0 : ℝ) < (mEff : ℝ) := by exact_mod_cast (by omega : 0 < mEff)
      refine ⟨fun _ => by positivity, ?_⟩
      simp [unifM, ne_of_gt hm_pos]
    have hcoin_eq : ∀ c : Fin q → Fin mEff,
        (if mEff = 0 then (0 : ℝ) else 1 / (mEff : ℝ) ^ q) = unifM.prodProb q c := by
      intro c
      simp [hm0, unifM, FinitePMF.prodProb, one_div]
    set Z : (t : Fin q) → (Fin t.val → Fin mEff) → Fin mEff → Bool :=
      fun t pref j =>
        treeDescentLeafRejectAux (clampedLeafEval xs fV) γ
          (inducedTreeProver (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) hm P xs fV φ σ t pref)
          j.val (Nat.clog 2 mEff) 0 mEff W0
    have hcond : ∀ (t : Fin q) (pref : Fin t.val → Fin mEff),
        pStar ≤ ∑ j : Fin mEff, if Z t pref j then unifM.prob j else 0 := by
      intro t pref
      set P_ind := inducedTreeProver (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) hm P xs fV φ σ t pref
      set vVec : Fin mEff → ℝ := fun j => clampedLeafEval xs fV j.val
      have hv_unit : IsUnitValued vVec := by
        intro j
        unfold vVec clampedLeafEval
        cases hget : (emittedList xs)[j.val]? with
        | none => exact ⟨le_refl 0, by norm_num⟩
        | some x => exact hfV x
      have havg_eq :
          (∑ j : Fin mEff, if Z t pref j then unifM.prob j else 0) =
            treeDescentRejectProb mEff vVec γ P_ind W0 := by
        have h1 : (∑ j : Fin mEff, if Z t pref j then unifM.prob j else 0) =
            (∑ j : Fin mEff, if Z t pref j then (1 : ℝ) else 0) / (mEff : ℝ) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : Z t pref j = true <;> simp [h, unifM, div_eq_mul_inv]
        rw [h1]
        have hcongr :
            (∑ j : Fin mEff, if Z t pref j then (1 : ℝ) else 0) =
            ∑ j : Fin mEff,
              if treeDescentLeafRejectAux (fun k => if hk : k < mEff then vVec ⟨k, hk⟩ else 0) γ P_ind
                j.val (Nat.clog 2 mEff) 0 mEff W0 then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hfeq : ∀ k l r W, l < r → r ≤ mEff →
              treeDescentLeafRejectAux (clampedLeafEval xs fV) γ P_ind j.val k l r W =
                treeDescentLeafRejectAux (fun k' => if hk : k' < mEff then vVec ⟨k', hk⟩ else 0) γ P_ind
                  j.val k l r W := by
            intro k
            induction k with
            | zero =>
              intro l r W hlr hrm
              have hlm : l < mEff := lt_of_lt_of_le hlr hrm
              simp [treeDescentLeafRejectAux, hlm, vVec]
            | succ k ihk =>
              intro l r W hlr hrm
              have hlm : l < mEff := lt_of_lt_of_le hlr hrm
              unfold treeDescentLeafRejectAux
              by_cases hWr : 0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ)
              · simp only [hWr, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                by_cases hlf : r - l ≤ 1
                · simp [hlf, hlm, vVec]
                · simp only [hlf, ↓reduceIte]
                  rcases hPi : P_ind l r W with ⟨WL, WR⟩
                  dsimp only
                  split_ifs with hbad hlt
                  · rfl
                  · exact ihk l (l + (r - l) / 2) WL (by omega) (by omega)
                  · exact ihk (l + (r - l) / 2) r WR (by omega) hrm
              · simp [hWr]
          change (if treeDescentLeafRejectAux (clampedLeafEval xs fV) γ P_ind
            j.val (Nat.clog 2 mEff) 0 mEff W0 = true then (1 : ℝ) else 0) = _
          rw [hfeq (Nat.clog 2 mEff) 0 mEff W0 (by omega) (le_refl mEff)]
        rw [hcongr]
        exact treeDescentLeafReject_avg_root vVec γ P_ind W0 hm
      rw [havg_eq]
      exact le_trans (hsep W0 hclaim.1 hclaim.2.1 hclaim.2.2)
        (treeDescentRejectProb_lb vVec P_ind hm hv_unit hγ0 hγ hclaim.1 hclaim.2.1)
    have hkern_le :
        acceptKernel (selectiveClampedBBProto X M mEff q εc γ a τAcc) P xs fV φ σ ≤
        ∑ c : Fin q → Fin mEff,
          if ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ) ≤
              (pStar - d_gap) * (q : ℝ)
          then unifM.prodProb q c else 0 := by
      rw [clamped_acceptKernel_eq]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [hcoin_eq c, clamped_vAccept_eq, clampedTranscript_W0]
      have hrej_eq :
          (Finset.univ.filter fun t : Fin q =>
            evalTranscriptDescentReject mEff (c t).val (1 + t.val * Nat.clog 2 mEff) γ
              (clampedLeafEval xs fV (c t).val) (P 0 xs []).1
              (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
                P c xs fV φ σ (1 + q * Nat.clog 2 mEff)).reverse = true) =
          (Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t) = true) := by
        refine Finset.filter_congr fun t _ => ?_
        have hbridge := evalTranscriptDescent_eq_leafReject (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
          hm P xs fV φ σ c t hclaim.1 hclaim.2.1
        dsimp only at hbridge
        rw [hbridge]
      rw [hrej_eq, hτ]
      have h1 : decide (mEff ≤ (emittedList xs).length) = true := decide_eq_true hem
      have h2 : decide ((0 : ℝ) ≤ (P 0 xs []).1 ∧ (P 0 xs []).1 ≤ (mEff : ℝ) ∧
          |(P 0 xs []).1 / (mEff : ℝ) - σ| ≤ εc + a) = true :=
        decide_eq_true hclaim
      simp only [h1, h2, Bool.true_and, decide_eq_true_eq]
      exact le_refl _
    exact le_trans hkern_le (martingale_lower_chernoff unifM hunif_valid Z hpStar hd_gap hcond)
  · have hzero : acceptKernel (selectiveClampedBBProto X M mEff q εc γ a τAcc) P xs fV φ σ = 0 := by
      rw [clamped_acceptKernel_eq]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [clamped_vAccept_eq, clampedTranscript_W0]
      have h2 : decide ((0 : ℝ) ≤ (P 0 xs []).1 ∧ (P 0 xs []).1 ≤ (mEff : ℝ) ∧
          |(P 0 xs []).1 / (mEff : ℝ) - σ| ≤ εc + a) = false :=
        decide_eq_false hclaim
      simp [h2]
    rw [hzero]
    exact le_of_lt (Real.exp_pos _)

/-- Reconstruct balanced-tree interval `(l, r)` from a chronological list of branch bits. -/
def intervalFromBits (mEff : ℕ) (bits : List Bool) : ℕ × ℕ :=
  bits.foldl (fun lr b =>
    if lr.2 - lr.1 ≤ 1 then lr
    else
      let mid := lr.1 + (lr.2 - lr.1) / 2
      if b then (mid, lr.2) else (lr.1, mid)) (0, mEff)

theorem intervalFromBits_eq_treeIntervalAt (mEff j : ℕ) :
    ∀ k : ℕ, intervalFromBits mEff (List.ofFn fun k' : Fin k => treeBranchDir mEff j k'.val) =
      treeIntervalAt mEff j k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold intervalFromBits at ih ⊢
    have hof : (List.ofFn fun k' : Fin (k + 1) => treeBranchDir mEff j k'.val) =
        (List.ofFn fun k' : Fin k => treeBranchDir mEff j k'.val) ++ [treeBranchDir mEff j k] := by
      rw [List.ofFn_succ', List.concat_eq_append]; rfl
    rw [hof, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rcases hI : treeIntervalAt mEff j k with ⟨l, r⟩
    have hstep : treeIntervalAt mEff j (k + 1) =
        if r - l ≤ 1 then (l, r)
        else if j < l + (r - l) / 2 then (l, l + (r - l) / 2)
        else (l + (r - l) / 2, r) := by
      simp [treeIntervalAt, hI]
    rw [hstep]
    by_cases hleaf : r - l ≤ 1
    · simp [hleaf]
    · simp only [hleaf, ↓reduceIte, treeBranchDir, hI]
      by_cases hlt : j < l + (r - l) / 2
      · have hnot : ¬ (l + (r - l) / 2 ≤ j) := by omega
        simp [hlt, hnot]
      · have hge : l + (r - l) / 2 ≤ j := by omega
        simp [hlt, hge]

/-- Honest `BBProver` for `selectiveClampedBBProto`: sends root sum `∑ fP(y_j)` at round `0`
and exact partial sums of `(l, mid)` and `(mid, r)` reconstructed from transcript branch bits. -/
noncomputable def honestClampedBBProver {X : Type} {M : ℕ} (mEff : ℕ) (fP : X → ℝ) :
    BBProver X M Bool (ℝ × ℝ) :=
  fun r xs hist =>
    let d := Nat.clog 2 mEff
    if r = 0 then (∑ j : Fin mEff, clampedLeafEval xs fP j.val, 0)
    else if d = 0 then (0, 0)
    else
      let idx := r - 1
      let t := idx / d
      let k := idx % d
      let tr := hist.reverse
      let bits := List.ofFn fun k' : Fin k => ((tr[1 + t * d + k'.val]?).map (·.2)).getD false
      let (l, rEnd) := intervalFromBits mEff bits
      let mid := l + (rEnd - l) / 2
      (∑ j ∈ Finset.Ico l mid, clampedLeafEval xs fP j,
       ∑ j ∈ Finset.Ico mid rEnd, clampedLeafEval xs fP j)

theorem honestClampedBBProver_step {X : Type} {M : ℕ} (mEff : ℕ) (fP : X → ℝ)
    {r t k : ℕ} (hr : r ≠ 0) (hd : Nat.clog 2 mEff ≠ 0)
    (hdiv : (r - 1) / Nat.clog 2 mEff = t) (hmod : (r - 1) % Nat.clog 2 mEff = k)
    (xs : Fin M → X × Bool) (hist : List ((ℝ × ℝ) × Bool)) :
    honestClampedBBProver mEff fP r xs hist =
      let bits := List.ofFn fun k' : Fin k =>
        ((hist.reverse[1 + t * Nat.clog 2 mEff + k'.val]?).map (·.2)).getD false
      let (l, rEnd) := intervalFromBits mEff bits
      let mid := l + (rEnd - l) / 2
      (∑ j ∈ Finset.Ico l mid, clampedLeafEval xs fP j,
       ∑ j ∈ Finset.Ico mid rEnd, clampedLeafEval xs fP j) := by
  subst hdiv; subst hmod
  unfold honestClampedBBProver
  dsimp only
  simp only [hr, hd, ↓reduceIte]

/-- Completeness error bound conditioned on a fixed good sample `xs` (`mEff ≤ |emittedList xs|`,
claim within `εc + a`, and empirical band violation rate `≤ pHon`). -/
theorem clamped_completeness_given_sample {X : Type} {M mEff q : ℕ} {εc γ a τAcc pHon d_gap : ℝ}
    (hm : 1 ≤ mEff) (hγ0 : 0 ≤ γ) (hpHon : 0 ≤ pHon) (hd_gap : 0 < d_gap) (hτ : τAcc = pHon + d_gap)
    (xs : Fin M → X × Bool) (fP fV φ : X → ℝ) (σ : ℝ) (hfP : IsUnitValued fP) (hfV : IsUnitValued fV)
    (hem : mEff ≤ (emittedList xs).length)
    (hclaim_ok : |(∑ j : Fin mEff, clampedLeafEval xs fP j.val) / (mEff : ℝ) - σ| ≤ εc + a)
    (hrho_ok : ((Finset.univ.filter fun j : Fin mEff =>
      γ < |clampedLeafEval xs fP j.val - clampedLeafEval xs fV j.val|).card : ℝ) / (mEff : ℝ) ≤ pHon) :
    1 - Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * (pHon + d_gap / 3))) ≤
      acceptKernel (selectiveClampedBBProto X M mEff q εc γ a τAcc)
        (honestClampedBBProver mEff fP) xs fV φ σ := by
  set Phon := honestClampedBBProver (M := M) mEff fP
  set pVec : Fin mEff → ℝ := fun j => clampedLeafEval xs fP j.val
  set vVec : Fin mEff → ℝ := fun j => clampedLeafEval xs fV j.val
  set W0 : ℝ := ∑ j : Fin mEff, pVec j
  have hm0 : mEff ≠ 0 := by omega
  have hPhon0 : (Phon 0 xs []).1 = W0 := by simp [Phon, honestClampedBBProver, W0, pVec]
  have hp_unit : IsUnitValued pVec := fun j => by
    unfold pVec clampedLeafEval; cases (emittedList xs)[j.val]? with
    | none => exact ⟨le_refl 0, by norm_num⟩ | some x => exact hfP x
  have hv_unit : IsUnitValued vVec := fun j => by
    unfold vVec clampedLeafEval; cases (emittedList xs)[j.val]? with
    | none => exact ⟨le_refl 0, by norm_num⟩ | some x => exact hfV x
  have hW0_ge : 0 ≤ W0 := Finset.sum_nonneg fun j _ => (hp_unit j).1
  have hW0_le : W0 ≤ (mEff : ℝ) := by
    calc W0 ≤ ∑ _j : Fin mEff, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hp_unit j).2
      _ = (mEff : ℝ) := by simp
  set unifM : FinitePMF (Fin mEff) := ⟨fun _ => (1 : ℝ) / (mEff : ℝ)⟩
  have hunif_valid : unifM.Valid := by
    have hm_pos : (0 : ℝ) < (mEff : ℝ) := by exact_mod_cast (by omega : 0 < mEff)
    refine ⟨fun _ => by positivity, ?_⟩
    simp [unifM, ne_of_gt hm_pos]
  have hcoin_eq : ∀ c : Fin q → Fin mEff,
      (if mEff = 0 then (0 : ℝ) else 1 / (mEff : ℝ) ^ q) = unifM.prodProb q c := by
    intro c
    simp [hm0, unifM, FinitePMF.prodProb, one_div]
  set Z : (t : Fin q) → (Fin t.val → Fin mEff) → Fin mEff → Bool :=
    fun t pref j =>
      treeDescentLeafRejectAux (clampedLeafEval xs fV) γ
        (inducedTreeProver (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) hm Phon xs fV φ σ t pref)
        j.val (Nat.clog 2 mEff) 0 mEff W0
  have hcond : ∀ (t : Fin q) (pref : Fin t.val → Fin mEff),
      (∑ j : Fin mEff, if Z t pref j then unifM.prob j else 0) ≤ pHon := by
    intro t pref
    set P_ind := inducedTreeProver (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) hm Phon xs fV φ σ t pref
    have hP_hon_eq : ∀ (j : Fin mEff) (k : ℕ), k < Nat.clog 2 mEff →
        let (l, r) := treeIntervalAt mEff j.val k
        2 ≤ r - l →
        P_ind l r 0 = honestTreeProver mEff pVec l r 0 := by
      intro j k hk
      rcases hI : treeIntervalAt mEff j.val k with ⟨l, r⟩
      dsimp only
      intro hge2
      have hmem := treeIntervalAt_mem mEff j.val k j.isLt
      rw [hI] at hmem
      have hdepth : treeNodeDepth mEff l r = k := by
        have := treeNodeDepth_eq j.isLt hk (by rw [hI]; exact hge2)
        simpa [hI] using this
      have hlm : l < mEff := by omega
      have hd_pos : 0 < Nat.clog 2 mEff := by omega
      set d := Nat.clog 2 mEff
      set rIdx := 1 + t.val * d + k
      have hrIdx_ne : rIdx ≠ 0 := by omega
      have hdiv_r : (rIdx - 1) / d = t.val := by
        have : rIdx - 1 = k + t.val * d := by omega
        rw [this, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt hk, zero_add]
      have hmod_r : (rIdx - 1) % d = k := by
        have : rIdx - 1 = k + t.val * d := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      set c_l := extendCoin t pref ⟨l, hlm⟩ ⟨0, hm⟩
      have hbits_eq :
          (List.ofFn fun k' : Fin k =>
            (((clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
              Phon c_l xs fV φ σ rIdx).reverse[1 + t.val * Nat.clog 2 mEff + k'.val]?).map (·.2)).getD false) =
          List.ofFn fun k' : Fin k => treeBranchDir mEff l k'.val := by
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        simp only [List.getElem_ofFn]
        have hidx_lt : idx < k := by simpa using h1
        have hlt_rIdx : 1 + t.val * Nat.clog 2 mEff + idx < rIdx := by
          change 1 + t.val * d + idx < 1 + t.val * d + k; omega
        rw [clampedTranscript_reverse_getElem? Phon c_l xs fV φ σ hlt_rIdx]
        simp only [Option.map_some, Option.getD_some, selectiveClampedBBProto]
        have hne0 : ¬ (1 + t.val * Nat.clog 2 mEff + idx = 0 ∨ Nat.clog 2 mEff = 0) := by omega
        simp only [hne0, ↓reduceIte]
        have hsub : 1 + t.val * d + idx - 1 = idx + t.val * d := by omega
        have hd_t : (1 + t.val * Nat.clog 2 mEff + idx - 1) / Nat.clog 2 mEff = t.val := by
          change (1 + t.val * d + idx - 1) / d = t.val
          rw [hsub, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt (lt_trans hidx_lt hk), zero_add]
        have hm_idx : (1 + t.val * Nat.clog 2 mEff + idx - 1) % Nat.clog 2 mEff = idx := by
          change (1 + t.val * d + idx - 1) % d = idx
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_trans hidx_lt hk)]
        simp only [hd_t, t.isLt, ↓reduceDIte, hm_idx]
        have hct : (c_l t).val = l := by simp [c_l, extendCoin]
        rw [hct]
      have hI_l : treeIntervalAt mEff l k = (l, r) :=
        ((treeIntervalAt_eq_of_mem mEff j.val l j.isLt k
          (by rw [hI]) (by rw [hI]; change l < r; omega)).1 k (le_refl k)).trans hI
      unfold P_ind inducedTreeProver
      simp only [hdepth, hlm, ↓reduceDIte]
      change honestClampedBBProver mEff fP rIdx xs
        (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc) Phon c_l xs fV φ σ rIdx) =
        honestTreeProver mEff pVec l r 0
      rw [honestClampedBBProver_step mEff fP hrIdx_ne (Nat.ne_of_gt hd_pos) hdiv_r hmod_r]
      dsimp only
      rw [hbits_eq, intervalFromBits_eq_treeIntervalAt, hI_l]
      unfold honestTreeProver
      have hrm : r ≤ mEff := hmem.2.2
      congr 1
      · refine Finset.sum_congr rfl fun idx hidx => ?_
        have hlt : idx < mEff := by have := (Finset.mem_Ico.1 hidx).2; omega
        simp [hlt, pVec]
      · refine Finset.sum_congr rfl fun idx hidx => ?_
        have hlt : idx < mEff := by have := (Finset.mem_Ico.1 hidx).2; omega
        simp [hlt, pVec]
    have hleaf_eq : ∀ j : Fin mEff,
        Z t pref j =
        treeDescentLeafRejectAux (fun k => if hk : k < mEff then vVec ⟨k, hk⟩ else 0) γ
          (honestTreeProver mEff pVec) j.val (Nat.clog 2 mEff) 0 mEff W0 := by
      intro j
      set d := Nat.clog 2 mEff
      have hgen : ∀ (kRem : ℕ) (hk : kRem ≤ d) (curW : ℝ),
          let (l, r) := treeIntervalAt mEff j.val (d - kRem)
          treeDescentLeafRejectAux (clampedLeafEval xs fV) γ P_ind j.val kRem l r curW =
          treeDescentLeafRejectAux (fun k => if hk : k < mEff then vVec ⟨k, hk⟩ else 0) γ
            (honestTreeProver mEff pVec) j.val kRem l r curW := by
        intro kRem
        induction kRem with
        | zero =>
          intro _ curW
          have hlf := treeIntervalAt_leaf_at_clog mEff j.val j.isLt
          rw [Nat.sub_zero]
          change let (l, r) := treeIntervalAt mEff j.val (Nat.clog 2 mEff); _
          rw [hlf]
          simp [treeDescentLeafRejectAux, j.isLt, vVec]
        | succ kRem ihk =>
          intro hk curW
          set step := d - (kRem + 1)
          rcases hI : treeIntervalAt mEff j.val step with ⟨l, r⟩
          dsimp only
          have hmem := treeIntervalAt_mem mEff j.val step j.isLt
          rw [hI] at hmem
          have hlm : l < mEff := by omega
          unfold treeDescentLeafRejectAux
          by_cases hWr : 0 ≤ curW ∧ curW ≤ ((r - l : ℕ) : ℝ)
          · simp only [hWr, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hlf : r - l ≤ 1
            · simp [hlf, hlm, vVec]
            · simp only [hlf, ↓reduceIte]
              have hstep_lt : step < d := by omega
              have hPeq : P_ind l r curW = honestTreeProver mEff pVec l r curW := by
                have h0 := hP_hon_eq j step hstep_lt
                rw [hI] at h0
                exact h0 (by omega)
              rw [hPeq]
              rcases honestTreeProver mEff pVec l r curW with ⟨WL, WR⟩
              dsimp only
              split_ifs with hbad hlt
              · rfl
              · have hnext : treeIntervalAt mEff j.val (d - kRem) = (l, l + (r - l) / 2) := by
                  rw [show d - kRem = step + 1 by omega]; simp [treeIntervalAt, hI, hlf, hlt]
                have := ihk (Nat.le_of_succ_le hk) WL
                simpa [hnext] using this
              · have hnext : treeIntervalAt mEff j.val (d - kRem) = (l + (r - l) / 2, r) := by
                  rw [show d - kRem = step + 1 by omega]; simp [treeIntervalAt, hI, hlf, hlt]
                have := ihk (Nat.le_of_succ_le hk) WR
                simpa [hnext] using this
          · simp [hWr]
      simpa [Z, Nat.sub_self, treeIntervalAt, d] using hgen d (le_refl d) W0
    have havg : (∑ j : Fin mEff, if Z t pref j then unifM.prob j else 0) =
        treeDescentRejectProb mEff vVec γ (honestTreeProver mEff pVec) W0 := by
      have h1 : (∑ j : Fin mEff, if Z t pref j then unifM.prob j else 0) =
          (∑ j : Fin mEff, if Z t pref j then (1 : ℝ) else 0) / (mEff : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : Z t pref j = true <;> simp [h, unifM, div_eq_mul_inv]
      rw [h1]
      simp_rw [hleaf_eq]
      exact treeDescentLeafReject_avg_root vVec γ (honestTreeProver mEff pVec) W0 hm
    rw [havg, treeDescentRejectProb_honest pVec vVec hm hp_unit hv_unit hγ0]
    exact hrho_ok
  have hcompl_eq :
      1 - acceptKernel (selectiveClampedBBProto X M mEff q εc γ a τAcc) Phon xs fV φ σ ≤
      ∑ c : Fin q → Fin mEff,
        if (pHon + d_gap) * (q : ℝ) <
            ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ)
        then unifM.prodProb q c else 0 := by
    have hsum1 : ∑ c : Fin q → Fin mEff, unifM.prodProb q c = 1 :=
      prodProb_sum_eq_one unifM hunif_valid q
    rw [← hsum1, clamped_acceptKernel_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [hcoin_eq c, clamped_vAccept_eq, clampedTranscript_W0, hPhon0]
    have hrej_eq :
        (Finset.univ.filter fun t : Fin q =>
          evalTranscriptDescentReject mEff (c t).val (1 + t.val * Nat.clog 2 mEff) γ
            (clampedLeafEval xs fV (c t).val) W0
            (clampedTranscript (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
              Phon c xs fV φ σ (1 + q * Nat.clog 2 mEff)).reverse = true) =
        (Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t) = true) := by
      refine Finset.filter_congr fun t _ => ?_
      have hbridge := evalTranscriptDescent_eq_leafReject (εc := εc) (γ := γ) (a := a) (τAcc := τAcc)
        hm Phon xs fV φ σ c t (by rw [hPhon0]; exact hW0_ge) (by rw [hPhon0]; exact hW0_le)
      dsimp only at hbridge
      rw [hPhon0] at hbridge
      rw [hbridge]
    rw [hrej_eq, hτ]
    have h1 : decide (mEff ≤ (emittedList xs).length) = true := decide_eq_true hem
    have h2 : decide (0 ≤ W0 ∧ W0 ≤ (mEff : ℝ) ∧ |W0 / (mEff : ℝ) - σ| ≤ εc + a) = true :=
      decide_eq_true ⟨hW0_ge, hW0_le, hclaim_ok⟩
    simp only [h1, h2, Bool.true_and, decide_eq_true_eq]
    by_cases hle : ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t) = true).card : ℝ) ≤
        (pHon + d_gap) * (q : ℝ)
    · have hnot : ¬ ((pHon + d_gap) * (q : ℝ) <
          ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ)) :=
        not_lt.2 hle
      simp [hle, hnot]
    · have hgt : (pHon + d_gap) * (q : ℝ) <
          ((Finset.univ.filter fun t : Fin q => Z t (adaptedPrefix c t) (c t)).card : ℝ) :=
        lt_of_not_ge hle
      simp [hle, hgt]
  have hbern := martingale_upper_bernstein unifM hunif_valid Z hpHon hd_gap hcond
  linarith

/-! ### 2. Emitted Conditional Law, First-`mEff` Truncation & Regimes 1–2 (`Thm 1b-i, ii`) -/

/-- Joint selective-emission PMF on `X × Bool` induced by `(D, φ)`. -/
noncomputable def selectiveEmitPMF {X : Type} [Fintype X] (D : FinitePMF X) (φ : X → ℝ) :
    FinitePMF (X × Bool) :=
  ⟨selectiveEmitProb D φ⟩

theorem selectiveEmitPMF_valid {X : Type} [Fintype X] (D : FinitePMF X) (φ : X → ℝ)
    (hD : D.Valid) (hφ : IsUnitValued φ) : (selectiveEmitPMF D φ).Valid := by
  refine ⟨fun p => ?_, ?_⟩
  · rcases p with ⟨x, b⟩
    cases b <;> simp only [selectiveEmitPMF, selectiveEmitProb, ↓reduceIte, Bool.false_eq_true]
    · exact mul_nonneg (hD.1 x) (by linarith [(hφ x).2])
    · exact mul_nonneg (hD.1 x) (hφ x).1
  · unfold selectiveEmitPMF
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : X, ∑ b : Bool, selectiveEmitProb D φ (x, b) = D.prob x := by
      intro x
      simp only [Fintype.sum_bool, selectiveEmitProb, ↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hinner]
    exact hD.2

/-- Conditional emitted-input PMF `Q(x) = D(x) φ(x) / coverage D φ` on `X`. -/
noncomputable def emittedPMF {X : Type} [Fintype X] (D : FinitePMF X) (φ : X → ℝ) : FinitePMF X :=
  ⟨emittedProb D φ⟩

theorem emittedPMF_valid {X : Type} [Fintype X] (D : FinitePMF X) (φ : X → ℝ)
    (hD : D.Valid) (hφ : IsUnitValued φ) (hcov : 0 < coverage D φ) :
    (emittedPMF D φ).Valid := by
  refine ⟨fun x => div_nonneg (mul_nonneg (hD.1 x) (hφ x).1) (le_of_lt hcov), ?_⟩
  change ∑ x : X, D.prob x * φ x / coverage D φ = 1
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  change coverage D φ * (coverage D φ)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt hcov)

theorem emittedPMF_expect_eq_selectiveRisk {X : Type} [Fintype X] (D : FinitePMF X) (f φ : X → ℝ) :
    (emittedPMF D φ).expect f = selectiveRisk D f φ := by
  change ∑ x : X, (D.prob x * φ x / coverage D φ) * f x = (∑ x : X, D.prob x * f x * φ x) / coverage D φ
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem emittedPMF_mismatch {X : Type} [Fintype X] (D : FinitePMF X) {β ρ γ : ℝ} {fP fV φ : X → ℝ}
    (hD : D.Valid) (hβ0 : 0 ≤ β) (hρ0 : 0 ≤ ρ) (hβρ : β < 1 - 2 * ρ)
    (hmis : MismatchSet D ρ γ fP fV) (hgate : IsValidGate D β φ) :
    MismatchSet (emittedPMF D φ) (rhoEff β ρ) γ fP fV := by
  rcases hmis with ⟨hfP, hfV, B, hBprob, hBband⟩
  refine ⟨hfP, hfV, B, ?_, hBband⟩
  have h1β : 0 < 1 - β := by linarith
  have hcov : 1 - β ≤ coverage D φ := hgate.2
  have hcov_pos : 0 < coverage D φ := lt_of_lt_of_le h1β hcov
  have hnum_le : ∑ x ∈ B, D.prob x * φ x ≤ ρ := by
    calc ∑ x ∈ B, D.prob x * φ x
        ≤ ∑ x ∈ B, D.prob x := Finset.sum_le_sum fun x _ => by
            nlinarith [hD.1 x, (hgate.1 x).2]
      _ = D.setProb B := rfl
      _ ≤ ρ := hBprob
  have hset : (emittedPMF D φ).setProb B = (∑ x ∈ B, D.prob x * φ x) / coverage D φ := by
    change ∑ x ∈ B, D.prob x * φ x / coverage D φ = (∑ x ∈ B, D.prob x * φ x) / coverage D φ
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hset, rhoEff_eq_div hβ0 hρ0 hβρ]
  calc (∑ x ∈ B, D.prob x * φ x) / coverage D φ
      ≤ ρ / coverage D φ := div_le_div_of_nonneg_right hnum_le (le_of_lt hcov_pos)
    _ ≤ ρ / (1 - β) := div_le_div_of_nonneg_left hρ0 h1β hcov

/-- Equivalence splitting off the first coordinate `Ω × (Fin M → Ω) ≃ (Fin (M + 1) → Ω)`. -/
def piConsEquiv (Ω : Type) (M : ℕ) : Ω × (Fin M → Ω) ≃ (Fin (M + 1) → Ω) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    rcases p with ⟨a, f⟩
    ext
    · rfl
    · simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

theorem emittedList_cons {X : Type} {M : ℕ} (p : X × Bool) (tail : Fin M → X × Bool) :
    emittedList (Fin.cons p tail) = if p.2 then p.1 :: emittedList tail else emittedList tail := by
  unfold emittedList
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.filterMap_cons]
  cases p.2 <;> rfl

theorem emittedList_length_eq_card {X : Type} :
    ∀ {M : ℕ} (xs : Fin M → X × Bool),
      (emittedList xs).length = (Finset.univ.filter fun i : Fin M => (xs i).2 = true).card
  | 0, xs => by simp [emittedList]
  | M + 1, xs => by
    have hcons : xs = Fin.cons (xs 0) (fun i : Fin M => xs i.succ) :=
      ((piConsEquiv (X × Bool) M).right_inv xs).symm
    have hlen : (emittedList xs).length =
        (if (xs 0).2 then 1 else 0) + (emittedList (fun i : Fin M => xs i.succ)).length := by
      conv_lhs => rw [hcons, emittedList_cons]
      cases (xs 0).2 <;> simp [Nat.add_comm]
    have hcard : (Finset.univ.filter fun i : Fin (M + 1) => (xs i).2 = true).card =
        (if (xs 0).2 then 1 else 0) +
          (Finset.univ.filter fun i : Fin M => (xs i.succ).2 = true).card := by
      have h1 : ∀ {n : ℕ} (q : Fin n → Bool),
          (Finset.univ.filter fun i : Fin n => q i = true).card =
            ∑ i : Fin n, if q i = true then 1 else 0 := fun q => by
        rw [Finset.card_filter]
      rw [h1, h1, Fin.sum_univ_succ]
    rw [hlen, hcard, emittedList_length_eq_card (fun i : Fin M => xs i.succ)]

/-- Exact first-`k` emitted-sample truncation factorization:
conditioned on `k ≤ (emittedList xs).length`, the first `k` emitted elements are i.i.d.
from `emittedPMF D φ`. -/
theorem selective_truncation_expect {X : Type} [Fintype X] (D : FinitePMF X) (φ : X → ℝ)
    (hD : D.Valid) (hφ : IsUnitValued φ) (hcov : 0 < coverage D φ) :
    ∀ (M k : ℕ) (h : (Fin k → X) → ℝ),
      (∑ xs : Fin M → X × Bool,
        selectiveEmitProdProb D φ M xs *
          (if hlen : k ≤ (emittedList xs).length
           then h (fun j : Fin k => (emittedList xs)[j.val]'(lt_of_lt_of_le j.isLt hlen))
           else 0)) =
      (∑ xs : Fin M → X × Bool,
        if k ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0) *
      (∑ ys : Fin k → X, (emittedPMF D φ).prodProb k ys * h ys) := by
  intro M
  induction M with
  | zero =>
    intro k h
    cases k with
    | zero =>
      have hsub : ∀ f g : Fin 0 → X, f = g := fun f g => funext fun i => Fin.elim0 i
      simp only [emittedList, selectiveEmitProdProb, FinitePMF.prodProb, List.ofFn_zero,
        List.filterMap_nil, List.length_nil, le_refl, ↓reduceDIte, ↓reduceIte, Finset.univ_unique,
        Finset.sum_singleton, Fin.prod_univ_zero, one_mul]
      congr 1; exact hsub _ _
    | succ k =>
      simp [emittedList]
  | succ M ih =>
    intro k h
    cases k with
    | zero =>
      have hsub : ∀ f g : Fin 0 → X, f = g := fun f g => funext fun i => Fin.elim0 i
      have hsum1 : ∑ xs : Fin (M + 1) → X × Bool, selectiveEmitProdProb D φ (M + 1) xs = 1 :=
        prodProb_sum_eq_one (selectiveEmitPMF D φ) (selectiveEmitPMF_valid D φ hD hφ) (M + 1)
      have hrew : ∀ xs : Fin (M + 1) → X × Bool,
          (fun j : Fin 0 => (emittedList xs)[j.val]'(lt_of_lt_of_le j.isLt (Nat.zero_le _))) = Fin.elim0 :=
        fun _ => hsub _ _
      simp only [Nat.zero_le, ↓reduceDIte, ↓reduceIte, hrew, ← Finset.sum_mul, hsum1, one_mul]
      simp only [FinitePMF.prodProb, Fin.prod_univ_zero, one_mul, Finset.univ_unique,
        Finset.sum_singleton]
      exact congrArg h (hsub _ _)
    | succ k =>
      set c := coverage D φ
      set Q := emittedPMF D φ
      have hdecomp : ∀ (g : (Fin (k + 1) → X) → ℝ),
          (∑ xs : Fin (M + 1) → X × Bool,
            selectiveEmitProdProb D φ (M + 1) xs *
              (if hlen : k + 1 ≤ (emittedList xs).length
               then g (fun j : Fin (k + 1) => (emittedList xs)[j.val]'(lt_of_lt_of_le j.isLt hlen))
               else 0)) =
          ((1 - c) * (∑ xs : Fin M → X × Bool,
              if k + 1 ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0) +
           c * (∑ xs : Fin M → X × Bool,
              if k ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0)) *
          (∑ ys : Fin (k + 1) → X, Q.prodProb (k + 1) ys * g ys) := by
        intro g
        rw [← Equiv.sum_comp (piConsEquiv (X × Bool) M), Fintype.sum_prod_type]
        have hprod_cons : ∀ (p : X × Bool) (tail : Fin M → X × Bool),
            selectiveEmitProdProb D φ (M + 1) (Fin.cons p tail) =
              selectiveEmitProb D φ p * selectiveEmitProdProb D φ M tail := fun p tail => by
          unfold selectiveEmitProdProb
          rw [Fin.prod_univ_succ]
          simp
        rw [Fintype.sum_prod_type]
        have hsplit_bool :
            (∑ x0 : X, ∑ b : Bool, ∑ tail : Fin M → X × Bool,
              selectiveEmitProdProb D φ (M + 1) (Fin.cons (x0, b) tail) *
                (if hlen : k + 1 ≤ (emittedList (Fin.cons (x0, b) tail)).length
                 then g (fun j : Fin (k + 1) =>
                   (emittedList (Fin.cons (x0, b) tail))[j.val]'(lt_of_lt_of_le j.isLt hlen))
                 else 0)) =
            (∑ x0 : X, ∑ tail : Fin M → X × Bool,
              D.prob x0 * (1 - φ x0) * selectiveEmitProdProb D φ M tail *
                (if hlen : k + 1 ≤ (emittedList tail).length
                 then g (fun j : Fin (k + 1) =>
                   (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hlen))
                 else 0)) +
            (∑ x0 : X, ∑ tail : Fin M → X × Bool,
              D.prob x0 * φ x0 * selectiveEmitProdProb D φ M tail *
                (if hlen : k ≤ (emittedList tail).length
                 then g (Fin.cons x0 (fun j : Fin k =>
                   (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hlen)))
                 else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x0 _ => ?_
          rw [Fintype.sum_bool, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun tail _ => ?_
            rw [hprod_cons]
            simp only [emittedList_cons, selectiveEmitProb, Bool.false_eq_true, ↓reduceIte]
          · refine Finset.sum_congr rfl fun tail _ => ?_
            rw [hprod_cons]
            simp only [emittedList_cons, selectiveEmitProb, ↓reduceIte]
            by_cases hk : k ≤ (emittedList tail).length
            · have hk1 : k + 1 ≤ (x0 :: emittedList tail).length := by simp [hk]
              simp only [hk, hk1, ↓reduceDIte]
              have hfun_eq :
                  (fun j : Fin (k + 1) => (x0 :: emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hk1)) =
                  Fin.cons x0 (fun j : Fin k => (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hk)) := by
                funext j
                refine Fin.cases ?_ ?_ j
                · simp
                · intro j'; simp
              rw [hfun_eq]
            · simp [hk]
        refine hsplit_bool.trans ?_
        have hfalse_part :
            (∑ x0 : X, ∑ tail : Fin M → X × Bool,
              D.prob x0 * (1 - φ x0) * selectiveEmitProdProb D φ M tail *
                (if hlen : k + 1 ≤ (emittedList tail).length
                 then g (fun j : Fin (k + 1) =>
                   (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hlen))
                 else 0)) =
            (1 - c) *
              ((∑ xs : Fin M → X × Bool,
                if k + 1 ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0) *
               (∑ ys : Fin (k + 1) → X, Q.prodProb (k + 1) ys * g ys)) := by
          have h1 : ∀ x0 : X,
              (∑ tail : Fin M → X × Bool,
                D.prob x0 * (1 - φ x0) * selectiveEmitProdProb D φ M tail *
                  (if hlen : k + 1 ≤ (emittedList tail).length
                   then g (fun j : Fin (k + 1) =>
                     (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hlen))
                   else 0)) =
              (D.prob x0 * (1 - φ x0)) *
                (∑ tail : Fin M → X × Bool,
                  selectiveEmitProdProb D φ M tail *
                    (if hlen : k + 1 ≤ (emittedList tail).length
                     then g (fun j : Fin (k + 1) =>
                       (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hlen))
                     else 0)) := fun x0 => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun tail _ => by ring
          simp_rw [h1, ← Finset.sum_mul, ih (k + 1) g]
          have hsum1c : ∑ x0 : X, D.prob x0 * (1 - φ x0) = 1 - c := by
            have : ∀ x0 : X, D.prob x0 * (1 - φ x0) = D.prob x0 - D.prob x0 * φ x0 := fun _ => by ring
            simp_rw [this, Finset.sum_sub_distrib, hD.2]
            rfl
          rw [hsum1c]
        have htrue_part :
            (∑ x0 : X, ∑ tail : Fin M → X × Bool,
              D.prob x0 * φ x0 * selectiveEmitProdProb D φ M tail *
                (if hlen : k ≤ (emittedList tail).length
                 then g (Fin.cons x0 (fun j : Fin k =>
                   (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hlen)))
                 else 0)) =
            c *
              ((∑ xs : Fin M → X × Bool,
                if k ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0) *
               (∑ ys : Fin (k + 1) → X, Q.prodProb (k + 1) ys * g ys)) := by
          have h1 : ∀ x0 : X,
              (∑ tail : Fin M → X × Bool,
                D.prob x0 * φ x0 * selectiveEmitProdProb D φ M tail *
                  (if hlen : k ≤ (emittedList tail).length
                   then g (Fin.cons x0 (fun j : Fin k =>
                     (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hlen)))
                   else 0)) =
              (c * Q.prob x0) *
                ((∑ xs : Fin M → X × Bool,
                  if k ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0) *
                 (∑ ys : Fin k → X, Q.prodProb k ys * g (Fin.cons x0 ys))) := by
            intro x0
            have hfactor : D.prob x0 * φ x0 = c * Q.prob x0 := by
              unfold Q emittedPMF emittedProb
              exact (mul_div_cancel₀ _ (ne_of_gt hcov)).symm
            rw [hfactor]
            have hmul :
                (∑ tail : Fin M → X × Bool,
                  c * Q.prob x0 * selectiveEmitProdProb D φ M tail *
                    (if hlen : k ≤ (emittedList tail).length
                     then g (Fin.cons x0 (fun j : Fin k =>
                       (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hlen)))
                     else 0)) =
                (c * Q.prob x0) *
                  (∑ tail : Fin M → X × Bool,
                    selectiveEmitProdProb D φ M tail *
                      (if hlen : k ≤ (emittedList tail).length
                       then g (Fin.cons x0 (fun j : Fin k =>
                         (emittedList tail)[j.val]'(lt_of_lt_of_le j.isLt hlen)))
                       else 0)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun tail _ => by ring
            rw [hmul, ih k (fun ys => g (Fin.cons x0 ys))]
          simp_rw [h1]
          have hys_split :
              (∑ ys : Fin (k + 1) → X, Q.prodProb (k + 1) ys * g ys) =
              ∑ x0 : X, Q.prob x0 * (∑ ys : Fin k → X, Q.prodProb k ys * g (Fin.cons x0 ys)) := by
            rw [← Equiv.sum_comp (piConsEquiv X k), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ys _ => ?_
            have hp : Q.prodProb (k + 1) (Fin.cons x0 ys) = Q.prob x0 * Q.prodProb k ys := by
              unfold FinitePMF.prodProb
              rw [Fin.prod_univ_succ]; simp
            change Q.prodProb (k + 1) (Fin.cons x0 ys) * g (Fin.cons x0 ys) = _
            rw [hp]; ring
          rw [hys_split, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x0 _ => by ring
        rw [hfalse_part, htrue_part]
        ring
      have h1 := hdecomp (fun _ => (1 : ℝ))
      have hQsum : ∑ ys : Fin (k + 1) → X, Q.prodProb (k + 1) ys * (1 : ℝ) = 1 := by
        simp_rw [mul_one]
        exact prodProb_sum_eq_one Q (emittedPMF_valid D φ hD hφ hcov) (k + 1)
      have hpr_eq :
          (∑ xs : Fin (M + 1) → X × Bool,
            if k + 1 ≤ (emittedList xs).length then selectiveEmitProdProb D φ (M + 1) xs else 0) =
          (1 - c) * (∑ xs : Fin M → X × Bool,
              if k + 1 ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0) +
          c * (∑ xs : Fin M → X × Bool,
              if k ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0) := by
        rw [hQsum, mul_one] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun xs _ => ?_
        split_ifs <;> ring
      rw [hdecomp h, ← hpr_eq]

/-- Protocol parameter positivity and concentration exponent bounds for Regimes 1 & 2. -/
theorem clamped_param_bounds {ρe γ ηStar δ : ℝ}
    (hρe0 : 0 ≤ ρe) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hη : 0 < ηStar) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    let m := clampedSampleCount ηStar δ
    let q := clampedQueryCount ρe γ ηStar δ
    let a := ηStar / 8
    let d_gap := ηStar / (4 * (1 - 2 * γ))
    let pHon := ρe + d_gap
    let pStar := ρe + 3 * d_gap
    1 ≤ m ∧ 1 ≤ q ∧
    2 * Real.exp (-2 * (m : ℝ) * a ^ 2) ≤ δ / 6 ∧
    Real.exp (-2 * (m : ℝ) * d_gap ^ 2) ≤ δ / 12 ∧
    Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * (pHon + d_gap / 3))) ≤ δ / 12 ∧
    Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * pStar)) ≤ δ / 12 := by
  intro m q a d_gap pHon pStar
  have h12 : 0 < 1 - 2 * γ := by linarith
  have h12_le : 1 - 2 * γ ≤ 1 := by linarith
  have h12δ_gt1 : 1 < 12 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hlog_pos : 0 < Real.log (12 / δ) := Real.log_pos h12δ_gt1
  have hm_real : 32 * Real.log (12 / δ) / ηStar ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_real
  have hm_ge1 : 1 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hm_pos_r)
  have hq_real : 64 * (1 - 2 * γ) * (ρe * (1 - 2 * γ) + ηStar) * Real.log (12 / δ) / ηStar ^ 2 ≤ (q : ℝ) :=
    Nat.le_ceil _
  have hρterm_pos : 0 < ρe * (1 - 2 * γ) + ηStar := by nlinarith
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hq_real
  have hq_ge1 : 1 ≤ q := Nat.succ_le_of_lt (by exact_mod_cast hq_pos_r)
  have hexp_log : Real.exp (-Real.log (12 / δ)) = δ / 12 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h2ma2 : Real.log (12 / δ) ≤ 2 * (m : ℝ) * a ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hm_real (show (0 : ℝ) ≤ ηStar ^ 2 / 32 by positivity)
    have hsimp : 32 * Real.log (12 / δ) / ηStar ^ 2 * (ηStar ^ 2 / 32) = Real.log (12 / δ) := by
      field_simp [ne_of_gt hη]
    have hsimp2 : (m : ℝ) * (ηStar ^ 2 / 32) = 2 * (m : ℝ) * a ^ 2 := by dsimp only [a]; ring
    linarith
  have hhoeff_a : 2 * Real.exp (-2 * (m : ℝ) * a ^ 2) ≤ δ / 6 := by
    have hle : Real.exp (-2 * (m : ℝ) * a ^ 2) ≤ δ / 12 := by
      rw [← hexp_log]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  have hd_ge : ηStar / 4 ≤ d_gap := by
    dsimp only [d_gap]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hhoeff_d : Real.exp (-2 * (m : ℝ) * d_gap ^ 2) ≤ δ / 12 := by
    have hd2 : a ^ 2 ≤ d_gap ^ 2 := by
      have ha_le : a ≤ d_gap := by dsimp only [a]; linarith
      nlinarith [show 0 ≤ a by dsimp only [a]; positivity]
    rw [← hexp_log]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hq_exp_common : ∀ denom : ℝ, 0 < denom → denom ≤ (ρe * (1 - 2 * γ) + ηStar) / (1 - 2 * γ) →
      Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * denom)) ≤ δ / 12 := by
    intro denom hden_pos hden_le
    rw [← hexp_log]
    apply Real.exp_le_exp.2
    have htarget : Real.log (12 / δ) ≤ (q : ℝ) * d_gap ^ 2 / (2 * denom) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * denom * Real.log (12 / δ) ≤
          2 * ((ρe * (1 - 2 * γ) + ηStar) / (1 - 2 * γ)) * Real.log (12 / δ) := by
        nlinarith
      have h2 : 2 * ((ρe * (1 - 2 * γ) + ηStar) / (1 - 2 * γ)) * Real.log (12 / δ) ≤
          (q : ℝ) * d_gap ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hq_real (show (0 : ℝ) ≤ d_gap ^ 2 by positivity)
        have hsimp : 64 * (1 - 2 * γ) * (ρe * (1 - 2 * γ) + ηStar) * Real.log (12 / δ) / ηStar ^ 2 * d_gap ^ 2 =
            4 * ((ρe * (1 - 2 * γ) + ηStar) / (1 - 2 * γ)) * Real.log (12 / δ) := by
          dsimp only [d_gap]
          field_simp [ne_of_gt hη, ne_of_gt h12]
          ring
        have hpos_rhs : 0 ≤ ((ρe * (1 - 2 * γ) + ηStar) / (1 - 2 * γ)) * Real.log (12 / δ) := by positivity
        linarith
      linarith
    have hneg : -(q : ℝ) * d_gap ^ 2 / (2 * denom) = -((q : ℝ) * d_gap ^ 2 / (2 * denom)) := by ring
    linarith
  have hpHon_le : pHon + d_gap / 3 ≤ (ρe * (1 - 2 * γ) + ηStar) / (1 - 2 * γ) := by
    dsimp only [pHon, d_gap]
    rw [le_div_iff₀ h12]
    have h1 : (ρe + ηStar / (4 * (1 - 2 * γ)) + ηStar / (4 * (1 - 2 * γ)) / 3) * (1 - 2 * γ) =
        ρe * (1 - 2 * γ) + ηStar / 3 := by
      field_simp [ne_of_gt h12]; ring
    linarith
  have hpStar_le : pStar ≤ (ρe * (1 - 2 * γ) + ηStar) / (1 - 2 * γ) := by
    dsimp only [pStar, d_gap]
    rw [le_div_iff₀ h12]
    have h1 : (ρe + 3 * (ηStar / (4 * (1 - 2 * γ)))) * (1 - 2 * γ) =
        ρe * (1 - 2 * γ) + 3 * ηStar / 4 := by
      field_simp [ne_of_gt h12]
    linarith
  refine ⟨hm_ge1, hq_ge1, hhoeff_a, hhoeff_d, ?_, ?_⟩
  · exact hq_exp_common (pHon + d_gap / 3) (by dsimp only [pHon, d_gap]; positivity) hpHon_le
  · exact hq_exp_common pStar (by dsimp only [pStar, d_gap]; positivity) hpStar_le

/-- Unified completeness & soundness lower/upper bounds for `selectiveClampedBBProto` factored
through the emission-sufficiency probability `Pr_M[mEff ≤ |emittedList xs|]`. -/
theorem clamped_proto_factored_bounds {X : Type} [Fintype X] {M : ℕ}
    (D : FinitePMF X) {β ρ ρe γ εc εf ηStar δ : ℝ} {fP fV φ : X → ℝ} {σ : ℝ}
    (hD : D.Valid) (hβ0 : 0 ≤ β) (hρ0 : 0 ≤ ρ) (hβρ : β < 1 - 2 * ρ)
    (hρe_eq : ρe = rhoEff β ρ)
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hη_eq : ηStar = (εf - εc) - 2 * kappaStar ρe γ)
    (hgap : 2 * kappaStar ρe γ < εf - εc) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3)
    (hmis : MismatchSet D ρ γ fP fV) (hgate : IsValidGate D β φ) :
    let mEff := clampedSampleCount ηStar δ
    let q := clampedQueryCount ρe γ ηStar δ
    let proto := selectiveClampedBBProto X M mEff q εc γ (ηStar / 8) (clampedAcceptThresh ρe γ ηStar)
    let pEmit := ∑ xs : Fin M → X × Bool,
      if mEff ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0
    (|selectiveRisk D fP φ - σ| ≤ εc →
      pEmit * (1 - δ / 3) ≤ protoAcceptProb proto D φ (honestClampedBBProver mEff fP) fV σ) ∧
    (|selectiveRisk D fP φ - σ| > εf →
      ∀ P, protoAcceptProb proto D φ P fV σ ≤ pEmit * (δ / 3)) := by
  classical
  intro mEff q proto pEmit
  have h1β : 0 < 1 - β := by linarith
  have hcov : 0 < coverage D φ := lt_of_lt_of_le h1β hgate.2
  have hη : 0 < ηStar := by rw [hη_eq]; exact sub_pos.2 hgap
  have hρe0 : 0 ≤ ρe := by rw [hρe_eq, rhoEff_eq_div hβ0 hρ0 hβρ]; positivity
  have hρe1 : ρe ≤ 1 := by
    have := rhoEff_lt_half hβ0 hρ0 hβρ
    linarith
  have h12 : 0 < 1 - 2 * γ := by linarith
  set Q := emittedPMF D φ
  have hQ_valid : Q.Valid := emittedPMF_valid D φ hD hgate.1 hcov
  have hQ_mis : MismatchSet Q ρe γ fP fV := by
    rw [hρe_eq]; exact emittedPMF_mismatch D hD hβ0 hρ0 hβρ hmis hgate
  set a := ηStar / 8
  set d_gap := ηStar / (4 * (1 - 2 * γ))
  set pHon := ρe + d_gap
  set pStar := ρe + 3 * d_gap
  have ⟨hm_ge1, _hq_ge1, hhoeff_a, hhoeff_d, hbern_le, hchern_le⟩ :=
    clamped_param_bounds (ρe := ρe) hρe0 hγ0 hγ hη hδ0 hδ1
  have hτ_hon : clampedAcceptThresh ρe γ ηStar = pHon + d_gap := by
    unfold clampedAcceptThresh; dsimp only [pHon, d_gap]; field_simp [ne_of_gt h12]; ring
  have hτ_snd : clampedAcceptThresh ρe γ ηStar = pStar - d_gap := by
    unfold clampedAcceptThresh; dsimp only [pStar, d_gap]; field_simp [ne_of_gt h12]; ring
  have hproto_valid : proto.Valid := selectiveClampedBBProto_valid X M mEff q _ _ _ _ hm_ge1
  have hkern_bounds : ∀ P xs, 0 ≤ acceptKernel proto P xs fV φ σ ∧ acceptKernel proto P xs fV φ σ ≤ 1 := by
    intro P xs
    let _ := proto.coinFintype
    unfold acceptKernel
    constructor
    · refine Finset.sum_nonneg fun c _ => ?_
      split_ifs
      · exact hproto_valid.1 c
      · exact le_refl 0
    · calc (∑ c : proto.Coin, if proto.vAccept c xs fV φ σ (runTranscript proto P c xs fV φ σ proto.rounds) = true
              then proto.coinProb c else 0)
          ≤ ∑ c : proto.Coin, proto.coinProb c := Finset.sum_le_sum fun c _ => by
              split_ifs
              · exact le_refl _
              · exact hproto_valid.1 c
        _ = 1 := hproto_valid.2
  have hprob_nn : ∀ xs, 0 ≤ selectiveEmitProdProb D φ M xs := fun xs =>
    prodProb_nonneg (selectiveEmitPMF D φ) (selectiveEmitPMF_valid D φ hD hgate.1) M xs
  constructor
  · -- Completeness
    intro hclose
    set indBad : X → ℝ := fun x => if γ < |fP x - fV x| then 1 else 0
    have hind_unit : IsUnitValued indBad := fun x => by
      dsimp only [indBad]; split_ifs <;> norm_num
    have hind_exp : Q.expect indBad ≤ ρe := by
      rcases hQ_mis with ⟨_, _, B, hBprob, hBband⟩
      calc Q.expect indBad = ∑ x : X, if γ < |fP x - fV x| then Q.prob x else 0 := by
              unfold FinitePMF.expect; refine Finset.sum_congr rfl fun x _ => by
                dsimp only [indBad]; split_ifs <;> ring
        _ ≤ ∑ x ∈ B, Q.prob x := by
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => hQ_valid.1 x)
              by_contra hnotB
              exact absurd (hBband x hnotB) (not_le.2 (Finset.mem_filter.1 hx).2)
        _ ≤ ρe := hBprob
    set goodC : (Fin mEff → X) → Prop := fun ys =>
      |(∑ j : Fin mEff, fP (ys j)) / (mEff : ℝ) - Q.expect fP| ≤ a ∧
      (∑ j : Fin mEff, indBad (ys j)) / (mEff : ℝ) ≤ Q.expect indBad + d_gap
    set gC : (Fin mEff → X) → ℝ := fun ys =>
      if goodC ys then 1 - Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * (pHon + d_gap / 3))) else 0
    have hpt : ∀ xs : Fin M → X × Bool,
        selectiveEmitProdProb D φ M xs *
          (if hlen : mEff ≤ (emittedList xs).length
           then gC (fun j : Fin mEff => (emittedList xs)[j.val]'(lt_of_lt_of_le j.isLt hlen))
           else 0) ≤
        selectiveEmitProdProb D φ M xs *
          acceptKernel proto (honestClampedBBProver mEff fP) xs fV φ σ := by
      intro xs
      refine mul_le_mul_of_nonneg_left ?_ (hprob_nn xs)
      by_cases hlen : mEff ≤ (emittedList xs).length
      · simp only [hlen, ↓reduceDIte, gC]
        set ys : Fin mEff → X := fun j => (emittedList xs)[j.val]'(lt_of_lt_of_le j.isLt hlen)
        by_cases hgood : goodC ys
        · simp only [hgood, ↓reduceIte]
          have hleaf_p : ∀ j : Fin mEff, clampedLeafEval xs fP j.val = fP (ys j) := fun j => by
            unfold clampedLeafEval ys
            rw [List.getElem?_eq_getElem (lt_of_lt_of_le j.isLt hlen)]
          have hleaf_v : ∀ j : Fin mEff, clampedLeafEval xs fV j.val = fV (ys j) := fun j => by
            unfold clampedLeafEval ys
            rw [List.getElem?_eq_getElem (lt_of_lt_of_le j.isLt hlen)]
          have hclaim_ok : |(∑ j : Fin mEff, clampedLeafEval xs fP j.val) / (mEff : ℝ) - σ| ≤ εc + a := by
            simp_rw [hleaf_p]
            have hrisk : Q.expect fP = selectiveRisk D fP φ := emittedPMF_expect_eq_selectiveRisk D fP φ
            have hclose' : |Q.expect fP - σ| ≤ εc := by rwa [hrisk]
            have htri := abs_sub_le ((∑ j : Fin mEff, fP (ys j)) / (mEff : ℝ)) (Q.expect fP) σ
            linarith [hgood.1, hclose']
          have hrho_ok : ((Finset.univ.filter fun j : Fin mEff =>
              γ < |clampedLeafEval xs fP j.val - clampedLeafEval xs fV j.val|).card : ℝ) / (mEff : ℝ) ≤ pHon := by
            have hcard_eq : ((Finset.univ.filter fun j : Fin mEff =>
                γ < |clampedLeafEval xs fP j.val - clampedLeafEval xs fV j.val|).card : ℝ) =
                ∑ j : Fin mEff, indBad (ys j) := by
              rw [← Finset.sum_boole]
              refine Finset.sum_congr rfl fun j _ => by
                simp [hleaf_p j, hleaf_v j, indBad]
            rw [hcard_eq]
            dsimp only [pHon]
            linarith [hgood.2, hind_exp]
          exact clamped_completeness_given_sample hm_ge1 hγ0 (by dsimp only [pHon, d_gap]; positivity)
            (by dsimp only [d_gap]; positivity) hτ_hon xs fP fV φ σ hmis.1 hmis.2.1 hlen hclaim_ok hrho_ok
        · simp only [hgood, ↓reduceIte]
          exact (hkern_bounds _ xs).1
      · simp only [hlen, ↓reduceDIte]
        exact (hkern_bounds _ xs).1
    have hlow : pEmit * (∑ ys : Fin mEff → X, Q.prodProb mEff ys * gC ys) ≤
        protoAcceptProb proto D φ (honestClampedBBProver mEff fP) fV σ := by
      rw [← selective_truncation_expect D φ hD hgate.1 hcov M mEff gC]
      exact Finset.sum_le_sum fun xs _ => hpt xs
    have hgood_prob : 1 - δ / 4 ≤ ∑ ys : Fin mEff → X, if goodC ys then Q.prodProb mEff ys else 0 := by
      have hsum1 : ∑ ys : Fin mEff → X, Q.prodProb mEff ys = 1 := prodProb_sum_eq_one Q hQ_valid mEff
      have hbad :
          (∑ ys : Fin mEff → X, if ¬ goodC ys then Q.prodProb mEff ys else 0) ≤
          (∑ ys : Fin mEff → X, if a < |(∑ j : Fin mEff, fP (ys j)) / (mEff : ℝ) - Q.expect fP|
            then Q.prodProb mEff ys else 0) +
          (∑ ys : Fin mEff → X, if Q.expect indBad + d_gap < (∑ j : Fin mEff, indBad (ys j)) / (mEff : ℝ)
            then Q.prodProb mEff ys else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ys _ => ?_
        have hnn := prodProb_nonneg Q hQ_valid mEff ys
        by_cases h1 : a < |(∑ j : Fin mEff, fP (ys j)) / (mEff : ℝ) - Q.expect fP| <;>
          by_cases h2 : Q.expect indBad + d_gap < (∑ j : Fin mEff, indBad (ys j)) / (mEff : ℝ)
        · simp [goodC, not_le.2 h1, not_le.2 h2, h1, h2, hnn]
        · simp [goodC, not_le.2 h1, h1, h2]
        · simp [goodC, not_le.2 h2, h1, h2]
        · have hg : goodC ys := ⟨not_lt.1 h1, not_lt.1 h2⟩
          simp [hg, h1, h2]
      have hcompl :
          (∑ ys : Fin mEff → X, if goodC ys then Q.prodProb mEff ys else 0) +
          (∑ ys : Fin mEff → X, if ¬ goodC ys then Q.prodProb mEff ys else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hsum1]
        refine Finset.sum_congr rfl fun ys _ => by by_cases h : goodC ys <;> simp [h]
      have h1 := finite_hoeffding_two_sided Q hQ_valid hmis.1 hm_ge1 (a := a) (div_nonneg (le_of_lt hη) (by norm_num))
      have h2 := finite_hoeffding_upper Q hQ_valid hind_unit hm_ge1 (a := d_gap) (div_nonneg (le_of_lt hη) (by positivity))
      linarith
    have hEgC : 1 - δ / 3 ≤ ∑ ys : Fin mEff → X, Q.prodProb mEff ys * gC ys := by
      have hfac : (∑ ys : Fin mEff → X, Q.prodProb mEff ys * gC ys) =
          (∑ ys : Fin mEff → X, if goodC ys then Q.prodProb mEff ys else 0) *
            (1 - Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * (pHon + d_gap / 3)))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ys _ => by dsimp only [gC]; split_ifs <;> ring
      rw [hfac]
      have hpos1 : 0 ≤ 1 - δ / 4 := by linarith
      have hpos2 : 0 ≤ 1 - δ / 12 := by linarith
      calc 1 - δ / 3 ≤ (1 - δ / 4) * (1 - δ / 12) := by nlinarith
        _ ≤ (∑ ys : Fin mEff → X, if goodC ys then Q.prodProb mEff ys else 0) *
              (1 - Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * (pHon + d_gap / 3)))) :=
            mul_le_mul hgood_prob (by linarith) hpos2 (by linarith)
    have hpEmit_nn : 0 ≤ pEmit := Finset.sum_nonneg fun xs _ => by split_ifs; exact hprob_nn xs; exact le_refl 0
    exact le_trans (mul_le_mul_of_nonneg_left hEgC hpEmit_nn) hlow
  · -- Soundness
    intro hfar P
    set ψV : X → ℝ := fun x => clampedPotential γ (fV x)
    have hψ_unit : IsUnitValued ψV := fun x => clampedPotential_unit hγ0 hγ
    have hmean_gap : |Q.expect fP - Q.expect ψV| ≤ kappaStar ρe γ :=
      clampedPotential_abs_expect_sub_le_kappaStar Q hQ_valid hρe0 hρe1 hγ0 hγ hQ_mis
    set goodS : (Fin mEff → X) → Prop := fun ys =>
      |(∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ) - Q.expect ψV| ≤ a
    set gS : (Fin mEff → X) → ℝ := fun ys =>
      if goodS ys then Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * pStar)) else 1
    have hpt : ∀ xs : Fin M → X × Bool,
        selectiveEmitProdProb D φ M xs * acceptKernel proto P xs fV φ σ ≤
        selectiveEmitProdProb D φ M xs *
          (if hlen : mEff ≤ (emittedList xs).length
           then gS (fun j : Fin mEff => (emittedList xs)[j.val]'(lt_of_lt_of_le j.isLt hlen))
           else 0) := by
      intro xs
      refine mul_le_mul_of_nonneg_left ?_ (hprob_nn xs)
      by_cases hlen : mEff ≤ (emittedList xs).length
      · simp only [hlen, ↓reduceDIte, gS]
        set ys : Fin mEff → X := fun j => (emittedList xs)[j.val]'(lt_of_lt_of_le j.isLt hlen)
        by_cases hgood : goodS ys
        · simp only [hgood, ↓reduceIte]
          have hsep : ∀ W : ℝ, 0 ≤ W → W ≤ (mEff : ℝ) → |W / (mEff : ℝ) - σ| ≤ εc + a →
              pStar ≤ posPart (|W / (mEff : ℝ) -
                (∑ j : Fin mEff, clampedPotential γ (clampedLeafEval xs fV j.val)) / (mEff : ℝ)| - γ) /
                  (1 - 2 * γ) := by
            intro W _ _ hWclose
            have havg_eq : (∑ j : Fin mEff, clampedPotential γ (clampedLeafEval xs fV j.val)) / (mEff : ℝ) =
                (∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ) := by
              congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              unfold clampedLeafEval ys ψV
              rw [List.getElem?_eq_getElem (lt_of_lt_of_le j.isLt hlen)]
            rw [havg_eq]
            have hrisk : Q.expect fP = selectiveRisk D fP φ := emittedPMF_expect_eq_selectiveRisk D fP φ
            have hfar' : |Q.expect fP - σ| > εf := by rwa [hrisk]
            have htri1 := abs_sub_le (Q.expect fP) (W / (mEff : ℝ)) σ
            have htri2 := abs_sub_le (Q.expect fP) ((∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ)) (W / (mEff : ℝ))
            have htri3 := abs_sub_le (Q.expect fP) (Q.expect ψV) ((∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ))
            have hsym1 : |(∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ) - W / (mEff : ℝ)| =
                |W / (mEff : ℝ) - (∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ)| := abs_sub_comm _ _
            have hsym2 : |Q.expect ψV - (∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ)| =
                |(∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ) - Q.expect ψV| := abs_sub_comm _ _
            have hks_alg : kappaStar ρe γ = γ + ρe * (1 - 2 * γ) := kappaStar_eq ρe γ
            have hdiff_lb : γ + ρe * (1 - 2 * γ) + 3 * ηStar / 4 ≤
                |W / (mEff : ℝ) - (∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ)| := by
              have hgood' : |(∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ) - Q.expect ψV| ≤ a := hgood
              dsimp only [a] at *
              linarith
            rw [le_div_iff₀ h12]
            have hpos_ge : |W / (mEff : ℝ) - (∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ)| - γ ≤
                posPart (|W / (mEff : ℝ) - (∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ)| - γ) :=
              le_max_right 0 _
            have hpS_mul : pStar * (1 - 2 * γ) = ρe * (1 - 2 * γ) + 3 * ηStar / 4 := by
              dsimp only [pStar, d_gap]; field_simp [ne_of_gt h12]
            linarith
          exact clamped_soundness_given_sample hm_ge1 hγ0 hγ (by dsimp only [pStar, d_gap]; positivity)
            (by dsimp only [d_gap]; positivity) hτ_snd xs fV φ σ hmis.2.1 hlen hsep P
        · simp only [hgood, ↓reduceIte]
          exact (hkern_bounds P xs).2
      · simp only [hlen, ↓reduceDIte]
        have hzero : acceptKernel proto P xs fV φ σ = 0 := by
          let P' : BBProver X M Bool (ℝ × ℝ) := P
          change acceptKernel (selectiveClampedBBProto X M mEff q εc γ (ηStar / 8)
            (clampedAcceptThresh ρe γ ηStar)) P' xs fV φ σ = 0
          rw [clamped_acceptKernel_eq]
          refine Finset.sum_eq_zero fun c _ => ?_
          rw [clamped_vAccept_eq]
          simp [decide_eq_false hlen]
        rw [hzero]
    have hhi : protoAcceptProb proto D φ P fV σ ≤
        pEmit * (∑ ys : Fin mEff → X, Q.prodProb mEff ys * gS ys) := by
      rw [← selective_truncation_expect D φ hD hgate.1 hcov M mEff gS]
      exact Finset.sum_le_sum fun xs _ => hpt xs
    have hEgS : (∑ ys : Fin mEff → X, Q.prodProb mEff ys * gS ys) ≤ δ / 3 := by
      have hsplit : (∑ ys : Fin mEff → X, Q.prodProb mEff ys * gS ys) ≤
          Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * pStar)) +
          ∑ ys : Fin mEff → X,
            if a < |(∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ) - Q.expect ψV|
            then Q.prodProb mEff ys else 0 := by
        have hsum1 : ∑ ys : Fin mEff → X, Q.prodProb mEff ys = 1 := prodProb_sum_eq_one Q hQ_valid mEff
        have hmul1 : Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * pStar)) =
            ∑ ys : Fin mEff → X, Q.prodProb mEff ys * Real.exp (-(q : ℝ) * d_gap ^ 2 / (2 * pStar)) := by
          rw [← Finset.sum_mul, hsum1, one_mul]
        rw [hmul1, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ys _ => ?_
        have hnn := prodProb_nonneg Q hQ_valid mEff ys
        by_cases hgood : goodS ys
        · have hnot : ¬ (a < |(∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ) - Q.expect ψV|) := not_lt.2 hgood
          simp [gS, hgood, hnot]
        · have hlt : a < |(∑ j : Fin mEff, ψV (ys j)) / (mEff : ℝ) - Q.expect ψV| := lt_of_not_ge hgood
          simp only [gS, hgood, ↓reduceIte, hlt, mul_one]
          nlinarith [Real.exp_pos (-(q : ℝ) * d_gap ^ 2 / (2 * pStar))]
      have hhoeff := finite_hoeffding_two_sided Q hQ_valid hψ_unit hm_ge1 (a := a)
        (div_nonneg (le_of_lt hη) (by norm_num))
      linarith
    have hpEmit_nn : 0 ≤ pEmit := Finset.sum_nonneg fun xs _ => by split_ifs; exact hprob_nn xs; exact le_refl 0
    exact le_trans hhi (mul_le_mul_of_nonneg_left hEgS hpEmit_nn)

/-- **Regime 1 (`β = 0`, `Thm 1b-i`):** Clamped-potential banded dsIPP closes `A2 App. B.1`'s
explicit open range $2\kappa^\star < g \le 2\kappa$ with error `δ / 3` and `q`-leaf query locality. -/
theorem regime1_clamped_ipp {X : Type} [Fintype X] (ρ γ εc εf δ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hgap : 2 * kappaStar ρ γ < εf - εc) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    let ηStar := (εf - εc) - 2 * kappaStar ρ γ
    let m := clampedSampleCount ηStar δ
    let q := clampedQueryCount ρ γ ηStar δ
    let proto := selectiveClampedBBProto X m m q εc γ (ηStar / 8) (clampedAcceptThresh ρ γ ηStar)
    1 ≤ m ∧ 1 ≤ q ∧ IsStrictSelectiveIPP proto 0 ρ γ εc εf (δ / 3) ∧
    (∀ r c xs fV fV' φ σ hist pm,
      proto.vMsg r c xs fV φ σ hist pm = proto.vMsg r c xs fV' φ σ hist pm) ∧
    (∀ c xs fV fV' φ σ hist,
      (∀ t : Fin q, clampedLeafEval xs fV (c t).val = clampedLeafEval xs fV' (c t).val) →
      proto.vAccept c xs fV φ σ hist = proto.vAccept c xs fV' φ σ hist) := by
  intro ηStar m q proto
  have hρe : rhoEff 0 ρ = ρ := by rw [rhoEff_eq_div (le_refl 0) hρ0 (by linarith)]; simp
  have hks : kappaStarSel 0 ρ γ = kappaStar ρ γ := by unfold kappaStarSel; rw [hρe]
  have hη : 0 < ηStar := sub_pos.2 hgap
  have ⟨hm_ge1, hq_ge1, _, _, _, _⟩ := clamped_param_bounds (ρe := ρ) hρ0 hγ0 hγ hη hδ0 hδ1
  have hvalid : proto.Valid := selectiveClampedBBProto_valid X m m q _ _ _ _ hm_ge1
  have hpEmit1 : ∀ (D : FinitePMF X) (φ : X → ℝ), D.Valid → IsValidGate D 0 φ →
      (∑ xs : Fin m → X × Bool,
        if m ≤ (emittedList xs).length then selectiveEmitProdProb D φ m xs else 0) = 1 := by
    intro D φ hD hgate
    have hcov_le : coverage D φ ≤ 1 := by
      calc coverage D φ = ∑ x : X, D.prob x * φ x := rfl
        _ ≤ ∑ x : X, D.prob x := Finset.sum_le_sum fun x _ => by nlinarith [hD.1 x, (hgate.1 x).2]
        _ = 1 := hD.2
    have hcov1 : coverage D φ = 1 := le_antisymm hcov_le (by linarith [hgate.2])
    have hzero_f : ∀ x : X, D.prob x * (1 - φ x) = 0 := by
      have hsum0 : ∑ x : X, D.prob x * (1 - φ x) = 0 := by
        have : ∀ x : X, D.prob x * (1 - φ x) = D.prob x - D.prob x * φ x := fun _ => by ring
        simp_rw [this, Finset.sum_sub_distrib, hD.2]
        change 1 - coverage D φ = 0; linarith
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hD.1 y) (by linarith [(hgate.1 y).2])).1
        hsum0 x (Finset.mem_univ x)
    have hsum1 : ∑ xs : Fin m → X × Bool, selectiveEmitProdProb D φ m xs = 1 :=
      prodProb_sum_eq_one (selectiveEmitPMF D φ) (selectiveEmitPMF_valid D φ hD hgate.1) m
    rw [← hsum1]
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases hall : ∀ i : Fin m, (xs i).2 = true
    · have hlen : (emittedList xs).length = m := by
        rw [emittedList_length_eq_card]
        have hfilt : (Finset.univ.filter fun i : Fin m => (xs i).2 = true) = Finset.univ := by
          ext i; simp [hall i]
        rw [hfilt]; simp
      simp [hlen]
    · push Not at hall
      rcases hall with ⟨i0, hi0⟩
      have hpf : (xs i0).2 = false := Bool.eq_false_iff.2 hi0
      have hprod0 : selectiveEmitProdProb D φ m xs = 0 := by
        unfold selectiveEmitProdProb
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        simp [selectiveEmitProb, hpf, hzero_f]
      simp [hprod0]
  refine ⟨hm_ge1, hq_ge1, ⟨hvalid, ?_, ?_⟩, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun c xs fV fV' φ σ hist hagree =>
      selectiveClampedBBProto_query_local X m m q _ _ _ _ c xs fV fV' φ σ hist hagree⟩
  · intro D fP fV φ σ hD _ _ hmis hgate hclose
    have hfb := clamped_proto_factored_bounds (M := m) (ρe := ρ) (ηStar := ηStar) (σ := σ)
      D hD (le_refl 0) hρ0 (by linarith) hρe.symm hγ0 hγ rfl hgap hδ0 hδ1 hmis hgate
    have h1 := hfb.1 hclose
    rw [hpEmit1 D φ hD hgate, one_mul] at h1
    exact ⟨honestClampedBBProver m fP, h1⟩
  · intro D fP fV φ σ hD _ _ hmis hgate hfar P
    have hfb := clamped_proto_factored_bounds (M := m) (ρe := ρ) (ηStar := ηStar) (σ := σ)
      D hD (le_refl 0) hρ0 (by linarith) hρe.symm hγ0 hγ rfl hgap hδ0 hδ1 hmis hgate
    have h2 := hfb.2 hfar P
    rw [hpEmit1 D φ hD hgate, one_mul] at h2
    exact h2

/-- **Regime 2 (`0 < β < 1 - 2ρ`, `Thm 1b-ii`):** Seamless selective clamped-potential dsIPP
via explicit first-`mEff` emitted truncation with error `7δ / 12` and `q`-leaf query locality. -/
theorem regime2_selective_clamped_ipp {X : Type} [Fintype X] (β ρ γ εc εf δ : ℝ)
    (hβ0 : 0 < β) (hρ0 : 0 ≤ ρ) (hβρ : β < 1 - 2 * ρ) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hgap : 2 * kappaStarSel β ρ γ < εf - εc) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    let ρe := rhoEff β ρ
    let ηStar := (εf - εc) - 2 * kappaStarSel β ρ γ
    let mEff := clampedSampleCount ηStar δ
    let M := selectiveRawSampleCount β mEff δ
    let q := clampedQueryCount ρe γ ηStar δ
    let proto := selectiveClampedBBProto X M mEff q εc γ (ηStar / 8) (clampedAcceptThresh ρe γ ηStar)
    1 ≤ mEff ∧ mEff ≤ M ∧ 1 ≤ q ∧ IsStrictSelectiveIPP proto β ρ γ εc εf (7 * δ / 12) ∧
    (∀ r c xs fV fV' φ σ hist pm,
      proto.vMsg r c xs fV φ σ hist pm = proto.vMsg r c xs fV' φ σ hist pm) ∧
    (∀ c xs fV fV' φ σ hist,
      (∀ t : Fin q, clampedLeafEval xs fV (c t).val = clampedLeafEval xs fV' (c t).val) →
      proto.vAccept c xs fV φ σ hist = proto.vAccept c xs fV' φ σ hist) := by
  intro ρe ηStar mEff M q proto
  have h1β : 0 < 1 - β := by linarith
  have hρe0 : 0 ≤ ρe := by rw [show ρe = ρ / (1 - β) from rhoEff_eq_div (le_of_lt hβ0) hρ0 hβρ]; positivity
  have hη : 0 < ηStar := sub_pos.2 hgap
  have ⟨hm_ge1, hq_ge1, _, _, _, _⟩ := clamped_param_bounds (ρe := ρe) hρe0 hγ0 hγ hη hδ0 hδ1
  have hlog4_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hM_real : (2 * (mEff : ℝ) + 8 * Real.log (4 / δ)) / (1 - β) ≤ (M : ℝ) := Nat.le_ceil _
  have hmEff_le_M : mEff ≤ M := by
    have hlt : (mEff : ℝ) ≤ (M : ℝ) := by
      have h1 : (mEff : ℝ) ≤ (2 * (mEff : ℝ) + 8 * Real.log (4 / δ)) / (1 - β) := by
        rw [le_div_iff₀ h1β]; nlinarith
      linarith
    exact_mod_cast hlt
  have hvalid : proto.Valid := selectiveClampedBBProto_valid X M mEff q _ _ _ _ hm_ge1
  have hpEmit_bounds : ∀ (D : FinitePMF X) (φ : X → ℝ), D.Valid → IsValidGate D β φ →
      let pEmit := ∑ xs : Fin M → X × Bool,
        if mEff ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0
      1 - δ / 4 ≤ pEmit ∧ pEmit ≤ 1 := by
    intro D φ hD hgate pEmit
    have hPvalid := selectiveEmitPMF_valid D φ hD hgate.1
    have hsum1 : ∑ xs : Fin M → X × Bool, selectiveEmitProdProb D φ M xs = 1 :=
      prodProb_sum_eq_one (selectiveEmitPMF D φ) hPvalid M
    have hpEmit_le1 : pEmit ≤ 1 := by
      rw [← hsum1]
      refine Finset.sum_le_sum fun xs _ => ?_
      split_ifs
      · exact le_refl _
      · exact prodProb_nonneg (selectiveEmitPMF D φ) hPvalid M xs
    refine ⟨?_, hpEmit_le1⟩
    set c := coverage D φ
    have hc_ge : 1 - β ≤ c := hgate.2
    have hc_pos : 0 < c := lt_of_lt_of_le h1β hc_ge
    have hMc : 2 * (mEff : ℝ) + 8 * Real.log (4 / δ) ≤ (M : ℝ) * c := by
      have h1 : 2 * (mEff : ℝ) + 8 * Real.log (4 / δ) ≤ (M : ℝ) * (1 - β) :=
        (div_le_iff₀ h1β).1 hM_real
      nlinarith
    set Z : (t : Fin M) → (Fin t.val → X × Bool) → X × Bool → Bool := fun _ _ p => p.2
    have hcond : ∀ (t : Fin M) (pref : Fin t.val → X × Bool),
        c ≤ ∑ p : X × Bool, if Z t pref p then (selectiveEmitPMF D φ).prob p else 0 := by
      intro _ _
      rw [Fintype.sum_prod_type]
      have hinner : ∀ x : X,
          (∑ b : Bool, if b = true then selectiveEmitProb D φ (x, b) else 0) = D.prob x * φ x := by
        intro x; simp [selectiveEmitProb]
      simp_rw [Z, selectiveEmitPMF, hinner]
      exact le_refl c
    have hchern := martingale_lower_chernoff (selectiveEmitPMF D φ) hPvalid Z hc_pos
      (show 0 ≤ c / 2 by positivity) hcond
    have hmiss_le :
        (∑ xs : Fin M → X × Bool,
          if ¬ (mEff ≤ (emittedList xs).length) then selectiveEmitProdProb D φ M xs else 0) ≤
        ∑ xs : Fin M → X × Bool,
          if ((Finset.univ.filter fun t : Fin M => Z t (adaptedPrefix xs t) (xs t)).card : ℝ) ≤
              (c - c / 2) * (M : ℝ)
          then (selectiveEmitPMF D φ).prodProb M xs else 0 := by
      refine Finset.sum_le_sum fun xs _ => ?_
      have hnn := prodProb_nonneg (selectiveEmitPMF D φ) hPvalid M xs
      by_cases hlen : mEff ≤ (emittedList xs).length
      · simp only [hlen, not_true_eq_false, ↓reduceIte]
        split_ifs
        · exact hnn
        · exact le_refl 0
      · have hlt_nat : (emittedList xs).length < mEff := lt_of_not_ge hlen
        have hcard_le : ((Finset.univ.filter fun t : Fin M => (xs t).2 = true).card : ℝ) ≤
            (c - c / 2) * (M : ℝ) := by
          rw [← emittedList_length_eq_card xs]
          have hlt_r : ((emittedList xs).length : ℝ) < (mEff : ℝ) := by exact_mod_cast hlt_nat
          linarith
        simp only [hlen, not_false_eq_true, ↓reduceIte, Z, hcard_le]
        exact le_refl _
    have hexp_le : Real.exp (-(M : ℝ) * (c / 2) ^ 2 / (2 * c)) ≤ δ / 4 := by
      have hexp_eq : -(M : ℝ) * (c / 2) ^ 2 / (2 * c) = -(M : ℝ) * c / 8 := by
        field_simp [ne_of_gt hc_pos]; ring
      rw [hexp_eq]
      have h4 : Real.exp (-Real.log (4 / δ)) = δ / 4 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [← h4]
      exact Real.exp_le_exp.2 (by linarith)
    have hcompl : pEmit +
        (∑ xs : Fin M → X × Bool,
          if ¬ (mEff ≤ (emittedList xs).length) then selectiveEmitProdProb D φ M xs else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hsum1]
      refine Finset.sum_congr rfl fun xs _ => by by_cases h : mEff ≤ (emittedList xs).length <;> simp [h]
    linarith
  refine ⟨hm_ge1, hmEff_le_M, hq_ge1, ⟨hvalid, ?_, ?_⟩, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun c xs fV fV' φ σ hist hagree =>
      selectiveClampedBBProto_query_local X M mEff q _ _ _ _ c xs fV fV' φ σ hist hagree⟩
  · intro D fP fV φ σ hD _ _ hmis hgate hclose
    have hfb := clamped_proto_factored_bounds (M := M) (ρe := ρe) (ηStar := ηStar) (σ := σ)
      D hD (le_of_lt hβ0) hρ0 hβρ rfl hγ0 hγ rfl hgap hδ0 hδ1 hmis hgate
    have ⟨hp_lo, _⟩ := hpEmit_bounds D φ hD hgate
    refine ⟨honestClampedBBProver mEff fP, ?_⟩
    have h1 := hfb.1 hclose
    calc 1 - 7 * δ / 12 ≤ (1 - δ / 4) * (1 - δ / 3) := by nlinarith
      _ ≤ (∑ xs : Fin M → X × Bool,
            if mEff ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0) *
            (1 - δ / 3) := mul_le_mul_of_nonneg_right hp_lo (by linarith)
      _ ≤ protoAcceptProb proto D φ (honestClampedBBProver mEff fP) fV σ := h1
  · intro D fP fV φ σ hD _ _ hmis hgate hfar P
    have hfb := clamped_proto_factored_bounds (M := M) (ρe := ρe) (ηStar := ηStar) (σ := σ)
      D hD (le_of_lt hβ0) hρ0 hβρ rfl hγ0 hγ rfl hgap hδ0 hδ1 hmis hgate
    have ⟨_, hp_hi⟩ := hpEmit_bounds D φ hD hgate
    have h2 := hfb.2 hfar P
    calc protoAcceptProb proto D φ P fV σ
        ≤ (∑ xs : Fin M → X × Bool,
            if mEff ≤ (emittedList xs).length then selectiveEmitProdProb D φ M xs else 0) * (δ / 3) := h2
      _ ≤ 1 * (δ / 3) := mul_le_mul_of_nonneg_right hp_hi (by linarith)
      _ ≤ 7 * δ / 12 := by linarith

/-! ### 3. Regime 3 Impossibility (`Fin 4`) & Matching Selective Sample Lower Bound (`Fin 5`) -/

/-- Unified 4-point selective-hiding coupling covering both total blackout (`diamSel = 1`)
and the interior selective regime (`diamSel = 2 * kappaStarSel β ρ γ`). -/
theorem regime3_fin4_witness {β ρ γ εc : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1)
    (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) (hεc0 : 0 ≤ εc) (_hεc1 : εc ≤ 1) :
    ∃ (D : FinitePMF (Fin 4)) (fV φ fPY fPN : Fin 4 → ℝ),
      D.Valid ∧ IsValidGate D β φ ∧
      MismatchSet D ρ γ fPY fV ∧ MismatchSet D ρ γ fPN fV ∧
      0 ≤ selectiveRisk D fPY φ ∧ selectiveRisk D fPY φ ≤ εc ∧
      min 1 (εc + diamSel β ρ γ) ≤ selectiveRisk D fPN φ := by
  by_cases hint : β < 1 - 2 * ρ ∧ γ < 1 / 2
  · rcases hint with ⟨hβρ, hγ⟩
    have h1β : 0 < 1 - β := by linarith
    set ρe : ℝ := rhoEff β ρ
    have hρe_eq : ρe = ρ / (1 - β) := rhoEff_eq_div hβ0 hρ0 hβρ
    have hρe_lt : ρe < 1 / 2 := rhoEff_lt_half hβ0 hρ0 hβρ
    have h12ρ : 0 < 1 - 2 * ρe := by linarith
    have hrem_nn : 0 ≤ 1 - β - 2 * ρ := by linarith
    set u : ℝ := min (1 - γ) (γ + εc / (1 - 2 * ρe))
    have hu_lo : γ ≤ u := le_min (by linarith) (by linarith [div_nonneg hεc0 (le_of_lt h12ρ)])
    have hu_hi : u ≤ 1 - γ := min_le_left _ _
    set D : FinitePMF (Fin 4) := ⟨![β, ρ, ρ, 1 - β - 2 * ρ]⟩
    set φ : Fin 4 → ℝ := ![0, 1, 1, 1]
    set fV : Fin 4 → ℝ := ![0, 0, 1, u]
    set fPY : Fin 4 → ℝ := ![0, 0, 0, u - γ]
    set fPN : Fin 4 → ℝ := ![0, 1, 1, u + γ]
    have hD : D.Valid := by
      refine ⟨fun i => by fin_cases i <;> simp [D] <;> linarith, ?_⟩
      simp [D, Fin.sum_univ_four]; ring
    have hcov : coverage D φ = 1 - β := by
      simp [coverage, FinitePMF.expect, D, φ, Fin.sum_univ_four]; ring
    have hgate : IsValidGate D β φ :=
      ⟨fun i => by fin_cases i <;> simp [φ], by rw [hcov]⟩
    have hmisY : MismatchSet D ρ γ fPY fV := by
      refine ⟨fun i => by fin_cases i <;> simp [fPY]; constructor <;> linarith,
        fun i => by fin_cases i <;> simp [fV]; constructor <;> linarith,
        {(2 : Fin 4)}, by simp [FinitePMF.setProb, D], fun i hi => ?_⟩
      fin_cases i
      · simp [fPY, fV, hγ0]
      · simp [fPY, fV, hγ0]
      · exact absurd (by simp) hi
      · simp [fPY, fV, abs_of_nonneg hγ0]
    have hmisN : MismatchSet D ρ γ fPN fV := by
      refine ⟨fun i => by fin_cases i <;> simp [fPN]; constructor <;> linarith,
        fun i => by fin_cases i <;> simp [fV]; constructor <;> linarith,
        {(1 : Fin 4)}, by simp [FinitePMF.setProb, D], fun i hi => ?_⟩
      fin_cases i
      · simp [fPN, fV, hγ0]
      · exact absurd (by simp) hi
      · simp [fPN, fV, hγ0]
      · simp [fPN, fV, abs_of_nonneg hγ0]
    have hμY_eq : selectiveRisk D fPY φ = (1 - 2 * ρe) * (u - γ) := by
      unfold selectiveRisk
      rw [hcov]
      simp only [D, fPY, φ, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hρe_eq]; field_simp [ne_of_gt h1β]; ring
    have hμN_eq : selectiveRisk D fPN φ = 2 * ρe + (1 - 2 * ρe) * (u + γ) := by
      unfold selectiveRisk
      rw [hcov]
      simp only [D, fPN, φ, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hρe_eq]; field_simp [ne_of_gt h1β]; ring
    have hμY_le : selectiveRisk D fPY φ ≤ εc := by
      rw [hμY_eq]
      have hu2 : u ≤ γ + εc / (1 - 2 * ρe) := min_le_right _ _
      have : (1 - 2 * ρe) * (u - γ) ≤ (1 - 2 * ρe) * (εc / (1 - 2 * ρe)) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h12ρ)
      rwa [mul_div_cancel₀ _ (ne_of_gt h12ρ)] at this
    have hdiam : diamSel β ρ γ = 2 * kappaStar ρe γ := by
      unfold diamSel; simp only [hβρ, hγ, and_self, ↓reduceIte]; rfl
    have hμN_ge : min 1 (εc + diamSel β ρ γ) ≤ selectiveRisk D fPN φ := by
      rw [hμN_eq, hdiam]
      rcases le_total (1 - γ) (γ + εc / (1 - 2 * ρe)) with hle | hge
      · have hu_eq : u = 1 - γ := min_eq_left hle
        rw [hu_eq]
        exact le_trans (min_le_left _ _) (by ring_nf; linarith)
      · have hu_eq : u = γ + εc / (1 - 2 * ρe) := min_eq_right hge
        rw [hu_eq]
        have halg : 2 * ρe + (1 - 2 * ρe) * (γ + εc / (1 - 2 * ρe) + γ) =
            εc + 2 * kappaStar ρe γ := by
          unfold kappaStar; field_simp [ne_of_gt h12ρ]; ring
        rw [halg]
        exact min_le_right _ _
    exact ⟨D, fV, φ, fPY, fPN, hD, hgate, hmisY, hmisN,
      by rw [hμY_eq]; exact mul_nonneg (le_of_lt h12ρ) (by linarith), hμY_le, hμN_ge⟩
  · have hdiam1 : diamSel β ρ γ = 1 := by unfold diamSel; simp only [hint, ↓reduceIte]
    have hmin1 : min 1 (εc + diamSel β ρ γ) = 1 := by rw [hdiam1]; exact min_eq_left (by linarith)
    by_cases hγhalf : 1 / 2 ≤ γ
    · set D : FinitePMF (Fin 4) := ⟨![1, 0, 0, 0]⟩
      set φ : Fin 4 → ℝ := ![1, 1, 1, 1]
      set fV : Fin 4 → ℝ := ![1 / 2, 0, 0, 0]
      set fPY : Fin 4 → ℝ := ![0, 0, 0, 0]
      set fPN : Fin 4 → ℝ := ![1, 0, 0, 0]
      have hD : D.Valid := ⟨fun i => by fin_cases i <;> simp [D], by simp [D, Fin.sum_univ_four]⟩
      have hcov : coverage D φ = 1 := by simp [coverage, FinitePMF.expect, D, φ, Fin.sum_univ_four]
      have hgate : IsValidGate D β φ :=
        ⟨fun i => by fin_cases i <;> simp [φ], by rw [hcov]; linarith⟩
      have hmisY : MismatchSet D ρ γ fPY fV := by
        refine ⟨fun i => by fin_cases i <;> simp [fPY],
          fun i => by fin_cases i <;> simp [fV]; norm_num, ∅, by simp [FinitePMF.setProb, hρ0],
          fun i _ => ?_⟩
        fin_cases i
        · simp [fPY, fV]; norm_num; linarith
        · simp [fPY, fV, hγ0]
        · simp [fPY, fV, hγ0]
        · simp [fPY, fV, hγ0]
      have hmisN : MismatchSet D ρ γ fPN fV := by
        refine ⟨fun i => by fin_cases i <;> simp [fPN],
          fun i => by fin_cases i <;> simp [fV]; norm_num, ∅, by simp [FinitePMF.setProb, hρ0],
          fun i _ => ?_⟩
        fin_cases i
        · simp [fPN, fV]; norm_num; linarith
        · simp [fPN, fV, hγ0]
        · simp [fPN, fV, hγ0]
        · simp [fPN, fV, hγ0]
      have hμY : selectiveRisk D fPY φ = 0 := by
        simp [selectiveRisk, hcov, D, fPY, φ, Fin.sum_univ_four]
      have hμN : selectiveRisk D fPN φ = 1 := by
        simp [selectiveRisk, hcov, D, fPN, φ, Fin.sum_univ_four]
      exact ⟨D, fV, φ, fPY, fPN, hD, hgate, hmisY, hmisN,
        by linarith, by linarith, by rw [hmin1, hμN]⟩
    · have h12ρ : 1 - 2 * ρ ≤ β := by
        by_contra hlt; exact hint ⟨lt_of_not_ge hlt, lt_of_not_ge hγhalf⟩
      set r : ℝ := (1 - β) / 2
      have h1β : 0 < 1 - β := by linarith
      have hr_nn : 0 ≤ r := by dsimp only [r]; linarith
      have hr_le : r ≤ ρ := by dsimp only [r]; linarith
      set D : FinitePMF (Fin 4) := ⟨![β, r, r, 0]⟩
      set φ : Fin 4 → ℝ := ![0, 1, 1, 1]
      set fV : Fin 4 → ℝ := ![0, 0, 1, 0]
      set fPY : Fin 4 → ℝ := ![0, 0, 0, 0]
      set fPN : Fin 4 → ℝ := ![0, 1, 1, 0]
      have hD : D.Valid := by
        refine ⟨fun i => by fin_cases i <;> simp [D] <;> linarith, ?_⟩
        simp [D, r, Fin.sum_univ_four]; ring
      have hcov : coverage D φ = 1 - β := by
        simp [coverage, FinitePMF.expect, D, φ, r, Fin.sum_univ_four]
      have hgate : IsValidGate D β φ :=
        ⟨fun i => by fin_cases i <;> simp [φ], by rw [hcov]⟩
      have hmisY : MismatchSet D ρ γ fPY fV := by
        refine ⟨fun i => by fin_cases i <;> simp [fPY],
          fun i => by fin_cases i <;> simp [fV], {(2 : Fin 4)},
          by simp [FinitePMF.setProb, D, hr_le], fun i hi => ?_⟩
        fin_cases i
        · simp [fPY, fV, hγ0]
        · simp [fPY, fV, hγ0]
        · exact absurd (by simp) hi
        · simp [fPY, fV, hγ0]
      have hmisN : MismatchSet D ρ γ fPN fV := by
        refine ⟨fun i => by fin_cases i <;> simp [fPN],
          fun i => by fin_cases i <;> simp [fV], {(1 : Fin 4)},
          by simp [FinitePMF.setProb, D, hr_le], fun i hi => ?_⟩
        fin_cases i
        · simp [fPN, fV, hγ0]
        · exact absurd (by simp) hi
        · simp [fPN, fV, hγ0]
        · simp [fPN, fV, hγ0]
      have hμY : selectiveRisk D fPY φ = 0 := by
        simp [selectiveRisk, hcov, D, fPY, φ, Fin.sum_univ_four]
      have hμN : selectiveRisk D fPN φ = 1 := by
        unfold selectiveRisk; rw [hcov]
        simp only [D, fPN, φ, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        dsimp only [r]; field_simp [ne_of_gt h1β]; ring
      exact ⟨D, fV, φ, fPY, fPN, hD, hgate, hmisY, hmisN,
        by linarith, by linarith, by rw [hmin1, hμN]⟩

/-- **Regime 3 Strict Impossibility (`Thm 1b-iii`):** No black-box selective IPP on `Fin 4`
can certify `εf - εc < diamSel β ρ γ` with `εf < 1` and `δ < 1/2`. -/
theorem regime3_impossibility_strict (s : ℕ) (proto : BBInteractiveProto (Fin 4) s)
    (β ρ γ εc εf δ : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hεc0 : 0 ≤ εc) (hcf : εc < εf) (hεf1 : εf < 1)
    (_hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hgap : εf - εc < diamSel β ρ γ) :
    ¬ IsStrictSelectiveIPP proto β ρ γ εc εf δ := by
  intro hipp
  rcases regime3_fin4_witness hβ0 hβ1 hρ0 hρ1 hγ0 hγ1 hεc0 (by linarith) with
    ⟨D, fV, φ, fPY, fPN, hD, hgate, hmisY, hmisN, hμY0, hμYle, hμNge⟩
  have hY : |selectiveRisk D fPY φ - 0| ≤ εc := by rw [sub_zero, abs_of_nonneg hμY0]; exact hμYle
  have hN : |selectiveRisk D fPN φ - 0| > εf := by
    have hgt : εf < min 1 (εc + diamSel β ρ γ) := lt_min hεf1 (by linarith)
    have hnn : 0 ≤ selectiveRisk D fPN φ := by linarith
    rw [sub_zero, abs_of_nonneg hnn]; linarith
  rcases hipp.2.1 D fPY fV φ 0 hD (le_refl 0) (by norm_num) hmisY hgate hY with ⟨P, hacc⟩
  have hsnd := hipp.2.2 D fPN fV φ 0 hD (le_refl 0) (by norm_num) hmisN hgate hN P
  linarith

/-- **Regime 3 Closed Impossibility (`Thm 1b-iii`):** No closed-soundness black-box selective
IPP on `Fin 4` can certify `εf - εc ≤ diamSel β ρ γ` with `εf ≤ 1` and `δ < 1/2`. -/
theorem regime3_impossibility_closed (s : ℕ) (proto : BBInteractiveProto (Fin 4) s)
    (β ρ γ εc εf δ : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hεc0 : 0 ≤ εc) (hcf : εc < εf) (hεf1 : εf ≤ 1)
    (_hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (hgap : εf - εc ≤ diamSel β ρ γ) :
    ¬ IsClosedSelectiveIPP proto β ρ γ εc εf δ := by
  intro hipp
  rcases regime3_fin4_witness hβ0 hβ1 hρ0 hρ1 hγ0 hγ1 hεc0 (by linarith) with
    ⟨D, fV, φ, fPY, fPN, hD, hgate, hmisY, hmisN, hμY0, hμYle, hμNge⟩
  have hY : |selectiveRisk D fPY φ - 0| ≤ εc := by rw [sub_zero, abs_of_nonneg hμY0]; exact hμYle
  have hN : |selectiveRisk D fPN φ - 0| ≥ εf := by
    have hle : εf ≤ min 1 (εc + diamSel β ρ γ) := le_min hεf1 (by linarith)
    have hnn : 0 ≤ selectiveRisk D fPN φ := by linarith
    rw [sub_zero, abs_of_nonneg hnn]; linarith
  rcases hipp.2.1 D fPY fV φ 0 hD (le_refl 0) (by norm_num) hmisY hgate hY with ⟨P, hacc⟩
  have hsnd := hipp.2.2 D fPN fV φ 0 hD (le_refl 0) (by norm_num) hmisN hgate hN P
  linarith

/-- Generic Pinsker + KL-tensorization lower bound for any valid black-box selective protocol
distinguishing `(DY, φ)` from `(DN, φ)` with shared `(fV, φ, σ)`. -/
theorem protoAcceptProb_pinsker_lb {X : Type} [Fintype X] {s : ℕ}
    (proto : BBInteractiveProto X s) (DY DN : FinitePMF X) (φ : X → ℝ)
    (P : BBProver X s proto.VMsg proto.PMsg) (fV : X → ℝ) (σ : ℝ)
    (hproto : proto.Valid) (hDY : DY.Valid) (hDN : DN.Valid) (hφ : IsUnitValued φ)
    (hac : AbsCont (selectiveEmitPMF DY φ) (selectiveEmitPMF DN φ)) :
    2 * |protoAcceptProb proto DY φ P fV σ - protoAcceptProb proto DN φ P fV σ| ^ 2 ≤
      (s : ℝ) * klDiv (selectiveEmitPMF DY φ) (selectiveEmitPMF DN φ) := by
  set QY := selectiveEmitPMF DY φ
  set QN := selectiveEmitPMF DN φ
  have hQY : QY.Valid := selectiveEmitPMF_valid DY φ hDY hφ
  have hQN : QN.Valid := selectiveEmitPMF_valid DN φ hDN hφ
  have hkern_unit : IsUnitValued (fun xs => acceptKernel proto P xs fV φ σ) := by
    intro xs
    let _ := proto.coinFintype
    unfold acceptKernel
    constructor
    · refine Finset.sum_nonneg fun c _ => ?_
      split_ifs
      · exact hproto.1 c
      · exact le_refl 0
    · calc (∑ c : proto.Coin, if proto.vAccept c xs fV φ σ (runTranscript proto P c xs fV φ σ proto.rounds) = true
              then proto.coinProb c else 0)
          ≤ ∑ c : proto.Coin, proto.coinProb c := Finset.sum_le_sum fun c _ => by
              split_ifs
              · exact le_refl _
              · exact hproto.1 c
        _ = 1 := hproto.2
  have hdiff := abs_expect_sub_le_tvDist (prodPMF QY s) (prodPMF QN s)
    (prodPMF_valid QY hQY s) (prodPMF_valid QN hQN s) hkern_unit
  have hE1 : (prodPMF QY s).expect (fun xs => acceptKernel proto P xs fV φ σ) =
      protoAcceptProb proto DY φ P fV σ := rfl
  have hE2 : (prodPMF QN s).expect (fun xs => acceptKernel proto P xs fV φ σ) =
      protoAcceptProb proto DN φ P fV σ := rfl
  rw [hE1, hE2] at hdiff
  have hac_prod : AbsCont (prodPMF QY s) (prodPMF QN s) := by
    intro xs hxsY hxsN
    apply hxsY
    change ∏ i : Fin s, QY.prob (xs i) = 0
    change ∏ i : Fin s, QN.prob (xs i) = 0 at hxsN
    rcases Finset.prod_eq_zero_iff.1 hxsN with ⟨i, hi, hi0⟩
    refine Finset.prod_eq_zero hi ?_
    by_contra hne
    exact hac (xs i) hne hi0
  have h1 := two_mul_tvDist_sq_le_klDiv (prodPMF QY s) (prodPMF QN s)
    (prodPMF_valid QY hQY s) (prodPMF_valid QN hQN s) hac_prod
  rw [klDiv_prod QY QN hQY hQN hac s] at h1
  have hsq : |protoAcceptProb proto DY φ P fV σ - protoAcceptProb proto DN φ P fV σ| ^ 2 ≤
      (tvDist (prodPMF QY s) (prodPMF QN s)) ^ 2 := by
    nlinarith [abs_nonneg (protoAcceptProb proto DY φ P fV σ - protoAcceptProb proto DN φ P fV σ)]
  linarith

/-- **Matching Selective Sample Lower Bound (`Thm 1b-iv`):**
Via a 5-point selective-emission coupling, finite Pinsker (`2 TV^2 ≤ KL`), KL tensorization,
and the binary chi-squared upper bound. -/
theorem selective_ipp_sample_lb (s : ℕ) (proto : BBInteractiveProto (Fin 5) s)
    (β ρ γ εc εf α0 δ : ℝ)
    (hβ0 : 0 ≤ β) (hρ0 : 0 ≤ ρ) (hβρ : β < 1 - 2 * ρ) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2)
    (hεc0 : 0 ≤ εc) (hcf : εc < εf) (hεf1 : εf ≤ 1)
    (hgap : 2 * kappaStarSel β ρ γ < εf - εc)
    (hα0 : 0 < α0) (hα1 : α0 < 1 / 2) (_hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hηL : 2 * ((εf - εc) - 2 * kappaStarSel β ρ γ) ≤ (1 - 2 * α0) * (1 - 2 * kappaStarSel β ρ γ))
    (hσ_nn : εc + 2 * ((εf - εc) - 2 * kappaStarSel β ρ γ) ≤ (1 - α0) * (1 - 2 * kappaStarSel β ρ γ))
    (hipp : IsStrictSelectiveIPP proto β ρ γ εc εf δ) :
    α0 * (1 - α0) * (1 - β - 2 * ρ) * (1 - 2 * γ) ^ 2 * (1 - 2 * δ) ^ 2 /
      (2 * (1 - β) ^ 2 * ((εf - εc) - 2 * kappaStarSel β ρ γ) ^ 2) ≤ (s : ℝ) := by
  set η : ℝ := (εf - εc) - 2 * kappaStarSel β ρ γ
  set L : ℝ := 1 - 2 * kappaStarSel β ρ γ
  set ρe : ℝ := rhoEff β ρ
  set rM : ℝ := 1 - β - 2 * ρ
  have h1β : 0 < 1 - β := by linarith
  have hrM : 0 < rM := by dsimp only [rM]; linarith
  have h12γ : 0 < 1 - 2 * γ := by linarith
  have hη_pos : 0 < η := sub_pos.2 hgap
  have hρe_eq : ρe = ρ / (1 - β) := rhoEff_eq_div hβ0 hρ0 hβρ
  have hL_eq : L = rM * (1 - 2 * γ) / (1 - β) := by
    dsimp only [L, rM]
    unfold kappaStarSel kappaStar
    rw [show rhoEff β ρ = ρ / (1 - β) from hρe_eq]
    field_simp [ne_of_gt h1β]; ring
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hL_le1 : L ≤ 1 := by
    rw [hL_eq, div_le_one h1β]
    have : rM ≤ 1 - β := by dsimp only [rM]; linarith
    nlinarith
  set pN : ℝ := 1 - α0
  set pY : ℝ := 1 - α0 - 2 * η / L
  have hpN_pos : 0 < pN := by dsimp only [pN]; linarith
  have hpN_lt1 : pN < 1 := by dsimp only [pN]; linarith
  have hpY_ge : α0 ≤ pY := by
    dsimp only [pY]
    have hdiv : 2 * η / L ≤ 1 - 2 * α0 := (div_le_iff₀ hL_pos).2 hηL
    linarith
  have hpY_pos : 0 < pY := lt_of_lt_of_le hα0 hpY_ge
  have hpY_lt1 : pY < 1 := by
    dsimp only [pY]; have : 0 < 2 * η / L := by positivity
    linarith
  set σ : ℝ := (1 - α0) * L - εc - 2 * η
  have hσ0 : 0 ≤ σ := by dsimp only [σ]; linarith
  have hσ1 : σ ≤ 1 := by
    dsimp only [σ]; have : (1 - α0) * L ≤ 1 := by nlinarith
    linarith
  set DY : FinitePMF (Fin 5) := ⟨![β, ρ, ρ, rM * pY, rM * (1 - pY)]⟩
  set DN : FinitePMF (Fin 5) := ⟨![β, ρ, ρ, rM * pN, rM * (1 - pN)]⟩
  set φ : Fin 5 → ℝ := ![0, 1, 1, 1, 1]
  set fV : Fin 5 → ℝ := ![0, 0, 1, 1 - γ, γ]
  set fPY : Fin 5 → ℝ := ![0, 0, 0, 1 - 2 * γ, 0]
  set fPN : Fin 5 → ℝ := ![0, 1, 1, 1, 2 * γ]
  have hDY : DY.Valid := by
    refine ⟨fun i => by fin_cases i <;> simp [DY] <;> nlinarith, ?_⟩
    simp [DY, rM, Fin.sum_univ_five]; ring
  have hDN : DN.Valid := by
    refine ⟨fun i => by fin_cases i <;> simp [DN] <;> nlinarith, ?_⟩
    simp [DN, rM, Fin.sum_univ_five]; ring
  have hcovY : coverage DY φ = 1 - β := by
    simp [coverage, FinitePMF.expect, DY, φ, rM, Fin.sum_univ_five]; ring
  have hcovN : coverage DN φ = 1 - β := by
    simp [coverage, FinitePMF.expect, DN, φ, rM, Fin.sum_univ_five]; ring
  have hgateY : IsValidGate DY β φ := ⟨fun i => by fin_cases i <;> simp [φ], by rw [hcovY]⟩
  have hgateN : IsValidGate DN β φ := ⟨fun i => by fin_cases i <;> simp [φ], by rw [hcovN]⟩
  have hfV_unit : IsUnitValued fV := fun i => by fin_cases i <;> simp [fV] <;> constructor <;> linarith
  have hmisY : MismatchSet DY ρ γ fPY fV := by
    refine ⟨fun i => by fin_cases i <;> simp [fPY]; constructor <;> linarith, hfV_unit,
      {(2 : Fin 5)}, by simp [FinitePMF.setProb, DY], fun i hi => ?_⟩
    fin_cases i
    · simp [fPY, fV, hγ0]
    · simp [fPY, fV, hγ0]
    · exact absurd (by simp) hi
    · simp [fPY, fV]; rw [show γ - 2 * γ = -γ by ring, abs_neg, abs_of_nonneg hγ0]
    · simp [fPY, fV, abs_of_nonneg hγ0]
  have hmisN : MismatchSet DN ρ γ fPN fV := by
    refine ⟨fun i => by fin_cases i <;> simp [fPN]; constructor <;> linarith, hfV_unit,
      {(1 : Fin 5)}, by simp [FinitePMF.setProb, DN], fun i hi => ?_⟩
    fin_cases i
    · simp [fPN, fV, hγ0]
    · exact absurd (by simp) hi
    · simp [fPN, fV, hγ0]
    · simp [fPN, fV]; rw [abs_of_nonneg hγ0]
    · simp [fPN, fV]; rw [show 2 * γ - γ = γ by ring, abs_of_nonneg hγ0]
  have hμY : selectiveRisk DY fPY φ = σ + εc := by
    unfold selectiveRisk; rw [hcovY]
    simp only [DY, fPY, φ, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (β * 0 * 0 + ρ * 0 * 1 + ρ * 0 * 1 + rM * pY * (1 - 2 * γ) * 1 +
        rM * (1 - pY) * 0 * 1) / (1 - β) = L * pY := by
      rw [hL_eq]; field_simp [ne_of_gt h1β]; ring
    rw [h1]
    dsimp only [pY, σ]; field_simp [ne_of_gt hL_pos]; ring
  have hμN : selectiveRisk DN fPN φ = σ + εf + η := by
    unfold selectiveRisk; rw [hcovN]
    simp only [DN, fPN, φ, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (β * 0 * 0 + ρ * 1 * 1 + ρ * 1 * 1 + rM * pN * 1 * 1 +
        rM * (1 - pN) * (2 * γ) * 1) / (1 - β) = 2 * kappaStarSel β ρ γ + L * pN := by
      rw [hL_eq]; unfold kappaStarSel kappaStar
      rw [show rhoEff β ρ = ρ / (1 - β) from hρe_eq]
      dsimp only [rM]; field_simp [ne_of_gt h1β]; ring
    rw [h1]; dsimp only [pN, σ, η]; ring
  have hcloseY : |selectiveRisk DY fPY φ - σ| ≤ εc := by
    rw [hμY, show σ + εc - σ = εc by ring, abs_of_nonneg hεc0]
  have hfarN : |selectiveRisk DN fPN φ - σ| > εf := by
    rw [hμN, show σ + εf + η - σ = εf + η by ring, abs_of_nonneg (by linarith)]
    linarith
  rcases hipp.2.1 DY fPY fV φ σ hDY hσ0 hσ1 hmisY hgateY hcloseY with ⟨P, haccY⟩
  have haccN := hipp.2.2 DN fPN fV φ σ hDN hσ0 hσ1 hmisN hgateN hfarN P
  set QY := selectiveEmitPMF DY φ
  set QN := selectiveEmitPMF DN φ
  have hac_single : AbsCont QY QN := by
    intro p hpY hpN
    rcases p with ⟨i, b⟩
    fin_cases i <;> cases b <;> simp [QY, QN, selectiveEmitPMF, selectiveEmitProb, DY, DN, φ] at hpY hpN
    · exact hpY hpN
    · exact hpY hpN
    · exact hpY hpN
    · rcases hpN with h | h <;> linarith
    · rcases hpN with h | h <;> linarith
  have hpinsker : 2 * (1 - 2 * δ) ^ 2 ≤ (s : ℝ) * klDiv QY QN := by
    have h1 := protoAcceptProb_pinsker_lb proto DY DN φ P fV σ hipp.1 hDY hDN hgateY.1 hac_single
    have hdiff_ge : 1 - 2 * δ ≤ protoAcceptProb proto DY φ P fV σ - protoAcceptProb proto DN φ P fV σ := by
      linarith only [haccY, haccN]
    have h0le : 0 ≤ 1 - 2 * δ := by linarith only [hδ1]
    have hge : 1 - 2 * δ ≤ |protoAcceptProb proto DY φ P fV σ - protoAcceptProb proto DN φ P fV σ| :=
      le_trans hdiff_ge (le_abs_self _)
    have hsq : (1 - 2 * δ) ^ 2 ≤ |protoAcceptProb proto DY φ P fV σ - protoAcceptProb proto DN φ P fV σ| ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hge hge h0le (le_trans h0le hge)
    exact le_trans (mul_le_mul_of_nonneg_left hsq (by norm_num)) h1
  have hkl_eq : klDiv QY QN =
      rM * (pY * Real.log (pY / pN) + (1 - pY) * Real.log ((1 - pY) / (1 - pN))) := by
    unfold klDiv
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    have h0 : (∑ b : Bool, if QY.prob (0, b) = 0 then 0 else QY.prob (0, b) * Real.log (QY.prob (0, b) / QN.prob (0, b))) = 0 := by
      simp only [Fintype.sum_bool, QY, QN, selectiveEmitPMF, selectiveEmitProb, DY, DN, φ,
        Fin.isValue, Matrix.cons_val_zero, ↓reduceIte, Bool.false_eq_true, mul_zero, sub_zero, mul_one]
      split_ifs with hβz <;> simp [hβz]
    have h1 : (∑ b : Bool, if QY.prob (1, b) = 0 then 0 else QY.prob (1, b) * Real.log (QY.prob (1, b) / QN.prob (1, b))) = 0 := by
      simp only [Fintype.sum_bool, QY, QN, selectiveEmitPMF, selectiveEmitProb, DY, DN, φ,
        Fin.isValue, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> simp
    have h2 : (∑ b : Bool, if QY.prob (2, b) = 0 then 0 else QY.prob (2, b) * Real.log (QY.prob (2, b) / QN.prob (2, b))) = 0 := by
      simp only [Fintype.sum_bool, QY, QN, selectiveEmitPMF, selectiveEmitProb, DY, DN, φ,
        Fin.isValue, Matrix.cons_val, ↓reduceIte, Bool.false_eq_true, mul_one, sub_self, mul_zero]
      split_ifs with hρz <;> simp [hρz]
    have h3 : (∑ b : Bool, if QY.prob (3, b) = 0 then 0 else QY.prob (3, b) * Real.log (QY.prob (3, b) / QN.prob (3, b))) =
        rM * pY * Real.log (pY / pN) := by
      simp only [Fintype.sum_bool, QY, QN, selectiveEmitPMF, selectiveEmitProb, DY, DN, φ,
        Fin.isValue, Matrix.cons_val, ↓reduceIte, Bool.false_eq_true, mul_one, sub_self, mul_zero,
        add_zero]
      have hne : rM * pY ≠ 0 := ne_of_gt (mul_pos hrM hpY_pos)
      simp only [hne, ↓reduceIte]
      rw [mul_div_mul_left _ _ (ne_of_gt hrM)]
    have h4 : (∑ b : Bool, if QY.prob (4, b) = 0 then 0 else QY.prob (4, b) * Real.log (QY.prob (4, b) / QN.prob (4, b))) =
        rM * (1 - pY) * Real.log ((1 - pY) / (1 - pN)) := by
      simp only [Fintype.sum_bool, QY, QN, selectiveEmitPMF, selectiveEmitProb, DY, DN, φ,
        Fin.isValue, Matrix.cons_val, ↓reduceIte, Bool.false_eq_true, mul_one, sub_self, mul_zero,
        add_zero]
      have hne : rM * (1 - pY) ≠ 0 := ne_of_gt (mul_pos hrM (sub_pos.2 hpY_lt1))
      simp only [hne, ↓reduceIte]
      rw [mul_div_mul_left _ _ (ne_of_gt hrM)]
    rw [h0, h1, h2, h3, h4]; ring
  have hkl_ub : klDiv QY QN ≤
      4 * (1 - β) ^ 2 * η ^ 2 / (α0 * (1 - α0) * rM * (1 - 2 * γ) ^ 2) := by
    rw [hkl_eq]
    have hchi := binaryKL_le_chiSq hpY_pos hpY_lt1 hpN_pos hpN_lt1
    have hmul := mul_le_mul_of_nonneg_left hchi (le_of_lt hrM)
    have halg : rM * ((pY - pN) ^ 2 / (pN * (1 - pN))) =
        4 * (1 - β) ^ 2 * η ^ 2 / (α0 * (1 - α0) * rM * (1 - 2 * γ) ^ 2) := by
      have hdiff : pY - pN = -(2 * η / L) := by dsimp only [pY, pN]; ring
      have hprod : pN * (1 - pN) = α0 * (1 - α0) := by dsimp only [pN]; ring
      rw [hdiff, hprod, hL_eq]
      field_simp [ne_of_gt hα0, ne_of_gt (show 0 < 1 - α0 by linarith only [hα1]), ne_of_gt hrM,
        ne_of_gt h12γ, ne_of_gt h1β]
      ring
    exact le_trans hmul (le_of_eq halg)
  have hcomb : 2 * (1 - 2 * δ) ^ 2 ≤
      (s : ℝ) * (4 * (1 - β) ^ 2 * η ^ 2 / (α0 * (1 - α0) * rM * (1 - 2 * γ) ^ 2)) :=
    le_trans hpinsker (mul_le_mul_of_nonneg_left hkl_ub (Nat.cast_nonneg s))
  have hden_pos : 0 < 2 * (1 - β) ^ 2 * η ^ 2 := by positivity
  have hnum_pos : 0 < α0 * (1 - α0) * rM * (1 - 2 * γ) ^ 2 := by
    have h1α : 0 < 1 - α0 := by linarith only [hα1]
    positivity
  rw [div_le_iff₀ hden_pos]
  have hmul_den := mul_le_mul_of_nonneg_right hcomb (le_of_lt hnum_pos)
  have hcancel : (s : ℝ) * (4 * (1 - β) ^ 2 * η ^ 2 / (α0 * (1 - α0) * rM * (1 - 2 * γ) ^ 2)) *
      (α0 * (1 - α0) * rM * (1 - 2 * γ) ^ 2) =
      (s : ℝ) * (4 * (1 - β) ^ 2 * η ^ 2) := by
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hnum_pos)]
  rw [hcancel] at hmul_den
  linarith only [hmul_den]

/-! ### 4. Complete Assembly of `MainTheorem1Spec` -/

/-- Full proof of **Main Theorem 1** (`MainTheorem1Spec` from `SelectiveEval/Statement.lean`). -/
theorem mainTheorem1_proved : MainTheorem1Spec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p v γ hp0 hp1 _ _ hγ0 hγ hpv
    exact clampedPotential_abs_sub_le_gamma hp0 hp1 hγ0 hγ hpv
  · intro X _ P ρ γ fP fV hP hρ0 hρ1 hγ0 hγ hmis
    exact ⟨fun x => clampedPotential_abs_sub_le_one_sub (hmis.1 x).1 (hmis.1 x).2 hγ0 hγ,
      clampedPotential_expect_abs_le_kappaStar P hP hρ0 hρ1 hγ0 hγ hmis,
      clampedPotential_abs_expect_sub_le_kappaStar P hP hρ0 hρ1 hγ0 hγ hmis⟩
  · intro m v γ W P hm hv hγ0 hγ hW0 hW1
    exact treeDescentRejectProb_lb v P hm hv hγ0 hγ hW0 hW1
  · intro m p v γ hm hp hv hγ0
    exact treeDescentRejectProb_honest p v hm hp hv hγ0
  · intro X _ ρ γ εc εf δ hρ0 hρ hγ0 hγ _ _ _ hgap hδ0 hδ1
    exact regime1_clamped_ipp ρ γ εc εf δ hρ0 hρ hγ0 hγ hgap hδ0 hδ1
  · intro X _ β ρ γ εc εf δ hβ0 hρ0 hβρ hγ0 hγ _ _ _ hgap hδ0 hδ1
    exact regime2_selective_clamped_ipp β ρ γ εc εf δ hβ0 hρ0 hβρ hγ0 hγ hgap hδ0 hδ1
  · intro s proto β ρ γ εc εf δ hβ0 hβ1 hρ0 hρ1 hγ0 hγ1 hεc0 hcf hεf1 hδ0 hδ hgap
    exact regime3_impossibility_strict s proto β ρ γ εc εf δ hβ0 hβ1 hρ0 hρ1 hγ0 hγ1
      hεc0 hcf hεf1 hδ0 hδ hgap
  · intro s proto β ρ γ εc εf δ hβ0 hβ1 hρ0 hρ1 hγ0 hγ1 hεc0 hcf hεf1 hδ0 hδ hgap
    exact regime3_impossibility_closed s proto β ρ γ εc εf δ hβ0 hβ1 hρ0 hρ1 hγ0 hγ1
      hεc0 hcf hεf1 hδ0 hδ hgap
  · intro s proto β ρ γ εc εf α0 δ hβ0 hρ0 hβρ hγ0 hγ hεc0 hcf hεf1 hgap hα0 hα1 hδ0 hδ1
      _ _ hηL hσ_nn hipp
    exact selective_ipp_sample_lb s proto β ρ γ εc εf α0 δ hβ0 hρ0 hβρ hγ0 hγ hεc0 hcf hεf1
      hgap hα0 hα1 hδ0 hδ1 hηL hσ_nn hipp

end

end SelectiveEval
