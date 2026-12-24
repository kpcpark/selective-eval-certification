module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic

/-!
# Certifiable Black-Box Selective Evaluation: Closing the Evaluator-Mismatch
# Interactive Gap, Robust Feasibility Polytopes, and Even–Odd Self-Correction
# Phase Transitions
## Module 0: Proof-Free Formal Specification (`SelectiveEval/Statement.lean`)

This proof-free specification module isolates every mathematical definition,
explicit interactive protocol, concrete rational/finite-field witness, and
headline theorem statement for:

- **Main Theorem 1:** Clamped-potential interactive protocols adapting Couteau–Melissaris–Paris's
  (`arXiv:2609.32007v2`, Fig. 6) balanced-tree skeleton with correctness, explicit
  sample/round/query counts, and $q$-leaf score-query locality guarantees on
  $2\kappa^\star < g \le 2\kappa$ (Regime 1) and $0 < \beta < 1 - 2\rho$ (Regime 2) within our
  finite exact-real-message black-box model (bounding retained-emission count $m_{\mathrm{eff}}$,
  raw-draw count $M$ scaling as $1/(1-\beta)$, explicit rounded leaf-query bound $q$, round count,
  and $q$-leaf score-query locality; verifier runtime, message bit-cost, and doubly-sublinear
  efficiency criteria are not formalized),
  3-regime selective interactive boundaries separating strict ($g < \mathrm{diam}_{\mathrm{sel}},
  \varepsilon_f < 1$) from closed ($g \le \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f \le 1$)
  impossibility, and finite-Pinsker sample lower bound with explicit
  $(1 - 2\rho/(1-\beta))(1 - 2\gamma)^2(1 - 2\delta)^2$ prefactor under interior conditions.
- **Main Theorem 2:** Existential score-free robust feasibility boundaries across the 3-class
  mismatch hierarchy $\mathcal{M}^{\mathrm{set}} \subseteq \mathcal{M}^{\mathrm{frac}} \subseteq
  \mathcal{M}^{\mathrm{coupled}}$ (expected-mass $\mathcal{M}^{\mathrm{frac}}$, explicit
  strict-separation conditions and capped `min(1, ·)` formulas) and discrete-subset
  (`MismatchSet`) answer-all certification thresholds; single-scalar coupled-oracle Lorenz–CVaR
  Farkas duality; algebraic Fourier–Motzkin Strong Farkas duality for partition-measurable
  $K$-bin $\mathcal{M}^{\mathrm{frac}}$ robust LPs; positive-scaling algebraic homogeneity
  (randomized-gate dilution when scaled weights stay in $[0, 1]$); and a universal 2-bin
  positive-mismatch ($\rho > 0$, $\mathcal{M}^{\mathrm{frac}}$) limit on extending Kotte's
  zero-mismatch `Prop. 5(c)` with fractional dominance over deterministic bin-constant gates.
- **Main Theorem 3:** Contaminated selective evaluability — passive selective amenability
  tightening extending Talwar (`arXiv:2611.10996v1`, `Thm. 9`) with exact unseen-tail
  sensitivity $\min(1, t/(1-\beta))$ (linear $1/(1-\beta)$ up to $t \le 1-\beta$); uniform
  2-query BLR guarantee on $\mathbb{F}_2^d$ below $\beta = 1/2$ ($T_3(A) \ge (1-\beta)(1-2\beta)_+$,
  selective tolerance $\frac{1-2\beta}{4(1-\beta)}$) versus the offset-hyperplane $H_1$
  even-parity-sum obstruction at $\beta = 1/2$; global additive energy $E_4(A) > 0$ separated
  from pointwise 3-query affine-coset recovery; and offset-$H_1$ codim-1 calculation vs.
  universal codim-$\ge 2$ affine-coset blindness.
- **Main Theorem 4 (`NV1`–`NV5`):** Concrete kernel witnesses for Regime 1/2 clamped interiors,
  Pinsker bound, blackout strict impossibility, binary-vs-continuous separation, 2-bin reversal
  & Farkas infeasibility, $\mathbb{F}_2^d$ BLR/$H_1$/codim-2 witnesses, and passive $2\times$
  unseen-tail amplification.

It uses **Mathlib-only imports** and contains **zero** local imports and **zero**
proofs (`theorem` / `lemma` / `example` / `by` count = `0`), verified via
`scripts/check_axioms.lean` (Tier 0 standalone `.olean` isolation). Every top-level `: Prop`
specification is proved verbatim in `SelectiveEval/Master.lean`.

### Canonical Anchors (`Citation & Convention Sheet`)

- **A1:** Kunal Talwar, *"Toward a theory of Evaluability"*, NeurIPS 2026
  (`arXiv:2611.10996v1`, 7 Nov 2026, 23 pp., `sha256[:16] = 2ee90900f85a8e82`;
  `Def. 3`, `Exa. 6`, `Defs. 4–6`, `Thm. 9`, `Thm. 10`, `Thm. 11`, `Cor. 1`, `Sec. 8`).
- **A2:** Geoffroy Couteau, Nikolas Melissaris, Tamara Paris,
  *"Interactive Proofs of Proximity for Model Evaluation"*
  (`arXiv:2609.32007v2`, 12 Nov 2026, 51 pp., `sha256[:16] = d74242a9d9b29aef`;
  `Def. 4.13`, `Lems. 4.14–4.15`, `Thm. 4.16`, `Lem. A.1`, `Thm. A.2`, `Lem. B.1`,
  `Thms. B.2–B.3`, `Cor. B.6`, explicit open problem in `App. B.1` p. 48).
- **A3:** Varun Kotte, *"When Can Risk Control Certify LLM Outputs? Feasibility
  under Abstention Budgets"*
  (`arXiv:2606.29054v3`, 8 Dec 2026, 33 pp., `sha256[:16] = 9bfb6c0c8625518c`;
  `Def. 1`, `Prop. 1`, `Cor. 2`, `Prop. 3`, `Prop. 5`, `App. A.5.1`, `Prop. 7`).

### Classical Attribution & Explicitly Preserved Open Boundaries

- **Classical foundations (credited, never claimed as new):** Hoeffding (1963),
  Bernstein (1924), Chernoff (1952), Pinsker (1964), Farkas (1902),
  Rockafellar–Uryasev (2000), Chow (1970) / El-Yaniv–Wiener (2010),
  Blum–Luby–Rubinfeld (1993) / Kopparty–Saraf (2009), discrete Fourier analysis on
  $\mathbb{F}_2^d$, and the base models of A1, A2, A3.
- **Preserved Open Boundaries:**
  1. Matching verifier *query* lower bound in the $\gamma > 0$ interior (`A2 Cor. B.6(4)`).
  2. Online/adaptive evaluator disagreement and hidden/unobservable abstention gates.
  3. Worst-case 3-query self-correction on arbitrary non-coset subsets and
     higher-degree / real-valued self-correctors (`A1 Sec. 8`).
  4. Finite-sample statistical calibration of the $K$-bin robust LP under shift.
-/

namespace SelectiveEval

@[expose] public section

open Finset

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Finite Probability Distributions, Selective Gates & 3-Class Mismatch Hierarchy -/

/-- A finite discrete mass function on a type `X`; probability validity is isolated in `FinitePMF.Valid`. -/
structure FinitePMF (X : Type) where
  prob : X → ℝ

/-- Probability simplex validity: nonnegative weights summing to `1`. -/
def FinitePMF.Valid {X : Type} [Fintype X] (P : FinitePMF X) : Prop :=
  (∀ x, 0 ≤ P.prob x) ∧ ∑ x : X, P.prob x = 1

/-- Expectation, subset mass, and `s`-fold i.i.d. product mass on `FinitePMF`. -/
noncomputable def FinitePMF.expect {X : Type} [Fintype X] (P : FinitePMF X) (f : X → ℝ) : ℝ :=
  ∑ x : X, P.prob x * f x
noncomputable def FinitePMF.setProb {X : Type} [Fintype X] (P : FinitePMF X) (S : Finset X) : ℝ :=
  ∑ x ∈ S, P.prob x
noncomputable def FinitePMF.prodProb {X : Type} [Fintype X] (P : FinitePMF X) (s : ℕ)
    (xs : Fin s → X) : ℝ :=
  ∏ i : Fin s, P.prob (xs i)

/-- Unit-interval `[0, 1]`, binary `{0, 1}`, positive part `(x)_+`, and $\gamma$-band envelopes. -/
def IsUnitValued {X : Type} (f : X → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1
def IsBinaryValued {X : Type} (f : X → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1
def posPart (x : ℝ) : ℝ := max 0 x
def uMinus (γ v : ℝ) : ℝ := max 0 (v - γ)
def uPlus (γ v : ℝ) : ℝ := min 1 (v + γ)

/-- Selective coverage, $\beta$-budget gate (`A3 Def. 1`), selective risk, and emitted conditional mass. -/
noncomputable def coverage {X : Type} [Fintype X] (P : FinitePMF X) (φ : X → ℝ) : ℝ := P.expect φ
def IsValidGate {X : Type} [Fintype X] (P : FinitePMF X) (β : ℝ) (φ : X → ℝ) : Prop :=
  IsUnitValued φ ∧ 1 - β ≤ coverage P φ
noncomputable def selectiveRisk {X : Type} [Fintype X] (P : FinitePMF X) (f φ : X → ℝ) : ℝ :=
  (∑ x : X, P.prob x * f x * φ x) / coverage P φ
noncomputable def emittedProb {X : Type} [Fintype X] (P : FinitePMF X) (φ : X → ℝ) (x : X) : ℝ :=
  P.prob x * φ x / coverage P φ

/-- Joint raw selective-emission probability on `X × Bool` and its `s`-fold i.i.d. product. -/
noncomputable def selectiveEmitProb {X : Type} [Fintype X] (P : FinitePMF X)
    (φ : X → ℝ) (p : X × Bool) : ℝ :=
  if p.2 then P.prob p.1 * φ p.1 else P.prob p.1 * (1 - φ p.1)
noncomputable def selectiveEmitProdProb {X : Type} [Fintype X] (P : FinitePMF X)
    (φ : X → ℝ) (s : ℕ) (xs : Fin s → X × Bool) : ℝ :=
  ∏ i : Fin s, selectiveEmitProb P φ (xs i)

/-- Class 1 (`A2 Def. 4.13`): Discrete-subset $(\rho, \gamma)$-evaluator mismatch
$\mathcal{M}^{\mathrm{set}}_{\rho,\gamma}(P, f_V)$. -/
def MismatchSet {X : Type} [Fintype X] (P : FinitePMF X) (ρ γ : ℝ)
    (fP fV : X → ℝ) : Prop :=
  IsUnitValued fP ∧ IsUnitValued fV ∧
  ∃ B : Finset X, P.setProb B ≤ ρ ∧ ∀ x, x ∉ B → |fP x - fV x| ≤ γ

/-- Class 2: Independent-fractional $(\rho, \gamma)$-mismatch
$\mathcal{M}^{\mathrm{frac}}_{\rho,\gamma}(P, f_V)$: pointwise fractional exceptional weights
$w : X \to [0, 1]$ bounding expected exceptional mass $\mathbb{E}_P[w] \le \rho$, where the
fractional envelope bounds the averaged loss $f_P(x)$ at each input $x$ (strictly larger than
the convex hull of subsets each individually satisfying $P(B) \le \rho$). -/
def MismatchFrac {X : Type} [Fintype X] (P : FinitePMF X) (ρ γ : ℝ)
    (fP fV : X → ℝ) : Prop :=
  IsUnitValued fP ∧ IsUnitValued fV ∧
  ∃ w : X → ℝ, IsUnitValued w ∧ P.expect w ≤ ρ ∧
    ∀ x, (1 - w x) * uMinus γ (fV x) ≤ fP x ∧
         fP x ≤ uPlus γ (fV x) + w x * (1 - uPlus γ (fV x))

/-- Class 1 (`Set`) $(\alpha, \beta)$-feasibility under $(\rho, \gamma)$-mismatch. -/
def SetFeasible {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) (α β ρ γ : ℝ) : Prop :=
  ∃ fP φ : X → ℝ, MismatchSet P ρ γ fP fV ∧ IsValidGate P β φ ∧
    P.expect (fun x => fP x * φ x) ≤ α * coverage P φ

/-- Class 2 (`Frac`) $(\alpha, \beta)$-feasibility under $(\rho, \gamma)$-mismatch. -/
def FracFeasible {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) (α β ρ γ : ℝ) : Prop :=
  ∃ fP φ : X → ℝ, MismatchFrac P ρ γ fP fV ∧ IsValidGate P β φ ∧
    P.expect (fun x => fP x * φ x) ≤ α * coverage P φ

/-- Class 3 (`Coupled` / atomless-oracle) $(\alpha, \beta)$-feasibility under $(\rho, \gamma)$-mismatch,
modeling an oracle selector $\phi \in \Phi_{\mathrm{all}}$ aligning its emitted region with $B$. -/
def CoupledFeasible {X : Type} [Fintype X] (P : FinitePMF X)
    (fV : X → ℝ) (α β ρ γ : ℝ) : Prop :=
  ∃ φ w z : X → ℝ,
    IsValidGate P β φ ∧
    IsUnitValued w ∧ P.expect w ≤ ρ ∧
    IsUnitValued z ∧
    (∀ x, posPart (φ x - w x) ≤ z x) ∧
    P.expect (fun x => uMinus γ (fV x) * z x) ≤ α * coverage P φ

/-! ### 2. Clamped Verifier Potential, Exact Selective Diameter & Balanced Interval Tree -/

/-- Clamped verifier potential $\Psi_\gamma$, mismatch constants $\kappa, \kappa^\star$,
effective conditional mismatch $\rho_{\mathrm{eff}}$, and selective diameter $\mathrm{diam}_{\mathrm{sel}}$. -/
def clampedPotential (γ v : ℝ) : ℝ := max γ (min (1 - γ) v)
def kappa (ρ γ : ℝ) : ℝ := ρ + (1 - ρ) * γ
def kappaStar (ρ γ : ℝ) : ℝ := ρ + (1 - 2 * ρ) * γ
noncomputable def rhoEff (β ρ : ℝ) : ℝ := min 1 (ρ / (1 - β))
noncomputable def kappaStarSel (β ρ γ : ℝ) : ℝ := kappaStar (rhoEff β ρ) γ
noncomputable def diamSel (β ρ γ : ℝ) : ℝ :=
  if β < 1 - 2 * ρ ∧ γ < 1 / 2 then 2 * kappaStarSel β ρ γ else 1

/-- Adaptive deterministic prover strategy on the balanced binary interval tree $\mathcal{T}_m$:
given interval `[l, r)` and claimed sum `W`, outputs sub-interval claims `(W_L, W_R)`. -/
abbrev TreeProver : Type := ℕ → ℕ → ℝ → ℝ × ℝ

/-- Expected rejection probability $\mathbb{E}[Z]$ of one length-proportional balanced binary-tree
band descent from `[l, r)` with claimed sum `W` and structural fuel `fuel`.
At every internal node (`r - l ≥ 2`), the verifier checks range/additivity of `(W_L, W_R)`
before branching left with probability `(mid - l)/(r - l)` and right with `(r - mid)/(r - l)`. -/
noncomputable def treeDescentRejectProbAux (v : ℕ → ℝ) (γ : ℝ) (P : TreeProver) :
    ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, l, r, W =>
    if 0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ) ∧ |W - v l| ≤ γ then 0 else 1
  | fuel + 1, l, r, W =>
    if ¬ (0 ≤ W ∧ W ≤ ((r - l : ℕ) : ℝ)) then 1
    else if r - l ≤ 1 then
      if |W - v l| ≤ γ then 0 else 1
    else
      let mid := l + (r - l) / 2
      let mL : ℕ := mid - l
      let mR : ℕ := r - mid
      let len : ℕ := r - l
      let (WL, WR) := P l r W
      if ¬ (0 ≤ WL ∧ WL ≤ (mL : ℝ) ∧ 0 ≤ WR ∧ WR ≤ (mR : ℝ) ∧ WL + WR = W) then 1
      else
        ((mL : ℝ) / (len : ℝ)) * treeDescentRejectProbAux v γ P fuel l mid WL +
        ((mR : ℝ) / (len : ℝ)) * treeDescentRejectProbAux v γ P fuel mid r WR

/-- Root expected rejection probability of one length-proportional descent on `Fin m`. -/
noncomputable def treeDescentRejectProb (m : ℕ) (v : Fin m → ℝ) (γ : ℝ)
    (P : TreeProver) (W : ℝ) : ℝ :=
  treeDescentRejectProbAux (fun j => if h : j < m then v ⟨j, h⟩ else 0) γ P m 0 m W

/-- Honest partial-sum tree prover on `Fin m`. -/
noncomputable def honestTreeProver (m : ℕ) (p : Fin m → ℝ) : TreeProver :=
  fun l r _ =>
    let mid := l + (r - l) / 2
    let pExt : ℕ → ℝ := fun j => if h : j < m then p ⟨j, h⟩ else 0
    (∑ j ∈ Finset.Ico l mid, pExt j, ∑ j ∈ Finset.Ico mid r, pExt j)

/-- Deterministic interval `(l, r)` reached after `k` steps along leaf `j` in $\mathcal{T}_m$. -/
def treeIntervalAt (m j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, m)
  | k + 1 =>
    let (l, r) := treeIntervalAt m j k
    if r - l ≤ 1 then (l, r)
    else
      let mid := l + (r - l) / 2
      if j < mid then (l, mid) else (mid, r)

/-- Branch direction (`false` = left, `true` = right) at step `k` along leaf `j` in $\mathcal{T}_m$. -/
def treeBranchDir (m j k : ℕ) : Bool :=
  let (l, r) := treeIntervalAt m j k
  let mid := l + (r - l) / 2
  decide (mid ≤ j)

/-! ### 3. Black-Box Finite-Round Interactive Protocol & Clamped Selective IPP -/

/-- A finite-round black-box interactive protocol taking `s` i.i.d. selective draws
`Fin s → X × Bool` from `selectiveEmitProb D φ`, query access to `(fV, φ)`, and claimed
selective risk `σ`. In each round `r`, the sample-aware prover sends `PMsg` and the verifier
replies `VMsg`. -/
structure BBInteractiveProto (X : Type) (s : ℕ) where
  Coin : Type
  [coinFintype : Fintype Coin]
  coinProb : Coin → ℝ
  VMsg : Type
  PMsg : Type
  rounds : ℕ
  vMsg : ℕ → Coin → (Fin s → X × Bool) → (X → ℝ) → (X → ℝ) → ℝ →
    List (PMsg × VMsg) → PMsg → VMsg
  vAccept : Coin → (Fin s → X × Bool) → (X → ℝ) → (X → ℝ) → ℝ →
    List (PMsg × VMsg) → Bool

/-- Validity of a protocol's internal verifier randomness distribution. -/
def BBInteractiveProto.Valid {X : Type} {s : ℕ} (proto : BBInteractiveProto X s) : Prop :=
  (∀ c : proto.Coin, 0 ≤ proto.coinProb c) ∧
  (@Finset.univ proto.Coin proto.coinFintype).sum proto.coinProb = 1

/-- Sample-aware adaptive prover strategy for a black-box interactive protocol. -/
abbrev BBProver (X : Type) (s : ℕ) (VMsg PMsg : Type) : Type :=
  ℕ → (Fin s → X × Bool) → List (PMsg × VMsg) → PMsg

/-- Reverse-chronological transcript after `r` interactive rounds. -/
def runTranscript {X : Type} {s : ℕ} (proto : BBInteractiveProto X s)
    (P : BBProver X s proto.VMsg proto.PMsg) (c : proto.Coin) (xs : Fin s → X × Bool)
    (fV φ : X → ℝ) (σ : ℝ) : ℕ → List (proto.PMsg × proto.VMsg)
  | 0 => []
  | r + 1 =>
    let hist := runTranscript proto P c xs fV φ σ r
    let pm := P r xs hist
    let vm := proto.vMsg r c xs fV φ σ hist pm
    (pm, vm) :: hist

/-- Verifier acceptance probability conditioned on a fixed raw selective sample `xs`. -/
noncomputable def acceptKernel {X : Type} {s : ℕ} (proto : BBInteractiveProto X s)
    (P : BBProver X s proto.VMsg proto.PMsg) (xs : Fin s → X × Bool)
    (fV φ : X → ℝ) (σ : ℝ) : ℝ :=
  (@Finset.univ proto.Coin proto.coinFintype).sum fun c =>
    if proto.vAccept c xs fV φ σ (runTranscript proto P c xs fV φ σ proto.rounds)
    then proto.coinProb c else 0

/-- Overall acceptance probability under `s` i.i.d. selective draws from `(D, φ)`. -/
noncomputable def protoAcceptProb {X : Type} [Fintype X] {s : ℕ}
    (proto : BBInteractiveProto X s) (D : FinitePMF X) (φ : X → ℝ)
    (P : BBProver X s proto.VMsg proto.PMsg) (fV : X → ℝ) (σ : ℝ) : ℝ :=
  ∑ xs : Fin s → X × Bool, selectiveEmitProdProb D φ s xs * acceptKernel proto P xs fV φ σ

/-- Strict-soundness $(\varepsilon_c, \varepsilon_f, \delta)$-selective IPP (uniform across all
claims $\sigma \in [0, 1]$). -/
def IsStrictSelectiveIPP {X : Type} [Fintype X] {s : ℕ}
    (proto : BBInteractiveProto X s) (β ρ γ εc εf δ : ℝ) : Prop :=
  proto.Valid ∧
  (∀ (D : FinitePMF X) (fP fV φ : X → ℝ) (σ : ℝ),
    D.Valid → 0 ≤ σ → σ ≤ 1 → MismatchSet D ρ γ fP fV → IsValidGate D β φ →
    |selectiveRisk D fP φ - σ| ≤ εc →
    ∃ P, 1 - δ ≤ protoAcceptProb proto D φ P fV σ) ∧
  (∀ (D : FinitePMF X) (fP fV φ : X → ℝ) (σ : ℝ),
    D.Valid → 0 ≤ σ → σ ≤ 1 → MismatchSet D ρ γ fP fV → IsValidGate D β φ →
    |selectiveRisk D fP φ - σ| > εf →
    ∀ P, protoAcceptProb proto D φ P fV σ ≤ δ)

/-- Closed-soundness $(\varepsilon_c, \varepsilon_f, \delta)$-selective IPP (rejects whenever
$|\mu_P(\phi) - \sigma| \ge \varepsilon_f$). -/
def IsClosedSelectiveIPP {X : Type} [Fintype X] {s : ℕ}
    (proto : BBInteractiveProto X s) (β ρ γ εc εf δ : ℝ) : Prop :=
  proto.Valid ∧
  (∀ (D : FinitePMF X) (fP fV φ : X → ℝ) (σ : ℝ),
    D.Valid → 0 ≤ σ → σ ≤ 1 → MismatchSet D ρ γ fP fV → IsValidGate D β φ →
    |selectiveRisk D fP φ - σ| ≤ εc →
    ∃ P, 1 - δ ≤ protoAcceptProb proto D φ P fV σ) ∧
  (∀ (D : FinitePMF X) (fP fV φ : X → ℝ) (σ : ℝ),
    D.Valid → 0 ≤ σ → σ ≤ 1 → MismatchSet D ρ γ fP fV → IsValidGate D β φ →
    |selectiveRisk D fP φ - σ| ≥ εf →
    ∀ P, protoAcceptProb proto D φ P fV σ ≤ δ)

/-- Ordered list of emitted inputs from `M` raw selective samples `(x_i, b_i)`. -/
def emittedList {X : Type} {M : ℕ} (xs : Fin M → X × Bool) : List X :=
  (List.ofFn xs).filterMap (fun p => if p.2 then some p.1 else none)

/-- Evaluates `fV` on the `j`-th emitted input (or `0` if out of bounds). -/
def clampedLeafEval {X : Type} {M : ℕ} (xs : Fin M → X × Bool) (fV : X → ℝ) (j : ℕ) : ℝ :=
  match (emittedList xs)[j]? with
  | some x => fV x
  | none => 0

/-- Evaluates one length-proportional balanced-tree descent of depth `depth` along leaf `leaf`
from chronological transcript `tr` starting at offset `base`, root claim `W`, and leaf value `vLeaf`. -/
noncomputable def evalTranscriptDescentAux (mEff leaf base : ℕ) (tr : List ((ℝ × ℝ) × Bool)) :
    ℕ → ℕ → ℕ → ℝ → Bool → ℝ × Bool
  | 0, _, _, curW, rej => (curW, rej)
  | k + 1, l, r, curW, rej =>
    if r - l ≤ 1 then (curW, rej)
    else
      let mid := l + (r - l) / 2
      let mL := mid - l
      let mR := r - mid
      let (WL, WR) := ((tr[base + (Nat.clog 2 mEff - (k + 1))]?).map (·.1)).getD (0, 0)
      let ok := decide (0 ≤ WL ∧ WL ≤ (mL : ℝ) ∧ 0 ≤ WR ∧ WR ≤ (mR : ℝ) ∧ WL + WR = curW)
      if !ok then (curW, true)
      else if leaf < mid then evalTranscriptDescentAux mEff leaf base tr k l mid WL rej
      else evalTranscriptDescentAux mEff leaf base tr k mid r WR rej

/-- Single-descent rejection indicator extracted from transcript `tr`. -/
noncomputable def evalTranscriptDescentReject (mEff leaf base : ℕ) (γ vLeaf W : ℝ)
    (tr : List ((ℝ × ℝ) × Bool)) : Bool :=
  let (leafW, rej) := evalTranscriptDescentAux mEff leaf base tr (Nat.clog 2 mEff) 0 mEff W false
  rej || !decide (|leafW - vLeaf| ≤ γ)

/-- Explicit Clamped-Potential Banded Selective IPP $\Pi_{\mathrm{clamp}}^{\mathrm{BB}}$
(with `M` raw samples, first-`mEff` emitted truncation, `q` independent balanced-tree descents,
and uniform leaf coins `Fin q → Fin mEff`). Setting `M = mEff` yields Regime 1 ($\beta = 0$). -/
noncomputable def selectiveClampedBBProto (X : Type) (M mEff q : ℕ)
    (εc γ a τAcc : ℝ) : BBInteractiveProto X M where
  Coin := Fin q → Fin mEff
  coinProb := fun _ => if mEff = 0 then 0 else (1 : ℝ) / ((mEff : ℝ) ^ q)
  VMsg := Bool
  PMsg := ℝ × ℝ
  rounds := 1 + q * Nat.clog 2 mEff
  vMsg := fun r c _ _ _ _ _ _ =>
    let d := Nat.clog 2 mEff
    if r = 0 ∨ d = 0 then false
    else
      let idx := r - 1
      let t := idx / d
      let k := idx % d
      if ht : t < q then treeBranchDir mEff (c ⟨t, ht⟩).val k else false
  vAccept := fun c xs fV _ σ hist =>
    let d := Nat.clog 2 mEff
    let tr := hist.reverse
    let W := ((tr[0]?).map (·.1.1)).getD 0
    let emittedOk := decide (mEff ≤ (emittedList xs).length)
    let claimOk := decide (0 ≤ W ∧ W ≤ (mEff : ℝ) ∧ |W / (mEff : ℝ) - σ| ≤ εc + a)
    let rejCount :=
      (Finset.univ.filter fun t : Fin q =>
        evalTranscriptDescentReject mEff (c t).val (1 + t.val * d) γ
          (clampedLeafEval xs fV (c t).val) W tr).card
    emittedOk && claimOk && decide ((rejCount : ℝ) ≤ τAcc * (q : ℝ))

/-- Explicit protocol parameters for $\Pi_{\mathrm{clamp}}^{\mathrm{BB}}$ (Regimes 1 & 2). -/
noncomputable def clampedSampleCount (ηStar δ : ℝ) : ℕ :=
  Nat.ceil (32 * Real.log (12 / δ) / ηStar ^ 2)
noncomputable def clampedQueryCount (ρ γ ηStar δ : ℝ) : ℕ :=
  Nat.ceil (64 * (1 - 2 * γ) * (ρ * (1 - 2 * γ) + ηStar) * Real.log (12 / δ) / ηStar ^ 2)
noncomputable def selectiveRawSampleCount (β : ℝ) (mEff : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil ((2 * (mEff : ℝ) + 8 * Real.log (4 / δ)) / (1 - β))
noncomputable def clampedAcceptThresh (ρ γ ηStar : ℝ) : ℝ :=
  ρ + ηStar / (2 * (1 - 2 * γ))

/-! ### 4. Robust Feasibility Boundaries, Lorenz–CVaR Duality & $K$-Bin Farkas Polytope -/

/-- Score-free robust boundaries ($B_{\mathrm{cont}}, B_{\mathrm{naive}}, B_{\mathrm{bin}}$)
and exact no-`(_)_+` discrete-subset (`MismatchSet`) answer-all certification thresholds. -/
def robustBudgetCont (α β ρ γ : ℝ) : ℝ :=
  min 1 (α * (1 - β) + β + ρ + posPart (1 - β - ρ) * γ)
def robustBudgetNaive (α β ρ γ : ℝ) : ℝ :=
  α * (1 - β) + β + ρ + (1 - ρ) * γ
noncomputable def robustBudgetBin (α β ρ γ : ℝ) : ℝ :=
  min 1 (β + ρ + α * (1 - β) / (1 - γ))
def answerAllContThresh (α ρ γ : ℝ) : ℝ := α - kappa ρ γ
noncomputable def answerAllBinThresh (α ρ γ : ℝ) : ℝ := (α - kappa ρ γ) / (1 - γ)

/-- Single-scalar Lorenz–CVaR dual objective $q t - \mathbb{E}_P[(t - u)_+]$. -/
noncomputable def lorenzDualAt {X : Type} [Fintype X] (P : FinitePMF X)
    (u : X → ℝ) (q t : ℝ) : ℝ :=
  q * t - P.expect (fun x => posPart (t - u x))

/-- Exact lower-tail Lorenz integral $S(q) = \max_{t \in \{0\} \cup \operatorname{range}(u)} (q t - \mathbb{E}_P[(t - u)_+])$. -/
noncomputable def lorenzTailVal {X : Type} [Fintype X] (P : FinitePMF X)
    (u : X → ℝ) (q : ℝ) : ℝ :=
  Finset.sup' (insert (0 : ℝ) (Finset.univ.image u))
    (Finset.insert_nonempty 0 _) (fun t => lorenzDualAt P u q t)

/-- Feasibility of a finite linear inequality system $A x \le b$. -/
def LinearSysFeasible {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Prop :=
  ∃ x : Fin n → ℝ, ∀ i : Fin m, (∑ j : Fin n, A i j * x j) ≤ b i

/-- Algebraic Farkas infeasibility witness $y \ge 0,\; y^\top A = 0,\; y^\top b < 0$. -/
def FarkasRefuted {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Prop :=
  ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧
    (∀ j : Fin n, (∑ i : Fin m, y i * A i j) = 0) ∧
    (∑ i : Fin m, y i * b i) < 0

/-- Partition-measurable (`bin`-constant) $K$-bin robust $\alpha$-validity against all
$f_P \in \mathcal{M}^{\mathrm{frac}}_{\rho,\gamma}$ for an arbitrary supplied partition
`bin : X → Fin K` (score-only certification additionally requires `bin` to assign equal
proxy scores `fV x = fV y` to the same bin label). -/
def KBinRobustAlphaValid {X : Type} [Fintype X] {K : ℕ} (P : FinitePMF X)
    (fV : X → ℝ) (bin : X → Fin K) (α β ρ γ : ℝ) (φBin : Fin K → ℝ) : Prop :=
  IsValidGate P β (fun x => φBin (bin x)) ∧
  ∀ fP : X → ℝ, MismatchFrac P ρ γ fP fV →
    P.expect (fun x => fP x * φBin (bin x)) ≤ α * coverage P (fun x => φBin (bin x))

/-- Explicit $O(N + K)$ linear-program formulation of $K$-bin $\mathcal{M}^{\mathrm{frac}}$ robust certification. -/
def KBinRobustLPFeasible {X : Type} [Fintype X] {K : ℕ} (P : FinitePMF X)
    (fV : X → ℝ) (bin : X → Fin K) (α β ρ γ : ℝ) (φBin : Fin K → ℝ) : Prop :=
  IsValidGate P β (fun x => φBin (bin x)) ∧
  ∃ (lam : ℝ) (s : X → ℝ), 0 ≤ lam ∧ (∀ x, 0 ≤ s x) ∧
    (∀ x, φBin (bin x) * (1 - uPlus γ (fV x)) - lam ≤ s x) ∧
    ρ * lam + P.expect (fun x => (uPlus γ (fV x) - α) * φBin (bin x) + s x) ≤ 0

/-- Worst-case mismatch excess risk mass under $\mathcal{M}^{\mathrm{frac}}_{\rho,\gamma}$
attained over finite dual breakpoints $\{0\} \cup \{\phi(x)(1 - u_+(v_x))\}$. -/
noncomputable def worstExcessMass {X : Type} [Fintype X] (P : FinitePMF X)
    (fV φ : X → ℝ) (ρ γ : ℝ) : ℝ :=
  Finset.inf'
    (insert (0 : ℝ) (Finset.univ.image (fun x => φ x * (1 - uPlus γ (fV x)))))
    (Finset.insert_nonempty 0 _)
    (fun lam => ρ * lam + P.expect (fun x => posPart (φ x * (1 - uPlus γ (fV x)) - lam)))

/-- Exact worst-case selective risk under $\mathcal{M}^{\mathrm{frac}}_{\rho,\gamma}$. -/
noncomputable def worstSelectiveRiskFrac {X : Type} [Fintype X] (P : FinitePMF X)
    (fV φ : X → ℝ) (ρ γ : ℝ) : ℝ :=
  (P.expect (fun x => uPlus γ (fV x) * φ x) + worstExcessMass P fV φ ρ γ) / coverage P φ

/-- Parametric 2-bin law on `Fin 3` establishing a limit on extending Kotte's zero-mismatch
monotone proxy-mean thresholding (`A3 Prop. 5(c)`) to strictly positive `MismatchFrac` mismatch
($\rho > 0$) for bin-constant gates: bin `0` has `(1-p)` at loss `0` and `p` at loss `1` (mean `p`);
bin `1` has constant loss `v2 > p`. -/
noncomputable def twoBinProbFun (p : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => (1 - p) / 2
  | ⟨1, _⟩ => p / 2
  | ⟨2, _⟩ => 1 / 2
def twoBinValFun (v2 : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => v2
def twoBinAssign : Fin 3 → Fin 2
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_two⟩
  | ⟨1, _⟩ => ⟨0, Nat.zero_lt_two⟩
  | ⟨2, _⟩ => ⟨1, Nat.one_lt_two⟩
def gate2 (a b : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-! ### 5. Contaminated Passive Evaluability & $\mathbb{F}_2^d$ Fourier Self-Correction -/

/-- `0-1` indicator loss, sample support, and unseen tail mass $P(X \setminus U)$. -/
def indLoss {X : Type} (c f : X → Bool) (x : X) : ℝ := if f x = c x then 0 else 1
def sampleSupport {X : Type} [DecidableEq X] {k : ℕ} (S : Fin k → X) : Finset X :=
  Finset.univ.image S
noncomputable def unseenTailMass {X : Type} [Fintype X] [DecidableEq X]
    (D : FinitePMF X) (U : Finset X) : ℝ :=
  D.setProb (Finset.univ \ U)

/-- Vector space $\mathbb{F}_2^d$, inner product, Walsh character, Fourier coefficient,
indicator, 3-tuple BLR density $T_3(A)$, and 4th-moment additive energy $E_4(A)$. -/
abbrev F2Vec (d : ℕ) : Type := Fin d → ZMod 2
def f2Dot {d : ℕ} (a x : F2Vec d) : ZMod 2 := ∑ i : Fin d, a i * x i
def walshChar {d : ℕ} (S x : F2Vec d) : ℝ := if f2Dot S x = 0 then 1 else -1
noncomputable def f2FourierCoeff {d : ℕ} (f : F2Vec d → ℝ) (S : F2Vec d) : ℝ :=
  (∑ x : F2Vec d, f x * walshChar S x) / (2 ^ d : ℝ)
def setIndicator {d : ℕ} (A : Finset (F2Vec d)) (x : F2Vec d) : ℝ := if x ∈ A then 1 else 0
noncomputable def blrTripleDensity {d : ℕ} (A : Finset (F2Vec d)) : ℝ :=
  ∑ S : F2Vec d, (f2FourierCoeff (setIndicator A) S) ^ 3
noncomputable def additiveEnergy4 {d : ℕ} (A : Finset (F2Vec d)) : ℝ :=
  ∑ S : F2Vec d, (f2FourierCoeff (setIndicator A) S) ^ 4

/-- Valid 2-query BLR partners, selective parity error, subspace complement, $H_1$, and subspaces. -/
def validPairs {d : ℕ} (A : Finset (F2Vec d)) (x : F2Vec d) : Finset (F2Vec d) :=
  Finset.univ.filter fun y => y ∈ A ∧ x + y ∈ A
noncomputable def selectiveParityErr {d : ℕ} (A : Finset (F2Vec d))
    (a : F2Vec d) (f : F2Vec d → ZMod 2) : ℝ :=
  ((A.filter fun z => f z ≠ f2Dot a z).card : ℝ) / (A.card : ℝ)
def subspaceComplement (d m : ℕ) : Finset (F2Vec d) :=
  Finset.univ.filter fun x => ∃ i : Fin d, i.val < m ∧ x i ≠ 0
def affineHyperplane1 (d : ℕ) (hd : 1 ≤ d) : Finset (F2Vec d) :=
  Finset.univ.filter fun x => x ⟨0, hd⟩ = 1
def IsF2Subspace {d : ℕ} (W : Finset (F2Vec d)) : Prop :=
  (0 : F2Vec d) ∈ W ∧ ∀ u ∈ W, ∀ v ∈ W, u + v ∈ W

/-- Concrete `F2Vec 3` decoder from a 3-bit natural `0..7` for `NV4` witnesses. -/
def f2Vec3OfNat (k : ℕ) : F2Vec 3
  | ⟨0, _⟩ => ((k % 2 : ℕ) : ZMod 2)
  | ⟨1, _⟩ => (((k / 2) % 2 : ℕ) : ZMod 2)
  | ⟨2, _⟩ => (((k / 4) % 2 : ℕ) : ZMod 2)

/-! ### 6. Headline Theorem Specifications (`MainTheorem1Spec`–`MainTheorem4Spec`) -/

/-- **Main Theorem 1:** Clamped-potential interactive protocol adapting A2 Fig. 6's balanced-tree
skeleton with correctness, explicit sample/round/query counts, and $q$-leaf score-query locality
guarantees on $2\kappa^\star < g \le 2\kappa$ (Regime 1, $\beta = 0$) and $0 < \beta < 1 - 2\rho$
(Regime 2) in the finite exact-real-message black-box model (bounding retained-emission count
$m_{\mathrm{eff}}$, raw-draw count $M$ scaling as $1/(1-\beta)$, explicit rounded leaf-query bound
$q$, round count, and $q$-leaf score-query locality; verifier runtime, message bit-cost, and any
doubly-sublinear efficiency criterion—note $q$ can remain a positive fraction of $m_{\mathrm{eff}}$
for fixed $\rho > 0, \gamma < 1/2$ as $\eta^\star_{\mathrm{sel}} \to 0$—are not formalized),
3-regime selective interactive boundaries separating strict ($g < \mathrm{diam}_{\mathrm{sel}},
\varepsilon_f < 1$; interior $g = \mathrm{diam}_{\mathrm{sel}}$ undecided and $\varepsilon_f = 1$
vacuous) from closed ($g \le \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f \le 1$) impossibility,
and finite-Pinsker sample lower bound with explicit coefficient
$\propto (1 - 2\rho/(1-\beta))(1 - 2\gamma)^2(1 - 2\delta)^2 / ((1-\beta)(\eta^\star_{\mathrm{sel}})^2)$
under interior conditions. -/
def MainTheorem1Spec : Prop :=
  -- (1a-i) Pointwise clamped potential & exact κ★ mean discrepancy
  (∀ (p v γ : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ γ → γ < 1 / 2 →
    |p - v| ≤ γ → |p - clampedPotential γ v| ≤ γ) ∧
  (∀ (X : Type) [Fintype X] (P : FinitePMF X) (ρ γ : ℝ) (fP fV : X → ℝ),
    P.Valid → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ < 1 / 2 → MismatchSet P ρ γ fP fV →
    (∀ x, |fP x - clampedPotential γ (fV x)| ≤ 1 - γ) ∧
    P.expect (fun x => |fP x - clampedPotential γ (fV x)|) ≤ kappaStar ρ γ ∧
    |P.expect fP - P.expect (fun x => clampedPotential γ (fV x))| ≤ kappaStar ρ γ) ∧
  -- (1a-ii) One-Banded-Descent Clamped Martingale Lemma on length-proportional T_m (∀ m ≥ 1)
  (∀ (m : ℕ) (v : Fin m → ℝ) (γ W : ℝ) (P : TreeProver),
    1 ≤ m → IsUnitValued v → 0 ≤ γ → γ < 1 / 2 → 0 ≤ W → W ≤ (m : ℝ) →
    posPart (|W / (m : ℝ) - (∑ j : Fin m, clampedPotential γ (v j)) / (m : ℝ)| - γ) /
      (1 - 2 * γ) ≤ treeDescentRejectProb m v γ P W) ∧
  (∀ (m : ℕ) (p v : Fin m → ℝ) (γ : ℝ),
    1 ≤ m → IsUnitValued p → IsUnitValued v → 0 ≤ γ →
    treeDescentRejectProb m v γ (honestTreeProver m p) (∑ j : Fin m, p j) =
      ((Finset.univ.filter fun j : Fin m => γ < |p j - v j|).card : ℝ) / (m : ℝ)) ∧
  -- (1b-i) Regime 1 (β = 0): Closing A2's open range 2κ★ < g ≤ 2κ with query locality
  (∀ (X : Type) [Fintype X] (ρ γ εc εf δ : ℝ),
    0 ≤ ρ → ρ < 1 / 2 → 0 ≤ γ → γ < 1 / 2 → 0 ≤ εc → εc < εf → εf ≤ 1 →
    2 * kappaStar ρ γ < εf - εc → 0 < δ → δ < 1 / 3 →
    let ηStar := (εf - εc) - 2 * kappaStar ρ γ
    let m := clampedSampleCount ηStar δ
    let q := clampedQueryCount ρ γ ηStar δ
    let proto := selectiveClampedBBProto X m m q εc γ (ηStar / 8) (clampedAcceptThresh ρ γ ηStar)
    1 ≤ m ∧ 1 ≤ q ∧ IsStrictSelectiveIPP proto 0 ρ γ εc εf (δ / 3) ∧
    (∀ r c xs fV fV' φ σ hist pm,
      proto.vMsg r c xs fV φ σ hist pm = proto.vMsg r c xs fV' φ σ hist pm) ∧
    (∀ c xs fV fV' φ σ hist,
      (∀ t : Fin q, clampedLeafEval xs fV (c t).val = clampedLeafEval xs fV' (c t).val) →
      proto.vAccept c xs fV φ σ hist = proto.vAccept c xs fV' φ σ hist)) ∧
  -- (1b-ii) Regime 2 (0 < β < 1 - 2ρ): Selective certifiable regime via first-m_eff truncation
  (∀ (X : Type) [Fintype X] (β ρ γ εc εf δ : ℝ),
    0 < β → 0 ≤ ρ → β < 1 - 2 * ρ → 0 ≤ γ → γ < 1 / 2 → 0 ≤ εc → εc < εf → εf ≤ 1 →
    2 * kappaStarSel β ρ γ < εf - εc → 0 < δ → δ < 1 / 3 →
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
      proto.vAccept c xs fV φ σ hist = proto.vAccept c xs fV' φ σ hist)) ∧
  -- (1b-iii) Regime 3: Total selective-hiding impossibility (strict & closed soundness)
  (∀ (s : ℕ) (proto : BBInteractiveProto (Fin 4) s) (β ρ γ εc εf δ : ℝ),
    0 ≤ β → β < 1 → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    0 ≤ εc → εc < εf → εf < 1 → 0 ≤ δ → δ < 1 / 2 →
    εf - εc < diamSel β ρ γ → ¬ IsStrictSelectiveIPP proto β ρ γ εc εf δ) ∧
  (∀ (s : ℕ) (proto : BBInteractiveProto (Fin 4) s) (β ρ γ εc εf δ : ℝ),
    0 ≤ β → β < 1 → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    0 ≤ εc → εc < εf → εf ≤ 1 → 0 ≤ δ → δ < 1 / 2 →
    εf - εc ≤ diamSel β ρ γ → ¬ IsClosedSelectiveIPP proto β ρ γ εc εf δ) ∧
  -- (1b-iv) Matching selective sample lower bound via finite Pinsker + KL tensorization
  (∀ (s : ℕ) (proto : BBInteractiveProto (Fin 5) s) (β ρ γ εc εf α0 δ : ℝ),
    0 ≤ β → 0 ≤ ρ → β < 1 - 2 * ρ → 0 ≤ γ → γ < 1 / 2 →
    0 ≤ εc → εc < εf → εf ≤ 1 → 2 * kappaStarSel β ρ γ < εf - εc →
    0 < α0 → α0 < 1 / 2 → 0 < δ → δ < 1 / 2 →
    let ηStarSel := (εf - εc) - 2 * kappaStarSel β ρ γ
    let L := 1 - 2 * kappaStarSel β ρ γ
    2 * ηStarSel ≤ (1 - 2 * α0) * L →
    εc + 2 * ηStarSel ≤ (1 - α0) * L →
    IsStrictSelectiveIPP proto β ρ γ εc εf δ →
    α0 * (1 - α0) * (1 - β - 2 * ρ) * (1 - 2 * γ) ^ 2 * (1 - 2 * δ) ^ 2 /
      (2 * (1 - β) ^ 2 * ηStarSel ^ 2) ≤ (s : ℝ))

/-- **Main Theorem 2:** Existential score-free robust feasibility boundaries across all 3
mismatch classes (with explicit strict-separation conditions and capped `min(1, ·)` formulas)
and discrete-subset (`MismatchSet`) answer-all certification thresholds; 3-class mismatch
hierarchy (expected-mass `MismatchFrac`) & coupled-oracle Lorenz–CVaR Farkas duality; algebraic
Fourier–Motzkin Strong Farkas for the partition-measurable $K$-bin robust LP; positive-scaling
algebraic homogeneity (randomized-gate dilution when scaled weights stay in $[0, 1]$); and
universal 2-bin positive-mismatch ($\rho > 0$, $\mathcal{M}^{\mathrm{frac}}$) limit on extending
Kotte's zero-mismatch `Prop. 5(c)` with fractional dominance over deterministic bin-constant gates. -/
def MainTheorem2Spec : Prop :=
  -- (2a) Exact score-free boundaries across all 3 mismatch classes & binary-vs-continuous split
  (∀ α β ρ γ μV : ℝ,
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
        μV ≤ answerAllBinThresh α ρ γ))) ∧
  -- (2b) 3-class hierarchy, Lorenz–CVaR single-scalar Farkas IFF & ratio monotonicity
  (∀ (X : Type) [Fintype X] (P : FinitePMF X) (fV : X → ℝ) (α β ρ γ : ℝ),
    P.Valid → IsUnitValued fV → 0 ≤ α → α < 1 → 0 ≤ β → β < 1 → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    (SetFeasible P fV α β ρ γ → FracFeasible P fV α β ρ γ) ∧
    (FracFeasible P fV α β ρ γ → CoupledFeasible P fV α β ρ γ) ∧
    (¬ CoupledFeasible P fV α β ρ γ ↔
      ∃ t : ℝ, 0 ≤ t ∧
        α * (1 - β) < lorenzDualAt P (fun x => uMinus γ (fV x)) (posPart (1 - β - ρ)) t)) ∧
  (∀ (X : Type) [Fintype X] (P : FinitePMF X) (u : X → ℝ) (ρ c₁ c₂ : ℝ),
    P.Valid → (∀ x, 0 ≤ u x) → 0 ≤ ρ → 0 < c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
    lorenzTailVal P u (posPart (c₁ - ρ)) / c₁ ≤ lorenzTailVal P u (posPart (c₂ - ρ)) / c₂) ∧
  -- (2c) Algebraic Fourier–Motzkin Strong Farkas, K-bin LP IFF, scaling homogeneity & 2-bin reversal
  (∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    ¬ LinearSysFeasible A b ↔ FarkasRefuted A b) ∧
  (∀ (X : Type) [Fintype X] (K : ℕ) (P : FinitePMF X) (fV : X → ℝ) (bin : X → Fin K)
    (α β ρ γ : ℝ) (φBin : Fin K → ℝ),
    P.Valid → IsUnitValued fV → 0 ≤ α → α < 1 → 0 ≤ β → β < 1 → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    (KBinRobustAlphaValid P fV bin α β ρ γ φBin ↔ KBinRobustLPFeasible P fV bin α β ρ γ φBin) ∧
    (KBinRobustAlphaValid P fV bin α β ρ γ φBin ↔
      IsValidGate P β (fun x => φBin (bin x)) ∧
      worstSelectiveRiskFrac P fV (fun x => φBin (bin x)) ρ γ ≤ α)) ∧
  (∀ (X : Type) [Fintype X] (P : FinitePMF X) (fV φ : X → ℝ) (ρ γ t M_inf : ℝ),
    P.Valid → IsUnitValued fV → IsUnitValued φ → 0 < coverage P φ → 0 ≤ ρ → ρ ≤ 1 →
    0 ≤ γ → γ ≤ 1 → 0 < t → (∀ x, φ x ≤ M_inf) →
    worstSelectiveRiskFrac P fV (fun x => t * φ x) ρ γ = worstSelectiveRiskFrac P fV φ ρ γ ∧
    worstExcessMass P fV φ ρ γ / coverage P φ ≤ (M_inf / coverage P φ) * ρ * (1 - γ)) ∧
  (∀ p v2 ρ : ℝ, 0 < p → p < v2 → v2 < 1 → (v2 - p) / (2 * v2) < ρ → ρ ≤ (1 - p) / 2 →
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
      rHE < r01 ∧ r01 < r10 ∧ rHE < r11)

/-- **Main Theorem 3:** Contaminated selective evaluability — passive selective amenability
tightening (`A1 Thm. 9`) with exact unseen-tail sensitivity $\min(1, t/(1-\beta))$ (linear
$1/(1-\beta)$ up to $t \le 1-\beta$), uniform 2-query BLR guarantee on $\mathbb{F}_2^d$ for
$\beta < 1/2$ versus the offset-hyperplane $H_1$ even-parity-sum obstruction at $\beta = 1/2$,
global $E_4(A) > 0$ separated from pointwise affine-coset 3-query recovery, and offset-$H_1$
codim-1 calculation vs. universal codim-$\ge 2$ affine-coset blindness. -/
def MainTheorem3Spec : Prop :=
  -- (3a) Passive contaminated selective amenability tightening & matching unseen-tail sensitivity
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
      min 1 (unseenTailMass D U / (1 - β))) ∧
  -- (3b) 2-query BLR active self-correction on F_2^d (β < 1/2), subspace sharpness & tolerance
  (∀ (d : ℕ) (A : Finset (F2Vec d)), 1 ≤ d →
    let β := 1 - (A.card : ℝ) / (2 ^ d : ℝ)
    (∀ x : F2Vec d, posPart (1 - 2 * β) ≤ ((validPairs A x).card : ℝ) / (2 ^ d : ℝ)) ∧
    blrTripleDensity A =
      ((Finset.univ.filter fun p : F2Vec d × F2Vec d =>
        p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ∈ A).card : ℝ) / ((2 ^ d : ℝ) ^ 2) ∧
    (1 - β) * posPart (1 - 2 * β) ≤ blrTripleDensity A ∧
    (β < 1 / 2 → ∀ (a : F2Vec d) (f : F2Vec d → ZMod 2) (x : F2Vec d),
      0 < (validPairs A x).card ∧
      (((validPairs A x).filter fun y => f y + f (x + y) ≠ f2Dot a x).card : ℝ) /
        ((validPairs A x).card : ℝ) ≤
        2 * (1 - β) * selectiveParityErr A a f / (1 - 2 * β))) ∧
  (∀ d m : ℕ, 1 ≤ m → m ≤ d →
    blrTripleDensity (subspaceComplement d m) =
      (1 - 1 / (2 ^ m : ℝ)) * (1 - 2 / (2 ^ m : ℝ))) ∧
  -- (3c) Even-parity-sum blackout on H_1, global E_4(A) vs. pointwise affine-coset 3-query recovery, offset-H_1 & codim->=2 blindness
  (∀ (d k : ℕ) (hd : 1 ≤ d), 1 ≤ k →
    ∀ x ∈ affineHyperplane1 d hd, ∀ ys : Fin (2 * k) → F2Vec d,
      (∀ i, ys i ∈ affineHyperplane1 d hd) → (∑ i : Fin (2 * k), ys i) ≠ x) ∧
  (∀ (d : ℕ) (A : Finset (F2Vec d)), 1 ≤ d → A.Nonempty →
    let β := 1 - (A.card : ℝ) / (2 ^ d : ℝ)
    additiveEnergy4 A =
      ((Finset.univ.filter fun q : F2Vec d × F2Vec d × F2Vec d =>
        q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2 ∈ A ∧ q.1 + q.2.1 + q.2.2 ∈ A).card : ℝ) /
      ((2 ^ d : ℝ) ^ 3) ∧
    (1 - β) ^ 4 + (1 - β) ^ 2 * β ^ 2 / ((2 ^ d : ℝ) - 1) ≤ additiveEnergy4 A) ∧
  (∀ (d : ℕ) (W : Finset (F2Vec d)) (x0 a : F2Vec d) (f : F2Vec d → ZMod 2),
    IsF2Subspace W →
    let A := W.image (fun w => x0 + w)
    (∀ x ∈ A, ∀ y1 ∈ A, ∀ y2 ∈ A, x + y1 + y2 ∈ A) ∧
    (∀ x ∈ A,
      (((A ×ˢ A).filter fun p => f p.1 + f p.2 + f (x + p.1 + p.2) ≠ f2Dot a x).card : ℝ) /
        ((A.card : ℝ) ^ 2) ≤ 3 * selectiveParityErr A a f)) ∧
  (∀ (d : ℕ) (hd : 1 ≤ d),
    let e0 : F2Vec d := Pi.single ⟨0, hd⟩ (1 : ZMod 2)
    (∀ x, x ∉ affineHyperplane1 d hd → ∀ y ∈ affineHyperplane1 d hd,
      x + y ∈ affineHyperplane1 d hd) ∧
    (∀ a x, x ∉ affineHyperplane1 d hd → f2Dot a x = f2Dot (a + e0) x) ∧
    (∀ a x, x ∈ affineHyperplane1 d hd → f2Dot a x ≠ f2Dot (a + e0) x)) ∧
  (∀ (d : ℕ) (W : Finset (F2Vec d)) (x0 : F2Vec d),
    2 ≤ d → IsF2Subspace W → 4 * W.card ≤ 2 ^ d →
    let A := W.image (fun w => x0 + w)
    ∃ v : F2Vec d, v ≠ 0 ∧
      (∀ a x, x ∈ A → f2Dot a x = f2Dot (a + v) x) ∧
      (∀ a, ∃ x : F2Vec d, f2Dot a x ≠ f2Dot (a + v) x))

/-- **Main Theorem 4 (`NV1`–`NV5`):** Concrete rational and finite-field kernel witnesses
for Regime 1 clamped interior & Pinsker bound (`NV1`), blackout diameter `1` strict
impossibility & Regime 2 clamped interior (`NV2`), strict binary-vs-continuous separation,
2-bin reversal/bin-constant fractional dominance & Farkas infeasibility (`NV3`),
subspace-complement `T_3` sharpness, exact BLR equality, `H_1` even-sum blackout / `E_4`
& codim-2 blindness (`NV4`), and passive `2×` unseen-tail amplification (`NV5`). -/
def MainTheorem4Spec : Prop :=
  -- NV1: Concrete A2 open-range witness (ρ = 1/5, γ = 1/4, g = 3/4), Regime 1 IPP & Pinsker LB
  (2 * kappaStar (1 / 5) (1 / 4) = 7 / 10 ∧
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
      (405 / 128 : ℝ) ≤ (s : ℝ))) ∧
  -- NV2: Selective blackout (β = 3/5, ρ = 1/5, γ = 0) & selective interior (β = 1/5, ρ = 1/10, γ = 1/5)
  (diamSel (3 / 5) (1 / 5) 0 = 1 ∧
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
      ¬ IsStrictSelectiveIPP proto (3 / 5) (1 / 5) 0 0 (9 / 10) (1 / 4))) ∧
  -- NV3: Binary-vs-continuous split, K = 2 reversal + fractional dominance, and Farkas infeasibility
  (robustBudgetBin (1 / 10) (1 / 5) (1 / 10) (1 / 5) = 2 / 5 ∧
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
        KBinRobustAlphaValid P (twoBinValFun (9 / 20)) twoBinAssign (3 / 5) (1 / 2) (1 / 4) 0 φBin)) ∧
  -- NV4: F_2^d sharpness (d = 2), exact BLR equality 1/2 = 1/2 (d = 3), H_1 blackout & codim-2 blindness
  (blrTripleDensity (subspaceComplement 2 2) = 3 / 8 ∧ (1 / 4 : ℝ) < 3 / 8 ∧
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
     f2Dot (f2Vec3OfNat 0) (f2Vec3OfNat 1) ≠ f2Dot (f2Vec3OfNat 3) (f2Vec3OfNat 1))) ∧
  -- NV5: Passive selective amenability 2× amplification witness on Fin 4 at β = 1/2
  (∃ D : FinitePMF (Fin 4), D.Valid ∧ (∀ x, D.prob x = 1 / 4) ∧
    ∃ U : Finset (Fin 4), U.card = 2 ∧ unseenTailMass D U = 1 / 2 ∧
      min 1 (unseenTailMass D U / (1 - (1 / 2 : ℝ))) = 1 ∧
      ∃ (c f f' : Fin 4 → Bool) (φ : Fin 4 → ℝ),
        IsValidGate D (1 / 2) φ ∧ (∀ x ∈ U, f x = f' x) ∧
        selectiveRisk D (indLoss c f) φ = 0 ∧ selectiveRisk D (indLoss c f') φ = 1 ∧
        |selectiveRisk D (indLoss c f) φ - selectiveRisk D (indLoss c f') φ| = 1)

end

end SelectiveEval
