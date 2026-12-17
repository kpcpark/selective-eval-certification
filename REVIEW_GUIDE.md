# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, side condition, boundary case, and headline theorem
of the accompanying self-contained standalone manuscript (`paper/Main.tex`)—unifying and extending
three canonical anchors under three free parameters $`(\beta, \rho, \gamma)`$:

> - **Canonical Anchor A1:** Kunal Talwar, *Toward a theory of Evaluability*, NeurIPS 2026 ([`arXiv:2611.10996v1`](https://arxiv.org/abs/2611.10996), 7 Nov 2026, 23 pp.; `Def. 3`, `Exa. 6`, `Defs. 4–6`, `Thms. 9–11`, `Cor. 1`, `Sec. 8`).
> - **Canonical Anchor A2:** Geoffroy Couteau, Nikolas Melissaris, and Tamara Paris, *Interactive Proofs of Proximity for Model Evaluation* ([`arXiv:2609.32007v2`](https://arxiv.org/abs/2609.32007), 12 Nov 2026, 51 pp.; `Def. 4.13`, `Lems. 4.14–4.15`, `Thm. 4.16`, `Lem. A.1`, `Thm. A.2`, `Lem. B.1`, `Thms. B.2–B.3`, `Cor. B.6`, and explicit open problem in `App. B.1`, p. 48).
> - **Canonical Anchor A3:** Varun Kotte, *When Can Risk Control Certify LLM Outputs? Feasibility under Abstention Budgets* ([`arXiv:2606.29054v3`](https://arxiv.org/abs/2606.29054), 8 Dec 2026, 33 pp.; `Def. 1`, `Prop. 1`, `Cor. 2`, `Prop. 3`, `Prop. 5`, `App. A.5.1`, `Prop. 7`).

one-to-one onto the **single proof-free Lean 4.36.0 `module` specification file**
[`SelectiveEval/Statement.lean`](SelectiveEval/Statement.lean):

- **File:** `SelectiveEval/Statement.lean`
- **Size:** `819` lines, `48,945` bytes (`≤ 1,000` lines / `≤ 100 KiB` cap)
- **Full SHA-256:** `011a4eeff1a1c0468db7030eaf3bd9b3321ed98e0363e98a651caf2f3a2d7224`
- **Imports & Purity:** `8` explicit `public import Mathlib.*` lines (`L3–L10`; `10` direct header imports including Lean 4's `2` implicit `Init` modules), `0` local imports, `0` user theorems/proofs (`27` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`, `112` non-internal / `164` total declarations).

A human referee does **not** need to read the `9,145` lines of downstream proofs across Modules 1–10 to trust logical validity: once the definitions and `: Prop` statements in `SelectiveEval/Statement.lean` are accepted as faithful to A1/A2/A3 and standard probability/LP/Fourier semantics, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem from the standard axioms `{propext, Classical.choice, Quot.sound}` alone.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 11 acyclic Lean 4.36 module-header declaration modules + thin root barrel
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (54 computable defs:
#    43 real/Finset/spec defs + 11 choice-free discrete defs), Tier 2 (80 principal
#    theorems across 10 proof modules), Tier 3 (13 non-exempt .lean files clean of
#    compiler overrides and extended meta/IO/partial tokens)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks (zero IO.)
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 11 declaration modules; thin barrel excluded)
for mod in Statement ClampedDescent FiniteConcentration IPPPhaseTransition \
           RobustBoundaries KBinFarkasLP PassiveAmenability F2FourierCore \
           SelfCorrectionPhase Witnesses Master; do
  lake env leanchecker -v "SelectiveEval.$mod"
done

# 6. Pure-stdlib Zero-Float exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`SelectiveEval/Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`D, \mathbb{E}_D[f], D(S), D^{\otimes s}`$ | `FinitePMF`, `.Valid`, `.expect`, `.setProb`, `.prodProb` (`L92–L104`) | Finite probability mass function on `[Fintype X]`, expectation, subset mass, and $`s`$-fold i.i.d. product mass |
| $`\phi, c(\phi), R_D(f, \phi), D_\phi`$ | `IsUnitValued`, `IsBinaryValued`, `coverage`, `IsValidGate`, `selectiveRisk`, `emittedProb`, `selectiveEmitProb` (`L109–L128`) | Selective gate $`\phi : \mathcal{X} \to [0, 1]`$ with coverage $`\ge 1 - \beta`$, conditional selective risk, and raw `(X × Bool)` emission law |
| $`\mathcal{M}^{\mathrm{set}}, \mathcal{M}^{\mathrm{frac}}, \mathcal{M}^{\mathrm{coupled}}`$ | `MismatchSet`, `MismatchFrac`, `SetFeasible`, `FracFeasible`, `CoupledFeasible` (`L134–L162`) | 3-class bounded $`(\rho, \gamma)`$-evaluator mismatch hierarchy (`A2 Def. 4.13`; `MismatchFrac` bounds expected exceptional mass $`\mathbb{E}_P[w] \le \rho`$ and applies the fractional envelope to averaged loss at each input) |
| $`\Psi_\gamma, \kappa, \kappa^\star, \rho_{\mathrm{eff}}, \mathrm{diam}_{\mathrm{sel}}`$ | `clampedPotential`, `kappa`, `kappaStar`, `rhoEff`, `kappaStarSel`, `diamSel` (`L175–L180`) | Clamped verifier potential $`\max(\gamma, \min(1-\gamma, v))`$, $`\kappa^\star = \rho + (1 - 2\rho)\gamma`$, effective mismatch, and selective diameter |
| $`\mathcal{T}_m, \Pi_{\mathrm{clamp}}^{\mathrm{BB}}, m, q, M`$ | `TreeProver`, `treeDescentRejectProb`, `BBInteractiveProto`, `IsStrictSelectiveIPP`, `IsClosedSelectiveIPP`, `selectiveClampedBBProto`, `clampedSampleCount`, `clampedQueryCount`, `selectiveRawSampleCount` (`L185–L388`) | Length-proportional balanced binary interval tree, finite-round black-box selective IPP predicates, and explicit clamped protocol |
| $`B_{\mathrm{bin}}, B_{\mathrm{cont}}, B_{\mathrm{naive}}, S(q)`$ | `robustBudgetCont`, `robustBudgetNaive`, `robustBudgetBin`, `answerAllContThresh`, `answerAllBinThresh`, `lorenzDualAt`, `lorenzTailVal` (`L395–L410`) | Score-free robust budget boundaries, no-`(_)_+` answer-all thresholds, and single-scalar Lorenz–CVaR dual |
| $`Ax \le b, y^\top A = 0, \mathrm{WR}_{\mathrm{frac}}`$ | `LinearSysFeasible`, `FarkasRefuted`, `KBinRobustAlphaValid`, `KBinRobustLPFeasible`, `worstExcessMass`, `worstSelectiveRiskFrac`, `twoBinProbFun`, `gate2` (`L416–L468`) | Algebraic Farkas duality, $`K`$-bin robust certification LP, worst-case fractional selective risk, and 2-bin positive-mismatch reversal law |
| $`t(U), \mathbb{F}_2^d, \chi_S, \hat{f}_S, T_3, E_4`$ | `indLoss`, `sampleSupport`, `unseenTailMass`, `F2Vec`, `f2Dot`, `walshChar`, `f2FourierCoeff`, `blrTripleDensity`, `additiveEnergy4`, `validPairs`, `subspaceComplement`, `affineHyperplane1`, `IsF2Subspace` (`L475–L509`) | Passive unseen tail mass, $`\mathbb{F}_2^d`$ Walsh–Fourier engine, 2-query BLR triple density $`T_3(A)`$, 4-tuple additive energy $`E_4(A)`$, and affine hyperplanes/cosets |

---

## 3. Three-Column Boundary Sheet (Canonical Anchors & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Source Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| **Main Thm 1(a)** (Clamped potential $`\Psi_\gamma`$ & balanced binary-tree martingale; sharpens `A2 Lem. 4.14`, `Lem. A.1`) | `MainTheorem1Spec` cl. 1–4 (`Statement.lean:521–536`; `ClampedDescent.lean:49,56,96,136,349,464`) | $`\forall \gamma \in [0, 1/2)`$: $`\lvert p - v \rvert \le \gamma \implies \lvert p - \Psi_\gamma(v)\rvert \le \gamma`$, $`\mathbb{E}_P[\lvert f_P - \Psi_\gamma(f_V)\rvert] \le \kappa^\star(\rho, \gamma)`$; $`\forall m \ge 1`$, arbitrary adaptive `TreeProver`: $`\mathbb{E}[Z] \ge (\lvert W/m - \overline{\Psi_\gamma(v)}\rvert - \gamma)_+ / (1 - 2\gamma)`$; honest prover equals exact fraction $`\lvert \{j : \lvert p_j - v_j\rvert > \gamma\}\rvert / m`$ |
| **Main Thm 1(b-i)–(b-ii)** (Regime 1 $`\beta = 0`$ closing `A2 App. B.1` $`2\kappa^\star < g \le 2\kappa`$ in finite exact-real model & Regime 2 $`0 < \beta < 1 - 2\rho`$) | `MainTheorem1Spec` cl. 5–6 (`Statement.lean:538–566`; `IPPPhaseTransition.lean:1557,1630`) | $`\forall \sigma \in [0, 1]`$, $`\delta \in (0, 1/3)`$, $`\gamma < 1/2`$, $`g > 2\kappa^\star_{\mathrm{sel}}`$: adapting A2 Fig. 6 in the finite exact-real-message model (sample upper bound $`m = O(\ln(1/\delta)/(\eta^\star)^2)`$, round count $`1 + q\lceil\log_2 m_{\mathrm{eff}}\rceil`$, `vMsg` $`f_V`$-independence, $`q`$-leaf `vAccept` locality; verifier runtime & message bit-length not formalized), Regime 1 ($`\beta = 0, \rho < 1/2`$) attains error $`\le \delta/3`$ and Regime 2 ($`0 < \beta < 1 - 2\rho`$) attains error $`\le 7\delta/12`$ via first-$`m_{\mathrm{eff}}`$ truncation |
| **Main Thm 1(b-iii)–(b-iv)** (Regime 3 strict vs. closed impossibility & finite-Pinsker sample LB; extends `A2 Thms. B.2–B.3`) | `MainTheorem1Spec` cl. 7–9 (`Statement.lean:568–587`; `IPPPhaseTransition.lean:1926,1946,2020`) | Strict: $`g < \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f < 1 \implies \neg\mathrm{IsStrictSelectiveIPP}`$ on `Fin 4` (strict case at positive interior $`g = \mathrm{diam}_{\mathrm{sel}}`$ left undecided; $`\varepsilon_f = 1`$ strict endpoint vacuous); Closed: $`g \le \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f \le 1 \implies \neg\mathrm{IsClosedSelectiveIPP}`$ (covers total blackout $`\beta \ge 1 - 2\rho`$ or $`\gamma \ge 1/2`$); Pinsker LB on `Fin 5` under interior conditions $`2\eta^\star_{\mathrm{sel}} \le (1-2\alpha_0)L`$, $`\varepsilon_c + 2\eta^\star_{\mathrm{sel}} \le (1-\alpha_0)L`$: $`s \ge \frac{\alpha_0(1-\alpha_0)(1-\beta-2\rho)(1-2\gamma)^2(1-2\delta)^2}{2(1-\beta)^2(\eta^\star_{\mathrm{sel}})^2}`$ (confidence factor $`(1-2\delta)^2`$; matches inverse-square gap scaling at fixed confidence) |
| **Main Thm 2(a)** (Score-free binary-vs-continuous boundaries & answer-all split; extends `A3 Prop. 1`, `Cor. 2`) | `MainTheorem2Spec` cl. 1 (`Statement.lean:595–628`; `RobustBoundaries.lean:643,685,731,909,1023,1038,1074,1215`) | Across all 3 classes $`\mathcal{M}^{\mathrm{set}}, \mathcal{M}^{\mathrm{frac}}, \mathcal{M}^{\mathrm{coupled}}`$: continuous feasible $`\iff \mu_V \le B_{\mathrm{cont}}`$ ($`B_{\mathrm{naive}} - B_{\mathrm{cont}} = \beta\gamma`$ whenever $`\beta > 0, \gamma > 0, \beta + \rho < 1, B_{\mathrm{cont}} < 1`$); binary ($`\gamma < 1`$) feasible $`\iff \mu_V \le B_{\mathrm{bin}}`$ (strictly $`B_{\mathrm{bin}} < B_{\mathrm{cont}}`$ whenever $`0 < \gamma < 1, B_{\mathrm{bin}} < 1`$; budgets saturate at `1` otherwise); answer-all exact `IFF` with NO `(_)_+`: $`\mu_V \le \alpha - \kappa`$ (cont) vs. $`\mu_V \le (\alpha - \kappa)/(1-\gamma)`$ (bin) |
| **Main Thm 2(b)** (3-class hierarchy, Lorenz–CVaR single-scalar Farkas `IFF` & ratio monotonicity; extends `A3 App. A.5.1`) | `MainTheorem2Spec` cl. 2–3 (`Statement.lean:630–639`; `RobustBoundaries.lean:38,76,220,603`) | $`\mathcal{M}^{\mathrm{set}} \subseteq \mathcal{M}^{\mathrm{frac}} \subseteq \mathcal{M}^{\mathrm{coupled}}`$; $`\neg\mathrm{CoupledFeasible} \iff \exists t \ge 0,\; (1-\beta-\rho)_+ t - \mathbb{E}_P[(t - u_-(f_V))_+] > \alpha(1-\beta)`$; $`c \mapsto S((c-\rho)_+)/c`$ nondecreasing on $`(0, 1]`$ |
| **Main Thm 2(c)** (Algebraic Fourier–Motzkin Strong Farkas, $`K`$-bin LP `IFF`, positive-scaling homogeneity & 2-bin positive-mismatch limit on `A3 Prop. 5(c)`) | `MainTheorem2Spec` cl. 4–7 (`Statement.lean:641–672`; `KBinFarkasLP.lean:311,525,620,681,779`) | $`\neg\mathrm{LinearSysFeasible}(A, b) \iff \mathrm{FarkasRefuted}(A, b)`$ (`0` topology); `KBinRobustAlphaValid ↔ KBinRobustLPFeasible ↔ (IsValidGate ∧ worstSelectiveRiskFrac ≤ α)`; algebraic 0-homogeneity $`\mathrm{WR}_{\mathrm{frac}}(t\phi) = \mathrm{WR}_{\mathrm{frac}}(\phi)`$ for all $`t > 0`$ (randomized-gate dilution interpretation when $`t\phi \in [0, 1]`$) & surcharge $`\le (M_\infty/c)\rho(1-\gamma)`$; $`\forall 0 < p < v_2 < 1,\; \frac{v_2 - p}{2v_2} < \rho \le \frac{1-p}{2}`$: under strictly positive $`\rho > 0`$ and $`\mathcal{M}^{\mathrm{frac}}`$, $`R(\phi^\star) < R(0,1) < R(1,0)`$ and $`R(\phi^\star) < R(1,1)`$ over all feasible deterministic **bin-constant** gates |
| **Main Thm 3(a)** (Passive selective amenability tightening & exact unseen-tail sensitivity; extends `A1 Thm. 9`) | `MainTheorem3Spec` cl. 1–2 (`Statement.lean:679–693`; `PassiveAmenability.lean:90,203,308`) | $`\mathbb{E}_{S_k}[\min(1, t(\mathrm{supp}(S_k))/(1-\beta))] \le 2\mathbf{e}(k)`$; $`\mathbf{e}(k) < 1/2 \implies \exists U, \lvert U\rvert \le k \wedge t(U) \le 2(1-\beta)\mathbf{e}(k)`$; exact unseen-tail sensitivity $`\lvert R(f,\phi) - R(f',\phi)\rvert \le \min(1, t(U)/(1-\beta))`$ (linear $`\frac{1}{1-\beta}`$ amplification for $`t(U) \le 1 - \beta`$, saturating at `1` above) |
| **Main Thm 3(b)** (2-query BLR on $`\mathbb{F}_2^d`$, $`T_3(A)`$ sharpness & selective tolerance; extends `A1 Thm. 11`, `Cor. 1`) | `MainTheorem3Spec` cl. 3–4 (`Statement.lean:695–709`; `SelfCorrectionPhase.lean:54,84,111,230`) | $`\forall d \ge 1, A \subseteq \mathbb{F}_2^d`$: valid-pair density $`\ge (1-2\beta)_+`$, $`T_3(A) \ge (1-\beta)(1-2\beta)_+`$, exact equality $`T_3(\mathbb{F}_2^d \setminus V_m) = (1-2^{-m})(1-2^{1-m})`$ ($`1 \le m \le d`$), conditional BLR error $`\le \frac{2(1-\beta)\varepsilon_{\mathrm{sel}}}{1-2\beta}`$ ($`\beta < 1/2`$) |
| **Main Thm 3(c)** ($`H_1`$ even-query blackout, global $`E_4(A)`$ vs. pointwise affine-coset 3-query recovery, offset $`H_1`$ & codim-$`\ge 2`$ blindness) | `MainTheorem3Spec` cl. 5–9 (`Statement.lean:711–739`; `SelfCorrectionPhase.lean:311,327,365,440,555`) | $`\forall d, k \ge 1`$: zero valid $`2k`$-tuples on $`H_1`$; $`\forall A \ne \emptyset`$: global $`E_4(A) \ge (1-\beta)^4 + \frac{(1-\beta)^2\beta^2}{2^d - 1}`$; separately, on any affine coset $`A = x_0 + W`$, pointwise 3-query error $`\le 3\varepsilon_{\mathrm{sel}}`$; codim-1 offset hyperplane $`H_1`$ extrapolation/distinguishability (linear codim-1 hyperplanes already exhibit label blindness) and universal label blindness for all affine cosets of codimension $`\ge 2`$ |
| **Main Thm 4 (`NV1`–`NV5`)** (Constructive extremal realizability & non-vacuity kernel witnesses) | `MainTheorem4Spec` (`Statement.lean:743–815`; `Witnesses.lean:42,91,210,304,465,568`) | `NV1` ($`7/10 < 3/4 < 4/5`$, Regime 1 IPP, Pinsker $`405/128 \le s`$), `NV2` (`Fin 4` blackout + Regime 2 IPP), `NV3` ($`2/5 < 13/25 < 14/25`$, $`29/55 < 23/40 < 27/40 < 4/5`$, Farkas `3/220` & `3/620`), `NV4` ($`3/8`$, BLR `1/2 = 1/2`, $`T_3(H_1) = 0, E_4(H_1) = 1/8`$, `{3,7}` blindness), `NV5` (`Fin 4` 2× amplification) |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `SelectiveEval/Master.lean` (`mainTheorem4Spec`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (executed in CI, zero `IO.`).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Negative traps formally refuted (`scripts/specification_checks.lean` §1):** Regime 3 total selective blackout on `Fin 4` at $`(\beta = 3/5, \rho = 1/5, \gamma = 0)`$ (`invalid_regime3_blackout_fin4`), exact `K = 2` Farkas infeasibility refuting $`\alpha = 1/2`$ (`invalid_twoBin_alpha_half`, margin $`3/220`$) and $`\alpha = 3/5`$ (`invalid_twoBin_alpha_threefifths`, margin $`3/620`$), universal even-query ($`2k`$-query) total blackout on $`H_1`$ (`invalid_even_query_blackout_H1`), and codimension-2 affine coset blindness on $`\{3, 7\} \subset \mathbb{F}_2^3`$ (`invalid_codim2_blindness_witness`).
- **Positive & worked-example checks (`scripts/specification_checks.lean` §2):** `NV1` open-range $`2\kappa^\star = 7/10 < 3/4 < 4/5 = 2\kappa`$ + Pinsker $`405/128 \le s`$ (`positive_nv1_open_range_and_pinsker`), `NV2` selective interior $`11/20 < 3/5`$ & blackout diameter `1` (`positive_nv2_selective_interior_and_blackout`), `NV3` binary-vs-continuous split $`2/5 < 13/25 < 14/25`$ + 2-bin reversal $`29/55 < 23/40 < 27/40 < 4/5`$ (`positive_nv3_split_and_2bin_reversal`), `NV4` $`T_3(\mathbb{F}_2^2 \setminus \{00\}) = 3/8`$, $`T_3(H_1) = 0`$, $`E_4(H_1) = 1/8`$ (`positive_nv4_blr_equality_and_h1_energy`), and `NV5` `Fin 4` 2× passive amplification (`positive_nv5_passive_2x_amplification`).

### 4.2 Dual-Definition & Derived Equivalences
- Length-proportional recursive tree descent expectation equals exact uniform leaf-path average over `Fin m`: `treeDescentLeafReject_avg_root` (`ClampedDescent.lean:786`).
- Coupled-oracle infeasibility equals existence of a single scalar Lorenz–CVaR witness $`t \ge 0`$: `not_coupledFeasible_iff_lorenzDual` (`RobustBoundaries.lean:603`).
- Algebraic Fourier–Motzkin Strong Farkas Lemma (`0` topology): `farkas_strong_iff` (`KBinFarkasLP.lean:311`).
- Three-way $`K`$-bin equivalence (`KBinRobustAlphaValid ↔ KBinRobustLPFeasible ↔ (IsValidGate ∧ worstSelectiveRiskFrac ≤ α)`): `kBinRobustAlphaValid_iff_lpFeasible` & `kBinRobustAlphaValid_iff_worstSelectiveRiskFrac` (`KBinFarkasLP.lean:525,620`).
- Exact Fourier-to-cardinality identities on $`\mathbb{F}_2^d`$: `blrTripleDensity_eq_card` & `additiveEnergy4_eq_card` (`F2FourierCore.lean:428,472`).

### 4.3 Primary-Source Baseline Reproductions (`A1`, `A2`, `A3`)
- **Talwar `A1 Thm. 9` (at $`\beta = 0`$):** `MainTheorem3Spec` cl. 1 recovers $`\Pr_D[x \notin U] \le 2\mathbf{e}(k)`$ verbatim when $`\beta = 0`$.
- **Couteau–Melissaris–Paris `A2 Thm. B.3` (at $`\beta = 0`$):** `MainTheorem1Spec` cl. 9 recovers the $`\Omega((1-2\delta)^2/(\eta^\star)^2)`$ sample lower bound at fixed confidence under its interior conditions when $`\beta = 0`$, and `MainTheorem1Spec` cl. 5 closes `A2 App. B.1`'s gap range $`2\kappa^\star < g \le 2\kappa`$ within our finite exact-real-message black-box model (bounding sample count, round count, and $`q`$-leaf score-query locality).
- **Kotte `A3 Prop. 1 / Cor. 2 / App. A.5.1` (at $`\rho = \gamma = 0`$):** `MainTheorem2Spec` recovers $`B_{\mathrm{bin}} = B_{\mathrm{cont}} = \alpha(1-\beta) + \beta`$ and the exact lower-tail characterization when $`\rho = \gamma = 0`$.
- **Classical BLR linearity threshold (at $`\beta = 0`$):** `MainTheorem3Spec` cl. 3 recovers $`\frac{1 - 2\beta}{4(1 - \beta)} = 1/4`$ at $`\beta = 0`$.

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `β < 1 - 2 * ρ` in `MainTheorem1Spec` cl. 6 (Regime 2) | At $`\beta = 3/5, \rho = 1/5, \gamma = 0`$, `NV2` exhibits two valid $`(\rho, 0)`$-mismatched evaluators on `Fin 4` with identical $`f_V`$ and selective risks `0` vs. `1` (total blackout, `diamSel = 1`) |
| Drop `γ < 1 / 2` in `MainTheorem1Spec` cl. 1–6 | At $`\gamma = 1/2`$, `clampedPotential (1/2) v = 1/2` is constant, $`1 - 2\gamma = 0`$ vanishes in the martingale denominator, and `diamSel = 1` (total blackout) |
| Drop `εf < 1` in `MainTheorem1Spec` cl. 7 (strict soundness) | When $`\varepsilon_f = 1`$, $`\lvert \mu_P - \sigma\rvert > 1`$ is vacuously impossible for $`\mu_P, \sigma \in [0, 1]`$, so the trivial accept-always protocol satisfies strict soundness; closed soundness (`cl. 8`) removes this restriction |
| Drop `γ < 1` in `MainTheorem2Spec` binary clauses | At $`\gamma = 1`$, $`1 - \gamma = 0`$ divides by zero in $`B_{\mathrm{bin}}`$ and `answerAllBinThresh`, while every $`f_P \in [0, 1]`$ lies within $`\gamma = 1`$ of any $`f_V`$ |
| Drop `β < 1 / 2` in `MainTheorem3Spec` cl. 3 (2-query BLR) | At $`\beta = 1/2`$ on $`H_1 = \{x : x_0 = 1\}`$, `validPairs H_1 x` is empty for every $`x \in H_1`$ and $`T_3(H_1) = 0`$ (total even-query blackout) |
| Drop `4 * W.card ≤ 2 ^ d` (codim $`\ge 2`$) in `MainTheorem3Spec` cl. 9 | On the codim-1 **offset** affine hyperplane $`H_1 = \{x : x_0 = 1\}`$, $`\chi_a|_{H_1} = \chi_{a'}|_{H_1} \implies a' = a`$ because $`H_1`$ spans $`\mathbb{F}_2^d`$, so universal label blindness across *all* codim-1 affine cosets fails (whereas linear codim-1 hyperplanes such as $`H_0 = \{x : x_0 = 0\}`$ already exhibit label blindness via $`e_0`$); universal blindness for every affine coset $`A = x_0 + W`$ holds at codimension $`\ge 2`$ |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Finite discrete domains & zero-based indexing:** All probability distributions are modeled on `[Fintype X]` via `FinitePMF X` (with simplex validity isolated in `FinitePMF.Valid`) and `0`-indexed `Fin` types, avoiding measure-theoretic overhead while preserving full exactness over all finite distributions.
2. **Selective-risk denominator positivity:** Whenever `IsValidGate P β φ` holds with $`\beta < 1`$, `coverage P φ ≥ 1 - β > 0` guarantees that `selectiveRisk` and `emittedProb` never encounter `0/0`.
3. **Computable vs. noncomputable split:** `35` real/division/`log`/`sup'`/`inf'` definitions in `SelectiveEval/Statement.lean` are `noncomputable def`, whereas `54` exported computable definitions (`43` Tier 1a real/`Finset`/spec defs under standard three axioms, `11` Tier 1b strictly choice-free discrete defs inside `[propext, Quot.sound]`) are audited `!isNoncomputable && !isUnsafe` in `scripts/check_axioms.lean`.
4. **Lean 4.36 `module` headers & linter note:** All `14` `.lean` files (`SelectiveEval.lean`, 11 modules in `SelectiveEval/`, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`) carry Lean 4.36 `module` headers (`Statement.lean` uses `@[expose] public section` inline to remain at `819` lines / `48,945` bytes). Building `SelectiveEval` emits two harmless Lean 4.36 unused-tactic `<;>` linter hints (`SelectiveEval/Witnesses.lean:127,227`), with `0` errors, `0` `sorry`, and `0` custom axioms.

---

## 5. Manuscript-to-Lean Deviations

Every mathematical theorem in `paper/Main.tex` is proved verbatim in Lean 4.36.0 (`SelectiveEval/Master.lean`) with **zero** unproven hypotheses, **zero** `sorry`s, and **zero** custom axioms. The following four transparent scope and representation conventions bridge prose and Lean syntax:

1. **Protocol adaptation, exact-real finite model, and strict-vs-closed boundaries (Main Theorem 1):** In `Main.tex` Section 3 and `SelectiveEval/Statement.lean` (`selectiveClampedBBProto`), Protocol $`\Pi_{\mathrm{clamp}}^{\mathrm{BB}}`$ substantively adapts Couteau–Melissaris–Paris's (`arXiv:2609.32007v2`, Fig. 6) balanced binary-tree verifier skeleton (`relationship: "adapts"` in `formalization.yaml`) while introducing the clamped potential $`\Psi_\gamma(v) = \max(\gamma, \min(1-\gamma, v))`$ analysis and first-$`m_{\mathrm{eff}}`$ selective truncation. The theorem establishes correctness, sample upper bound $`O(\ln(1/\delta)/(\eta^\star_{\mathrm{sel}})^2)`$, round count $`1 + q\lceil\log_2 m_{\mathrm{eff}}\rceil`$, and $`q`$-leaf verifier-score query locality in a finite exact-real-message model; verifier running time, message bit-precision costs, and bit-level overhead relative to A2's Appendix B.1 criterion are not formalized. The finite-Pinsker lower bound has confidence factor $`(1-2\delta)^2`$ and matches the inverse-square gap scaling at fixed confidence under its interior hypotheses. Strict ($`g < \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f < 1`$) and closed ($`g \le \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f \le 1`$) soundness boundaries are stated separately: at a positive interior gap $`g = \mathrm{diam}_{\mathrm{sel}}`$, closed soundness is ruled out while strict soundness remains undecided, and at $`\varepsilon_f = 1`$ strict rejection is vacuous (an always-accept verifier satisfies it).
2. **Expected-mass `MismatchFrac`, positive-scaling identity, non-saturation conditions, and bin-constant 2-bin scope (Main Theorem 2):** `Main.tex` Section 4 and `SelectiveEval/Statement.lean` separate $`\mathcal{M}^{\mathrm{set}} \subseteq \mathcal{M}^{\mathrm{frac}} \subseteq \mathcal{M}^{\mathrm{coupled}}`$. Specifically, `MismatchFrac` constrains **expected** exceptional mass $`\mathbb{E}_P[w] \le \rho`$ and bounds the averaged loss at each input (strictly larger than the convex hull of subsets each individually satisfying $`P(B) \le \rho`$, e.g., on one atom of mass 1 with $`f_V = 0, \gamma = 0, \rho = 1/2`$; `SelectiveEval/Statement.lean` is preserved byte-immutable for archival v1.0.0 SHA-256 while `Challenge.lean` carries this clarified docstring). Strict budget inequalities hold under explicit non-saturation/interior conditions ($`0 < \gamma < 1, B_{\mathrm{bin}} < 1`$ for $`B_{\mathrm{bin}} < B_{\mathrm{cont}}`$; $`\beta, \gamma > 0, \beta + \rho < 1, B_{\mathrm{cont}} < 1`$ for $`B_{\mathrm{naive}} - B_{\mathrm{cont}} = \beta\gamma`$; saturating at `1` otherwise). Positive scaling $`\phi \mapsto t\phi`$ ($`\forall t > 0`$) is an algebraic homogeneity identity whose randomized-gate interpretation applies only when $`t\phi(x) \in [0, 1]`$. The 2-bin family (`twoBin_refutation`) demonstrates a limit on extending Kotte's zero-mismatch `Prop. 5(c)` thresholding to strictly positive $`\rho > 0`$ under $`\mathcal{M}^{\mathrm{frac}}`$, and establishes fractional dominance strictly over deterministic **bin-constant (whole-bin)** gates (not arbitrary pointwise subsets breaking bins, e.g., in `NV3` accepting the zero-loss atom in bin 0 plus bin 1 yields coverage `17/20` and worst-case risk `1/2 < 29/55`).
3. **Global additive energy vs. pointwise affine-coset recovery, offset $`H_1`$ codim-1 scope, and unseen-tail saturation (Main Theorem 3):** `Main.tex` Section 5 and `SelectiveEval/Statement.lean` distinguish (i) the universal **global** 4th-moment additive-energy lower bound $`E_4(A) \ge (1-\beta)^4 + \frac{(1-\beta)^2\beta^2}{2^d - 1}`$ valid for every nonempty subset $`A \subseteq \mathbb{F}_2^d`$ from (ii) **pointwise** 3-query recovery ($`\le 3\varepsilon_{\mathrm{sel}}`$) proved on every affine coset $`A = x_0 + W`$ (preserving non-coset worst-case 3-query recovery as Open Boundary #3). Codimension-1 non-blindness is specifically proved for the **offset** affine hyperplane $`H_1`$ (whereas linear codim-1 hyperplanes already have label blindness), paired with universal blindness across all affine cosets of codimension $`\ge 2`$. Passive unseen-tail risk is exact $`\min(1, t(U)/(1-\beta))`$, giving linear $`1/(1-\beta)`$ amplification only up to $`t(U) \le 1 - \beta`$ and saturating at `1` above.
4. **Finite discrete `FinitePMF` model, archival `Main.pdf` preservation, exploratory solver disclosure, and preserved open boundaries:** All theorems are formalized over arbitrary finite discrete distributions `FinitePMF X` (`[Fintype X]`). On the `palomar` branch, `paper/Main.pdf` is preserved unmodified as the archival Zenodo `v1.0.0` PDF (`doi:10.5281/zenodo.25205776`) while prose scope and provenance precisions are recorded in `paper/Main.tex`, `README.md`, `REVIEW_GUIDE.md`, `formalization.yaml`, and `Challenge.lean`. During preliminary hypothesis discovery (not shipped as proof evidence), exploratory exact rational LP/Farkas scripts were used solely for candidate-parameter search prior to exact verification. All four open boundaries—(1) matching verifier query lower bounds in the $`\gamma > 0`$ interior (`A2 Cor. B.6(4)`) and bit-precision/runtime costs, (2) adaptive/online mismatch and hidden abstention gates, (3) non-coset worst-case 3-query and higher-degree/real self-correctors (`A1 Sec. 8`), and (4) finite-sample statistical calibration of the $`K`$-bin robust LP under shift—remain explicitly open and unproved.

---

## 6. Complete 11-Module & Barrel SHA-256 Manifest

| # | File | Lines | Bytes | Src Thms | SHA-256 (first 16 hex; full for `Statement.lean` above) |
| :-: | :--- | --: | --: | --: | :--- |
| — | `SelectiveEval.lean` *(thin barrel)* | 24 | 962 | 0 | `59f5ae5bc467c1aa` |
| 0 | `SelectiveEval/Statement.lean` | 819 | 48,945 | 0 | `011a4eeff1a1c0468db7030eaf3bd9b3321ed98e0363e98a651caf2f3a2d7224` |
| 1 | `SelectiveEval/ClampedDescent.lean` | 810 | 39,781 | 28 | `6d1f5baee465d5ce` |
| 2 | `SelectiveEval/FiniteConcentration.lean` | 1,300 | 69,746 | 27 | `d982ed6d2b88b700` |
| 3 | `SelectiveEval/IPPPhaseTransition.lean` | 2,246 | 124,998 | 35 | `43d6a443f87f962f` |
| 4 | `SelectiveEval/RobustBoundaries.lean` | 1,411 | 65,876 | 20 | `d68810c75eaaf881` |
| 5 | `SelectiveEval/KBinFarkasLP.lean` | 1,071 | 53,871 | 14 | `eb6e398a8cdb4a04` |
| 6 | `SelectiveEval/PassiveAmenability.lean` | 395 | 20,162 | 9 | `a90cf08ff298df4e` |
| 7 | `SelectiveEval/F2FourierCore.lean` | 518 | 23,382 | 41 | `7eb8bc6355076519` |
| 8 | `SelectiveEval/SelfCorrectionPhase.lean` | 671 | 32,392 | 15 | `8b94eab7b2fd0db8` |
| 9 | `SelectiveEval/Witnesses.lean` | 608 | 30,832 | 13 | `550d91859fb8ba7c` |
| 10 | `SelectiveEval/Master.lean` | 115 | 6,584 | 6 | `23c17f6ba35a0cca` |
| **Total** | **11 declaration modules + thin barrel** | **9,988** | **517,531** | **208** | *(213 non-internal kernel theorems / 346 non-internal / 833 total decls)* |
