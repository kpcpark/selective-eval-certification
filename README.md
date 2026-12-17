# Certifiable Black-Box Selective Evaluation: Closing the Evaluator-Mismatch Interactive Gap, Robust Feasibility Polytopes, and Even–Odd Self-Correction Phase Transitions

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (819 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(819%20lines)-blueviolet)](SelectiveEval/Statement.lean)
[![Verify CI](https://github.com/kpcpark/selective-eval-certification/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/selective-eval-certification/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25205775.svg)](https://doi.org/10.5281/zenodo.25205775)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`9,964` lines across `11` strictly acyclic Lean 4.36 `module`-header declaration modules plus `24`-line zero-declaration thin root barrel `SelectiveEval.lean` = `9,988` total lines in independent namespace `SelectiveEval`; `208` source theorems / `213` non-internal kernel theorems / `833` total kernel declarations; `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `SelectiveEval.Statement`, Tier 1a/1b computability audit on `54` definitions [`11` strictly choice-free inside `[propext, Quot.sound]`, `43` under standard three axioms], Tier 2 audit on `80` principal theorems across all `10` proof modules strictly inside `[propext, Classical.choice, Quot.sound]`, Tier 3 extended source guard across all `13` non-exempt `.lean` files, machine-checked `scripts/specification_checks.lean` with zero `IO.`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`SelectiveEval/Statement.lean`](SelectiveEval/Statement.lean) (`819` lines, `48,945` bytes, `8` Mathlib-only public imports; mapped 1:1 to canonical anchors and the manuscript in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **100% pure Python 3.10+ standard-library Zero-Float** exact verification suite (`verify/verify_selective_eval.py` & `verify/test_verify.py`, `max_abs_error = 0`), a self-contained full-proof standalone original manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml` v0.4).

> **Certifiable Black-Box Selective Evaluation: Closing the Evaluator-Mismatch Interactive Gap, Robust Feasibility Polytopes, and Even–Odd Self-Correction Phase Transitions**
> Yoon-Jong Lee (2026) — Source-based study adapting Couteau, Melissaris, and Paris's ([`arXiv:2609.32007v2`](https://arxiv.org/abs/2609.32007), Fig. 6) balanced binary-tree verifier skeleton with new clamped analysis (closing the explicit Appendix B.1 gap range $`2\kappa^\star < g \le 2\kappa`$ within our finite exact-real-message black-box model) and unifying/extending Kunal Talwar (NeurIPS 2026, [`arXiv:2611.10996v1`](https://arxiv.org/abs/2611.10996)) and Varun Kotte ([`arXiv:2606.29054v3`](https://arxiv.org/abs/2606.29054)) via three free parameters $`(\beta, \rho, \gamma)`$.
> *Branch & Archival Note (`palomar`):* [`paper/Main.pdf`](paper/Main.pdf) is preserved unmodified as the archival Zenodo `v1.0.0` PDF (`doi:10.5281/zenodo.25205776`), and [`SelectiveEval/Statement.lean`](SelectiveEval/Statement.lean) is preserved byte-immutable for its archival SHA-256; prose scope and provenance precisions are maintained in [`paper/Main.tex`](paper/Main.tex), `README.md`, [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md), [`formalization.yaml`](formalization.yaml), and [`Challenge.lean`](Challenge.lean).

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25205775`](https://doi.org/10.5281/zenodo.25205775)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25205776`](https://doi.org/10.5281/zenodo.25205776)
- **Repository:** [`kpcpark/selective-eval-certification`](https://github.com/kpcpark/selective-eval-certification)
- **Manuscript:** [`paper/Main.pdf`](paper/Main.pdf) ([`paper/Main.tex`](paper/Main.tex))
- **Proof-free specification & audit map:** [`SelectiveEval/Statement.lean`](SelectiveEval/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions faithfully capture selective abstention budgets $`\beta`$, bounded $`(\rho, \gamma)`$-evaluator mismatch, finite-round black-box interactive proofs of proximity, the three-class mismatch hierarchy $`\mathcal{M}^{\mathrm{set}} \subseteq \mathcal{M}^{\mathrm{frac}} \subseteq \mathcal{M}^{\mathrm{coupled}}`$, $`K`$-bin robust certification LPs, and contaminated selective evaluability on $`\mathbb{F}_2^d`$. Inspect the single proof-free file **[`SelectiveEval/Statement.lean`](SelectiveEval/Statement.lean)** (`819` lines, `48,945` bytes, SHA-256 `011a4eeff1a1c0468db7030eaf3bd9b3321ed98e0363e98a651caf2f3a2d7224`) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, mutation audit table, and Manuscript-to-Lean deviations):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `SelectiveEval/Statement.lean` carries a Lean 4.36 `module` header, declares `8` explicit `public import Mathlib.*` lines (`L3–L10`; `10` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`0` other `SelectiveEval.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`27` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `112` non-internal / `164` total kernel declarations.
2. **Conservative three-parameter model fidelity:** Three free parameters $`(\beta, \rho, \gamma)`$ unify and extend A1/A2/A3: abstention budget $`\beta \in [0, 1)`$ (coverage $`\ge 1 - \beta`$), exceptional disagreement mass $`\rho \in [0, 1]`$, and in-band tolerance $`\gamma \in [0, 1]`$. Setting $`\beta = 0`$ recovers A1 and A2 verbatim; setting $`\rho = \gamma = 0`$ recovers A3 and A1 verbatim.
3. **Fail-closed kernel, computability, metadata & extended Tier 3 source audit (`scripts/check_axioms.lean` & `.github/workflows/verify.yml`):**
   - **Compile-time specification locks:** definitional equality between `selectiveEvalMaster` (`SelectiveEval/Master.lean`) + all `4` headline specification theorems and the `: Prop` specs in `SelectiveEval/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `SelectiveEval.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`43` defs) & Tier 1b (`11` defs):** `54` exported computable definitions checked `!isNoncomputable && !isUnsafe`; `11` discrete definitions (`treeIntervalAt`, `treeBranchDir`, `emittedList`, `twoBinAssign`, `f2Vec3OfNat`, `adaptedPrefix`, `piSnocEquiv`, `treeNodeDepth`, `extendCoin`, `intervalFromBits`, `piConsEquiv`) are strictly free of `Classical.choice` (`[propext, Quot.sound]`), while `43` real/`Finset`/specification definitions use standard `[propext, Classical.choice, Quot.sound]`.
   - **Tier 2 (`80` theorems):** principal theorems spanning all `10` proof modules strictly inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 & Lean 4.36 `module` guard:** verifies Lean 4.36 `module` headers, line/byte caps, zero `unsafe`/`implemented_by`/`extern`/`csimp` and zero extended forbidden tokens (`partial`/`initialize`/`run_cmd`/`IO.`/`Lean.Elab`/`opaque`/`macro`/`syntax`) across all `13` non-exempt `.lean` files, pure-stdlib `formalization.yaml` v0.4 cross-check, machine-checked `scripts/specification_checks.lean` (zero `IO.`), and required sequential `lake env leanchecker -v` `.olean` replay across all `11` declaration modules.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **Main Theorem 1 (Clamped Potential $`\Psi_\gamma`$, `A2 App. B.1` Finite-Model Resolution & 3-Regime Selective IPP)** | **(1a)** Clamped verifier potential $`\Psi_\gamma(v) = \max(\gamma, \min(1 - \gamma, v))`$ ($`\gamma < 1/2`$) preserves the $`\gamma`$-bound on initially in-band discrepancies ($`\lvert p - v\rvert \le \gamma \implies \lvert p - \Psi_\gamma(v)\rvert \le \gamma`$), attains exact mean discrepancy $`\kappa^\star = \rho + (1 - 2\rho)\gamma`$, and sharpens the length-proportional balanced binary-tree descent martingale (`∀ m ≥ 1`) to denominator $`1 - 2\gamma`$; **(1b-i)–(1b-ii)** Adapting A2's Fig. 6 balanced-tree skeleton in the finite exact-real-message black-box model (establishing correctness, sample upper bound $`m = O(\ln(1/\delta)/(\eta^\star)^2)`$, round count $`1 + q\lceil\log_2 m_{\mathrm{eff}}\rceil`$, `vMsg` $`f_V`$-independence, and $`q`$-leaf score-query locality; verifier runtime and message bit-cost are not formalized), Protocol $`\Pi_{\mathrm{clamp}}^{\mathrm{BB}}`$ closes `A2 App. B.1`'s gap range $`2\kappa^\star < g \le 2\kappa`$ ($`\beta = 0`$, err $`\le \delta/3`$) and extends across $`0 < \beta < 1 - 2\rho`$ via first-$`m_{\mathrm{eff}}`$ truncation (err $`\le 7\delta/12`$), both uniform over $`\sigma \in [0, 1]`$; **(1b-iii)–(1b-iv)** Regime 3 selective-hiding impossibility on `Fin 4` separates **strict** soundness ($`g < \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f < 1`$; leaving interior $`g = \mathrm{diam}_{\mathrm{sel}}`$ undecided and noting vacuous strict endpoint $`\varepsilon_f = 1`$) from **closed** soundness ($`g \le \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f \le 1`$, covering total blackout at $`\beta \ge 1 - 2\rho`$ or $`\gamma \ge 1/2`$), paired with a finite-Pinsker sample lower bound on `Fin 5` carrying confidence factor $`(1 - 2\delta)^2`$ and matching the inverse-square gap scaling $`\Omega(1/((1-\beta)(\eta^\star_{\mathrm{sel}})^2))`$ at fixed confidence under explicit interior conditions | `mainTheorem1Spec` (`Master.lean` / `ClampedDescent.lean` / `FiniteConcentration.lean` / `IPPPhaseTransition.lean`) |
| **Main Theorem 2 (Binary–Continuous Split, 3-Class Lorenz–CVaR / $`K`$-Bin Farkas LP & Positive-Mismatch Limit on `A3 Prop. 5(c)`)** | **(2a)** Across all three mismatch classes $`\mathcal{M}^{\mathrm{set}} \subseteq \mathcal{M}^{\mathrm{frac}} \subseteq \mathcal{M}^{\mathrm{coupled}}`$ (where $`\mathcal{M}^{\mathrm{frac}}`$ bounds expected exceptional mass $`\mathbb{E}_P[w] \le \rho`$), exact score-free robust feasibility separates strictly as $`B_{\mathrm{bin}} < B_{\mathrm{cont}}`$ whenever $`0 < \gamma < 1`$ and $`B_{\mathrm{bin}} < 1`$, and $`B_{\mathrm{naive}} - B_{\mathrm{cont}} = \beta\gamma > 0`$ whenever $`\beta > 0, \gamma > 0, \beta + \rho < 1`$, and $`B_{\mathrm{cont}} < 1`$ (saturating at `1` otherwise, e.g., $`B_{\mathrm{bin}} = B_{\mathrm{cont}} = 1 < 3/2 = B_{\mathrm{naive}}`$ at $`\alpha = \beta = \rho = \gamma = 1/2`$), alongside exact no-`(_)_+` answer-all `IFF` thresholds ($`\mu_V \le \alpha - \kappa`$ vs. $`\mu_V \le (\alpha - \kappa)/(1-\gamma)`$); **(2b)** Exact single-scalar coupled-oracle Lorenz–CVaR Farkas `IFF` and ratio monotonicity of $`c \mapsto S((c-\rho)_+)/c`$; **(2c)** Pure algebraic Fourier–Motzkin Strong Farkas Lemma (`0` topology), three-way $`K`$-bin robust LP equivalence under $`\mathcal{M}^{\mathrm{frac}}`$, algebraic positive-scaling homogeneity $`\mathrm{WR}_{\mathrm{frac}}(t\phi) = \mathrm{WR}_{\mathrm{frac}}(\phi)`$ for all $`t > 0`$ (yielding randomized-gate dilution whenever $`t\phi(x) \in [0, 1]`$), and a universal $`\forall`$ 2-bin parametric family ($`0 < p < v_2 < 1`$, strictly positive $`\frac{v_2-p}{2v_2} < \rho \le \frac{1-p}{2}`$ under $`\mathcal{M}^{\mathrm{frac}}`$) showing that Kotte's zero-mismatch proxy-mean thresholding (`A3 Prop. 5(c)`) does not extend to positive mismatch, proving Robust Score-Order Reversal $`R(0,1) < R(1,0)`$ and Headroom-Equalized Fractional Dominance $`R(\phi^\star) < \min(R(1,0), R(0,1), R(1,1))`$ over all feasible **deterministic bin-constant (whole-bin)** gates | `mainTheorem2Spec` (`Master.lean` / `RobustBoundaries.lean` / `KBinFarkasLP.lean`) |
| **Main Theorem 3 (Contaminated Selective Evaluability & $`\mathbb{F}_2^d`$ Even–Odd Self-Correction Phase Transition)** | **(3a)** Passive selective amenability extends `A1 Thm. 9` with exact unseen-tail selective risk $`\min(1, t(U)/(1-\beta))`$ (linear $`\frac{1}{1-\beta}`$ amplification for $`t(U) \le 1 - \beta`$, saturating at `1` for $`t(U) > 1 - \beta`$; giving $`\Pr_D[x \notin U] \le 2(1-\beta)\mathbf{e}(k)`$ when $`\mathbf{e}(k) < 1/2`$); **(3b)** Self-contained $`\mathbb{F}_2^d`$ Walsh–Fourier analysis proves valid-pair density $`\ge (1-2\beta)_+`$, global BLR triple density $`T_3(A) \ge (1-\beta)(1-2\beta)_+`$ (exact equality $`T_3(\mathbb{F}_2^d \setminus V_m) = (1-2^{-m})(1-2^{1-m})`$ for every codimension $`m`$ subspace), and selective BLR tolerance $`\varepsilon_{\mathrm{sel}} < \frac{1-2\beta}{4(1-\beta)}`$ for $`\beta < 1/2`$; **(3c)** At $`\beta = 1/2`$, the offset affine hyperplane $`H_1`$ suffers `0`-tuple blackout for every even query count $`2k`$, separating (i) the universal **global** 4th-moment additive-energy bound $`E_4(A) \ge (1-\beta)^4 + \frac{(1-\beta)^2\beta^2}{2^d-1} > 0`$ for every nonempty $`A \subseteq \mathbb{F}_2^d`$ from (ii) **pointwise** 3-query recovery ($`\le 3\varepsilon_{\mathrm{sel}}`$) proved on every affine coset $`A = x_0 + W`$, paired with the codim-1 offset hyperplane $`H_1`$ extrapolation/distinguishability calculation (noting linear codim-1 hyperplanes already exhibit label blindness) versus universal label blindness on all affine cosets of codimension $`\ge 2`$ | `mainTheorem3Spec` (`Master.lean` / `PassiveAmenability.lean` / `F2FourierCore.lean` / `SelfCorrectionPhase.lean`) |
| **Main Theorem 4 (`NV1`–`NV5` Non-Vacuity & Extremal Realizability Witnesses)** | Concrete kernel witnesses: `NV1` ($`7/10 < 3/4 < 4/5`$, Regime 1 IPP, Pinsker $`405/128 \le s`$), `NV2` (`Fin 4` `0`-vs-`1` blackout + Regime 2 IPP), `NV3` ($`2/5 < 13/25 < 14/25`$, $`29/55 < 23/40 < 27/40 < 4/5`$, exact `FarkasRefuted` margins `3/220` & `3/620`), `NV4` ($`T_3 = 3/8`$, exact BLR `1/2 = 1/2`, $`T_3(H_1) = 0, E_4(H_1) = 1/8`$, `{3,7}` blindness), and `NV5` (`Fin 4` 2× passive amplification) | `mainTheorem4Spec` (`Master.lean` / `Witnesses.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5 (`Manuscript-to-Lean Deviations`):

- **Protocol adaptation & exact-real finite model scope (Main Theorem 1):** Protocol $`\Pi_{\mathrm{clamp}}^{\mathrm{BB}}`$ substantively adapts Couteau–Melissaris–Paris's (`arXiv:2609.32007v2`, Fig. 6) balanced binary-tree structure while replacing the unclipped analysis and parameters via $`\Psi_\gamma`$ and first-$`m_{\mathrm{eff}}`$ truncation (`relationship: "adapts"` in `formalization.yaml`). The formal theorem establishes correctness, sample upper bound $`O(\ln(1/\delta)/(\eta^\star_{\mathrm{sel}})^2)`$, round count, and $`q`$-leaf score-query locality in an exact-real-message finite model; verifier running time, message bit-precision cost, and bit-level overhead relative to A2's Appendix B.1 criterion are not formalized. Strict ($`g < \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f < 1`$) and closed ($`g \le \mathrm{diam}_{\mathrm{sel}}, \varepsilon_f \le 1`$) impossibility boundaries are separated (strict soundness at positive interior $`g = \mathrm{diam}_{\mathrm{sel}}`$ is undecided, and $`\varepsilon_f = 1`$ makes strict rejection vacuous).
- **Mismatch-class assumptions, bin-constant dominance, scaling & affine-coset scope (Main Theorems 2–3):** `MismatchFrac` constrains **expected** exceptional mass $`\mathbb{E}_P[w] \le \rho`$ and bounds the averaged loss at each input (strictly larger than the convex hull of subsets individually satisfying $`P(B) \le \rho`$; `SelectiveEval/Statement.lean` is kept byte-immutable for its archival SHA-256 while `Challenge.lean` carries the clarified docstring). Positive scaling $`\phi \mapsto t\phi`$ ($`t > 0`$) is an algebraic homogeneity identity whose randomized-gate interpretation applies only when $`t\phi(x) \in [0, 1]`$. Main Theorem 2's 2-bin family (`twoBin_refutation`) demonstrates that Kotte's zero-mismatch `Prop. 5(c)` thresholding does not extend to strictly positive $`\rho > 0`$ under $`\mathcal{M}^{\mathrm{frac}}`$, with fractional dominance restricted to deterministic **bin-constant (whole-bin)** gates (arbitrary pointwise subsets breaking bins can achieve lower risk, e.g., $`1/2 < 29/55`$ in `NV3`). Main Theorem 3 distinguishes global $`E_4(A) > 0`$ additive energy (all nonempty $`A \subseteq \mathbb{F}_2^d`$) from pointwise 3-query recovery (all affine cosets $`A = x_0 + W`$), and qualifies codim-1 non-blindness to the offset hyperplane $`H_1`$ (linear codim-1 hyperplanes already have label blindness) versus universal blindness on all affine cosets of codimension $`\ge 2`$.
- **Archival PDF & compiler linter note:** `paper/Main.pdf` is retained unmodified as the archival Zenodo `v1.0.0` PDF while prose precisions live in `paper/Main.tex`, `README.md`, `REVIEW_GUIDE.md`, `formalization.yaml`, and `Challenge.lean`. Building `SelectiveEval` emits two harmless Lean 4.36 unused-tactic `<;>` linter hints (`SelectiveEval/Witnesses.lean:127,227`), with `0` errors, `0` `sorry`, and `0` custom axioms.

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_selective_eval.py`](verify/verify_selective_eval.py) (`verify/test_verify.py`, `7` pytest tests, `~1s`) uses **100% Python 3.10+ standard library only** under **strict Zero-Float exact arithmetic** (`fractions.Fraction` and arbitrary-precision integers, `0` float literals, `0` true-division `/` operators, `max_abs_error = "0"`; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), exploratory exact rational LP and Farkas scripts were used solely for heuristic candidate-parameter search prior to exact verification. Every check in `verify/verify_selective_eval.py` is 100% pure-stdlib Zero-Float exact arithmetic, and every theorem in the paper is proved in the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following four questions remain **open** and are not claimed:

1. **Tightening the verifier query lower bound in the $`\gamma > 0`$ interior (`A2 Cor. B.6(4)`) and bit-precision / runtime costs:** In our finite exact-real-message model, clamped analysis closes the gap threshold $`g > 2\kappa^\star`$ with sample upper bound $`O(\ln(1/\delta)/(\eta^\star)^2)`$ and a finite-Pinsker lower bound carrying confidence factor $`(1 - 2\delta)^2`$ that matches the inverse-square gap scaling $`(\eta^\star)^{-2}`$ at fixed confidence under explicit interior conditions (while cutting verifier score queries by $`(1 - 2\gamma)`$); verifier running time, message bit-precision costs, and matching verifier *query* lower bounds in $`\gamma / \eta^\star`$ remain open.
2. **Adaptive/online evaluator disagreement and hidden abstention gates:** Following `A2 §4.2`, evaluators $`(f_P, f_V)`$ are fixed non-adaptively before protocol execution and abstention $`\phi(x)`$ is publicly observable; online adversarial evaluators or hidden gates remain open.
3. **Beyond linear parity self-correctors and general non-coset 3-query recovery:** Main Theorem 3 establishes universal $`E_4(A) > 0`$ additive energy and exact pointwise 3-query affine coset recovery; worst-case non-coset 3-query recovery and higher-degree or real-valued self-correctors (`A1 Sec. 8`) remain open.
4. **Finite-sample statistical calibration of the $`K`$-bin robust LP:** Main Theorem 2 characterizes exact population/empirical LP feasibility and algebraic Farkas duality; combining $`K`$-bin robust LPs with finite-sample Hoeffding–Bentkus / Clopper–Pearson confidence envelopes under simultaneous distribution shift remains open.

---

## 5. Repository Layout

```text
selective-eval-certification/
├── SelectiveEval.lean                  # Thin 0-declaration root barrel (24L, module header)
├── SelectiveEval/
│   ├── Statement.lean                  # Module 0: Proof-free Mathlib-only spec (819L, 0 user thms)
│   ├── ClampedDescent.lean             # Module 1: Clamped potential Psi_gamma & balanced-tree martingale (810L)
│   ├── FiniteConcentration.lean        # Module 2: Finite Hoeffding, Bernstein, Chernoff, KL & Pinsker (1,300L)
│   ├── IPPPhaseTransition.lean         # Module 3: 3-regime selective IPP, blackout & Pinsker LB (2,246L)
│   ├── RobustBoundaries.lean           # Module 4: Binary/continuous split, 3-class hierarchy & Lorenz-CVaR (1,411L)
│   ├── KBinFarkasLP.lean               # Module 5: Fourier-Motzkin Strong Farkas, K-bin LP & 2-bin refutation (1,071L)
│   ├── PassiveAmenability.lean         # Module 6: 1/(1-beta) passive amenability & tail sensitivity (395L)
│   ├── F2FourierCore.lean              # Module 7: Self-contained F_2^d Walsh-Fourier, Parseval, T_3 & E_4 (518L)
│   ├── SelfCorrectionPhase.lean        # Module 8: BLR tolerance, H_1 even blackout, 3-query escape & blindness (671L)
│   ├── Witnesses.lean                  # Module 9: Constructive non-vacuity witnesses NV1-NV5 & Farkas certs (608L)
│   └── Master.lean                     # Module 10: All 4 headline specs & selectiveEvalMaster (115L)
├── scripts/
│   ├── check_axioms.lean               # Fail-closed Tier 0 / 1a / 1b / 2 / 3 extended audit (module header)
│   └── specification_checks.lean       # Machine-checked SpecSanity checks, zero IO. (module header)
├── verify/
│   ├── verify_selective_eval.py        # Pure-stdlib Zero-Float exact verifier (max_abs_error = 0)
│   ├── test_verify.py                  # 7 pytest verification checks (~1s)
│   └── requirements.txt                # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                        # Self-contained full-proof standalone manuscript
│   └── Main.pdf                        # Compiled manuscript (pdflatex 2-pass, 0 warnings)
├── .github/workflows/verify.yml        # Serial build, module/Tier-3/YAML guards, check_axioms, leanchecker, pytest
├── formalization.yaml                  # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                     # Notation, 3-col boundary sheet, SpecSanity, SHA-256 & Deviations
├── CITATION.cff                        # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                             # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, model minimalism and canonical-anchor fidelity, soundness constraints, line-by-line auditing of `SelectiveEval/Statement.lean` against the rendered PDFs of the canonical anchors (`arXiv:2611.10996v1`, `arXiv:2609.32007v2`, `arXiv:2606.29054v3`), prior-art attribution separating classical foundations, and explicit preservation of Lean-vs-prose and open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, compiler overrides, or meta/IO escape hatches.

---

## Contact

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
