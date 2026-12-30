# Lean 4 Validation Report — *Informational Effects in Conflict Escalation*

**Manuscript:** *Informational Effects in Conflict Escalation* (`current version/main.tex` and `current version/online.tex`, Constantine Sorokin & Eyal Winter; December 30, 2026 revision)

**Lean Package:** `current version/Lean/` (root module `Escalation`)

**Verification run (30 December 2026).** The semantic preflight and final adversarial review covered the harmonic-mean bound of Proposition OE.2 and its equal-means specialization in Corollary 1 in `main.tex` and `online.tex`. The previous review of 29 December covered Proposition 1, Theorems 2 and 3 and equations (OA.10)–(OA.11). The full build and axiom checks cover all 31 exported results and the non-vacuity witness.

**Scope Certified (31 Exported Specifications Covering Main Text, Appendices A–E, and Online Appendices OA, OB, OC, OD, OE):**
- **Section 2 (`main.tex`, `\ref{sec:model}`):** Assumption 1 (`\ref{ass:regularity}`, `0 ≤ θMin < θMax ≤ ∞` with finite mean; `0 < tMax ≤ ∞`), definitional bridges `symmetricPeaceIsLimitSpec` ($q_G[F] = \lim_{c\uparrow 1} q_c[F, F]$ across all perturbed equilibrium families of $(F, F)$) and `nontrivialComparisonIffNeSpec` ($\mu_0 \ne \mu_1 \iff \text{quantile difference on positive measure}$ for all Borel probability measures on $\mathbb R$), **Theorem 1** (`\ref{thm:info}`, aliases `\ref{mps}`, `\ref{welfare}`), Assumption 2 (`\ref{ass:shape}`) & **Theorem 2** (`\ref{thm:global-peace}`, full unequal wild-type probability $\liminf_{(c_1, c_2) \to (1, 1)} q_{c_1, c_2}[F_1, F_2] \ge q[F_0]$ plus common-$c$ and selected-equilibrium clauses), **Proposition 1** (`\ref{prop:symmetric-minimum}`, admissibility, unperturbed equilibrium optimality of $E_k$, local strict minimum at $k = 0$ without Assumption 2, and global strict minimum under Assumption 2), and Assumption 3 (`\ref{ass:onesided-regularity}`) & **Theorem 3** (`\ref{onesided}`, full unequal wild-type ratio $p_1 / p_2 \to r$ limits $q^{(r)}$ in both parts (i) and (ii), including all $r > 0$ when $\bar\theta = \infty$ in part (i) and all $r > 0$ in part (ii)).
- **Section 3 (`main.tex`, `\ref{sec:mechanisms}`):** **Proposition 2** (`\ref{prop:equilibrium}`, type-coordinate perturbed equilibrium characterization under the canonical lowest-type-zero convention, symmetric equilibrium class equivalence, and symmetric wild-type selection) and **Observation 1** (`\ref{indie}`).
- **Section 4 (`main.tex`, `\ref{sec:implications}`):** **Proposition 3** (`\ref{prop:asym-welfare}`), **Proposition 4** (`\ref{FOD}`, alias `\ref{fod-welfare}`, exported via `propHigherStakesLowerPeaceSpec`, named `[0, 1]` example `propHigherStakesExampleSpec`, combined `propHigherStakesSpec`, and existential corollary `propHigherStakesCanLowerWelfareSpec`), and **Corollary 1** (`\ref{cor:noinfo}`, equal-means `corAnyInfoBeatsNoneEqualMeansSpec`).
- **Appendix B (`main.tex`, `\ref{app:symmetric}`):** **Lemma 1** (`\ref{lem:integrated-quantile}`), the integrated-quantile comparison.
- **Online Appendix OA (`online.tex`, `\ref{app:oa}`):** **Lemma OA.2** (`\ref{wild-type-uniqueness}`, perturbed equilibrium), **Lemma OA.3** (`\ref{FOC}`, symmetric equilibrium), **Lemma OA.4** (`\ref{lem:tail-criterion}`, comparable tails), **Lemma OA.5** (`\ref{limit-matching}`, rank matching and wild-type limits), **Lemma OA.6** (`\ref{disaster-formula}`, disaster probability), **Proposition OA.7** (`\ref{prop:selection}`, selection), **Remark OA.8** (`\ref{rem:finite-c}`, rare wild types), and the **Unequal wild-type probabilities** section (`\eqref{two-rate-matching}` & `\eqref{rate-shift}`, `lemmaTwoRateWildTypeLimitsSpec`).
- **Online Appendices OC, OD and OE:** **Proposition OC.1** (`\ref{prop:sufficient}`), **Inequality `(OD.1)`** (`\eqref{mps-dcx}`, with $\Phi$ on $[0, \infty)$), **Proposition OD.1** (`\ref{cor:asym-exposure}`, with $\Phi$ on $[0, \infty)$), **Lemma OD.2** (`\ref{onesided-half}`), **Remark OD.3** (`\ref{rem:onesided-reverse}`, general `remOnesidedReverseSpec` and named `Uniform[2, 3]` witness `remOnesidedReverseExampleSpec`), **Proposition OE.1** (`\ref{maxminsp}`), and **Proposition OE.2** (`\ref{cor:noinfo-general}`).
- **Intentional Exclusions:** auxiliary proof-step Lemmas OA.1 (`\ref{lem:regularity}`), OB.1 (`\ref{lem:local-domination}`), and OB.2 (`\ref{lem:path-differentiability}`); the unnumbered mixed-strategy no-information benchmark (`main.tex` §4.3, `online.tex` OE); unnumbered prose claims (including the Section 3.2 welfare decomposition and war-of-attrition correspondence, the exposure identities after `(OD.1)`, the weaker baseline condition in OC, and the unnumbered extensions in OE); and all numerical tables and figures (Tables 1–3, Figure 1 in `main.tex` §3.2, Figure O1 in `online.tex` OF, and the Remark OD.3 decimals).

---

## 1. Verdict & Axiom Summary

- **Toolchain & Mathlib:** `leanprover/lean4:v4.33.1` + `mathlib4` `v4.33.1`
- **Build Status:** `lake build` (`lean_build`) succeeded across `3190/3190` targets (`0` errors, `0` warnings)
- **Proof Completeness:** `0` `sorry`s, `0` `admit`s, `0` `native_decide`s, `0` custom `axiom`s, `0` `opaque`/`unsafe`/`extern`/`implemented_by` shortcuts across all `56` project Lean files (`70,002` lines: `34` `Escalation` core/proof files totaling `65,016` lines + `22` vendored `MathEcon` files including `MathEcon.lean` totaling `4,986` lines)
- **Non-Vacuity Verified:**
  - `Escalation/Defs/Examples.lean` & `Escalation/Proofs/NonVacuity.lean`: public named witnesses `uniformZeroOne`, `quadraticZeroOne`, `uniformTwoThree`, `onesidedReverseDirection`, and `expOneTech`, with `assumptions_nonempty`.
  - `Escalation/Proofs/SufficientConditions.lean`: constructive existence witnesses (`∃ F₀ : RegularValueDist`) for all seven parametric families (`Beta`, `Uniform`, `Exponential`, `Gamma` for all $a > 0$, `Weibull`, `Lognormal`, and `Pareto` for $\alpha > 1$).
  - `Escalation/Proofs/AsymWelfare.lean`: constructive nontrivial mean-preserving-spread pair (`betaQuarterTwo` $\le_{\mathrm{cx}}$ `spreadDist`) satisfying Assumption 1(a) and Assumption 2.
  - `Escalation/Proofs/TwoRateWildTypes.lean` proves `twoRateWildTypeFilter_neBot` and, for every $r>0$, `ratioWildTypeFilter_neBot`. These checks rule out vacuous convergence and ensure uniqueness of limits when they exist. Theorem 2, Corollary 1 and Proposition OE.2 bound the unrestricted `Filter.liminf`. They require no convergence of the relative rates.
  - `Escalation/Proofs/LocalOnesided.lean` & `Escalation/Proofs/OnesidedReversal.lean`: verified `uniformTwoThree` + `onesidedReverseDirection` witness for Remark OD.3 (`remOnesidedReverseExampleSpec`) and constructive uniform-prior + polynomial $\mathrm{Beta}(2, 2)$-on-$[1/3, 2/3]$ Markov Blackwell-garbling family witnessing the existential reversal claim of Theorem 3(ii) for every $r > 0$.
- **Axiom Footprint (`#print axioms` in `Escalation.lean`):** `assumptions_nonempty` and all **31** certified theorems in `Escalation/ProofInterface.lean` depend exclusively on Lean's three standard classical axioms:
  `[propext, Classical.choice, Quot.sound]`.

---

## 2. Human-Audit Inspection Boundary & Reproduction

To verify what the Lean theorems state without reading the `~67,000` lines of proof scripts, a human reviewer need only inspect the theorem-interface layer and the underlying model definitions (`2,886` lines total across 11 files, including the 16-line umbrella `Escalation/Defs.lean`):
1. **Theorem & Proof Interfaces (`1,647` lines):**
    - `Escalation/PaperInterface.lean` (`1,442` lines) — Defines all 31 specifications as standalone `Prop`s (`<claim>Spec`), importing only `Escalation.Defs`, `Escalation.Defs.Examples`, `Escalation.Defs.LocalOnesided`, and four Mathlib analysis/order modules (zero proof modules, zero hidden typeclass or `variable` binders).
    - `Escalation/ProofInterface.lean` (`205` lines) — Exports `theorem certified_<claim> : <claim>Spec` for all 31 specifications with zero added hypotheses.
2. **Transitive Model, Example, Signal & Order Definitions (`1,223` lines):**
    - `Escalation/Defs/Environment.lean` (`227` lines) — `quantile`, `survival`, `RegularValueDist`, `EscalationTech`, `realizedPayoff`, `actionPayoff`, `escalationBayesianGame`.
    - `Escalation/Defs/SymmetricEquilibrium.lean` (`164` lines) — `perturbedInterimPayoff`, `unperturbedInterimPayoff`, `IsPerturbedEquilibrium`, `IsWildTypeSelectedStrategy`, `plannedExposure`, `strategyPeaceProb`, `perturbedStrategyPeaceProb`, `strategyExAnteUtility`, `peaceProb`, `exAnteUtility`, `quantilePeaceProb`, `firstConcessionExposure`.
    - `Escalation/Defs/StochasticComparison.lean` (`52` lines) & `Escalation/ExtendedExpectation.lean` (`101` lines) — `IsNontrivialComparison`, `FOSD`, `upperExpectation` in `EReal`, and `ConvexOrder` (`IsMeanPreservingSpread`).
    - `Escalation/Defs/AsymmetricEquilibrium.lean` (`331` lines) — `IsAsymPerturbedEquilibrium`, `perturbedMatchingIndex`, `perturbedMatchingShift`, `matchingIndex`, `IsAdmissibleShift`, `HasConvergentMatchingShift`, `HasComparableUpperTails`, `E_k` exposure/strategy/peace objects, `instantExitExtendedStrategy₁`, `IsAsymWildTypeSelectedProfile`, `IsAsymWildTypeSelectedExtendedProfile`, and the unequal wild-type probability primitives `IsTwoRatePerturbedEquilibrium`, `twoRatePerturbedStrategyPeaceProb`, `twoRateMatchingIndex`, `twoRateMatchingShift`, `twoRateWildTypeFilter`, `ratioWildTypeFilter`, and `HasTwoRatePeaceLimit`.
    - `Escalation/Defs/GlobalPeace.lean` (`93` lines) — `HasConvexBaselineExposure`, `IsLogConcaveDensity`, and the seven parametric family predicates.
    - `Escalation/Defs/LocalOnesided.lean` (`99` lines) — `IsLocalOnesidedDirection`, `perturbedDensityMeasure`, `directionCdfShift`, `InducesPosteriorValueDist` (with explicit `Integrable` guards on $\mu_{\mathrm{prior}} \otimes_m \kappa$), and `IsBlackwellMoreInformative` ($\gamma \circ_k \kappa_{\mathrm{more}}$).
    - `Escalation/Defs/Examples.lean` (`156` lines) — Named distributions and directions `uniformZeroOne`, `quadraticZeroOne`, `uniformTwoThree`, `onesidedReverseDirection`, and `expOneTech`.

Run the build, axiom checks and project kernel replay from the supplied `Lean/` directory with the pinned dependencies installed.
```bash
lake build
lake env lean Escalation.lean
lake env leanchecker --verbose Escalation
```

---

## 3. Source-to-Lean Coverage & Domain Qualification Table (All 31 Certified Specifications)

### Section 2 — Model and Main Results (`main.tex`, `\ref{sec:model}`)

| Manuscript Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Assumption 1(a)–(b)** (`\ref{ass:regularity}`) | `main.tex`, §2.1 | `RegularValueDist`, `EscalationTech` | `assumptions_nonempty` (`Proofs/NonVacuity.lean`) | $0 \le \underline\theta < \bar\theta \le \infty$, finite mean, continuous $f > 0$ on $(\underline\theta, \bar\theta)$; $0 < \bar T \le \infty$, continuous $g > 0$ on $(0, \bar T)$. |
| **Symmetric limit-peace bridge** | `main.tex`, §2.2 | `symmetricPeaceIsLimitSpec` | `certified_symmetricPeaceIsLimit` | Proves $q_c[F, F] \to q_G[F]$ as $c \uparrow 1$ for every family of $c$-perturbed equilibria of $(F, F)$ (`IsAsymPerturbedEquilibrium G F F c`). |
| **Distributional nontriviality bridge** | `main.tex`, §2.3 | `nontrivialComparisonIffNeSpec` | `certified_nontrivialComparisonIffNe` | Proves $\mu_0 \ne \mu_1 \iff \mathrm{IsNontrivialComparison}\;\mu_0\;\mu_1$ for all Borel probability measures on $\mathbb R$ (atoms and unbounded supports allowed). |
| **Theorem 1** (`\ref{thm:info}` / `\ref{mps}` / `\ref{welfare}`) | `main.tex`, §2.3 & App. B | `thmInformationPeaceAndWelfareSpec` | `certified_thmInformationPeaceAndWelfare` | Combines (i) peace $q_G[F^0] \le q_G[F^1]$ and (ii) utility $\overline U_G[F^0] \le \overline U_G[F^1]$ across all $G$, with strict inequalities stated directly under $F^0.\mu \ne F^1.\mu$. |
| **Assumption 2 & Theorem 2** (`\ref{ass:shape}`, `\ref{thm:global-peace}`) | `main.tex`, §2.3 & App. C; `online.tex`, App. OA | `HasConvexBaselineExposure`, `thmGlobalPeaceSpec` | `certified_thmGlobalPeace` | Full unequal wild-type probability $\liminf_{(c_1, c_2) \to (1, 1)} q_{c_1, c_2}[F_1, F_2] \ge q_G[F_0]$ (`twoRateWildTypeFilter`, in both `ℝ` and `EReal`), plus common-$c$ `liminf` and $q_c \to q_{\mathrm{sel}} \ge q_G[F_0]$ across every selected profile; strict inequalities under $F_0.\mu \ne F_1.\mu \vee F_0.\mu \ne F_2.\mu$. |
| **Proposition 1** (`\ref{prop:symmetric-minimum}`) | `main.tex`, §2.3; `online.tex`, App. OB | `propSymmetricMinimumSpec` | `certified_propSymmetricMinimum` | For bounded support $\bar\theta < \infty$: proves every $k \in \mathbb R$ is admissible for $(F, F)$, $E_k$ is an unperturbed Nash equilibrium on $(\underline\theta, \bar\theta)$, $q_G(E_0) = q_G[F]$, $q_G(E_k) > q_G[F]$ for all sufficiently small $k \ne 0$ uniformly across $G$, and for every $k \ne 0$ under Assumption 2. |
| **Assumption 3 & Theorem 3** (`\ref{ass:onesided-regularity}`, `\ref{onesided}`) | `main.tex`, §2.3 & App. D; `online.tex`, App. OA & OB | `IsLocalOnesidedDirection`, `thmLocalOnesidedAndReversalSpec` | `certified_thmLocalOnesidedAndReversal` | Part (i): general $0 \le \underline\theta < \bar\theta \le \infty$ without Assumption 2; certifies existence of $q^{(r)}_G[F_\eta, F]$ (`HasTwoRatePeaceLimit`) for all $r > 0$, agreement with $q_G[F_\eta, F]$ at $r = 1$, $q^{(r)}_G[F_\eta, F] > q_G[F]$ uniformly for $\eta \in (0, \bar\eta)$ and $\lvert r - 1\rvert < \rho$ (and for every $r > 0$ when $\bar\theta = \infty$). `IsLocalOnesidedDirection` omits $\int \delta = 0$ because requiring a probability measure for small $\eta > 0$ implies it under $\lvert\delta\rvert \le K f$. Part (ii): for every $r > 0$, witnesses the existential claim with the uniform prior $\mathrm{Uniform}[0, 1]$, explicit Markov kernels $\kappa_2, \kappa_*, \kappa_h$, Blackwell garbling, $\lvert f_1^h - f_1\rvert \le C h f_1$, uniform CDF convergence, and existence of limits satisfying $q^{(r)}_G[F_1^h, F_2] < q^{(r)}_G[F_1, F_2]$ across all $G$. |

### Section 3 — Equilibrium and Economic Mechanisms (`main.tex`, `\ref{sec:mechanisms}`)

| Manuscript Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Proposition 2** (`\ref{prop:equilibrium}`) | `main.tex`, §3.1 & App. A and `online.tex`, App. OA | `propEquilibriumAndSelectionSpec` | `certified_propEquilibriumAndSelection` | Part (a) in type coordinates: unique canonical profile $(\sigma_1, \sigma_2)$ on $[\underline\theta_i, \bar\theta_i] \cap \mathbb R$ with $\sigma_i(\underline\theta_i) = 0$, uniqueness on `posSupportInterval`, boundary normalization preserving equilibrium/peace/payoffs, cutoff $\theta_{0,i}$ (`= \underline\theta_i` on at least one side, null zero-action set on that side), continuity on `supportInterval`, strict monotonicity above $\theta_{0,i}$, and common finite supremum $\bar a_c \in (0, \bar T)$; Part (b): equivalence with full-support `IsPerturbedEquilibrium` when $F_1 = F_2 = F$, plus `IsWildTypeSelectedStrategy` on `halfOpenSupport`, `IsAsymWildTypeSelectedProfile` on `interiorInterval`, continuity, strict monotonicity, `SurjOn` onto $[0, \bar T)$, $\tau(x) \uparrow \bar T$, and global interim best response in the game without wild types. |
| **Observation 1** (`\ref{indie}`) | `main.tex`, §3.1 & App. A | `obsTechnologyNeutralitySpec` | `certified_obsTechnologyNeutrality` | Proves $q_G[F] = q[\mu_F]$ and invariance of $q_G[F]$ and $\overline U_G[F]$ across all $0 < \bar T \le \infty$. |

### Section 4 — Economic Implications and Limits (`main.tex`, `\ref{sec:implications}`)

| Manuscript Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Proposition 3** (`\ref{prop:asym-welfare}`) | `main.tex`, §4.1 & App. E | `propAsymWelfareCanFallSpec` | `certified_propAsymWelfareCanFall` | Constructive `Beta(1/4, 2)` baseline + multiplicative `Uniform[1/2, 3/2]` spread on $[0, 3/2]$ with $F_0.\mu \ne F_1.\mu$; proves $q = 1 > q_G[F_0]$ and strict drops in both party 2 and aggregate utility across all $G$ and all Borel measurable selected profiles. |
| **Proposition 4(i)** (`\ref{FOD}`) | `main.tex`, §4.2 & App. E | `propHigherStakesLowerPeaceSpec` | `certified_propHigherStakesLowerPeace` | `FOSD` peace comparison across all $G$, strict under $F^0.\mu \ne F^1.\mu$. |
| **Proposition 4(ii) (named example)** (`\ref{FOD}` / `\ref{fod-welfare}`) | `main.tex`, §4.2 & App. E | `propHigherStakesExampleSpec` | `certified_propHigherStakesExample` | Certifies `FOSD`, strict inequality $F^0 \ne F^1$, $q_G[F^1] < q_G[F^0]$, and $\overline U_G[F^1] < \overline U_G[F^0]$ across all $G$ for named `uniformZeroOne` ($F^0(x)=x$) and `quadraticZeroOne` ($F^1(x)=x^2$) on $[0, 1]$. |
| **Proposition 4 (combined)** (`\ref{FOD}` / `\ref{fod-welfare}`) | `main.tex`, §4.2 & App. E | `propHigherStakesSpec` | `certified_propHigherStakes` | Conjunction of `propHigherStakesLowerPeaceSpec` and `propHigherStakesExampleSpec`. |
| **Proposition 4(ii) (existential)** (`\ref{FOD}` / `\ref{fod-welfare}`) | `main.tex`, §4.2 & App. E | `propHigherStakesCanLowerWelfareSpec` | `certified_propHigherStakesCanLowerWelfare` | Existential corollary of `propHigherStakesExampleSpec` on $[0, 1]$. |
| **Corollary 1** (`\ref{cor:noinfo}`) | `main.tex`, §4.3 & App. C | `corAnyInfoBeatsNoneEqualMeansSpec` | `certified_corAnyInfoBeatsNoneEqualMeans` | Equal-means hypothesis `F₁.mean = F₂.mean`, proving $2 / (2 + \mu) < \liminf_{(c_1,c_2)\to(1,1)} q_{c_1,c_2}$ in both `ℝ` and `EReal`. |

### Appendix B — Integrated-quantile comparison (`main.tex`, `\ref{app:symmetric}`)

| Manuscript Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Lemma 1** (`\ref{lem:integrated-quantile}`) | `main.tex`, App. B | `lemmaIntegratedQuantileComparisonSpec` | `certified_lemmaIntegratedQuantileComparison` | Arbitrary Borel probability measures $\mu, \hat\mu$ on $[0, \infty)$ with finite means (atoms allowed); test functions $\Phi$ typed on $[0, \infty)$ (`ContDiffOn ℝ 1 Φ (Ici 0)`, `AntitoneOn`, `ConvexOn`, strict under `derivWithin Φ (Ici 0) z < 0`). |

### Online Appendices OA, OC, OD, & OE (`online.tex`, `\ref{app:oa}`, `\ref{app:baseline}`, `\ref{app:exposure}`, `\ref{app:oe}`)

| Online Appendix Item | Source Location | Specification (`PaperInterface.lean`) | Certified Theorem (`ProofInterface.lean`) | Domain & Translation Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Lemma OA.2** (`\ref{wild-type-uniqueness}`) | `online.tex`, App. OA | `propPerturbedEquilibriumUniquenessSpec` | `certified_propPerturbedEquilibriumUniqueness` | Rank-coordinate perturbed equilibrium uniqueness on `posSupportInterval`; finite common top exposure $\bar b_c > 0$; rank-matching bijection & ODEs; symmetry when $Q_1 = Q_2$. |
| **Lemma OA.3** (`\ref{FOC}`) | `online.tex`, App. OA | `propSelectedSymmetricEquilibriumSpec` | `certified_propSelectedSymmetricEquilibrium` | Selection uniqueness, $\tau(\underline\theta)=0$, `ContinuousOn` and `StrictMonoOn` on `halfOpenSupport`, `SurjOn` onto $[0, \bar T)$, $\tau(x) \uparrow \bar T$ as $x \uparrow \bar\theta$, interior FOC, and global interim best response. |
| **Lemma OA.4** (`\ref{lem:tail-criterion}`) | `online.tex`, App. OA | `lemmaComparableTailsSpec` | `certified_lemmaComparableTails` | Standalone equivalence `\eqref{kappa-condition} ↔ \eqref{eq:tail}`, plus the two sufficient conditions: equal upper quantiles near rank one (`Q₁ = Q₂` on `(1 - δ, 1)`), or positive finite density limits at a common finite upper endpoint. |
| **Lemma OA.5** (`\ref{limit-matching}`) | `online.tex`, App. OA | `lemmaLimitMatchingSpec` | `certified_lemmaLimitMatching` | Part (a): sequential convergence of matching, planned exposures, and perturbed physical strategies on `interiorInterval` across all `IsAsymPerturbedEquilibrium` families (plus unperturbed interim optimality of $E_k$, and rank matching `\eqref{limit-matching-eq}` and exposure ODEs `\eqref{limit-strategies}` for $E_\kappa$), and full $c \uparrow 1$ selection under `\eqref{kappa-condition}` ($\iff$ `\eqref{eq:tail}`); Part (b): explicit convergence for both $C_{c_n} \to +\infty$ and $C_{c_n} \to -\infty$. |
| **Lemma OA.6** (`\ref{disaster-formula}`) | `online.tex`, App. OA | `lemmaDisasterFormulaSpec` | `certified_lemmaDisasterFormula` | Covers every `IsAdmissibleShift` $E_k$, technology neutrality, specialization at $\kappa$, and symmetric reduction under `EqOn Q₁ Q₂ (Ioo 0 1)`. |
| **Proposition OA.7** (`\ref{prop:selection}` / `\ref{cor:tail-classification}`) | `online.tex`, App. OA | `propUpperTailSelectionSpec` | `certified_propUpperTailSelection` | Unconditional `(a)`/`(b)`/`(c)` selection trichotomy across all `F₁, F₂, G`, including non-convergence in `(b)` and interior rank matching in `(c)`. |
| **Remark OA.8** (`\ref{rem:finite-c}`) | `online.tex`, App. OA | `remRareWildTypesSpec` | `certified_remRareWildTypes` | Proves $q_c[F_0, F_0] \to q_G[F_0]$ (across `IsAsymPerturbedEquilibrium G F₀ F₀ c`) and $\exists c_0 \in (0, 1), \forall c \in (c_0, 1), q_c[F_0, F_0] < q_c[F_1, F_2]$ under $F_0.\mu \ne F_1.\mu \vee F_0.\mu \ne F_2.\mu$. |
| **Unequal wild-type probabilities** (`\eqref{two-rate-matching}`, `\eqref{rate-shift}`) | `online.tex`, App. OA | `lemmaTwoRateWildTypeLimitsSpec` | `certified_lemmaTwoRateWildTypeLimits` | Existence, uniqueness, rank matching $A_2(v) = A_1(u) + C(c_1,c_2)$ and first-order conditions for $(c_1,c_2)\in(0,1)^2$. As $(c_{1,n},c_{2,n})\to(1,1)$, if $C_n\to k\in\mathbb R$, the matched ranks, exposures, strategies and peace probability converge to those of $E_k$. If $C_n\to+\infty$ or $C_n\to-\infty$, peace tends to one. Given a common upper endpoint $\bar\theta$ and a finite equal-rate limit $C_c\to\kappa$, a ratio $p_1/p_2\to r>0$ gives $C\to\kappa+(\log r)/\bar\theta$ with $1/\infty=0$ and peace converges to its value at that shift (`HasTwoRatePeaceLimit`). |
| **Proposition OC.1** (`\ref{prop:sufficient}`) | `online.tex`, App. OC | `propSufficientShapeConditionsSpec` | `certified_propSufficientShapeConditions` | Convexity of $\beta_{F_0}$ on `interiorInterval` iff IGFR; log-concavity; constructive existence + IGFR for `Beta`, `Uniform`, `Exponential`, `Gamma` ($a > 0$), `Weibull`, `Lognormal`, `Pareto` ($\alpha > 1$). |
| **Inequality `(OD.1)`** (`\eqref{mps-dcx}`) | `online.tex`, App. OD | `propPlannedExposureOrderingSpec` | `certified_propPlannedExposureOrdering` | Quantifies over $\Phi$ on $[0, \infty)$ (`Ici 0`), with strict inequality under $F^0.\mu \ne F^1.\mu$ and `derivWithin Φ (Ici 0) z < 0`. |
| **Proposition OD.1** (`\ref{cor:asym-exposure}`) | `online.tex`, App. OD | `corAsymExposureOrderingSpec` | `certified_corAsymExposureOrdering` | Part (i): shape-free $\mathbb E[Z_{12,k}] \le \mathbb E[Z_{F_0}]$ for all admissible $k$ (and $\kappa$) + $\mathbb E[Z_{F_0}] > 0$; Part (ii): decreasing-convex ordering for $\Phi$ on $[0, \infty)$, stated separately for a finite limit $C_c \to \kappa$ ($Z_{12,\kappa}$) and for immediate concession $C_c \to \pm\infty$ ($\Phi(0)$, where $Z_{12}=0$). |
| **Lemma OD.2** (`\ref{onesided-half}`) | `online.tex`, App. OD | `lemmaOnesidedHalfComparisonSpec` | `certified_lemmaOnesidedHalfComparison` | Integrability of $D(x)/(x^2 S_F(x))$ when $\underline\theta > 0$, positivity of two-sided derivative $d_2 > 0$ under $D \not\equiv 0$, two-sided derivative $d_2 / 2$ when $\underline\theta = 0$, and right-hand derivative $d_2 / 2 + \mathrm{atomTerm} \ge d_2 / 2$ for general $\underline\theta \ge 0$. |
| **Remark OD.3 (general)** (`\ref{rem:onesided-reverse}`) | `online.tex`, App. OD | `remOnesidedReverseSpec` | `certified_remOnesidedReverse` | Proves $F_\eta \le_{\mathrm{cx}} F$ for $\eta < 0$, left-hand derivative $d_2 / 2 - \mathrm{atomTerm}$, strict peace drop when $\underline\theta = 0$ or $\mathrm{atomTerm} < d_2 / 2$, and strict peace increase when $\mathrm{atomTerm} > d_2 / 2$. |
| **Remark OD.3 (named example)** (`\ref{rem:onesided-reverse}`) | `online.tex`, App. OD | `remOnesidedReverseExampleSpec` | `certified_remOnesidedReverseExample` | Certifies the named `uniformTwoThree` ($\mathrm{Uniform}[2, 3]$) and `onesidedReverseDirection` ($\delta(x) = 6(x-2) - 24(x-2)^2 + 20(x-2)^3$ on $(2, 3)$, $0$ outside) witness: small-$\eta > 0$ MPS and small-$\eta < 0$ MPC, comparable upper tails, wild-type peace convergence, and $q_G[F_\eta, F] > q_G[F]$ across all $G$ for small $\eta < 0$ despite $F_\eta \le_{\mathrm{cx}} F$ (proved internally via `d₂ / 2 < atomTerm` in `remOnesidedReverse_uniform23`). |
| **Proposition OE.1** (`\ref{maxminsp}`) | `online.tex`, App. OE | `corPeaceBoundsSpec` | `certified_corPeaceBounds` | Arbitrary Borel probability measures $\mu_F$ supported on $[\underline\theta, \bar\theta]$ ($0 \le \underline\theta < \bar\theta < \infty$). |
| **Proposition OE.2** (`\ref{cor:noinfo-general}`) | `online.tex`, App. OE | `corAnyInfoBeatsNoneSpec` | `certified_corAnyInfoBeatsNone` | With $h=2\mu_1\mu_2/(\mu_1+\mu_2)$, the shape-free strict bound $2 / (2 + h) < \liminf_{(c_1,c_2)\to(1,1)} q_{c_1,c_2}$ in `ℝ` and `EReal` across all `F₁, F₂ : RegularValueDist` and `G : EscalationTech`. |

---

## 4. Intended Clarifications & Proof-Strategy Notes

1. **Equilibrium Classes & Null Lower-Boundary Reconciliation (`Defs/SymmetricEquilibrium.lean`, `Defs/AsymmetricEquilibrium.lean`, `Proofs/PaperBridges.lean`):** `IsPerturbedEquilibrium`, `IsAsymPerturbedEquilibrium`, and `IsTwoRatePerturbedEquilibrium` quantify over Borel measurable pure strategies $[0, \infty]$ (`ℝ≥0∞`) without pre-assuming monotonicity or atomlessness. Under fair-coin tie-breaking $1 + \theta_i / 2$, when $\underline\theta_1 > 0$ and party 2 has an equilibrium atom at zero ($v_0 > 0$), the single $F_1$-null boundary point $\theta_1 = \underline\theta_1$ has no pure best response: action $0$ ties with the atom and gives $1 + c_2 v_0 \underline\theta_1 / 2$, whereas its payoff from positive actions tends to $1 + c_2 v_0 \underline\theta_1$ as $a \downarrow 0$. Accordingly, `IsAsymPerturbedEquilibrium` and `IsTwoRatePerturbedEquilibrium` impose interim optimality on `posSupportInterval` ($(\underline\theta_i, \bar\theta_i] \cap \mathbb R$, probability $1$). `propEquilibriumAndSelectionSpec` reconciles this explicitly for Proposition 2. Note also that `strategyPeaceProb` evaluates $\min(\sigma_1, \sigma_2) \le T$ whereas `main.tex` phrases peace as concession strictly before $T$; independence and atomlessness of $G$ make $\min(\sigma_1, \sigma_2) = T$ a null event.
2. **Unequal Wild-Type Probability Filters (`Defs/AsymmetricEquilibrium.lean`, `Proofs/TwoRateWildTypes.lean`):** `twoRateWildTypeFilter := 𝓝[<] 1 ×ˢ 𝓝[<] 1` captures $(c_1, c_2) \to (1^-, 1^-)$ over $(0, 1)^2$, and `ratioWildTypeFilter r := twoRateWildTypeFilter ⊓ Filter.comap (fun p ↦ (1 - p.1) / (1 - p.2)) (𝓝 r)` captures vanishing wild-type probabilities with $p_1 / p_2 \to r$. `HasTwoRatePeaceLimit` includes the explicit guard `0 < r` alongside existence of $(c_1, c_2)$-equilibria and convergence of all equilibrium families along `ratioWildTypeFilter r`, ensuring non-vacuity (`ratioWildTypeFilter_neBot`) and uniqueness of $q^{(r)}$ in `ℝ` (`hasTwoRatePeaceLimit_unique`).
3. **Finite Brinkmanship Ceilings $\bar T < \infty$ in Immediate Concession (`Defs/AsymmetricEquilibrium.lean`):** When $C_c \to +\infty$ and $\bar\theta_2 = \infty$, $H_G(s_{1,c}(x)) \to +\infty$ while $s_{1,c}(x) < \bar T$, so $s_{1,c}(x) \to G.\mathrm{tMax}$ in `ℝ≥0∞` ($\bar T$ if $\bar T < \infty$, `⊤` if $\bar T = \infty$), which `instantExitExtendedStrategy₁` records directly.
4. **Extended Expectations & Half-Line Test Functions (`ExtendedExpectation.lean`, `PaperInterface.lean`, `Proofs/PaperBridges.lean`):** `ConvexOrder` uses `EReal`-valued `upperExpectation` over all convex $\varphi : \mathbb R \to \mathbb R$, avoiding Bochner `∫ = 0` totalization. Decreasing convex test functions $\Phi$ in Lemma 1, `(OD.1)`, and Proposition OD.1(ii) are typed directly on $[0, \infty)$ (`ContDiffOn ℝ 1 Φ (Ici 0)`, `AntitoneOn Φ (Ici 0)`, `ConvexOn ℝ (Ici 0) Φ`), extended in `Proofs/PaperBridges.lean` (`exists_contDiff_extension_Ici_zero`) by the affine tangent $\Phi(0) + \Phi'_+(0) z$ for $z < 0$.
5. **Theorem 3(ii) (`Proofs/OnesidedReversal.lean`).** The statement is existential for each $r>0$. The paper uses the rational family $H_n(x)=x^n/[x^n+(1-x)^n]$ in Appendix D and illustrates $n=20$, $r=1$ in Figures 1 and O1. Lean uses a uniform prior on $[0,1]$ and a polynomial coarse signal with a rescaled $\mathrm{Beta}(2,2)$ law on $[1/3,2/3]$. It constructs the Markov kernels for $F_t(x)=(1-t)x+tH_{\mathrm{poly}}(x)$ directly. For each $r>0$, `exists_t_b_q_fam_r_gt` chooses $t_b(r)\in(0,1)$ and bounds the disaster probability there to show $q^{(r)}(t_b(r))>q^{(r)}(0)$. The proof scales the derivative bounds for $r=1$ by $\max(r,r^{-1})$ and applies the mean value theorem to obtain $t_*\in(0,t_b(r))$.
6. **Corollary 1 and Proposition OE.2.** `TwoRatePeaceLowerBound` requires equilibrium existence at every pair of ordinary-type probabilities in $(0,1)^2$ and a strict bound for every equilibrium family. The joint lower limit is either one or the probability of peace at an admissible shift. In `Proofs/NoInformation.lean`, `MixedBenchmark.shifted_bound` proves the strict harmonic-mean bound at each such shift. The paper differentiates along the common index. Lean uses party 1's rank on the escalating interval, bounds the initial product after immediate concessions, and proves that the cumulative disaster probability plus the survival-weighted benchmark strictly decreases. The tail means are positive and strictly exceed the marginal values on the interior. The argument permits unbounded supports and unequal upper endpoints. Setting the two means equal gives Corollary 1. Lean certifies the inequality. The derivation of the mixed no-information equilibrium itself remains in the paper.
7. **Other Key Proof-Engineering Routes:**
   - *Proposition 1 without Stieltjes measures or Fatou (`Proofs/SymmetricMinimum.lean`):* Global strictness under Assumption 2 combines `exists_harmonicQuantile_of_rankMatched` with AM-GM strictness on the rank-matching ODE. For the local strict minimum without Assumption 2, the single-jump structure of $x(t)$ at $t_0$ permits differentiating $g(k)$ via Fubini + DCT (avoiding Stieltjes integration); when $\underline\theta = 0$, the sharp bound $L < 2J$ is proved via $z = -\log W_0$, Cauchy–Schwarz, and cubic Young's inequality $(a - b)^2(a + 2b) \ge 0$, and the scaled derivative is bounded below on a compact interior interval $[a, b]$ via Cauchy–Schwarz + DCT (avoiding Fatou's lemma and `Lp` spaces).
   - *Two-rate perturbed equilibria and ratio shift (Proofs/TwoRateWildTypes.lean).* The proof uses an AM–GM bound on exposure to establish equilibrium existence and uniqueness. If $C_n$ converges to a finite $k$, dominated convergence gives the peace probability at $E_k$. If $C_n$ tends to either infinity, the bounds on the probability of peace give a limit of one. For (OA.11) the key is the constant sign of $K(c_1,c_2,s)=c_2/(1-c_2s)-c_1/(1-c_1s)$.
   - *Aligned-shift expansion `(OB.6)` (`Proofs/LocalOnesidedTwoRate.lean`):* Aligns the lower cutoff via `j_n` and `h_n = a_n + j_n` (handling both `lowerMatchingLimit = ⊥` and finite `lowerMatchingLimit`), runs the two-stage distribution/matching interpolation on the common active interval, and reuses `interior_firstVariation_ibp` with an explicit primitive `shift_kernel_ibp` canceling the `S_0` boundary term.
   - *Hazard-clock isomorphism (`Proofs/QuantileFoundation.lean`), type-coordinate first variation (`Proofs/LocalOnesided.lean`), and constant-quantile harmonic comparison (`Proofs/HarmonicBound.lean`):* Unchanged from prior verification.

---

## 5. Schematic Module Dependency DAG & Third-Party Attribution

*(Simplified high-level module DAG; several proof modules also import `PaperInterface.lean` directly to type their exported theorems against `*Spec`, while `Defs/*` and `PaperInterface.lean` remain strictly free of proof imports and the import graph is acyclic.)*

```mermaid
flowchart TD
    EE["Escalation/ExtendedExpectation.lean<br/>(upperExpectation, ConvexOrder)"] --> Defs["Escalation/Defs.lean + Defs/LocalOnesided.lean<br/>(Environment, Symmetric/Asymmetric/Two-Rate Equilibrium,<br/>StochasticComparison, GlobalPeace, Markov Signals)"]
    ME["Escalation/MathEcon.lean<br/>(SingleParameter, ValueDistribution, BayesianGame)"] --> Defs
    Defs --> Ex["Escalation/Defs/Examples.lean<br/>(Named Distributions & Directions)"]
    Ex --> NV["Escalation/Proofs/NonVacuity.lean"]
    Defs --> PI["Escalation/PaperInterface.lean<br/>(All 31 *Spec Declarations)"]
    Ex --> PI
    Defs --> QF["Escalation/Proofs/QuantileFoundation.lean<br/>(General Quantiles & expTech Isomorphism)"]
    PI --> SC["Escalation/Proofs/SufficientConditions.lean<br/>(Prop. OC.1: IGFR, Log-Concavity & All 7 Families)"]
    QF --> SC
    QF --> PU["Escalation/Proofs/PerturbedUniqueness.lean"]
    PU --> SE["Escalation/Proofs/SymmetricEquilibrium.lean<br/>(Lemma OA.3 Core & Obs. 1)"]
    NV --> St["Escalation/Proofs/Stakes.lean<br/>(Prop. 4(i)-(ii))"]
    SE --> St
    SE --> SP["Escalation/Proofs/SymmetricPeace.lean<br/>((OD.1), Thm. 1(i), Prop. OE.1 & quantilePath_le_and_lt)"]
    SP --> SW["Escalation/Proofs/SymmetricWelfare.lean<br/>(Thm. 1(ii))"]
    QF --> APU["Escalation/Proofs/AsymPerturbedUniqueness.lean<br/>(Lemma OA.2)"]
    APU --> ALM["Escalation/Proofs/AsymLimitMatching.lean<br/>(Lemma OA.5 Core & Lemma OA.4)"]
    ALM --> APF["Escalation/Proofs/AsymPeaceFormula.lean<br/>(Lemma OA.6)"]
    SE --> APF
    SC --> HB["Escalation/Proofs/HarmonicBound.lean<br/>(Log-Concave, Mean-Exposure & Harmonic Engines)"]
    SP --> HB
    APF --> GP["Escalation/Proofs/GlobalPeace.lean<br/>(Prop. OA.7, Prop. OD.1, Geometric-mean bound and common-c Thm. 2)"]
    HB --> GP
    GP --> SM["Escalation/Proofs/SymmetricMinimum.lean<br/>(Prop. 1: Local & Global Symmetric Minimum)"]
    GP --> NI["Escalation/Proofs/NoInformation.lean<br/>(Harmonic-mean bound for every admissible shift)"]
    APF --> NI
    NI --> TR
    GP --> TR["Escalation/Proofs/TwoRateWildTypes.lean<br/>(OA Two-Rate Limits (OA.10)-(OA.11), Thm. 2 & Prop. OE.2)"]
    APF --> LO["Escalation/Proofs/LocalOnesided.lean<br/>(Lemma OD.2, Remark OD.3, Equal-Rate Thm. 3(i))"]
    SP --> LO
    LO --> LOTR["Escalation/Proofs/LocalOnesidedTwoRate.lean<br/>(Eq. (OB.6) & Two-Rate Thm. 3(i))"]
    SM --> LOTR
    TR --> LOTR
    PI --> OR["Escalation/Proofs/OnesidedReversal.lean<br/>(Two-Rate Thm. 3(ii): Blackwell Garbling Reversal ∀ r > 0)"]
    GP --> OR
    TR --> OR
    St --> OR
    PI --> AW["Escalation/Proofs/AsymWelfare.lean<br/>(Prop. 3: Beta(1/4, 2) Welfare Drop)"]
    SE --> AW
    PI --> PB["Escalation/Proofs/PaperBridges.lean<br/>(Bridges, Prop. 2, Lemmas, Cor. 1, Named Examples)"]
    SW --> PB
    TR --> PB
    LOTR --> PB
    OR --> PB
    PI --> PrI["Escalation/ProofInterface.lean<br/>(All 31 Certified Theorems)"]
    NV --> PrI
    SM --> PrI
    TR --> PrI
    PB --> PrI
    AW --> PrI
    SC --> PrI
```

**External Open-Source Code Attribution (Apache-2.0, full details in `NOTICE.md`):**
- `Escalation/ExtendedExpectation.lean`: `upperExpectation` adapted from `nikhgarg/AppliedModelingLib` (`AppliedModelingLib/Foundations/Probability/ExtendedExpectation.lean`, Apache-2.0).
- `Escalation/MathEcon/*`: 21 foundational mathematical-economics modules backported from `matheconlib/matheconlib` (`3b1ed649219d36f3d2a4a0806195240cce0b87b1`, Apache-2.0; authors Bo Cowgill, Jujian Zhang, Ruiz Chen, Daniel Lyng, Ben Eltschig) to Lean `v4.33.1`.
