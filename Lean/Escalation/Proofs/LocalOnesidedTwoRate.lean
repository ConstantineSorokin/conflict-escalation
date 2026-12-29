/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.PaperInterface
import Escalation.Proofs.AsymLimitMatching
import Escalation.Proofs.AsymPeaceFormula
import Escalation.Proofs.LocalOnesided
import Escalation.Proofs.SymmetricMinimum
import Escalation.Proofs.TwoRateWildTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Local One-Sided Robustness under Unequal Wild-Type Probabilities (Theorem 3(i))

Proves the full unequal wild-type probability form of **Theorem 3(i) (`\ref{onesided}`)**
(`main.tex`, Section 2.3; `online.tex`, Online Appendix OB, eq. `\eqref{aligned-shift}` / `(OB.6)`):
under Assumption 3 (`IsLocalOnesidedDirection F δ`), for a small one-sided mean-preserving spread
$F_\eta$ at symmetry, there exist $\bar\eta > 0$ and $\rho > 0$ such that for every
$\eta \in (0, \bar\eta)$, every escalation technology $G$, and every wild-type ratio $r > 0$,
the limiting peace probability $q^{(r)}_G[F_\eta, F]$ exists (`HasTwoRatePeaceLimit`), coincides
with $q_G[F_\eta, F]$ at $r = 1$, and strictly exceeds $q_G[F]$ whenever $|r - 1| < \rho$ — and
for every $r > 0$ when $\bar\theta = \infty$.
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Interval

/-! ## 1. Support, Measure, Calculus, and General-Shift Type-Coordinate Helpers -/

private lemma toReal_θMax_pos (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    0 < F.θMax.toReal :=
  ENNReal.toReal_pos F.θMax_pos.ne' hMax.ne

private lemma θMin_lt_toReal_θMax (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    F.θMin < F.θMax.toReal := by
  by_contra hle
  exact not_le_of_gt F.θMin_lt_θMax
    ((ENNReal.ofReal_toReal hMax.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hle)))

private lemma ofReal_lt_θMax_iff (F : RegularValueDist) (hMax : F.θMax < ⊤) {x : ℝ} :
    ENNReal.ofReal x < F.θMax ↔ x < F.θMax.toReal := by
  refine ⟨fun hx ↦ lt_of_not_ge fun hge ↦ not_le_of_gt hx
    ((ENNReal.ofReal_toReal hMax.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hge)), fun hx ↦ ?_⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [ENNReal.ofReal_eq_zero.mpr hx0]
    exact F.θMax_pos
  · rw [← ENNReal.ofReal_toReal hMax.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0.le).mpr hx

private lemma interiorInterval_eq_Ioo (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    F.interiorInterval = Ioo F.θMin F.θMax.toReal := by
  ext x
  simp [RegularValueDist.interiorInterval, ofReal_lt_θMax_iff F hMax]

private lemma halfOpenSupport_eq_Ico (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    F.halfOpenSupport = Ico F.θMin F.θMax.toReal := by
  ext x
  simp [RegularValueDist.halfOpenSupport, ofReal_lt_θMax_iff F hMax]

private lemma upperTailSet_eq_Ioo (F : RegularValueDist) (hMax : F.θMax < ⊤) (x : ℝ) :
    {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax} = Ioo x F.θMax.toReal := by
  ext t
  simp [ofReal_lt_θMax_iff F hMax]

private lemma isNontrivialComparison_perturbed (F : RegularValueDist) (δ : ℝ → ℝ) (η : ℝ)
    [IsProbabilityMeasure (perturbedDensityMeasure F δ η)]
    (hne : perturbedDensityMeasure F δ η ≠ F.μ) :
    IsNontrivialComparison F.μ (perturbedDensityMeasure F δ η) := by
  have hcompl : perturbedDensityMeasure F δ η (Ici F.θMin)ᶜ = 0 := by
    rw [perturbedDensityMeasure]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (measurableSet_Ici.compl)]
    have hempty : (Ici F.θMin)ᶜ ∩ F.interiorInterval = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_Ici, not_le, RegularValueDist.interiorInterval,
        mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hlt hgt _
      exact not_lt_of_gt hlt hgt
    rw [hempty, measure_empty]
  by_contra hnot
  unfold IsNontrivialComparison at hnot
  have hzero : volume {u ∈ Ioo (0 : ℝ) 1 |
      quantile F.μ u ≠ quantile (perturbedDensityMeasure F δ η) u} = 0 :=
    le_antisymm (not_lt.mp hnot) zero_le
  have hae : quantile F.μ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      quantile (perturbedDensityMeasure F δ η) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine ae_iff.mpr ?_
    convert hzero using 2
    ext u
    simp only [mem_ofPred_eq, Classical.not_imp, and_comm]
  have hμ_eq : F.μ = perturbedDensityMeasure F δ η := by
    rw [← map_quantile_eq F.measure_compl_Ici_θMin, ← map_quantile_eq hcompl]
    exact Measure.map_congr hae
  exact hne hμ_eq.symm

private lemma hasDerivAt_survivalFn (G₀ : RegularValueDist) {x : ℝ}
    (hx : x ∈ G₀.interiorInterval) :
    HasDerivAt G₀.survivalFn (-G₀.f x) x :=
  ((hasDerivAt_const x (1 : ℝ)).sub (G₀.hasDerivAt_cdfFn hx)).congr_deriv (by ring)

private lemma setIntegral_split_Ioo {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hg : IntegrableOn g (Ioo a c) volume) :
    ∫ x in Ioo a c, g x = (∫ x in Ioo a b, g x) + ∫ x in Ioo b c, g x := by
  rcases hbc.eq_or_lt with rfl | hbc_lt
  · simp
  · have hunion : Ioo a c = Ioc a b ∪ Ioo b c := (Ioc_union_Ioo_eq_Ioo hab hbc_lt).symm
    have hdisj : Disjoint (Ioc a b) (Ioo b c) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
    rw [hunion] at hg ⊢
    obtain ⟨hg1, hg2⟩ := integrableOn_union.mp hg
    rw [setIntegral_union hdisj measurableSet_Ioo hg1 hg2, integral_Ioc_eq_integral_Ioo]

private lemma exp_neg_sub_abs_le_min {u v : ℝ} :
    |Real.exp (-u) - Real.exp (-v)| ≤ Real.exp (-min u v) * |u - v| := by
  let m := min u v
  have hm_u : 0 ≤ u - m := sub_nonneg.mpr (min_le_left u v)
  have hm_v : 0 ≤ v - m := sub_nonneg.mpr (min_le_right u v)
  have hfact : Real.exp (-u) - Real.exp (-v) =
      Real.exp (-m) * (Real.exp (-(u - m)) - Real.exp (-(v - m))) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  rw [hfact, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsub := exp_neg_sub_abs_le hm_u hm_v
  rw [show (u - m) - (v - m) = u - v by ring] at hsub
  exact mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le

private lemma mul_exp_neg_half_le_two {z : ℝ} :
    z * Real.exp (-z / 2) ≤ 2 := by
  have h1 : 1 + z / 2 ≤ Real.exp (z / 2) := by linarith [Real.add_one_le_exp (z / 2)]
  have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two (Real.exp_pos (-z / 2)).le)
  have hprod : Real.exp (z / 2) * (2 * Real.exp (-z / 2)) = 2 := by
    calc Real.exp (z / 2) * (2 * Real.exp (-z / 2))
        = 2 * (Real.exp (z / 2) * Real.exp (-z / 2)) := by ring
      _ = 2 * Real.exp (z / 2 + (-z / 2)) := by rw [← Real.exp_add]
      _ = 2 * Real.exp 0 := by congr 2; ring
      _ = 2 := by simp
  rw [hprod] at hmul
  have h2 : 0 ≤ 2 * Real.exp (-z / 2) := by positivity
  nlinarith

/-- Moving-basepoint quotient limit for a $C^1$ function via the Mean Value Theorem. -/
private lemma tendsto_quot_moving_of_hasDerivAt {g g' : ℝ → ℝ} {S : Set ℝ} {z₀ Δ : ℝ}
    (hS : IsOpen S) (hz₀ : z₀ ∈ S)
    (hg : ∀ w ∈ S, HasDerivAt g (g' w) w) (hg' : ContinuousAt g' z₀)
    {u v η : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 z₀)) (hv : Tendsto v atTop (𝓝 z₀))
    (hquot : Tendsto (fun n ↦ (v n - u n) / η n) atTop (𝓝 Δ)) :
    Tendsto (fun n ↦ (g (v n) - g (u n)) / η n) atTop (𝓝 (g' z₀ * Δ)) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hS z₀ hz₀
  have hIoo_sub : Ioo (z₀ - r) (z₀ + r) ⊆ S := fun w hw ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hev : ∀ᶠ n in atTop, u n ∈ Ioo (z₀ - r) (z₀ + r) ∧ v n ∈ Ioo (z₀ - r) (z₀ + r) :=
    (hu.eventually (Ioo_mem_nhds (by linarith) (by linarith))).and
      (hv.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  have hex : ∀ n, ∃ c : ℝ,
      min (u n) (v n) ≤ c ∧ c ≤ max (u n) (v n) ∧
      (u n ∈ Ioo (z₀ - r) (z₀ + r) → v n ∈ Ioo (z₀ - r) (z₀ + r) →
        g (v n) - g (u n) = g' c * (v n - u n)) := by
    intro n
    by_cases hmem : u n ∈ Ioo (z₀ - r) (z₀ + r) ∧ v n ∈ Ioo (z₀ - r) (z₀ + r)
    · rcases lt_trichotomy (u n) (v n) with hlt | heq | hgt
      · have hsub : Icc (u n) (v n) ⊆ S := fun w hw ↦
          hIoo_sub ⟨hmem.1.1.trans_le hw.1, hw.2.trans_lt hmem.2.2⟩
        obtain ⟨c, hc_Ioo, hc_slope⟩ := exists_hasDerivAt_eq_slope g g' hlt
          (fun w hw ↦ (hg w (hsub hw)).continuousAt.continuousWithinAt)
          (fun w hw ↦ hg w (hsub ⟨hw.1.le, hw.2.le⟩))
        refine ⟨c, by rw [min_eq_left hlt.le]; exact hc_Ioo.1.le,
          by rw [max_eq_right hlt.le]; exact hc_Ioo.2.le, fun _ _ ↦ ?_⟩
        have hne : v n - u n ≠ 0 := (sub_pos.mpr hlt).ne'
        rw [hc_slope, div_mul_cancel₀ _ hne]
      · refine ⟨u n, by rw [heq, min_self], by rw [heq, max_self], fun _ _ ↦ ?_⟩
        rw [heq]; ring
      · have hsub : Icc (v n) (u n) ⊆ S := fun w hw ↦
          hIoo_sub ⟨hmem.2.1.trans_le hw.1, hw.2.trans_lt hmem.1.2⟩
        obtain ⟨c, hc_Ioo, hc_slope⟩ := exists_hasDerivAt_eq_slope g g' hgt
          (fun w hw ↦ (hg w (hsub hw)).continuousAt.continuousWithinAt)
          (fun w hw ↦ hg w (hsub ⟨hw.1.le, hw.2.le⟩))
        refine ⟨c, by rw [min_eq_right hgt.le]; exact hc_Ioo.1.le,
          by rw [max_eq_left hgt.le]; exact hc_Ioo.2.le, fun _ _ ↦ ?_⟩
        have hne : u n - v n ≠ 0 := (sub_pos.mpr hgt).ne'
        have hm := congrArg (· * (u n - v n)) hc_slope
        rw [div_mul_cancel₀ _ hne] at hm
        linarith
    · exact ⟨u n, min_le_left _ _, le_max_left _ _, fun hu' hv' ↦ absurd ⟨hu', hv'⟩ hmem⟩
  choose c hc_lo hc_hi hc_eq using hex
  have hc_lim : Tendsto c atTop (𝓝 z₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa [min_self] using hu.min hv)
      (by simpa [max_self] using hu.max hv) hc_lo hc_hi
  have hprod := (hg'.tendsto.comp hc_lim).mul hquot
  refine hprod.congr' ?_
  filter_upwards [hev] with n ⟨hu', hv'⟩
  dsimp only [Function.comp_apply]
  rw [hc_eq n hu' hv', mul_div_assoc]

private lemma swap_rect_intervalIntegral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    (∫ x in c..d, ∫ s in a..b, g s x) = ∫ s in a..b, ∫ x in c..d, g s x := by
  have hswap := integral_integral_swap (μ := volume.restrict (Icc c d))
    (ν := volume.restrict (Icc a b)) (f := fun x s ↦ g s x) (by
      rw [Measure.prod_restrict]
      exact (hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))
  have hlhs : ∫ x in c..d, ∫ s in a..b, g s x = ∫ x in Icc c d, ∫ s in Icc a b, g s x := by
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hrhs : ∫ s in a..b, ∫ x in c..d, g s x = ∫ s in Icc a b, ∫ x in Icc c d, g s x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
  rw [hlhs, hrhs]
  exact hswap

private lemma continuousOn_rect_intervalIntegral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun s ↦ ∫ t in c..d, g s t) (Icc a b) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in c..p.2, g p.1 t) (Icc a b ×ˢ Icc c d) := by
  let cl₁ : ℝ → ℝ := fun s ↦ max a (min b s)
  let cl₂ : ℝ → ℝ := fun t ↦ max c (min d t)
  have hcl₁_mem : ∀ s, cl₁ s ∈ Icc a b := fun s ↦
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcl₂_mem : ∀ t, cl₂ t ∈ Icc c d := fun t ↦
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hcl₁_eq : ∀ s ∈ Icc a b, cl₁ s = s := fun s hs ↦ by
    dsimp [cl₁]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hcl₂_eq : ∀ t ∈ Icc c d, cl₂ t = t := fun t ht ↦ by
    dsimp [cl₂]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let f : ℝ → ℝ → ℝ := fun s t ↦ g (cl₁ s) (cl₂ t)
  have hf : Continuous f.uncurry :=
    hg.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
        (continuous_const.max (continuous_const.min continuous_snd)))
      fun p ↦ ⟨hcl₁_mem p.1, hcl₂_mem p.2⟩
  refine ⟨(intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf c d).continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr ?_,
    (intervalIntegral.continuous_parametric_primitive_of_continuous
      (a₀ := c) hf).continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr ?_⟩
  · rw [uIcc_of_le hcd]
    intro t ht
    dsimp [f]; rw [hcl₁_eq s hs, hcl₂_eq t ht]
  · rw [uIcc_of_le hp.2.1]
    intro t ht
    dsimp [f]; rw [hcl₁_eq p.1 hp.1, hcl₂_eq t ⟨ht.1, ht.2.trans hp.2.2⟩]

private lemma cdfFn_mem_Ioo_of_interior (G₀ : RegularValueDist) {x : ℝ}
    (hx : x ∈ G₀.interiorInterval) :
    G₀.cdfFn x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, G₀.cdfFn_lt_one hx.2⟩
  rw [← G₀.cdfFn_of_le_θMin le_rfl]
  exact G₀.strictMonoOn_cdfFn ⟨le_rfl, G₀.θMin_lt_θMax.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1

/-- Type-coordinate disaster formula for ANY admissible shift `k` when `G₁` and `F` share the same
bounded support `[F.θMin, F.θMax]`. -/
private theorem shiftedDisaster_type_formula (G₁ F : RegularValueDist)
    (hmin : G₁.θMin = F.θMin) (hmax : G₁.θMax = F.θMax) (hMax : F.θMax < ⊤) (k : ℝ) :
    let B := F.θMax.toReal
    let x_m := F.quantileFn (1 / 2)
    let L_F : ℝ → ℝ := fun x ↦ ∫ t in x_m..x, F.f t / (t * F.survivalFn t)
    let u₀ := shiftedLowestRank₁ G₁.quantileFn F.quantileFn k
    let x₀ := G₁.quantileFn u₀
    let y : ℝ → ℝ := fun x ↦
      F.quantileFn (shiftedRankMatch G₁.quantileFn F.quantileFn k (G₁.cdfFn x))
    let b : ℝ → ℝ := fun x ↦ ∫ t in x₀..x, y t * (G₁.f t / G₁.survivalFn t)
    IsAdmissibleShift G₁.quantileFn F.quantileFn k ∧
      x₀ ∈ Ico F.θMin B ∧
      G₁.cdfFn x₀ = u₀ ∧
      (∀ x ∈ Ioo F.θMin B,
        (x₀ < x ↔
          lowerMatchingLimit F.quantileFn <
            ((matchingIndex G₁.quantileFn (G₁.cdfFn x) + k : ℝ) : EReal))) ∧
      (∀ x ∈ Ioo x₀ B,
        y x ∈ Ioo F.θMin B ∧
          L_F (y x) = matchingIndex G₁.quantileFn (G₁.cdfFn x) + k ∧
          shiftedExposure₁ G₁.quantileFn F.quantileFn k (G₁.cdfFn x) = b x ∧
          0 ≤ b x) ∧
      1 - shiftedPeaceProb expTech G₁ F k =
        ∫ x in Ioo x₀ B, (y x * F.survivalFn (y x)) * G₁.f x * Real.exp (-b x) := by
  intro B x_m L_F u₀ x₀ y b
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hho_F : F.halfOpenSupport = Ico F.θMin B := halfOpenSupport_eq_Ico F hMax
  have hint_G₁ : G₁.interiorInterval = Ioo F.θMin B := by
    rw [interiorInterval_eq_Ioo G₁ (hmax.symm ▸ hMax), hmin, hmax]
  have hsupp_G₁ : G₁.supportInterval = F.supportInterval := by
    unfold RegularValueDist.supportInterval; rw [hmin, hmax]
  have hadm : IsAdmissibleShift G₁.quantileFn F.quantileFn k :=
    Or.inl ⟨upperMatchingLimit_eq_top_of_θMax_lt_top G₁ (hmax.symm ▸ hMax),
      upperMatchingLimit_eq_top_of_θMax_lt_top F hMax⟩
  have hadm_p := admissibleShift_props G₁ F hadm
  obtain ⟨hu₀_Ico, hv₀_Ico, _, hu₀_iff, hv_spec, hv_cont, hv_mono, _, _, _, _, _, _, _, hb₁_cont,
    _, _, _, _, _, _, _, _, _⟩ := hadm_p
  let v := shiftedRankMatch G₁.quantileFn F.quantileFn k
  let b₁ := shiftedExposure₁ G₁.quantileFn F.quantileFn k
  -- Verify `matchingIndex F.quantileFn (F.cdfFn z) = L_F z` on `Ioo F.θMin B`
  have hL_eq : ∀ z ∈ Ioo F.θMin B, matchingIndex F.quantileFn (F.cdfFn z) = L_F z := by
    have hxm_int : x_m ∈ F.interiorInterval :=
      F.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hL_integrand_cont : ContinuousOn (fun t ↦ F.f t / (t * F.survivalFn t))
        F.interiorInterval :=
      F.f_continuousOn.div (continuousOn_id.mul F.continuous_survivalFn.continuousOn) fun t ht ↦
        (mul_pos (F.θMin_nonneg.trans_lt ht.1) (F.survivalFn_pos ht.2)).ne'
    have hL_deriv : ∀ z ∈ F.interiorInterval, HasDerivAt L_F (F.f z / (z * F.survivalFn z)) z :=
      fun z hz ↦ intervalIntegral.integral_hasDerivAt_right
        (hL_integrand_cont.mono
          (F.convex_interiorInterval.ordConnected.uIcc_subset hxm_int hz)).intervalIntegrable
        (hL_integrand_cont.stronglyMeasurableAtFilter F.isOpen_interiorInterval z hz)
        (hL_integrand_cont.continuousAt (F.isOpen_interiorInterval.mem_nhds hz))
    have hm_deriv : ∀ z ∈ F.interiorInterval,
        HasDerivAt (fun w ↦ matchingIndex F.quantileFn (F.cdfFn w))
          (F.f z / (z * F.survivalFn z)) z := by
      intro z hz
      have hu := cdfFn_mem_Ioo_of_interior F hz
      let g_m : ℝ → ℝ := fun s ↦ 1 / (F.quantileFn s * (1 - s))
      have hg_cont : ContinuousOn g_m (Ioo (0 : ℝ) 1) :=
        continuousOn_const.div
          ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
            (continuousOn_const.sub continuousOn_id)) fun s hs ↦
          (mul_pos (F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs).1)
            (sub_pos.mpr hs.2)).ne'
      have hd_u : HasDerivAt (matchingIndex F.quantileFn) (g_m (F.cdfFn z)) (F.cdfFn z) :=
        intervalIntegral.integral_hasDerivAt_right
          (hg_cont.mono
            (ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ hu)).intervalIntegrable
          (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo (F.cdfFn z) hu)
          (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hu))
      refine (hd_u.comp z (F.hasDerivAt_cdfFn hz)).congr_deriv ?_
      have hQz : F.quantileFn (F.cdfFn z) = z := F.quantileFn_cdfFn ⟨hz.1.le, hz.2.le⟩
      have hSz : 1 - F.cdfFn z = F.survivalFn z := rfl
      dsimp only [g_m]
      rw [hQz, hSz]; ring
    have hconst : ∀ z ∈ F.interiorInterval,
        matchingIndex F.quantileFn (F.cdfFn z) - L_F z =
          matchingIndex F.quantileFn (F.cdfFn x_m) - L_F x_m := fun z hz ↦
      F.isOpen_interiorInterval.is_const_of_deriv_eq_zero
        F.convex_interiorInterval.isPreconnected
        (fun w hw ↦ ((hm_deriv w hw).sub (hL_deriv w hw)).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ (((hm_deriv w hw).sub (hL_deriv w hw)).congr_deriv (sub_self _)).deriv)
        hz hxm_int
    have hxm0 : matchingIndex F.quantileFn (F.cdfFn x_m) - L_F x_m = 0 := by
      have hcx : F.cdfFn x_m = 1 / 2 := F.cdfFn_quantileFn (u := 1 / 2) ⟨by norm_num, by norm_num⟩
      dsimp only [L_F]
      rw [hcx, matchingIndex, intervalIntegral.integral_same, intervalIntegral.integral_same,
        sub_zero]
    exact fun z hz ↦ sub_eq_zero.mp ((hconst z (hint_F.symm ▸ hz)).trans hxm0)
  -- `x₀ ∈ Ico F.θMin B` and `G₁.cdfFn x₀ = u₀`
  have hx₀_ho : x₀ ∈ Ico F.θMin B := by
    change G₁.quantileFn u₀ ∈ Ico F.θMin B
    rw [← hho_F]
    have hmem := G₁.quantileFn_mem_halfOpenSupport hu₀_Ico
    unfold RegularValueDist.halfOpenSupport at hmem ⊢
    rwa [hmin, hmax] at hmem
  have hx₀_cdf : G₁.cdfFn x₀ = u₀ := G₁.cdfFn_quantileFn hu₀_Ico
  have hx₀_supp_G₁ : x₀ ∈ G₁.supportInterval := by
    rw [hsupp_G₁]; exact ⟨hx₀_ho.1, (ofReal_lt_θMax_iff F hMax).mpr hx₀_ho.2 |>.le⟩
  -- Cutoff equivalence on `Ioo F.θMin B`
  have hx₀_iff : ∀ x ∈ Ioo F.θMin B,
      x₀ < x ↔
        lowerMatchingLimit F.quantileFn <
          ((matchingIndex G₁.quantileFn (G₁.cdfFn x) + k : ℝ) : EReal) := by
    intro x hx
    have hx_G₁ : x ∈ G₁.interiorInterval := hint_G₁.symm ▸ hx
    have hu_x : G₁.cdfFn x ∈ Ioo (0 : ℝ) 1 := cdfFn_mem_Ioo_of_interior G₁ hx_G₁
    have hx_supp_G₁ : x ∈ G₁.supportInterval := ⟨hx_G₁.1.le, hx_G₁.2.le⟩
    have hlt_u : x₀ < x ↔ u₀ < G₁.cdfFn x := by
      rw [← hx₀_cdf]
      exact (G₁.strictMonoOn_cdfFn.lt_iff_lt hx₀_supp_G₁ hx_supp_G₁).symm
    have hmem_u : u₀ < G₁.cdfFn x ↔ G₁.cdfFn x ∈ Ioo u₀ 1 :=
      ⟨fun h ↦ ⟨h, hu_x.2⟩, fun h ↦ h.1⟩
    rw [hlt_u, hmem_u, ← hu₀_iff (G₁.cdfFn x) hu_x]
  -- Properties of `y` on `Ioo x₀ B`
  have hy_props : ∀ x ∈ Ioo x₀ B,
      y x ∈ Ioo F.θMin B ∧ L_F (y x) = matchingIndex G₁.quantileFn (G₁.cdfFn x) + k := by
    intro x hx
    have hx_G₁ : x ∈ G₁.interiorInterval := hint_G₁.symm ▸ ⟨hx₀_ho.1.trans_lt hx.1, hx.2⟩
    have hu_x := cdfFn_mem_Ioo_of_interior G₁ hx_G₁
    have hu_gt : u₀ < G₁.cdfFn x := by
      rw [← hx₀_cdf]
      exact G₁.strictMonoOn_cdfFn hx₀_supp_G₁ ⟨hx_G₁.1.le, hx_G₁.2.le⟩ hx.1
    obtain ⟨hv_mem, hv_eq, _⟩ := hv_spec (G₁.cdfFn x) ⟨hu_gt, hu_x.2⟩
    have hv01 : v (G₁.cdfFn x) ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hv_mem.1, hv_mem.2⟩
    have hy_Ioo : y x ∈ Ioo F.θMin B := hint_F ▸ F.quantileFn_mem_interiorInterval hv01
    have hcdf_y : F.cdfFn (y x) = v (G₁.cdfFn x) := F.cdfFn_quantileFn ⟨hv01.1.le, hv01.2⟩
    refine ⟨hy_Ioo, ?_⟩
    rw [← hL_eq (y x) hy_Ioo, hcdf_y, hv_eq]
  have hy_cont : ContinuousOn y (Ioo x₀ B) := by
    have hcdf_maps : MapsTo G₁.cdfFn (Ioo x₀ B) (Ioo u₀ 1) := by
      intro x hx
      have hx_G₁ : x ∈ G₁.interiorInterval := hint_G₁.symm ▸ ⟨hx₀_ho.1.trans_lt hx.1, hx.2⟩
      exact ⟨hx₀_cdf ▸ G₁.strictMonoOn_cdfFn hx₀_supp_G₁ ⟨hx_G₁.1.le, hx_G₁.2.le⟩ hx.1,
        (cdfFn_mem_Ioo_of_interior G₁ hx_G₁).2⟩
    have hv_maps : MapsTo (fun x ↦ v (G₁.cdfFn x)) (Ioo x₀ B) (Ico (0 : ℝ) 1) := fun x hx ↦
      let hm := (hv_spec (G₁.cdfFn x) (hcdf_maps hx)).1
      ⟨hv₀_Ico.1.trans hm.1.le, hm.2⟩
    exact F.continuousOn_quantileFn.comp
      (hv_cont.comp G₁.continuous_cdfFn.continuousOn hcdf_maps) hv_maps
  -- Relate `b₁ (G₁.cdfFn x)` and `b x` on `Ioo x₀ B`
  have hb_props : ∀ x ∈ Ioo x₀ B, b₁ (G₁.cdfFn x) = b x ∧ 0 ≤ b x := by
    intro x hx
    have hx_G₁ : x ∈ G₁.interiorInterval := hint_G₁.symm ▸ ⟨hx₀_ho.1.trans_lt hx.1, hx.2⟩
    have hu_x := cdfFn_mem_Ioo_of_interior G₁ hx_G₁
    have hu_gt : u₀ < G₁.cdfFn x := by
      rw [← hx₀_cdf]
      exact G₁.strictMonoOn_cdfFn hx₀_supp_G₁ ⟨hx_G₁.1.le, hx_G₁.2.le⟩ hx.1
    have hsub_Ioo : Ioo x₀ x ⊆ Ioo x₀ B := Ioo_subset_Ioo_right hx.2.le
    let φ_b : ℝ → ℝ := (Ioo x₀ x).piecewise (fun t ↦ y t / G₁.survivalFn t) (fun _ ↦ 0)
    have hφ_b_meas : Measurable φ_b := by
      refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_Ioo
      exact (hy_cont.mono hsub_Ioo).div G₁.continuous_survivalFn.continuousOn fun t ht ↦
        (G₁.survivalFn_pos (show t ∈ G₁.interiorInterval from
          hint_G₁.symm ▸ ⟨hx₀_ho.1.trans_lt ht.1, ht.2.trans hx.2⟩).2).ne'
    have hSx_pos : 0 < G₁.survivalFn x := G₁.survivalFn_pos hx_G₁.2
    have hφ_b_int : Integrable φ_b G₁.μ := by
      refine Integrable.of_bound hφ_b_meas.aestronglyMeasurable (B / G₁.survivalFn x) ?_
      filter_upwards with t
      by_cases ht : t ∈ Ioo x₀ x
      · simp only [φ_b, piecewise_eq_of_mem _ _ _ ht]
        have ht_Ioo := hsub_Ioo ht
        have ht_G₁ : t ∈ G₁.interiorInterval := hint_G₁.symm ▸ ⟨hx₀_ho.1.trans_lt ht.1, ht_Ioo.2⟩
        have hyt := (hy_props t ht_Ioo).1
        have hSt_pos := G₁.survivalFn_pos ht_G₁.2
        have hSt_ge : G₁.survivalFn x ≤ G₁.survivalFn t :=
          sub_le_sub_left ((cdf G₁.μ).mono ht.2.le) 1
        rw [Real.norm_of_nonneg (div_nonneg (F.θMin_nonneg.trans hyt.1.le) hSt_pos.le)]
        exact div_le_div₀ hB.le hyt.2.le hSx_pos hSt_ge
      · simp only [φ_b, piecewise_eq_of_notMem _ _ _ ht, norm_zero]
        exact div_nonneg hB.le hSx_pos.le
    have htype_b : ∫ t, φ_b t ∂G₁.μ = b x := by
      rw [G₁.integral_eq_integral_f φ_b]
      have hsub_G₁ : Ioo x₀ x ⊆ G₁.interiorInterval := fun t ht ↦
        hint_G₁.symm ▸ ⟨hx₀_ho.1.trans_lt ht.1, ht.2.trans hx.2⟩
      have hfun : EqOn (fun t ↦ φ_b t * G₁.f t)
          ((Ioo x₀ x).indicator (fun t ↦ y t * (G₁.f t / G₁.survivalFn t)))
          G₁.interiorInterval := by
        intro t _
        by_cases ht : t ∈ Ioo x₀ x
        · simp only [φ_b, piecewise_eq_of_mem _ _ _ ht, indicator_of_mem ht]; ring
        · simp [φ_b, piecewise_eq_of_notMem _ _ _ ht, indicator_of_notMem ht]
      rw [setIntegral_congr_fun G₁.isOpen_interiorInterval.measurableSet hfun,
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_G₁,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le]
    have hquant_b : ∫ t, φ_b t ∂G₁.μ = b₁ (G₁.cdfFn x) := by
      rw [integral_eq_integral_quantile G₁.measure_compl_Ici_θMin hφ_b_int,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hfun_u : EqOn (fun s ↦ φ_b (quantile G₁.μ s))
          ((Ioo u₀ (G₁.cdfFn x)).indicator (fun s ↦ F.quantileFn (v s) / (1 - s)))
          (Ioo (0 : ℝ) 1) := by
        intro s hs
        change φ_b (G₁.quantileFn s) = _
        have hq_int := G₁.quantileFn_mem_interiorInterval hs
        have hq_supp : G₁.quantileFn s ∈ G₁.supportInterval := ⟨hq_int.1.le, hq_int.2.le⟩
        have hcdf_q : G₁.cdfFn (G₁.quantileFn s) = s := G₁.cdfFn_quantileFn ⟨hs.1.le, hs.2⟩
        have hmem_iff : G₁.quantileFn s ∈ Ioo x₀ x ↔ s ∈ Ioo u₀ (G₁.cdfFn x) := by
          simp only [mem_Ioo]
          rw [← hx₀_cdf, ← G₁.strictMonoOn_cdfFn.lt_iff_lt hx₀_supp_G₁ hq_supp,
            ← G₁.strictMonoOn_cdfFn.lt_iff_lt hq_supp ⟨hx_G₁.1.le, hx_G₁.2.le⟩, hcdf_q]
        by_cases hs_mem : s ∈ Ioo u₀ (G₁.cdfFn x)
        · have hq_mem := hmem_iff.mpr hs_mem
          simp only [φ_b, piecewise_eq_of_mem _ _ _ hq_mem, indicator_of_mem hs_mem]
          have hS_q : G₁.survivalFn (G₁.quantileFn s) = 1 - s := by
            change 1 - G₁.cdfFn (G₁.quantileFn s) = 1 - s; rw [hcdf_q]
          dsimp only [y]
          rw [hcdf_q, hS_q]
        · have hq_nmem : G₁.quantileFn s ∉ Ioo x₀ x := mt hmem_iff.mp hs_mem
          simp [φ_b, piecewise_eq_of_notMem _ _ _ hq_nmem, indicator_of_notMem hs_mem]
      rw [setIntegral_congr_fun measurableSet_Ioo hfun_u, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo hu₀_Ico.1 hu_x.2.le)]
      dsimp only [b₁, shiftedExposure₁]
      rw [if_neg (not_le.mpr hu_gt), intervalIntegral.integral_of_le hu_gt.le,
        integral_Ioc_eq_integral_Ioo]
    have hb_nn : 0 ≤ b x := by
      rw [← htype_b]
      refine integral_nonneg fun t ↦ ?_
      by_cases ht : t ∈ Ioo x₀ x
      · simp only [φ_b, piecewise_eq_of_mem _ _ _ ht]
        have ht_G₁ : t ∈ G₁.interiorInterval :=
          hint_G₁.symm ▸ ⟨hx₀_ho.1.trans_lt ht.1, ht.2.trans hx.2⟩
        exact div_nonneg (F.θMin_nonneg.trans (hy_props t (hsub_Ioo ht)).1.1.le)
          (G₁.survivalFn_pos ht_G₁.2).le
      · simp [φ_b, piecewise_eq_of_notMem _ _ _ ht]
    exact ⟨hquant_b.symm.trans htype_b, hb_nn⟩
  -- Disaster integral via `lemmaDisasterFormula` and pushforward
  have hdis_u : 1 - shiftedPeaceProb expTech G₁ F k =
      ∫ u in u₀..1, (1 - v u) * F.quantileFn (v u) * Real.exp (-b₁ u) :=
    (lemmaDisasterFormula G₁ F k hadm expTech expTech).2.1
  have hb_cont : ContinuousOn b (Ioo x₀ B) := by
    refine ContinuousOn.congr ?_ (fun x hx ↦ (hb_props x hx).1.symm)
    refine hb₁_cont.comp G₁.continuous_cdfFn.continuousOn fun x hx ↦ ?_
    have hx_G₁ : x ∈ G₁.interiorInterval := hint_G₁.symm ▸ ⟨hx₀_ho.1.trans_lt hx.1, hx.2⟩
    exact ⟨(cdfFn_mem_Ioo_of_interior G₁ hx_G₁).1.le, (cdfFn_mem_Ioo_of_interior G₁ hx_G₁).2⟩
  let φ_I : ℝ → ℝ := (Ioo x₀ B).piecewise
    (fun x ↦ (y x * F.survivalFn (y x)) * Real.exp (-b x)) (fun _ ↦ 0)
  have hφ_I_meas : Measurable φ_I := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_Ioo
    exact (hy_cont.mul (F.continuous_survivalFn.comp_continuousOn hy_cont)).mul
      (Real.continuous_exp.comp_continuousOn hb_cont.neg)
  have hφ_I_int : Integrable φ_I G₁.μ := by
    refine Integrable.of_bound hφ_I_meas.aestronglyMeasurable B ?_
    filter_upwards with x
    by_cases hx : x ∈ Ioo x₀ B
    · simp only [φ_I, piecewise_eq_of_mem _ _ _ hx]
      have hy_i := (hy_props x hx).1
      have hS_nn : 0 ≤ F.survivalFn (y x) := (F.survivalFn_pos (hint_F.symm ▸ hy_i).2).le
      have hS_le1 : F.survivalFn (y x) ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ _)
      have hexp_le1 : Real.exp (-b x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb_props x hx).2)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (F.θMin_nonneg.trans hy_i.1.le) hS_nn)
        (Real.exp_pos _).le)]
      calc y x * F.survivalFn (y x) * Real.exp (-b x)
          ≤ B * 1 * 1 := mul_le_mul (mul_le_mul hy_i.2.le hS_le1 hS_nn hB.le) hexp_le1
            (Real.exp_pos _).le (mul_nonneg hB.le zero_le_one)
        _ = B := by ring
    · simp only [φ_I, piecewise_eq_of_notMem _ _ _ hx, norm_zero]
      exact hB.le
  have htype_I : ∫ x, φ_I x ∂G₁.μ =
      ∫ x in Ioo x₀ B, (y x * F.survivalFn (y x)) * G₁.f x * Real.exp (-b x) := by
    rw [G₁.integral_eq_integral_f φ_I]
    have hsub_G₁ : Ioo x₀ B ⊆ G₁.interiorInterval := fun x hx ↦
      hint_G₁.symm ▸ ⟨hx₀_ho.1.trans_lt hx.1, hx.2⟩
    have hfun : EqOn (fun x ↦ φ_I x * G₁.f x)
        ((Ioo x₀ B).indicator (fun x ↦ (y x * F.survivalFn (y x)) * G₁.f x * Real.exp (-b x)))
        G₁.interiorInterval := by
      intro x _
      by_cases hx : x ∈ Ioo x₀ B
      · simp only [φ_I, piecewise_eq_of_mem _ _ _ hx, indicator_of_mem hx]; ring
      · simp [φ_I, piecewise_eq_of_notMem _ _ _ hx, indicator_of_notMem hx]
    rw [setIntegral_congr_fun G₁.isOpen_interiorInterval.measurableSet hfun,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_G₁]
  have hquant_I : ∫ x, φ_I x ∂G₁.μ =
      ∫ u in u₀..1, (1 - v u) * F.quantileFn (v u) * Real.exp (-b₁ u) := by
    rw [integral_eq_integral_quantile G₁.measure_compl_Ici_θMin hφ_I_int,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hfun_u : EqOn (fun s ↦ φ_I (quantile G₁.μ s))
        ((Ioo u₀ 1).indicator (fun s ↦ (1 - v s) * F.quantileFn (v s) * Real.exp (-b₁ s)))
        (Ioo (0 : ℝ) 1) := by
      intro s hs
      change φ_I (G₁.quantileFn s) = _
      have hq_int := G₁.quantileFn_mem_interiorInterval hs
      have hq_supp : G₁.quantileFn s ∈ G₁.supportInterval := ⟨hq_int.1.le, hq_int.2.le⟩
      have hcdf_q : G₁.cdfFn (G₁.quantileFn s) = s := G₁.cdfFn_quantileFn ⟨hs.1.le, hs.2⟩
      have hmem_iff : G₁.quantileFn s ∈ Ioo x₀ B ↔ s ∈ Ioo u₀ 1 := by
        simp only [mem_Ioo]
        rw [← hx₀_cdf, ← G₁.strictMonoOn_cdfFn.lt_iff_lt hx₀_supp_G₁ hq_supp, hcdf_q]
        exact ⟨fun h ↦ ⟨h.1, hs.2⟩, fun h ↦ ⟨h.1, (hint_G₁ ▸ hq_int).2⟩⟩
      by_cases hs_mem : s ∈ Ioo u₀ 1
      · have hq_mem := hmem_iff.mpr hs_mem
        simp only [φ_I, piecewise_eq_of_mem _ _ _ hq_mem, indicator_of_mem hs_mem,
          ← (hb_props _ hq_mem).1]
        obtain ⟨hv_mem, _, _⟩ := hv_spec s hs_mem
        have hv01 : v s ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hv_mem.1, hv_mem.2⟩
        have hS_v : F.survivalFn (F.quantileFn (v s)) = 1 - v s := by
          change 1 - F.cdfFn (F.quantileFn (v s)) = 1 - v s
          rw [F.cdfFn_quantileFn ⟨hv01.1.le, hv01.2⟩]
        dsimp only [y]
        rw [hcdf_q, hS_v]; ring
      · have hq_nmem : G₁.quantileFn s ∉ Ioo x₀ B := mt hmem_iff.mp hs_mem
        simp [φ_I, piecewise_eq_of_notMem _ _ _ hq_nmem, indicator_of_notMem hs_mem]
    rw [setIntegral_congr_fun measurableSet_Ioo hfun_u, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left hu₀_Ico.1),
      intervalIntegral.integral_of_le hu₀_Ico.2.le, integral_Ioc_eq_integral_Ioo]
  exact ⟨hadm, hx₀_ho, hx₀_cdf, hx₀_iff,
    fun x hx ↦ ⟨(hy_props x hx).1, (hy_props x hx).2, (hb_props x hx).1, (hb_props x hx).2⟩,
    hdis_u.trans (hquant_I.symm.trans htype_I)⟩

/-! ## 2. Lower-Endpoint Integrability and Exact Cutoff Alignment -/

private theorem lower_integrability_of_finite_lowerLimit (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    (hne_bot : lowerMatchingLimit F.quantileFn ≠ ⊥) :
    let B := F.θMax.toReal
    let x_m := F.quantileFn (1 / 2)
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let R_η : ℝ → ℝ → ℝ := fun η x ↦ Real.log (F.survivalFn x / (F_can η).survivalFn x)
    let J_η : ℝ → ℝ → ℝ := fun η x ↦
      R_η η x / x - ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
    Tendsto (fun x ↦ F.cdfFn x / x) (𝓝[>] F.θMin) (𝓝 0) ∧
      IntegrableOn (fun t ↦ F.cdfFn t / t ^ 2) (Ioo F.θMin x_m) volume ∧
      IntegrableOn (fun t ↦ d t / t ^ 2) (Ioo F.θMin B) volume ∧
      ∃ g_dom : ℝ → ℝ,
        IntegrableOn g_dom (Ioo F.θMin B) volume ∧
        ∀ η ∈ Ioo (-ηBar) ηBar,
          IntegrableOn (fun t ↦ R_η η t / t ^ 2) (Ioo F.θMin B) volume ∧
          (∀ t ∈ Ioo F.θMin B, |R_η η t / t ^ 2| ≤ |η| * g_dom t) ∧
          Tendsto (J_η η) (𝓝[>] F.θMin) (𝓝 (-∫ t in Ioo F.θMin B, R_η η t / t ^ 2)) := by
  intro B x_m D d R_η J_η
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hx_m_int : x_m ∈ F.interiorInterval :=
    F.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hx_m_Ioo : x_m ∈ Ioo F.θMin B := hint_F ▸ hx_m_int
  have hx_m_pos : 0 < x_m := F.θMin_nonneg.trans_lt hx_m_Ioo.1
  obtain ⟨_, _, hL_mono, hL_tendsto_min, hshift_props⟩ :=
    type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  let L_F : ℝ → ℝ := fun x ↦ ∫ t in x_m..x, F.f t / (t * F.survivalFn t)
  -- Step 1: `lowerMatchingLimit ≠ ⊥` implies `IntegrableOn (fun t ↦ F.f t / t) (Ioo F.θMin x_m)`
  have hlim_ne_top : lowerMatchingLimit F.quantileFn ≠ ⊤ := by unfold lowerMatchingLimit; simp
  let ℓ₀ := (lowerMatchingLimit F.quantileFn).toReal
  have hcoe_ℓ₀ : (ℓ₀ : EReal) = lowerMatchingLimit F.quantileFn :=
    EReal.coe_toReal hlim_ne_top hne_bot
  have hL_lim_real : Tendsto L_F (𝓝[>] F.θMin) (𝓝 ℓ₀) :=
    EReal.tendsto_coe.mp (hcoe_ℓ₀ ▸ hL_tendsto_min)
  have hL_ge_ℓ₀ : ∀ z ∈ Ioo F.θMin x_m, ℓ₀ ≤ L_F z := by
    intro z hz
    have hz_int : z ∈ F.interiorInterval := hint_F.symm ▸ ⟨hz.1, hz.2.trans hx_m_Ioo.2⟩
    refine le_of_tendsto hL_lim_real ?_
    filter_upwards [Ioo_mem_nhdsGT hz.1] with w hw
    have hw_int : w ∈ F.interiorInterval :=
      hint_F.symm ▸ ⟨hw.1, (hw.2.trans hz.2).trans hx_m_Ioo.2⟩
    exact (hL_mono hw_int hz_int hw.2).le
  have hft_int : IntegrableOn (fun t ↦ F.f t / t) (Ioo F.θMin x_m) volume := by
    have hsub : Ioo F.θMin x_m ⊆ F.interiorInterval := fun t ht ↦
      hint_F.symm ▸ ⟨ht.1, ht.2.trans hx_m_Ioo.2⟩
    have hcont_ft : ContinuousOn (fun t ↦ F.f t / t) (Ioo F.θMin x_m) :=
      (F.f_continuousOn.mono hsub).div continuousOn_id fun t ht ↦
        (F.θMin_nonneg.trans_lt ht.1).ne'
    refine ⟨hcont_ft.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hcov : AECover (volume.restrict (Ioo F.θMin x_m)) (𝓝[>] F.θMin)
        (fun z ↦ Ioo z x_m) :=
      aecover_Ioo_of_Ioo (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    have hlin := hcov.lintegral_tendsto_of_countably_generated
      (continuous_enorm.measurable.comp_aemeasurable (hcont_ft.aemeasurable measurableSet_Ioo))
    have hle_ℓ₀ : ∫⁻ t in Ioo F.θMin x_m, ‖F.f t / t‖ₑ ≤ ENNReal.ofReal (-ℓ₀) := by
      refine le_of_tendsto hlin ?_
      filter_upwards [Ioo_mem_nhdsGT hx_m_Ioo.1] with z hz
      have hsub_z : Ioo z x_m ⊆ Ioo F.θMin x_m := Ioo_subset_Ioo_left hz.1.le
      rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub_z]
      have hsub_int : Icc z x_m ⊆ F.interiorInterval := fun t ht ↦
        hint_F.symm ▸ ⟨hz.1.trans_le ht.1, ht.2.trans_lt hx_m_Ioo.2⟩
      have hcont_z : ContinuousOn (fun t ↦ F.f t / t) (Icc z x_m) :=
        (F.f_continuousOn.mono hsub_int).div continuousOn_id fun t ht ↦
          (F.θMin_nonneg.trans_lt (hz.1.trans_le ht.1)).ne'
      have hint_z : IntegrableOn (fun t ↦ F.f t / t) (Ioo z x_m) volume :=
        hcont_z.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hnn_z : 0 ≤ᵐ[volume.restrict (Ioo z x_m)] fun t ↦ F.f t / t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact div_nonneg (F.f_pos t (hsub (hsub_z ht)).1 (hsub (hsub_z ht)).2).le
          (F.θMin_nonneg.trans_lt (hz.1.trans ht.1)).le
      have hcongr : (fun t ↦ ‖F.f t / t‖ₑ) =ᵐ[volume.restrict (Ioo z x_m)]
          fun t ↦ ENNReal.ofReal (F.f t / t) := by
        filter_upwards [hnn_z] with t ht using Real.enorm_eq_ofReal ht
      simp only [Function.comp_apply]
      rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_z hnn_z]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcont_L : ContinuousOn (fun t ↦ F.f t / (t * F.survivalFn t)) (Icc z x_m) :=
        (F.f_continuousOn.mono hsub_int).div
          (continuousOn_id.mul F.continuous_survivalFn.continuousOn) fun t ht ↦
          (mul_pos (F.θMin_nonneg.trans_lt (hz.1.trans_le ht.1))
            (F.survivalFn_pos (hsub_int ht).2)).ne'
      have hint_L : IntegrableOn (fun t ↦ F.f t / (t * F.survivalFn t)) (Ioo z x_m) volume :=
        hcont_L.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hL_neg : ∫ t in Ioo z x_m, F.f t / (t * F.survivalFn t) = -L_F z := by
        dsimp only [L_F]
        rw [intervalIntegral.integral_symm, neg_neg, intervalIntegral.integral_of_le hz.2.le,
          integral_Ioc_eq_integral_Ioo]
      calc ∫ t in Ioo z x_m, F.f t / t
          ≤ ∫ t in Ioo z x_m, F.f t / (t * F.survivalFn t) := by
            refine setIntegral_mono_on hint_z hint_L measurableSet_Ioo fun t ht ↦ ?_
            have ht_int := hsub (hsub_z ht)
            have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht_int.1
            have hS_pos := F.survivalFn_pos ht_int.2
            have hS_le1 : F.survivalFn t ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ t)
            exact div_le_div_of_nonneg_left (F.f_pos t ht_int.1 ht_int.2).le
              (mul_pos ht_pos hS_pos) ((mul_le_mul_of_nonneg_left hS_le1 ht_pos.le).trans_eq
                (mul_one t))
        _ = -L_F z := hL_neg
        _ ≤ -ℓ₀ := neg_le_neg (hL_ge_ℓ₀ z hz)
    exact lt_of_le_of_lt hle_ℓ₀ ENNReal.ofReal_lt_top
  -- Step 2: `F.cdfFn x / x → 0` as `x ↓ F.θMin`
  have hcdf_div_lim : Tendsto (fun x ↦ F.cdfFn x / x) (𝓝[>] F.θMin) (𝓝 0) := by
    have htail0 : Tendsto
        (fun x ↦ ∫ t in Ioo F.θMin x_m, (Ioo F.θMin x).indicator (fun t ↦ F.f t / t) t)
        (𝓝[>] F.θMin) (𝓝 (∫ _ in Ioo F.θMin x_m, (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ ‖F.f t / t‖)
        (Eventually.of_forall fun _ ↦ hft_int.aestronglyMeasurable.indicator measurableSet_Ioo)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ t)
        hft_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx
      exact (indicator_of_notMem (fun h ↦ not_lt_of_ge h.2.le hx.2) _).symm
    rw [integral_zero] at htail0
    refine squeeze_zero' ?_ ?_ htail0
    · filter_upwards [Ioo_mem_nhdsGT hx_m_Ioo.1] with x hx
      exact div_nonneg (ProbabilityTheory.cdf_nonneg F.μ x) (F.θMin_nonneg.trans_lt hx.1).le
    · filter_upwards [Ioo_mem_nhdsGT hx_m_Ioo.1] with x hx
      have hx_pos : 0 < x := F.θMin_nonneg.trans_lt hx.1
      have hsub_x : Ioo F.θMin x ⊆ Ioo F.θMin x_m := Ioo_subset_Ioo_right hx.2.le
      have hcdf_eq : F.cdfFn x / x = ∫ t in Ioo F.θMin x, F.f t / x := by
        have hx_supp : x ∈ F.supportInterval :=
          ⟨hx.1.le, (ofReal_lt_θMax_iff F hMax).mpr (hx.2.trans hx_m_Ioo.2) |>.le⟩
        rw [F.cdfFn_eq_integral hx_supp, intervalIntegral.integral_of_le hx.1.le,
          integral_Ioc_eq_integral_Ioo, integral_div]
      rw [hcdf_eq, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_x]
      refine setIntegral_mono_on
        ((F.integrableOn_f.mono_set fun t ht ↦
          hint_F.symm ▸ ⟨ht.1, (ht.2.trans hx.2).trans hx_m_Ioo.2⟩).div_const x)
        (hft_int.mono_set hsub_x) measurableSet_Ioo fun t ht ↦ ?_
      have ht_int : t ∈ F.interiorInterval :=
        hint_F.symm ▸ ⟨ht.1, (ht.2.trans hx.2).trans hx_m_Ioo.2⟩
      exact div_le_div_of_nonneg_left (F.f_pos t ht_int.1 ht_int.2).le
        (F.θMin_nonneg.trans_lt ht.1) ht.2.le
  -- Step 3: `IntegrableOn (fun t ↦ F.cdfFn t / t ^ 2) (Ioo F.θMin x_m)` via Tonelli
  have hcdf_inv2_int : IntegrableOn (fun t ↦ F.cdfFn t / t ^ 2) (Ioo F.θMin x_m) volume := by
    classical
    have hcont_c2 : ContinuousOn (fun t ↦ F.cdfFn t / t ^ 2) (Ioo F.θMin x_m) :=
      F.continuous_cdfFn.continuousOn.div (continuousOn_id.pow 2) fun t ht ↦
        pow_ne_zero 2 (F.θMin_nonneg.trans_lt ht.1).ne'
    refine ⟨hcont_c2.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    let mI := volume.restrict (Ioo F.θMin x_m)
    let cf := (Ioo F.θMin x_m).piecewise F.f (fun _ ↦ 0)
    have hsub_m : Ioo F.θMin x_m ⊆ F.interiorInterval := fun t ht ↦
      hint_F.symm ▸ ⟨ht.1, ht.2.trans hx_m_Ioo.2⟩
    have hcf_meas : Measurable cf :=
      (F.f_continuousOn.mono hsub_m).measurable_piecewise continuousOn_const measurableSet_Ioo
    let Ker : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.1 < p.2}.indicator
      (fun p ↦ ENNReal.ofReal (cf p.1 / p.2 ^ 2))
    have hKer_meas : Measurable Ker :=
      (ENNReal.measurable_ofReal.comp
        ((hcf_meas.comp measurable_fst).div (measurable_snd.pow_const 2))).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    have hslice_t : ∀ t ∈ Ioo F.θMin x_m,
        ‖F.cdfFn t / t ^ 2‖ₑ = ∫⁻ u, Ker (u, t) ∂mI := by
      intro t ht
      have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht.1
      have ht_supp : t ∈ F.supportInterval :=
        ⟨ht.1.le, (ofReal_lt_θMax_iff F hMax).mpr (ht.2.trans hx_m_Ioo.2) |>.le⟩
      have hsub_t : Ioo F.θMin t ⊆ Ioo F.θMin x_m := Ioo_subset_Ioo_right ht.2.le
      have hind : ∀ u ∈ Ioo F.θMin x_m, Ker (u, t) =
          (Iio t).indicator (fun u ↦ ENNReal.ofReal (F.f u / t ^ 2)) u := fun u hu ↦ by
        by_cases hut : u < t <;> simp [Ker, hut, cf, piecewise_eq_of_mem _ _ _ hu]
      have hset : Iio t ∩ Ioo F.θMin x_m = Ioo F.θMin t := by
        ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans ht.2⟩⟩
      have hnn_u : 0 ≤ᵐ[volume.restrict (Ioo F.θMin t)] fun u ↦ F.f u / t ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hu_int := hsub_m (hsub_t hu)
        exact div_nonneg (F.f_pos u hu_int.1 hu_int.2).le (sq_nonneg t)
      have hint_u : IntegrableOn (fun u ↦ F.f u / t ^ 2) (Ioo F.θMin t) volume :=
        (F.integrableOn_f.mono_set (hsub_t.trans hsub_m)).div_const (t ^ 2)
      rw [setLIntegral_congr_fun measurableSet_Ioo hind, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, hset,
        ← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, integral_div,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
        ← F.cdfFn_eq_integral ht_supp]
      exact Real.enorm_eq_ofReal (div_nonneg (ProbabilityTheory.cdf_nonneg F.μ t) (sq_nonneg t))
    have hae_t : (fun t ↦ ‖F.cdfFn t / t ^ 2‖ₑ) =ᵐ[mI] fun t ↦ ∫⁻ u, Ker (u, t) ∂mI := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hslice_t t ht
    change (∫⁻ t, ‖F.cdfFn t / t ^ 2‖ₑ ∂mI) < ⊤
    rw [lintegral_congr_ae hae_t, ← lintegral_prod_symm _ hKer_meas.aemeasurable,
      lintegral_prod _ hKer_meas.aemeasurable]
    have hslice_u : (fun u ↦ ∫⁻ t, Ker (u, t) ∂mI) ≤ᵐ[mI] fun u ↦ ‖F.f u / u‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_pos : 0 < u := F.θMin_nonneg.trans_lt hu.1
      have hu_int := hsub_m hu
      have hf_nn : 0 ≤ F.f u := (F.f_pos u hu_int.1 hu_int.2).le
      have hind : ∀ t ∈ Ioo F.θMin x_m, Ker (u, t) =
          (Ioi u).indicator (fun t ↦ ENNReal.ofReal (F.f u / t ^ 2)) t := fun t _ ↦ by
        by_cases hut : u < t <;> simp [Ker, hut, cf, piecewise_eq_of_mem _ _ _ hu]
      have hset : Ioi u ∩ Ioo F.θMin x_m = Ioo u x_m := by
        ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hu.1.trans h.1, h.2⟩⟩
      have hcont_inv2 : ContinuousOn (fun t : ℝ ↦ F.f u / t ^ 2) (Icc u x_m) :=
        continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
          pow_ne_zero 2 (hu_pos.trans_le ht.1).ne'
      have hint_t : IntegrableOn (fun t : ℝ ↦ F.f u / t ^ 2) (Ioo u x_m) volume :=
        hcont_inv2.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hnn_t : 0 ≤ᵐ[volume.restrict (Ioo u x_m)] fun t : ℝ ↦ F.f u / t ^ 2 :=
        Eventually.of_forall fun t ↦ div_nonneg hf_nn (sq_nonneg t)
      have hftc : ∫ t in u..x_m, F.f u / t ^ 2 = F.f u * (1 / u - 1 / x_m) := by
        have hd : ∀ t ∈ [[u, x_m]], HasDerivAt (fun z ↦ -F.f u / z) (F.f u / t ^ 2) t := by
          intro t ht
          rw [uIcc_of_le hu.2.le] at ht
          have ht_pos : 0 < t := hu_pos.trans_le ht.1
          exact ((hasDerivAt_inv ht_pos.ne').const_mul (-F.f u)).congr_of_eventuallyEq
            (Eventually.of_forall fun z ↦ by ring) |>.congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (uIcc_of_le hu.2.le ▸ hcont_inv2).intervalIntegrable]
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioo hind, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hset,
        ← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hu.2.le, hftc,
        Real.enorm_eq_ofReal (div_nonneg hf_nn hu_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub_le : 1 / u - 1 / x_m ≤ 1 / u := sub_le_self _ (one_div_nonneg.mpr hx_m_pos.le)
      calc F.f u * (1 / u - 1 / x_m) ≤ F.f u * (1 / u) :=
            mul_le_mul_of_nonneg_left hsub_le hf_nn
        _ = F.f u / u := by ring
    exact lt_of_le_of_lt (lintegral_mono_ae hslice_u) hft_int.2
  -- Step 4: Dominating function `g_dom` on `Ioo F.θMin B`
  let g_dom : ℝ → ℝ := fun t ↦ if t < x_m then 4 * K * (F.cdfFn t / t ^ 2) else 2 * K / x_m ^ 2
  have hg_dom_int : IntegrableOn g_dom (Ioo F.θMin B) volume := by
    have hunion : Ioo F.θMin B = Ioo F.θMin x_m ∪ Ico x_m B :=
      (Ioo_union_Ico_eq_Ioo hx_m_Ioo.1 hx_m_Ioo.2.le).symm
    rw [hunion, integrableOn_union]
    refine ⟨IntegrableOn.congr_fun (hcdf_inv2_int.const_mul (4 * K))
        (fun t ht ↦ (if_pos ht.2).symm) measurableSet_Ioo, ?_⟩
    have hfin : volume (Ico x_m B) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    exact IntegrableOn.congr_fun (integrableOn_const (C := 2 * K / x_m ^ 2) (hs := hfin.ne))
      (fun t ht ↦ (if_neg (not_lt.mpr ht.1)).symm) measurableSet_Ico
  have hS_ge_half : ∀ t ∈ Ioo F.θMin x_m, (1 / 2 : ℝ) ≤ F.survivalFn t := by
    intro t ht
    have hcdf_xm : F.cdfFn x_m = 1 / 2 := F.cdfFn_quantileFn (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hle : F.cdfFn t ≤ F.cdfFn x_m := (cdf F.μ).mono ht.2.le
    change (1 / 2 : ℝ) ≤ 1 - F.cdfFn t
    linarith
  have hd_le_gdom : ∀ t ∈ Ioo F.θMin B, |d t / t ^ 2| ≤ g_dom t := by
    intro t ht
    have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ht
    have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht.1
    have hS_pos := F.survivalFn_pos ht_int.2
    rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
    dsimp only [g_dom, d]
    split_ifs with hlt
    · have hS_half := hS_ge_half t ⟨ht.1, hlt⟩
      have hD_lo := (hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).1
      have hd_le : |D t / F.survivalFn t| ≤ 2 * K * F.cdfFn t := by
        rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
        calc |D t| ≤ K * F.cdfFn t := hD_lo
          _ = 2 * K * F.cdfFn t * (1 / 2) := by ring
          _ ≤ 2 * K * F.cdfFn t * F.survivalFn t :=
              mul_le_mul_of_nonneg_left hS_half
                (mul_nonneg (by positivity) (ProbabilityTheory.cdf_nonneg F.μ t))
      calc |D t / F.survivalFn t| / t ^ 2 ≤ (2 * K * F.cdfFn t) / t ^ 2 :=
            div_le_div_of_nonneg_right hd_le (sq_nonneg t)
        _ = 2 * (K * (F.cdfFn t / t ^ 2)) := by ring
        _ ≤ 4 * (K * (F.cdfFn t / t ^ 2)) := by
            have hnn : 0 ≤ K * (F.cdfFn t / t ^ 2) :=
              mul_nonneg hK (div_nonneg (ProbabilityTheory.cdf_nonneg F.μ t) (sq_nonneg t))
            linarith
        _ = 4 * K * (F.cdfFn t / t ^ 2) := by ring
    · have hge : x_m ≤ t := not_lt.mp hlt
      have hd_le_K : |D t / F.survivalFn t| ≤ K := by
        rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
        exact (hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).2
      calc |D t / F.survivalFn t| / t ^ 2 ≤ K / x_m ^ 2 :=
            div_le_div₀ hK hd_le_K (sq_pos_of_pos hx_m_pos) (pow_le_pow_left₀ hx_m_pos.le hge 2)
        _ ≤ 2 * (K / x_m ^ 2) := by
            have hnn : 0 ≤ K / x_m ^ 2 := div_nonneg hK (sq_nonneg x_m)
            linarith
        _ = 2 * K / x_m ^ 2 := by ring
  have hd_inv2_int : IntegrableOn (fun t ↦ d t / t ^ 2) (Ioo F.θMin B) volume := by
    have hcont_d : ContinuousOn (fun t ↦ d t / t ^ 2) (Ioo F.θMin B) :=
      ((hD_cont.mono fun t ht ↦ ⟨(hint_F.symm ▸ ht).1.le, (hint_F.symm ▸ ht).2.le⟩).div
        F.continuous_survivalFn.continuousOn fun t ht ↦
          (F.survivalFn_pos (hint_F.symm ▸ ht).2).ne').div
        (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (F.θMin_nonneg.trans_lt ht.1).ne'
    refine hg_dom_int.mono' (hcont_d.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact hd_le_gdom t ht
  refine ⟨hcdf_div_lim, hcdf_inv2_int, hd_inv2_int, g_dom, hg_dom_int, fun η hη ↦ ?_⟩
  have hR_le_gdom : ∀ t ∈ Ioo F.θMin B, |R_η η t / t ^ 2| ≤ |η| * g_dom t := by
    intro t ht
    have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ht
    have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht.1
    have hS_pos := F.survivalFn_pos ht_int.2
    have hR_pt := (hshift_props η hη t ht_int).1
    rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
    dsimp only [g_dom]
    split_ifs with hlt
    · have hS_half := hS_ge_half t ⟨ht.1, hlt⟩
      have hd_le : |d t| ≤ 2 * K * F.cdfFn t := by
        dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
        calc |D t| ≤ K * F.cdfFn t := (hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).1
          _ = 2 * K * F.cdfFn t * (1 / 2) := by ring
          _ ≤ 2 * K * F.cdfFn t * F.survivalFn t :=
              mul_le_mul_of_nonneg_left hS_half
                (mul_nonneg (by positivity) (ProbabilityTheory.cdf_nonneg F.μ t))
      calc |R_η η t| / t ^ 2 ≤ (2 * |η| * |d t|) / t ^ 2 :=
            div_le_div_of_nonneg_right hR_pt (sq_nonneg t)
        _ ≤ (2 * |η| * (2 * K * F.cdfFn t)) / t ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by positivity))
              (sq_nonneg t)
        _ = |η| * (4 * K * (F.cdfFn t / t ^ 2)) := by ring
    · have hge : x_m ≤ t := not_lt.mp hlt
      have hd_le_K : |d t| ≤ K := by
        dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
        exact (hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).2
      calc |R_η η t| / t ^ 2 ≤ (2 * |η| * K) / x_m ^ 2 :=
            div_le_div₀ (by positivity)
              (hR_pt.trans (mul_le_mul_of_nonneg_left hd_le_K (by positivity)))
              (sq_pos_of_pos hx_m_pos) (pow_le_pow_left₀ hx_m_pos.le hge 2)
        _ = |η| * (2 * K / x_m ^ 2) := by ring
  have hR_int_all : IntegrableOn (fun t ↦ R_η η t / t ^ 2) (Ioo F.θMin B) volume := by
    have hR_cont : ContinuousOn (R_η η) (Ioo F.θMin B) := by
      refine ContinuousOn.log
        (F.continuous_survivalFn.continuousOn.div (F_can η).continuous_survivalFn.continuousOn
          fun t ht ↦ ?_) fun t ht ↦ ?_
      · have hp : 0 < (F_can η).survivalFn t := by
          linarith [(hf_surv_bounds η hη t (hint_F.symm ▸ ht)).2.2.1,
            F.survivalFn_pos (hint_F.symm ▸ ht).2]
        exact hp.ne'
      · have hp : 0 < (F_can η).survivalFn t := by
          linarith [(hf_surv_bounds η hη t (hint_F.symm ▸ ht)).2.2.1,
            F.survivalFn_pos (hint_F.symm ▸ ht).2]
        exact (div_pos (F.survivalFn_pos (hint_F.symm ▸ ht).2) hp).ne'
    refine (hg_dom_int.const_mul |η|).mono'
      ((hR_cont.div (continuousOn_id.pow 2) fun t ht ↦
        pow_ne_zero 2 (F.θMin_nonneg.trans_lt ht.1).ne').aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact hR_le_gdom t ht
  have hRx_lim : Tendsto (fun x ↦ R_η η x / x) (𝓝[>] F.θMin) (𝓝 0) := by
    have hub : Tendsto (fun x ↦ (4 * |η| * K) * (F.cdfFn x / x)) (𝓝[>] F.θMin) (𝓝 0) := by
      simpa using hcdf_div_lim.const_mul (4 * |η| * K)
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [Ioo_mem_nhdsGT hx_m_Ioo.1] with x hx
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ ⟨hx.1, hx.2.trans hx_m_Ioo.2⟩
    have hx_pos : 0 < x := F.θMin_nonneg.trans_lt hx.1
    have hS_pos := F.survivalFn_pos hx_int.2
    have hS_half := hS_ge_half x hx
    have hd_le : |d x| ≤ 2 * K * F.cdfFn x := by
      dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
      calc |D x| ≤ K * F.cdfFn x := (hD_bounds x ⟨hx_int.1.le, hx_int.2.le⟩).1
        _ = 2 * K * F.cdfFn x * (1 / 2) := by ring
        _ ≤ 2 * K * F.cdfFn x * F.survivalFn x :=
            mul_le_mul_of_nonneg_left hS_half
              (mul_nonneg (by positivity) (ProbabilityTheory.cdf_nonneg F.μ x))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx_pos]
    calc |R_η η x| / x ≤ (2 * |η| * (2 * K * F.cdfFn x)) / x :=
          div_le_div_of_nonneg_right
            ((hshift_props η hη x hx_int).1.trans (mul_le_mul_of_nonneg_left hd_le (by positivity)))
            hx_pos.le
      _ = (4 * |η| * K) * (F.cdfFn x / x) := by ring
  have htail_lim : Tendsto
      (fun x ↦ ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2)
      (𝓝[>] F.θMin) (𝓝 (∫ t in Ioo F.θMin B, R_η η t / t ^ 2)) := by
    have hdct : Tendsto
        (fun x ↦ ∫ t in Ioo F.θMin B, (Ioi x).indicator (fun t ↦ R_η η t / t ^ 2) t)
        (𝓝[>] F.θMin) (𝓝 (∫ t in Ioo F.θMin B, R_η η t / t ^ 2)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ ‖R_η η t / t ^ 2‖)
        (Eventually.of_forall fun _ ↦ hR_int_all.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ t)
        hR_int_all.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx
      exact (indicator_of_mem (show t ∈ Ioi x from hx.2) (fun t ↦ R_η η t / t ^ 2)).symm
    refine hdct.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx_m_Ioo.1] with x hx
    rw [upperTailSet_eq_Ioo F hMax x, setIntegral_indicator measurableSet_Ioi]
    have hinter : Ioo F.θMin B ∩ Ioi x = Ioo x B := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hx.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [hinter]
  have hJ_lim : Tendsto (J_η η) (𝓝[>] F.θMin) (𝓝 (-∫ t in Ioo F.θMin B, R_η η t / t ^ 2)) := by
    simpa [J_η] using hRx_lim.sub htail_lim
  exact ⟨hR_int_all, hR_le_gdom, hJ_lim⟩

private theorem cutoff_alignment_seq (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    {η_seq a_seq : ℕ → ℝ}
    (hη_mem : ∀ n, η_seq n ∈ Ioo (0 : ℝ) ηBar)
    (hη_lim : Tendsto η_seq atTop (𝓝 0))
    (ha_lim : Tendsto a_seq atTop (𝓝 0)) :
    let D := directionCdfShift F δ
    let κ_seq : ℕ → ℝ := fun n ↦ matchingShift (F_can (η_seq n)).quantileFn F.quantileFn
    let x₀_seq : ℕ → ℝ := fun n ↦
      (F_can (η_seq n)).quantileFn
        (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn (κ_seq n + a_seq n))
    ∃ (j_seq : ℕ → ℝ) (j_star : ℝ) (C_j : ℝ),
      0 ≤ C_j ∧
      Tendsto x₀_seq atTop (𝓝 F.θMin) ∧
      Tendsto (fun n ↦ j_seq n / η_seq n) atTop (𝓝 j_star) ∧
      (∀ n, |j_seq n| ≤ C_j * η_seq n) ∧
      Tendsto (fun n ↦ a_seq n + j_seq n) atTop (𝓝 0) ∧
      (∀ n, F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (a_seq n + j_seq n)) =
        x₀_seq n) ∧
      (0 < F.θMin → j_star = -∫ t in F.interiorInterval, D t / (t ^ 2 * F.survivalFn t)) := by
  intro D κ_seq x₀_seq
  let B := F.θMax.toReal
  let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
  let R_η : ℝ → ℝ → ℝ := fun η x ↦ Real.log (F.survivalFn x / (F_can η).survivalFn x)
  let J_η : ℝ → ℝ → ℝ := fun η x ↦
    R_η η x / x - ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hθ_lt_B : F.θMin < B := θMin_lt_toReal_θMax F hMax
  have hx_m_int : F.quantileFn (1 / 2) ∈ F.interiorInterval :=
    F.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hx_m_Ioo : F.quantileFn (1 / 2) ∈ Ioo F.θMin B := hint_F ▸ hx_m_int
  let L_F : ℝ → ℝ := fun x ↦ ∫ t in F.quantileFn (1 / 2)..x, F.f t / (t * F.survivalFn t)
  obtain ⟨hL_deriv_eq, _, hL_mono, hL_tendsto_min, hshift_props⟩ :=
    type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  have hη_Ioo : ∀ n, η_seq n ∈ Ioo (-ηBar) ηBar := fun n ↦
    ⟨(neg_lt_zero.mpr hηBar_pos).trans (hη_mem n).1, (hη_mem n).2⟩
  -- Cutoff characterizations from `shiftedDisaster_type_formula`
  have hdis_n : ∀ n, x₀_seq n ∈ Ico F.θMin B ∧
      ∀ x ∈ Ioo F.θMin B,
        (x₀_seq n < x ↔
          lowerMatchingLimit F.quantileFn < ((L_F x + a_seq n + J_η (η_seq n) x : ℝ) : EReal)) := by
    intro n
    have hfp := shiftedDisaster_type_formula (F_can (η_seq n)) F
      (hF_can _ (hη_Ioo n)).2.1 (hF_can _ (hη_Ioo n)).2.2.1 hMax (κ_seq n + a_seq n)
    refine ⟨hfp.2.1, fun x hx ↦ ?_⟩
    rw [hfp.2.2.2.1 x hx]
    have hid := (hshift_props (η_seq n) (hη_Ioo n) x (hint_F.symm ▸ hx)).2.2.2.2.2
    have hrew : matchingIndex (F_can (η_seq n)).quantileFn ((F_can (η_seq n)).cdfFn x) +
          (κ_seq n + a_seq n) = L_F x + a_seq n + J_η (η_seq n) x := by
      dsimp only [κ_seq, L_F, J_η, R_η] at hid ⊢
      linarith
    rw [hrew]
  -- 1. Prove `x₀_seq → F.θMin`
  have hx₀_lim : Tendsto x₀_seq atTop (𝓝 F.θMin) := by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ Eventually.of_forall fun n ↦ hc.trans_le (hdis_n n).1.1, fun c hc ↦ ?_⟩
    let z := min ((F.θMin + c) / 2) (F.quantileFn (1 / 2))
    have hz_Ioo : z ∈ Ioo F.θMin B :=
      ⟨lt_min (by linarith) hx_m_Ioo.1, (min_le_right _ _).trans_lt hx_m_Ioo.2⟩
    have hz_lt_c : z < c := (min_le_left _ _).trans_lt (by linarith)
    have hz_pos : 0 < z := F.θMin_nonneg.trans_lt hz_Ioo.1
    have hlt_Lz : lowerMatchingLimit F.quantileFn < (L_F z : EReal) := by
      have hz_int : z ∈ F.interiorInterval := hint_F.symm ▸ hz_Ioo
      have hz' : (F.θMin + z) / 2 ∈ F.interiorInterval :=
        hint_F.symm ▸ ⟨by linarith [hz_Ioo.1], by linarith [hz_Ioo.1, hz_Ioo.2]⟩
      have hle_min : lowerMatchingLimit F.quantileFn ≤ (L_F ((F.θMin + z) / 2) : EReal) := by
        refine le_of_tendsto hL_tendsto_min ?_
        filter_upwards [Ioo_mem_nhdsGT (hint_F ▸ hz').1] with w hw
        have hw_int : w ∈ F.interiorInterval :=
          hint_F.symm ▸ ⟨hw.1, hw.2.trans (hint_F ▸ hz').2⟩
        exact EReal.coe_le_coe_iff.mpr (hL_mono hw_int hz' hw.2).le
      exact hle_min.trans_lt
        (EReal.coe_lt_coe_iff.mpr (hL_mono hz' hz_int (by linarith [hz_Ioo.1])))
    have hJz_lim : Tendsto (fun n ↦ J_η (η_seq n) z) atTop (𝓝 0) := by
      have hub : Tendsto (fun n ↦ (4 * K / z) * η_seq n) atTop (𝓝 0) := by
        simpa using hη_lim.const_mul (4 * K / z)
      refine squeeze_zero_norm (fun n ↦ ?_) hub
      have h4K := (hshift_props (η_seq n) (hη_Ioo n) z (hint_F.symm ▸ hz_Ioo)).2.2.2.1
      rw [abs_of_pos (hη_mem n).1] at h4K
      have hdiv_eq : |J_η (η_seq n) z| = |z * J_η (η_seq n) z| / z := by
        rw [abs_mul, abs_of_pos hz_pos, mul_div_cancel_left₀ _ hz_pos.ne']
      rw [Real.norm_eq_abs, hdiv_eq]
      exact (div_le_div_of_nonneg_right h4K hz_pos.le).trans_eq (by ring)
    have hsum_lim : Tendsto (fun n ↦ ((L_F z + a_seq n + J_η (η_seq n) z : ℝ) : EReal))
        atTop (𝓝 (L_F z : EReal)) := by
      have hr : Tendsto (fun n ↦ L_F z + a_seq n + J_η (η_seq n) z) atTop (𝓝 (L_F z)) := by
        simpa using ((tendsto_const_nhds (x := L_F z)).add ha_lim).add hJz_lim
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hr
    filter_upwards [hsum_lim.eventually (Ioi_mem_nhds hlt_Lz)] with n hn
    exact ((hdis_n n).2 z hz_Ioo |>.mpr hn).trans hz_lt_c
  -- Helper: when `0 < F.θMin`, `lowerMatchingLimit F.quantileFn ≠ ⊥`
  have hne_bot_of_θMin_pos : 0 < F.θMin → lowerMatchingLimit F.quantileFn ≠ ⊥ := by
    intro hθ_pos hbot
    have hSxm : 0 < F.survivalFn (F.quantileFn (1 / 2)) := F.survivalFn_pos hx_m_int.2
    let C_lb := -(1 / (F.θMin * F.survivalFn (F.quantileFn (1 / 2))))
    have hge : (C_lb : EReal) ≤ lowerMatchingLimit F.quantileFn := by
      refine ge_of_tendsto hL_tendsto_min ?_
      filter_upwards [Ioo_mem_nhdsGT hx_m_Ioo.1] with x hx
      rw [EReal.coe_le_coe_iff]
      have hsub_xm : Ioo x (F.quantileFn (1 / 2)) ⊆ F.interiorInterval := fun t ht ↦
        hint_F.symm ▸ ⟨hx.1.trans ht.1, ht.2.trans hx_m_Ioo.2⟩
      have hcont_xm : ContinuousOn (fun t ↦ F.f t / (t * F.survivalFn t))
          (Icc x (F.quantileFn (1 / 2))) :=
        (F.f_continuousOn.div (continuousOn_id.mul F.continuous_survivalFn.continuousOn) fun t ht ↦
          (mul_pos (hθ_pos.trans ht.1) (F.survivalFn_pos ht.2)).ne').mono fun t ht ↦ by
          change t ∈ F.interiorInterval
          rw [hint_F]
          exact ⟨hx.1.trans_le ht.1, ht.2.trans_lt hx_m_Ioo.2⟩
      have hLx : L_F x = -∫ t in Ioo x (F.quantileFn (1 / 2)), F.f t / (t * F.survivalFn t) := by
        dsimp only [L_F]
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.2.le,
          integral_Ioc_eq_integral_Ioo]
      have hint_le : ∫ t in Ioo x (F.quantileFn (1 / 2)), F.f t / (t * F.survivalFn t) ≤
          1 / (F.θMin * F.survivalFn (F.quantileFn (1 / 2))) := by
        have hf_le1 : ∫ t in Ioo x (F.quantileFn (1 / 2)), F.f t ≤ 1 := by
          calc ∫ t in Ioo x (F.quantileFn (1 / 2)), F.f t
              ≤ ∫ t in F.interiorInterval, F.f t :=
                setIntegral_mono_set F.integrableOn_f
                  (ae_restrict_iff' F.isOpen_interiorInterval.measurableSet |>.mpr
                    (Eventually.of_forall fun t ht ↦ (F.f_pos t ht.1 ht.2).le))
                  hsub_xm.eventuallyLE
            _ = 1 := F.integral_f_eq_one
        calc ∫ t in Ioo x (F.quantileFn (1 / 2)), F.f t / (t * F.survivalFn t)
            ≤ ∫ t in Ioo x (F.quantileFn (1 / 2)),
                F.f t / (F.θMin * F.survivalFn (F.quantileFn (1 / 2))) := by
              refine setIntegral_mono_on
                (hcont_xm.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
                ((F.integrableOn_f.mono_set hsub_xm).div_const _) measurableSet_Ioo fun t ht ↦ ?_
              have ht_int := hsub_xm ht
              have hSt_ge : F.survivalFn (F.quantileFn (1 / 2)) ≤ F.survivalFn t :=
                sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
              exact div_le_div_of_nonneg_left (F.f_pos t ht_int.1 ht_int.2).le
                (mul_pos hθ_pos hSxm)
                (mul_le_mul ht_int.1.le hSt_ge hSxm.le (hθ_pos.le.trans ht_int.1.le))
          _ = (∫ t in Ioo x (F.quantileFn (1 / 2)), F.f t) /
                (F.θMin * F.survivalFn (F.quantileFn (1 / 2))) := integral_div _ _
          _ ≤ 1 / (F.θMin * F.survivalFn (F.quantileFn (1 / 2))) :=
              div_le_div_of_nonneg_right hf_le1 (mul_pos hθ_pos hSxm).le
      change C_lb ≤ L_F x
      dsimp only [C_lb]; rw [hLx]; exact neg_le_neg hint_le
    rw [hbot] at hge
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hge)
  -- Split on `lowerMatchingLimit F.quantileFn = ⊥` vs `≠ ⊥`
  by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
  · refine ⟨fun _ ↦ 0, 0, 0, le_rfl, hx₀_lim, by simp,
      fun _ ↦ by simp, by simpa using ha_lim, fun n ↦ ?_,
      fun hθ ↦ absurd hbot (hne_bot_of_θMin_pos hθ)⟩
    have hfp0 := shiftedDisaster_type_formula F F rfl rfl hMax (a_seq n + 0)
    have hx₀_eq : x₀_seq n = F.θMin := by
      refine le_antisymm ?_ (hdis_n n).1.1
      by_contra hgt
      push Not at hgt
      let mid := (F.θMin + x₀_seq n) / 2
      have hmid_Ioo : mid ∈ Ioo F.θMin B :=
        ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith [(hdis_n n).1.2]⟩
      have hlt_x₀ : x₀_seq n < mid :=
        ((hdis_n n).2 mid hmid_Ioo).mpr (by rw [hbot]; exact EReal.bot_lt_coe _)
      dsimp [mid] at hlt_x₀; linarith
    have hx₀'_eq : F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (a_seq n + 0)) =
        F.θMin := by
      refine le_antisymm ?_ hfp0.2.1.1
      by_contra hgt
      push Not at hgt
      let x₀' := F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (a_seq n + 0))
      let mid := (F.θMin + x₀') / 2
      have hmid_Ioo : mid ∈ Ioo F.θMin B :=
        ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith [hfp0.2.1.2]⟩
      have hlt_x₀' : x₀' < mid :=
        (hfp0.2.2.2.1 mid hmid_Ioo).mpr (by rw [hbot]; exact EReal.bot_lt_coe _)
      dsimp [mid] at hlt_x₀'; linarith
    rw [hx₀_eq, hx₀'_eq]
  · -- Case `lowerMatchingLimit F.quantileFn ≠ ⊥`
    obtain ⟨hcdf_div_lim, _, hd_inv2_int, g_dom, hg_dom_int, hR_dom⟩ :=
      lower_integrability_of_finite_lowerLimit F δ hMax hK hηBar_pos hηBar_leK
        hδ_bdd hD_cont hD_bounds hF_can hbot
    have hlim_ne_top : lowerMatchingLimit F.quantileFn ≠ ⊤ := by unfold lowerMatchingLimit; simp
    let ℓ₀ := (lowerMatchingLimit F.quantileFn).toReal
    have hcoe_ℓ₀ : (ℓ₀ : EReal) = lowerMatchingLimit F.quantileFn :=
      EReal.coe_toReal hlim_ne_top hbot
    have hL_lim_real : Tendsto L_F (𝓝[>] F.θMin) (𝓝 ℓ₀) :=
      EReal.tendsto_coe.mp (hcoe_ℓ₀ ▸ hL_tendsto_min)
    let j_seq : ℕ → ℝ := fun n ↦
      if x₀_seq n = F.θMin then -∫ t in Ioo F.θMin B, R_η (η_seq n) t / t ^ 2
      else J_η (η_seq n) (x₀_seq n)
    let j_star : ℝ := -∫ t in Ioo F.θMin B, d t / t ^ 2
    -- Prove `j_seq n / η_seq n → j_star`
    have hj_quot : Tendsto (fun n ↦ j_seq n / η_seq n) atTop (𝓝 j_star) := by
      let term1 : ℕ → ℝ := fun n ↦
        if x₀_seq n = F.θMin then 0 else (R_η (η_seq n) (x₀_seq n) / η_seq n) / x₀_seq n
      let term2 : ℕ → ℝ := fun n ↦
        ∫ t in Ioo F.θMin B, (Ioi (x₀_seq n)).indicator
          (fun t ↦ (R_η (η_seq n) t / η_seq n) / t ^ 2) t
      have hj_eq : ∀ n, j_seq n / η_seq n = term1 n - term2 n := by
        intro n
        have hη_ne : η_seq n ≠ 0 := (hη_mem n).1.ne'
        dsimp only [j_seq, term1, term2]
        split_ifs with heq
        · rw [zero_sub, neg_div, ← integral_div]
          congr 1
          rw [setIntegral_indicator measurableSet_Ioi]
          have hinter : Ioo F.θMin B ∩ Ioi (x₀_seq n) = Ioo F.θMin B := by
            rw [heq]; exact inter_eq_left.mpr fun _ ht ↦ ht.1
          rw [hinter]
          exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
        · dsimp only [J_η]
          rw [sub_div, upperTailSet_eq_Ioo F hMax (x₀_seq n), ← integral_div,
            setIntegral_indicator measurableSet_Ioi]
          have hinter : Ioo F.θMin B ∩ Ioi (x₀_seq n) = Ioo (x₀_seq n) B := by
            ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
            exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨(hdis_n n).1.1.trans_lt h.1, h.2⟩, h.1⟩⟩
          rw [hinter]
          congr 1
          · ring
          · exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
      have hterm1_lim : Tendsto term1 atTop (𝓝 0) := by
        let ψ : ℝ → ℝ := fun x ↦ if x ≤ F.θMin then 0 else 4 * K * (F.cdfFn x / x)
        have hψ_lim : Tendsto ψ (𝓝[≥] F.θMin) (𝓝 0) := by
          rw [Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp
            (by simpa using hcdf_div_lim.const_mul (4 * K) :
              Tendsto (fun x ↦ 4 * K * (F.cdfFn x / x)) (𝓝[>] F.θMin) (𝓝 0)) ε hε
          refine ⟨δ₀, hδ₀_pos, fun x hx_ge hx_dist ↦ ?_⟩
          rcases (mem_Ici.mp hx_ge).eq_or_lt with rfl | hx_gt
          · simp [ψ, hε]
          · dsimp only [ψ]; rw [if_neg (not_le.mpr hx_gt)]
            exact hδ₀ hx_gt hx_dist
        have hx₀_ge : Tendsto x₀_seq atTop (𝓝[≥] F.θMin) :=
          tendsto_nhdsWithin_iff.mpr ⟨hx₀_lim, Eventually.of_forall fun n ↦ (hdis_n n).1.1⟩
        refine squeeze_zero_norm' ?_ (hψ_lim.comp hx₀_ge)
        filter_upwards [hx₀_lim.eventually (gt_mem_nhds hx_m_Ioo.1)] with n hx₀_lt_xm
        dsimp only [term1, ψ, Function.comp_apply]
        by_cases heq : x₀_seq n = F.θMin
        · rw [if_pos heq, norm_zero, if_pos heq.le]
        · have hgt : F.θMin < x₀_seq n := lt_of_le_of_ne (hdis_n n).1.1 (Ne.symm heq)
          rw [if_neg heq, if_neg (not_le.mpr hgt)]
          have hx₀_int : x₀_seq n ∈ F.interiorInterval :=
            hint_F.symm ▸ ⟨hgt, (hdis_n n).1.2⟩
          have hx₀_pos : 0 < x₀_seq n := F.θMin_nonneg.trans_lt hgt
          have hS_pos := F.survivalFn_pos hx₀_int.2
          have hS_half : (1 / 2 : ℝ) ≤ F.survivalFn (x₀_seq n) := by
            have hcdf_xm : F.cdfFn (F.quantileFn (1 / 2)) = 1 / 2 :=
              F.cdfFn_quantileFn (u := 1 / 2) ⟨by norm_num, by norm_num⟩
            have hle : F.cdfFn (x₀_seq n) ≤ F.cdfFn (F.quantileFn (1 / 2)) :=
              (cdf F.μ).mono hx₀_lt_xm.le
            change (1 / 2 : ℝ) ≤ 1 - F.cdfFn (x₀_seq n); linarith
          have hd_le : |d (x₀_seq n)| ≤ 2 * K * F.cdfFn (x₀_seq n) := by
            dsimp only [d]; rw [abs_div, abs_of_pos hS_pos, div_le_iff₀ hS_pos]
            calc |D (x₀_seq n)| ≤ K * F.cdfFn (x₀_seq n) :=
                  (hD_bounds _ ⟨hx₀_int.1.le, hx₀_int.2.le⟩).1
              _ = 2 * K * F.cdfFn (x₀_seq n) * (1 / 2) := by ring
              _ ≤ 2 * K * F.cdfFn (x₀_seq n) * F.survivalFn (x₀_seq n) :=
                  mul_le_mul_of_nonneg_left hS_half
                    (mul_nonneg (by positivity) (ProbabilityTheory.cdf_nonneg F.μ _))
          have hR_pt := (hshift_props (η_seq n) (hη_Ioo n) (x₀_seq n) hx₀_int).1
          rw [abs_of_pos (hη_mem n).1] at hR_pt
          rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (hη_mem n).1, abs_of_pos hx₀_pos]
          calc |R_η (η_seq n) (x₀_seq n)| / η_seq n / x₀_seq n
              ≤ (2 * η_seq n * (2 * K * F.cdfFn (x₀_seq n))) / η_seq n / x₀_seq n :=
                div_le_div_of_nonneg_right
                  (div_le_div_of_nonneg_right
                    (hR_pt.trans
                      (mul_le_mul_of_nonneg_left hd_le (mul_nonneg zero_le_two (hη_mem n).1.le)))
                    (hη_mem n).1.le) hx₀_pos.le
            _ = 4 * K * (F.cdfFn (x₀_seq n) / x₀_seq n) := by
                field_simp [(hη_mem n).1.ne', hx₀_pos.ne']; ring
      have hterm2_lim : Tendsto term2 atTop (𝓝 (∫ t in Ioo F.θMin B, d t / t ^ 2)) := by
        refine tendsto_integral_of_dominated_convergence g_dom (fun n ↦ ?_)
          hg_dom_int (fun n ↦ ?_) ?_
        · have hi := (hR_dom (η_seq n) (hη_Ioo n)).1
          have hi' : IntegrableOn (fun t ↦ (R_η (η_seq n) t / η_seq n) / t ^ 2)
              (Ioo F.θMin B) volume :=
            IntegrableOn.congr_fun (hi.div_const (η_seq n)) (fun t _ ↦ by ring) measurableSet_Ioo
          exact hi'.aestronglyMeasurable.indicator measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hbound := (hR_dom (η_seq n) (hη_Ioo n)).2.1 t ht
          rw [abs_of_pos (hη_mem n).1] at hbound
          refine (norm_indicator_le_norm_self _ t).trans ?_
          rw [Real.norm_eq_abs, show (R_η (η_seq n) t / η_seq n) / t ^ 2 =
            (R_η (η_seq n) t / t ^ 2) / η_seq n by ring,
            abs_div, abs_of_pos (hη_mem n).1, div_le_iff₀ (hη_mem n).1, mul_comm]
          exact hbound
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ht
          have hR_lim_t : Tendsto (fun n ↦ (R_η (η_seq n) t / η_seq n) / t ^ 2)
              atTop (𝓝 (d t / t ^ 2)) := by
            have hq : Tendsto (fun n ↦ R_η (η_seq n) t / η_seq n) atTop (𝓝 (d t)) := by
              rw [← tendsto_sub_nhds_zero_iff]
              have hub : Tendsto (fun n ↦ (2 * (d t) ^ 2) * η_seq n) atTop (𝓝 0) := by
                simpa using hη_lim.const_mul (2 * (d t) ^ 2)
              refine squeeze_zero_norm (fun n ↦ ?_) hub
              have hquad := (hshift_props (η_seq n) (hη_Ioo n) t ht_int).2.1
              have hηp := (hη_mem n).1
              rw [Real.norm_eq_abs,
                show R_η (η_seq n) t / η_seq n - d t =
                  (R_η (η_seq n) t - η_seq n * d t) / η_seq n by field_simp [hηp.ne'],
                abs_div, abs_of_pos hηp, div_le_iff₀ hηp]
              exact hquad.trans_eq (by ring)
            exact hq.div_const (t ^ 2)
          refine hR_lim_t.congr' ?_
          filter_upwards [hx₀_lim.eventually (gt_mem_nhds ht.1)] with n hn
          exact (indicator_of_mem (show t ∈ Ioi (x₀_seq n) from hn)
            (fun s ↦ (R_η (η_seq n) s / η_seq n) / s ^ 2)).symm
      simpa only [zero_sub, j_star] using (hterm1_lim.sub hterm2_lim).congr fun n ↦ (hj_eq n).symm
    -- Uniform bound `|j_seq n| ≤ C_j * η_seq n`
    have hCj_ex : ∃ C_j ≥ 0, ∀ n, |j_seq n| ≤ C_j * η_seq n := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hj_quot 1 zero_lt_one
      let S_fin : Finset ℝ := insert (|j_star| + 1)
        ((Finset.range N).image fun k ↦ |j_seq k / η_seq k|)
      let C_j := S_fin.max' (Finset.insert_nonempty _ _)
      have hCj_ge : |j_star| + 1 ≤ C_j := Finset.le_max' S_fin _ (Finset.mem_insert_self _ _)
      refine ⟨C_j, by linarith [abs_nonneg j_star], fun n ↦ ?_⟩
      have hq_le : |j_seq n / η_seq n| ≤ C_j := by
        by_cases hn : n < N
        · exact Finset.le_max' S_fin _
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
        · have hd := hN n (not_lt.mp hn)
          rw [Real.dist_eq] at hd
          have h1 : |j_seq n / η_seq n| ≤ |j_star| + 1 := by
            have := abs_sub_abs_le_abs_sub (j_seq n / η_seq n) j_star; linarith
          exact h1.trans hCj_ge
      rw [abs_div, abs_of_pos (hη_mem n).1, div_le_iff₀ (hη_mem n).1] at hq_le
      exact hq_le
    obtain ⟨C_j, hCj_nn, hCj_bdd⟩ := hCj_ex
    -- `a_seq n + j_seq n → 0`
    have hj_lim0 : Tendsto j_seq atTop (𝓝 0) := by
      have hmul := hj_quot.mul hη_lim
      simp only [mul_zero] at hmul
      exact hmul.congr fun n ↦ div_mul_cancel₀ _ (hη_mem n).1.ne'
    have hh_lim0 : Tendsto (fun n ↦ a_seq n + j_seq n) atTop (𝓝 0) := by
      simpa using ha_lim.add hj_lim0
    -- Exact cutoff alignment `x₀'_n = x₀_seq n`
    have halign : ∀ n,
        F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (a_seq n + j_seq n)) =
          x₀_seq n := by
      intro n
      let h_n := a_seq n + j_seq n
      let x₀' := F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn h_n)
      have hfp0 := shiftedDisaster_type_formula F F rfl rfl hMax h_n
      have hx₀'_iff : ∀ x ∈ Ioo F.θMin B, x₀' < x ↔ ℓ₀ < L_F x + h_n := by
        intro x hx
        rw [hfp0.2.2.2.1 x hx, ← hcoe_ℓ₀, EReal.coe_lt_coe_iff,
          (hL_deriv_eq x (hint_F.symm ▸ hx)).2]
      have hx₀_iff_real : ∀ x ∈ Ioo F.θMin B,
          x₀_seq n < x ↔ ℓ₀ < L_F x + a_seq n + J_η (η_seq n) x := by
        intro x hx
        rw [(hdis_n n).2 x hx, ← hcoe_ℓ₀, EReal.coe_lt_coe_iff]
      rcases (hdis_n n).1.1.eq_or_lt with heq | hgt
      · have heq' : x₀_seq n = F.θMin := heq.symm
        have hj_eq_n : j_seq n = -∫ t in Ioo F.θMin B, R_η (η_seq n) t / t ^ 2 := by
          dsimp only [j_seq]; exact if_pos heq'
        have hJ_lim_n := (hR_dom (η_seq n) (hη_Ioo n)).2.2
        rw [← hj_eq_n] at hJ_lim_n
        have hh_nn : 0 ≤ h_n := by
          have hsum_ge : ℓ₀ ≤ ℓ₀ + h_n := by
            have hlim_sum : Tendsto (fun x ↦ L_F x + a_seq n + J_η (η_seq n) x)
                (𝓝[>] F.θMin) (𝓝 (ℓ₀ + h_n)) := by
              simpa [h_n, add_assoc] using (hL_lim_real.add tendsto_const_nhds).add hJ_lim_n
            refine ge_of_tendsto hlim_sum ?_
            filter_upwards [Ioo_mem_nhdsGT hθ_lt_B] with x hx
            exact ((hx₀_iff_real x hx).mp (by rw [heq']; exact hx.1)).le
          linarith
        have hx₀'_eq : x₀' = F.θMin := by
          refine le_antisymm ?_ hfp0.2.1.1
          by_contra hgt'
          push Not at hgt'
          let mid := (F.θMin + x₀') / 2
          have hmid_Ioo : mid ∈ Ioo F.θMin B :=
            ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith [hfp0.2.1.2]⟩
          have hL_gt : ℓ₀ < L_F mid := by
            let mid' := (F.θMin + mid) / 2
            have hmid'_int : mid' ∈ F.interiorInterval :=
              hint_F.symm ▸ ⟨by dsimp [mid']; linarith [hmid_Ioo.1],
                by dsimp [mid']; linarith [hmid_Ioo.1, hmid_Ioo.2]⟩
            have hle : ℓ₀ ≤ L_F mid' := by
              refine le_of_tendsto hL_lim_real ?_
              filter_upwards [Ioo_mem_nhdsGT (hint_F ▸ hmid'_int).1] with w hw
              exact (hL_mono (hint_F.symm ▸ ⟨hw.1, hw.2.trans (hint_F ▸ hmid'_int).2⟩)
                hmid'_int hw.2).le
            exact hle.trans_lt (hL_mono hmid'_int (hint_F.symm ▸ hmid_Ioo)
              (by dsimp [mid']; linarith [hmid_Ioo.1]))
          have hlt_mid : x₀' < mid := (hx₀'_iff mid hmid_Ioo).mpr (by linarith)
          dsimp [mid] at hlt_mid; linarith
        exact hx₀'_eq.trans heq'.symm
      · have hx₀_Ioo : x₀_seq n ∈ Ioo F.θMin B := ⟨hgt, (hdis_n n).1.2⟩
        have hx₀_int : x₀_seq n ∈ F.interiorInterval := hint_F.symm ▸ hx₀_Ioo
        have hj_eq_n : j_seq n = J_η (η_seq n) (x₀_seq n) := by
          dsimp only [j_seq]; exact if_neg hgt.ne'
        have hcont_sum : ContinuousAt (fun z ↦ L_F z + a_seq n + J_η (η_seq n) z) (x₀_seq n) :=
          (((hL_deriv_eq _ hx₀_int).1.add_const (a_seq n)).add
            (hshift_props (η_seq n) (hη_Ioo n) _ hx₀_int).2.2.2.2.1).continuousAt
        have hle_ℓ₀ : L_F (x₀_seq n) + h_n ≤ ℓ₀ := by
          rw [show L_F (x₀_seq n) + h_n = L_F (x₀_seq n) + a_seq n + J_η (η_seq n) (x₀_seq n) by
            dsimp [h_n]; rw [hj_eq_n]; ring]
          refine le_of_tendsto (hcont_sum.mono_left (nhdsWithin_le_nhds (s := Iio (x₀_seq n)))) ?_
          filter_upwards [Ioo_mem_nhdsLT hgt] with z hz
          exact not_lt.mp
            (mt (hx₀_iff_real z ⟨hz.1, hz.2.trans hx₀_Ioo.2⟩).mpr (not_lt.mpr hz.2.le))
        have hge_ℓ₀ : ℓ₀ ≤ L_F (x₀_seq n) + h_n := by
          rw [show L_F (x₀_seq n) + h_n = L_F (x₀_seq n) + a_seq n + J_η (η_seq n) (x₀_seq n) by
            dsimp [h_n]; rw [hj_eq_n]; ring]
          refine ge_of_tendsto (hcont_sum.mono_left (nhdsWithin_le_nhds (s := Ioi (x₀_seq n)))) ?_
          filter_upwards [Ioo_mem_nhdsGT hx₀_Ioo.2] with z hz
          exact ((hx₀_iff_real z ⟨hgt.trans hz.1, hz.2⟩).mp hz.1).le
        have hcut_eq : L_F (x₀_seq n) + h_n = ℓ₀ := le_antisymm hle_ℓ₀ hge_ℓ₀
        have hiff_eq : ∀ x ∈ Ioo F.θMin B, x₀' < x ↔ x₀_seq n < x := fun x hx ↦ by
          rw [hx₀'_iff x hx, ← hcut_eq]
          have h1 : L_F (x₀_seq n) + h_n < L_F x + h_n ↔ L_F (x₀_seq n) < L_F x :=
            add_lt_add_iff_right h_n
          rw [h1, hL_mono.lt_iff_lt hx₀_int (hint_F.symm ▸ hx)]
        rcases lt_trichotomy x₀' (x₀_seq n) with hlt | heq | hgt'
        · exact absurd ((hiff_eq (x₀_seq n) hx₀_Ioo).mp hlt) (lt_irrefl _)
        · exact heq
        · exact absurd ((hiff_eq x₀' ⟨hgt.trans hgt', hfp0.2.1.2⟩).mpr hgt') (lt_irrefl _)
    refine ⟨j_seq, j_star, C_j, hCj_nn, hx₀_lim, hj_quot, hCj_bdd, hh_lim0, halign,
      fun _ ↦ ?_⟩
    dsimp only [j_star, d]
    rw [hint_F]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring

/-! ## 3. Stage A: Distribution Change Holding Matched Type Fixed -/

private theorem aligned_stageA_limit (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hδ_cont : ContinuousOn δ F.interiorInterval)
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    {η_seq h_seq : ℕ → ℝ}
    (hη_mem : ∀ n, η_seq n ∈ Ioo (0 : ℝ) ηBar)
    (hη_lim : Tendsto η_seq atTop (𝓝 0))
    (hh_lim : Tendsto h_seq atTop (𝓝 0))
    (hx₀_lim : Tendsto
      (fun n ↦ F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (h_seq n)))
      atTop (𝓝 F.θMin)) :
    let B := F.θMax.toReal
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let x₀_seq : ℕ → ℝ := fun n ↦
      F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (h_seq n))
    let y₀_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch F.quantileFn F.quantileFn (h_seq n) (F.cdfFn x))
    let B0_seq : ℕ → ℝ → ℝ := fun n x ↦
      ∫ t in x₀_seq n..x, y₀_seq n t * ((F_can (η_seq n)).f t / (F_can (η_seq n)).survivalFn t)
    let g_stageA : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (w_F x * δ x - w_F x * F.f x * (x * d x - ∫ t in F.θMin..x, d t))
    (∀ n, IntegrableOn
        (fun x ↦ w_F (y₀_seq n x) * (F_can (η_seq n)).f x * Real.exp (-B0_seq n x))
        (Ioo (x₀_seq n) B) volume) ∧
      IntegrableOn g_stageA F.interiorInterval volume ∧
      Tendsto (fun n ↦
        ((∫ x in Ioo (x₀_seq n) B,
            w_F (y₀_seq n x) * (F_can (η_seq n)).f x * Real.exp (-B0_seq n x)) -
          (1 - shiftedPeaceProb expTech F F (h_seq n))) / η_seq n)
        atTop (𝓝 (∫ x in F.interiorInterval, g_stageA x)) := by
  intro B D d w_F x₀_seq y₀_seq B0_seq g_stageA
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hη_Ioo : ∀ n, η_seq n ∈ Ioo (-ηBar) ηBar := fun n ↦
    ⟨(neg_lt_zero.mpr hηBar_pos).trans (hη_mem n).1, (hη_mem n).2⟩
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  obtain ⟨_, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  obtain ⟨hL_deriv_eq, hL_cont, _, _, _⟩ := type_matchingIndex_and_shift_identity F δ
    hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  obtain ⟨L_inv, _, hL_inv_left, _, _, hL_inv_reg⟩ := matchingIndex_type_inv_props F
  let L_F : ℝ → ℝ := fun x ↦ ∫ t in F.quantileFn (1 / 2)..x, F.f t / (t * F.survivalFn t)
  let a₀ : ℝ → ℝ := fun t ↦ F.f t / F.survivalFn t
  let a_n : ℕ → ℝ → ℝ := fun n t ↦ (F_can (η_seq n)).f t / (F_can (η_seq n)).survivalFn t
  let b₀_seq : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in x₀_seq n..x, y₀_seq n t * a₀ t
  -- Shifted disaster formula at `(F, F)` with shift `h_seq n`
  have hdis0 : ∀ n,
      x₀_seq n ∈ Ico F.θMin B ∧
      (∀ x ∈ Ioo (x₀_seq n) B,
        y₀_seq n x ∈ Ioo F.θMin B ∧
          L_F (y₀_seq n x) = L_F x + h_seq n ∧
          0 ≤ b₀_seq n x) ∧
      1 - shiftedPeaceProb expTech F F (h_seq n) =
        ∫ x in Ioo (x₀_seq n) B, w_F (y₀_seq n x) * F.f x * Real.exp (-b₀_seq n x) := by
    intro n
    have hfp := shiftedDisaster_type_formula F F rfl rfl hMax (h_seq n)
    refine ⟨hfp.2.1, fun x hx ↦ ?_, hfp.2.2.2.2.2⟩
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ ⟨hfp.2.1.1.trans_lt hx.1, hx.2⟩
    have h1 := hfp.2.2.2.2.1 x hx
    refine ⟨h1.1, ?_, h1.2.2.2⟩
    exact h1.2.1.trans (by rw [(hL_deriv_eq x hx_int).2])
  have hy₀_eq_inv : ∀ n, ∀ x ∈ Ioo (x₀_seq n) B, y₀_seq n x = L_inv (L_F x + h_seq n) := by
    intro n x hx
    have h1 := (hdis0 n).2.1 x hx
    rw [← h1.2.1, hL_inv_left (y₀_seq n x) (hint_F.symm ▸ h1.1)]
  have hy₀_cont : ∀ n, ContinuousOn (y₀_seq n) (Ioo (x₀_seq n) B) := by
    intro n
    refine ContinuousOn.congr ?_ (hy₀_eq_inv n)
    intro x hx
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ ⟨(hdis0 n).1.1.trans_lt hx.1, hx.2⟩
    have h1 := (hdis0 n).2.1 x hx
    have hz_RL : L_F x + h_seq n ∈ L_F '' F.interiorInterval :=
      ⟨y₀_seq n x, hint_F.symm ▸ h1.1, h1.2.1⟩
    have hsum_c : ContinuousAt (fun z ↦ L_F z + h_seq n) x :=
      ((hL_deriv_eq x hx_int).1.add_const (h_seq n)).continuousAt
    exact (ContinuousAt.comp (f := fun z ↦ L_F z + h_seq n)
      (hL_inv_reg _ hz_RL).1 hsum_c).continuousWithinAt
  -- Uniform hazard-rate comparison between `a_n n` and `a₀` on `Ioo F.θMin B`
  have ha_bounds : ∀ n, ∀ t ∈ Ioo F.θMin B,
      (1 / 2 : ℝ) * a₀ t ≤ a_n n t ∧
        a_n n t ≤ (5 / 3 : ℝ) * a₀ t ∧
        |a_n n t - a₀ t| ≤ 3 * K * η_seq n * a₀ t ∧
        a_n n t - a₀ t = η_seq n *
          ((δ t * F.survivalFn t + F.f t * D t) /
            ((F_can (η_seq n)).survivalFn t * F.survivalFn t)) := by
    intro n t ht
    have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ht
    have hf_pos := F.f_pos t ht_int.1 ht_int.2
    have hS_pos := F.survivalFn_pos ht_int.2
    have hfb := hf_surv_bounds (η_seq n) (hη_Ioo n) t ht_int
    have hSη_pos : 0 < (F_can (η_seq n)).survivalFn t := by linarith [hfb.2.2.1]
    have hfη_eq : (F_can (η_seq n)).f t = F.f t + η_seq n * δ t := by
      rw [(hF_can (η_seq n) (hη_Ioo n)).2.2.2.1]
    have hSη_eq : (F_can (η_seq n)).survivalFn t = F.survivalFn t - η_seq n * D t :=
      ((hF_can (η_seq n) (hη_Ioo n)).2.2.2.2.2 t ⟨ht_int.1.le, ht_int.2.le⟩).2
    have hlo : (1 / 2 : ℝ) * a₀ t ≤ a_n n t := by
      dsimp only [a₀, a_n]
      rw [mul_div_assoc', div_le_div_iff₀ hS_pos hSη_pos]
      nlinarith [hfb.1, hfb.2.2.2]
    have hhi : a_n n t ≤ (5 / 3 : ℝ) * a₀ t := by
      dsimp only [a₀, a_n]
      rw [mul_div_assoc', div_le_div_iff₀ hSη_pos hS_pos]
      nlinarith [hfb.2.1, hfb.2.2.1]
    have hdiff_eq : a_n n t - a₀ t = η_seq n *
        ((δ t * F.survivalFn t + F.f t * D t) /
          ((F_can (η_seq n)).survivalFn t * F.survivalFn t)) := by
      dsimp only [a₀, a_n]
      rw [hfη_eq, hSη_eq]
      have hSη_ne : F.survivalFn t - η_seq n * D t ≠ 0 := hSη_eq ▸ hSη_pos.ne'
      field_simp [hSη_ne, hS_pos.ne']
      ring
    have habs : |a_n n t - a₀ t| ≤ 3 * K * η_seq n * a₀ t := by
      rw [hdiff_eq, abs_mul, abs_of_pos (hη_mem n).1, abs_div,
        abs_of_pos (mul_pos hSη_pos hS_pos)]
      have hnum : |δ t * F.survivalFn t + F.f t * D t| ≤ 2 * K * F.f t * F.survivalFn t := by
        calc |δ t * F.survivalFn t + F.f t * D t|
            ≤ |δ t * F.survivalFn t| + |F.f t * D t| := abs_add_le _ _
          _ = |δ t| * F.survivalFn t + F.f t * |D t| := by
              rw [abs_mul, abs_mul, abs_of_pos hS_pos, abs_of_pos hf_pos]
          _ ≤ (K * F.f t) * F.survivalFn t + F.f t * (K * F.survivalFn t) :=
              add_le_add (mul_le_mul_of_nonneg_right (hδ_bdd t ht_int) hS_pos.le)
                (mul_le_mul_of_nonneg_left (hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).2 hf_pos.le)
          _ = 2 * K * F.f t * F.survivalFn t := by ring
      have hden_ge : (3 / 4 : ℝ) * F.survivalFn t ^ 2 ≤
          (F_can (η_seq n)).survivalFn t * F.survivalFn t := by
        rw [sq]; nlinarith [hfb.2.2.1]
      have hrat : |δ t * F.survivalFn t + F.f t * D t| /
            ((F_can (η_seq n)).survivalFn t * F.survivalFn t) ≤ 3 * K * a₀ t := by
        calc |δ t * F.survivalFn t + F.f t * D t| /
              ((F_can (η_seq n)).survivalFn t * F.survivalFn t)
            ≤ (2 * K * F.f t * F.survivalFn t) / ((3 / 4 : ℝ) * F.survivalFn t ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden_ge
          _ = (8 / 3 : ℝ) * K * a₀ t := by dsimp [a₀]; field_simp [hS_pos.ne']; ring
          _ ≤ 3 * K * a₀ t := by
              have hnn : 0 ≤ K * a₀ t := mul_nonneg hK (div_nonneg hf_pos.le hS_pos.le)
              linarith
      calc η_seq n * (|δ t * F.survivalFn t + F.f t * D t| /
              ((F_can (η_seq n)).survivalFn t * F.survivalFn t))
          ≤ η_seq n * (3 * K * a₀ t) := mul_le_mul_of_nonneg_left hrat (hη_mem n).1.le
        _ = 3 * K * η_seq n * a₀ t := by ring
    exact ⟨hlo, hhi, habs, hdiff_eq⟩
  -- Integrability and comparison of `B0_seq n` and `b₀_seq n`
  have hya_int : ∀ n, ∀ x ∈ Ioo (x₀_seq n) B,
      IntegrableOn (fun t ↦ y₀_seq n t * a₀ t) (Ioo (x₀_seq n) x) volume ∧
      IntegrableOn (fun t ↦ y₀_seq n t * a_n n t) (Ioo (x₀_seq n) x) volume := by
    intro n x hx
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ ⟨(hdis0 n).1.1.trans_lt hx.1, hx.2⟩
    have hSx_pos := F.survivalFn_pos hx_int.2
    have hsub_U : Ioo (x₀_seq n) x ⊆ Ioo (x₀_seq n) B := Ioo_subset_Ioo_right hx.2.le
    have hsub_F : Ioo (x₀_seq n) x ⊆ F.interiorInterval := fun t ht ↦
      hint_F.symm ▸ ⟨(hdis0 n).1.1.trans_lt ht.1, ht.2.trans hx.2⟩
    have ha0_c : ContinuousOn a₀ (Ioo (x₀_seq n) x) :=
      (F.f_continuousOn.mono hsub_F).div F.continuous_survivalFn.continuousOn fun t ht ↦
        (F.survivalFn_pos (hsub_F ht).2).ne'
    have han_c : ContinuousOn (a_n n) (Ioo (x₀_seq n) x) := by
      have hint_eq : (F_can (η_seq n)).interiorInterval = F.interiorInterval := by
        unfold RegularValueDist.interiorInterval
        rw [(hF_can _ (hη_Ioo n)).2.1, (hF_can _ (hη_Ioo n)).2.2.1]
      exact ((F_can (η_seq n)).f_continuousOn.mono (hsub_F.trans hint_eq.symm.subset)).div
        (F_can (η_seq n)).continuous_survivalFn.continuousOn fun t ht ↦
        ((F_can (η_seq n)).survivalFn_pos (hint_eq.symm ▸ hsub_F ht).2).ne'
    refine ⟨((F.integrableOn_f.mono_set hsub_F).const_mul (B / F.survivalFn x)).mono'
        (((hy₀_cont n).mono hsub_U).mul ha0_c |>.aestronglyMeasurable measurableSet_Ioo) ?_,
      ((F.integrableOn_f.mono_set hsub_F).const_mul ((5 / 3 : ℝ) * B / F.survivalFn x)).mono'
        (((hy₀_cont n).mono hsub_U).mul han_c |>.aestronglyMeasurable measurableSet_Ioo) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_int := hsub_F ht
      have hyt := ((hdis0 n).2.1 t (hsub_U ht)).1
      have hSt_pos := F.survivalFn_pos ht_int.2
      have hSt_ge : F.survivalFn x ≤ F.survivalFn t :=
        sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
      have hf_nn := (F.f_pos t ht_int.1 ht_int.2).le
      rw [Real.norm_of_nonneg (mul_nonneg (F.θMin_nonneg.trans hyt.1.le)
        (div_nonneg hf_nn hSt_pos.le))]
      calc y₀_seq n t * (F.f t / F.survivalFn t)
          = (y₀_seq n t / F.survivalFn t) * F.f t := by ring
        _ ≤ (B / F.survivalFn x) * F.f t :=
            mul_le_mul_of_nonneg_right (div_le_div₀ hB.le hyt.2.le hSx_pos hSt_ge) hf_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_int := hsub_F ht
      have hyt := ((hdis0 n).2.1 t (hsub_U ht)).1
      have hSt_pos := F.survivalFn_pos ht_int.2
      have hSt_ge : F.survivalFn x ≤ F.survivalFn t :=
        sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
      have hf_nn := (F.f_pos t ht_int.1 ht_int.2).le
      have han_le := (ha_bounds n t (hint_F ▸ ht_int)).2.1
      have han_nn : 0 ≤ a_n n t :=
        (mul_nonneg (by norm_num) (div_nonneg hf_nn hSt_pos.le)).trans
          (ha_bounds n t (hint_F ▸ ht_int)).1
      rw [Real.norm_of_nonneg (mul_nonneg (F.θMin_nonneg.trans hyt.1.le) han_nn)]
      calc y₀_seq n t * a_n n t
          ≤ B * ((5 / 3 : ℝ) * a₀ t) :=
            mul_le_mul hyt.2.le han_le han_nn hB.le
        _ = (5 / 3 : ℝ) * B * (F.f t / F.survivalFn t) := by dsimp [a₀]; ring
        _ ≤ (5 / 3 : ℝ) * B * (F.f t / F.survivalFn x) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hf_nn hSx_pos hSt_ge) (by positivity)
        _ = (5 / 3 : ℝ) * B / F.survivalFn x * F.f t := by ring
  have hB0_props : ∀ n, ∀ x ∈ Ioo (x₀_seq n) B,
      (1 / 2 : ℝ) * b₀_seq n x ≤ B0_seq n x ∧
      0 ≤ B0_seq n x ∧
      |B0_seq n x - b₀_seq n x| ≤ 3 * K * η_seq n * b₀_seq n x := by
    intro n x hx
    obtain ⟨hi0, hin⟩ := hya_int n x hx
    have hsub_U : Ioo (x₀_seq n) x ⊆ Ioo (x₀_seq n) B := Ioo_subset_Ioo_right hx.2.le
    have hsub_Ioo : Ioo (x₀_seq n) x ⊆ Ioo F.θMin B := fun t ht ↦
      ⟨(hdis0 n).1.1.trans_lt ht.1, ht.2.trans hx.2⟩
    have hlo : (1 / 2 : ℝ) * b₀_seq n x ≤ B0_seq n x := by
      dsimp only [b₀_seq, B0_seq]
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_mono_on (hi0.const_mul (1 / 2 : ℝ)) hin measurableSet_Ioo fun t ht ↦ ?_
      have hyt_nn : 0 ≤ y₀_seq n t := F.θMin_nonneg.trans ((hdis0 n).2.1 t (hsub_U ht)).1.1.le
      calc (1 / 2 : ℝ) * (y₀_seq n t * a₀ t)
          = y₀_seq n t * ((1 / 2 : ℝ) * a₀ t) := by ring
        _ ≤ y₀_seq n t * a_n n t :=
            mul_le_mul_of_nonneg_left (ha_bounds n t (hsub_Ioo ht)).1 hyt_nn
    have hnn : 0 ≤ B0_seq n x :=
      (mul_nonneg (by norm_num) ((hdis0 n).2.1 x hx).2.2).trans hlo
    have hdiff : |B0_seq n x - b₀_seq n x| ≤ 3 * K * η_seq n * b₀_seq n x := by
      dsimp only [b₀_seq, B0_seq]
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_sub hin hi0,
        ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hi0.const_mul (3 * K * η_seq n)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hyt_nn : 0 ≤ y₀_seq n t := F.θMin_nonneg.trans ((hdis0 n).2.1 t (hsub_U ht)).1.1.le
      rw [Real.norm_eq_abs, show y₀_seq n t * a_n n t - y₀_seq n t * a₀ t =
        y₀_seq n t * (a_n n t - a₀ t) by ring, abs_mul, abs_of_nonneg hyt_nn]
      calc y₀_seq n t * |a_n n t - a₀ t|
          ≤ y₀_seq n t * (3 * K * η_seq n * a₀ t) :=
            mul_le_mul_of_nonneg_left (ha_bounds n t (hsub_Ioo ht)).2.2.1 hyt_nn
        _ = 3 * K * η_seq n * (y₀_seq n t * a₀ t) := by ring
    exact ⟨hlo, hnn, hdiff⟩
  -- Continuity and integrability of the Stage-A integrands on `Ioo (x₀_seq n) B`
  let Φ_mid : ℕ → ℝ → ℝ := fun n x ↦
    w_F (y₀_seq n x) * (F_can (η_seq n)).f x * Real.exp (-B0_seq n x)
  let Φ_0 : ℕ → ℝ → ℝ := fun n x ↦
    w_F (y₀_seq n x) * F.f x * Real.exp (-b₀_seq n x)
  have hΦ_int : ∀ n,
      IntegrableOn (Φ_mid n) (Ioo (x₀_seq n) B) volume ∧
      IntegrableOn (Φ_0 n) (Ioo (x₀_seq n) B) volume := by
    intro n
    have hsub_F : Ioo (x₀_seq n) B ⊆ F.interiorInterval := fun x hx ↦
      hint_F.symm ▸ ⟨(hdis0 n).1.1.trans_lt hx.1, hx.2⟩
    have hint_eq : (F_can (η_seq n)).interiorInterval = F.interiorInterval := by
      unfold RegularValueDist.interiorInterval
      rw [(hF_can _ (hη_Ioo n)).2.1, (hF_can _ (hη_Ioo n)).2.2.1]
    have hb_conts : ContinuousOn (b₀_seq n) (Ioo (x₀_seq n) B) ∧
        ContinuousOn (B0_seq n) (Ioo (x₀_seq n) B) := by
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · let x₂ := (x + B) / 2
        have hx₂_Ioo : x₂ ∈ Ioo (x₀_seq n) B :=
          ⟨by dsimp [x₂]; linarith [hx.1, hx.2], by dsimp [x₂]; linarith [hx.2]⟩
        have hprim := intervalIntegral.continuousOn_primitive_interval'
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx₂_Ioo.1.le).mpr
            (hya_int n x₂ hx₂_Ioo).1) left_mem_uIcc
        rw [uIcc_of_le hx₂_Ioo.1.le] at hprim
        refine (hprim x ⟨hx.1.le, by dsimp [x₂]; linarith [hx.2]⟩).mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin]
        exact ⟨Ioo (x₀_seq n) x₂, isOpen_Ioo, ⟨hx.1, by dsimp [x₂]; linarith [hx.2]⟩,
          fun z hz ↦ ⟨hz.1.1.le, hz.1.2.le⟩⟩
      · let x₂ := (x + B) / 2
        have hx₂_Ioo : x₂ ∈ Ioo (x₀_seq n) B :=
          ⟨by dsimp [x₂]; linarith [hx.1, hx.2], by dsimp [x₂]; linarith [hx.2]⟩
        have hprim := intervalIntegral.continuousOn_primitive_interval'
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx₂_Ioo.1.le).mpr
            (hya_int n x₂ hx₂_Ioo).2) left_mem_uIcc
        rw [uIcc_of_le hx₂_Ioo.1.le] at hprim
        refine (hprim x ⟨hx.1.le, by dsimp [x₂]; linarith [hx.2]⟩).mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin]
        exact ⟨Ioo (x₀_seq n) x₂, isOpen_Ioo, ⟨hx.1, by dsimp [x₂]; linarith [hx.2]⟩,
          fun z hz ↦ ⟨hz.1.1.le, hz.1.2.le⟩⟩
    have hw_c : ContinuousOn (fun x ↦ w_F (y₀_seq n x)) (Ioo (x₀_seq n) B) :=
      (hy₀_cont n).mul (F.continuous_survivalFn.comp_continuousOn (hy₀_cont n))
    refine ⟨((F.integrableOn_f.mono_set hsub_F).const_mul ((5 / 4 : ℝ) * F.mean)).mono'
        (((hw_c.mul ((F_can (η_seq n)).f_continuousOn.mono
          (hsub_F.trans hint_eq.symm.subset))).mul
          (Real.continuous_exp.comp_continuousOn hb_conts.2.neg)).aestronglyMeasurable
          measurableSet_Ioo) ?_,
      ((F.integrableOn_f.mono_set hsub_F).const_mul F.mean).mono'
        (((hw_c.mul (F.f_continuousOn.mono hsub_F)).mul
          (Real.continuous_exp.comp_continuousOn hb_conts.1.neg)).aestronglyMeasurable
          measurableSet_Ioo) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx_int := hsub_F hx
      have hy_int : y₀_seq n x ∈ F.interiorInterval := hint_F.symm ▸ ((hdis0 n).2.1 x hx).1
      have hfb := hf_surv_bounds (η_seq n) (hη_Ioo n) x hx_int
      have hfη_nn : 0 ≤ (F_can (η_seq n)).f x := by linarith [hfb.1, F.f_pos x hx_int.1 hx_int.2]
      have hw_nn : 0 ≤ w_F (y₀_seq n x) :=
        mul_nonneg (F.θMin_nonneg.trans hy_int.1.le) (F.survivalFn_pos hy_int.2).le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw_nn hfη_nn) (Real.exp_pos _).le)]
      calc w_F (y₀_seq n x) * (F_can (η_seq n)).f x * Real.exp (-B0_seq n x)
          ≤ F.mean * ((5 / 4 : ℝ) * F.f x) * 1 :=
            mul_le_mul (mul_le_mul (hmean_le _ ⟨hy_int.1.le, hy_int.2⟩) hfb.2.1 hfη_nn
              F.mean_nonneg)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB0_props n x hx).2.1))
              (Real.exp_pos _).le
              (mul_nonneg F.mean_nonneg (mul_nonneg (by norm_num) (F.f_pos x hx_int.1 hx_int.2).le))
        _ = (5 / 4 : ℝ) * F.mean * F.f x := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx_int := hsub_F hx
      have hy_int : y₀_seq n x ∈ F.interiorInterval := hint_F.symm ▸ ((hdis0 n).2.1 x hx).1
      have hf_nn : 0 ≤ F.f x := (F.f_pos x hx_int.1 hx_int.2).le
      have hw_nn : 0 ≤ w_F (y₀_seq n x) :=
        mul_nonneg (F.θMin_nonneg.trans hy_int.1.le) (F.survivalFn_pos hy_int.2).le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw_nn hf_nn) (Real.exp_pos _).le)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (hmean_le _ ⟨hy_int.1.le, hy_int.2⟩) hf_nn)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((hdis0 n).2.1 x hx).2.2))
        (Real.exp_pos _).le (mul_nonneg F.mean_nonneg hf_nn)).trans_eq (mul_one _)
  -- Rewrite the Stage-A quotient as an integral on `Ioo F.θMin B`
  let qA : ℕ → ℝ → ℝ := fun n ↦
    (Ioo (x₀_seq n) B).indicator fun x ↦ (Φ_mid n x - Φ_0 n x) / η_seq n
  have hqA_eq : ∀ n,
      ((∫ x in Ioo (x₀_seq n) B, Φ_mid n x) - (1 - shiftedPeaceProb expTech F F (h_seq n))) /
          η_seq n =
        ∫ x in Ioo F.θMin B, qA n x := by
    intro n
    rw [(hdis0 n).2.2, ← integral_sub (hΦ_int n).1 (hΦ_int n).2, ← integral_div,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left (hdis0 n).1.1)]
  -- Uniform dominating bound `‖qA n x‖ ≤ 7 * K * F.mean * F.f x`
  have hqA_bound : ∀ n, ∀ᵐ x ∂volume.restrict (Ioo F.θMin B),
      ‖qA n x‖ ≤ (7 * K * F.mean) * F.f x := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ hx
    have hf_nn : 0 ≤ F.f x := (F.f_pos x hx_int.1 hx_int.2).le
    by_cases hx_U : x ∈ Ioo (x₀_seq n) B
    · simp only [qA, indicator_of_mem hx_U, Real.norm_eq_abs]
      have hy_int : y₀_seq n x ∈ F.interiorInterval := hint_F.symm ▸ ((hdis0 n).2.1 x hx_U).1
      have hw_nn : 0 ≤ w_F (y₀_seq n x) :=
        mul_nonneg (F.θMin_nonneg.trans hy_int.1.le) (F.survivalFn_pos hy_int.2).le
      have hw_le : w_F (y₀_seq n x) ≤ F.mean := hmean_le _ ⟨hy_int.1.le, hy_int.2⟩
      have hfη_eq : (F_can (η_seq n)).f x = F.f x + η_seq n * δ x := by
        rw [(hF_can (η_seq n) (hη_Ioo n)).2.2.2.1]
      have hdecomp : (Φ_mid n x - Φ_0 n x) / η_seq n =
          w_F (y₀_seq n x) * δ x * Real.exp (-B0_seq n x) +
            w_F (y₀_seq n x) * F.f x *
              ((Real.exp (-B0_seq n x) - Real.exp (-b₀_seq n x)) / η_seq n) := by
        dsimp only [Φ_mid, Φ_0]; rw [hfη_eq]; field_simp [(hη_mem n).1.ne']; ring
      rw [hdecomp]
      have ht1 : |w_F (y₀_seq n x) * δ x * Real.exp (-B0_seq n x)| ≤ K * F.mean * F.f x := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_pos (Real.exp_pos _)]
        calc w_F (y₀_seq n x) * |δ x| * Real.exp (-B0_seq n x)
            ≤ F.mean * (K * F.f x) * 1 :=
              mul_le_mul (mul_le_mul hw_le (hδ_bdd x hx_int) (abs_nonneg _) F.mean_nonneg)
                (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB0_props n x hx_U).2.1))
                (Real.exp_pos _).le (mul_nonneg F.mean_nonneg (mul_nonneg hK hf_nn))
          _ = K * F.mean * F.f x := by ring
      have hexp_q : |(Real.exp (-B0_seq n x) - Real.exp (-b₀_seq n x)) / η_seq n| ≤ 6 * K := by
        rw [abs_div, abs_of_pos (hη_mem n).1, div_le_iff₀ (hη_mem n).1]
        have hmin_ge : b₀_seq n x / 2 ≤ min (B0_seq n x) (b₀_seq n x) :=
          le_min (by linarith [(hB0_props n x hx_U).1])
            (by linarith [((hdis0 n).2.1 x hx_U).2.2])
        have hexp_le : Real.exp (-min (B0_seq n x) (b₀_seq n x)) ≤
            Real.exp (-b₀_seq n x / 2) := Real.exp_le_exp.mpr (by linarith)
        calc |Real.exp (-B0_seq n x) - Real.exp (-b₀_seq n x)|
            ≤ Real.exp (-min (B0_seq n x) (b₀_seq n x)) * |B0_seq n x - b₀_seq n x| :=
              exp_neg_sub_abs_le_min
          _ ≤ Real.exp (-b₀_seq n x / 2) * (3 * K * η_seq n * b₀_seq n x) :=
              mul_le_mul hexp_le (hB0_props n x hx_U).2.2 (abs_nonneg _) (Real.exp_pos _).le
          _ = (3 * K * η_seq n) * (b₀_seq n x * Real.exp (-b₀_seq n x / 2)) := by ring
          _ ≤ (3 * K * η_seq n) * 2 :=
              mul_le_mul_of_nonneg_left mul_exp_neg_half_le_two
                (mul_nonneg (mul_nonneg (by norm_num) hK) (hη_mem n).1.le)
          _ = 6 * K * η_seq n := by ring
      have ht2 : |w_F (y₀_seq n x) * F.f x *
            ((Real.exp (-B0_seq n x) - Real.exp (-b₀_seq n x)) / η_seq n)| ≤
          6 * K * F.mean * F.f x := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_nonneg hf_nn]
        calc w_F (y₀_seq n x) * F.f x *
              |(Real.exp (-B0_seq n x) - Real.exp (-b₀_seq n x)) / η_seq n|
            ≤ (F.mean * F.f x) * (6 * K) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hw_le hf_nn) hexp_q (abs_nonneg _)
                (mul_nonneg F.mean_nonneg hf_nn)
          _ = 6 * K * F.mean * F.f x := by ring
      exact (abs_add_le _ _).trans (by linarith)
    · simp only [qA, indicator_of_notMem hx_U, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) F.mean_nonneg) hf_nn
  -- Pointwise convergence `qA n x → g_stageA x` on `Ioo F.θMin B`
  have hy₀_lim : ∀ t ∈ Ioo F.θMin B, Tendsto (fun n ↦ y₀_seq n t) atTop (𝓝 t) := by
    intro t ht
    have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ht
    have hLt_RL : L_F t ∈ L_F '' F.interiorInterval := ⟨t, ht_int, rfl⟩
    have hcont_inv := (hL_inv_reg (L_F t) hLt_RL).1
    have hsum_lim : Tendsto (fun n ↦ L_F t + h_seq n) atTop (𝓝 (L_F t)) := by
      simpa using (tendsto_const_nhds (x := L_F t)).add hh_lim
    have hcomp := hcont_inv.tendsto.comp hsum_lim
    rw [hL_inv_left t ht_int] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hx₀_lim.eventually (gt_mem_nhds ht.1)] with n hn
    exact (hy₀_eq_inv n t ⟨hn, ht.2⟩).symm
  have hqA_lim : ∀ᵐ x ∂volume.restrict (Ioo F.θMin B),
      Tendsto (fun n ↦ qA n x) atTop (𝓝 (g_stageA x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ hx
    have hSx_pos := F.survivalFn_pos hx_int.2
    have hsub_x : Ioo F.θMin x ⊆ F.interiorInterval := fun t ht ↦
      hint_F.symm ▸ ⟨ht.1, ht.2.trans hx.2⟩
    -- 1. `b₀_seq n x → plannedExposure F x`
    have hb₀_lim : Tendsto (fun n ↦ b₀_seq n x) atTop (𝓝 (plannedExposure F x)) := by
      have hdom_b : IntegrableOn (fun t ↦ (B / F.survivalFn x) * F.f t) (Ioo F.θMin x) volume :=
        (F.integrableOn_f.mono_set hsub_x).const_mul (B / F.survivalFn x)
      have hdct := tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Ioo F.θMin x))
        (F := fun n ↦ (Ioo (x₀_seq n) x).indicator fun t ↦ y₀_seq n t * a₀ t)
        (f := fun t ↦ t * a₀ t) (fun t ↦ (B / F.survivalFn x) * F.f t)
        (fun n ↦ by
          by_cases hlt : x₀_seq n < x
          · have hi := (hya_int n x ⟨hlt, hx.2⟩).1
            have hmeas : AEStronglyMeasurable
                ((Ioo (x₀_seq n) x).indicator fun t ↦ y₀_seq n t * a₀ t)
                (volume.restrict (Ioo F.θMin x)) := by
              rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
                Measure.restrict_restrict measurableSet_Ioo,
                inter_eq_left.mpr (Ioo_subset_Ioo_left (hdis0 n).1.1)]
              exact hi.aestronglyMeasurable
            exact hmeas
          · have hemp : Ioo (x₀_seq n) x = ∅ := Ioo_eq_empty hlt
            rw [hemp, indicator_empty]; exact aestronglyMeasurable_zero)
        hdom_b
        (fun n ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht_int := hsub_x ht
          have hf_nn := (F.f_pos t ht_int.1 ht_int.2).le
          by_cases ht_U : t ∈ Ioo (x₀_seq n) x
          · simp only [indicator_of_mem ht_U]
            have hyt := ((hdis0 n).2.1 t ⟨ht_U.1, ht.2.trans hx.2⟩).1
            have hSt_pos := F.survivalFn_pos ht_int.2
            have hSt_ge : F.survivalFn x ≤ F.survivalFn t :=
              sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
            rw [Real.norm_of_nonneg (mul_nonneg (F.θMin_nonneg.trans hyt.1.le)
              (div_nonneg hf_nn hSt_pos.le))]
            calc y₀_seq n t * (F.f t / F.survivalFn t)
                = (y₀_seq n t / F.survivalFn t) * F.f t := by ring
              _ ≤ (B / F.survivalFn x) * F.f t :=
                  mul_le_mul_of_nonneg_right (div_le_div₀ hB.le hyt.2.le hSx_pos hSt_ge) hf_nn
          · simp only [indicator_of_notMem ht_U, norm_zero]
            exact mul_nonneg (div_nonneg hB.le hSx_pos.le) hf_nn)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hmul := (hy₀_lim t ⟨ht.1, ht.2.trans hx.2⟩).mul_const (a₀ t)
          refine hmul.congr' ?_
          filter_upwards [hx₀_lim.eventually (gt_mem_nhds ht.1)] with n hn
          exact (indicator_of_mem (show t ∈ Ioo (x₀_seq n) x from ⟨hn, ht.2⟩)
            (fun s ↦ y₀_seq n s * a₀ s)).symm)
      have hβ_eq : ∫ t in Ioo F.θMin x, t * a₀ t = plannedExposure F x := by
        unfold plannedExposure RegularValueDist.hazardRate
        rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
      rw [hβ_eq] at hdct
      refine hdct.congr' ?_
      filter_upwards [hx₀_lim.eventually (gt_mem_nhds hx.1)] with n hn
      dsimp only [b₀_seq]
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_left (hdis0 n).1.1),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hn.le]
    -- 2. `B0_seq n x → plannedExposure F x`
    have hB0_lim : Tendsto (fun n ↦ B0_seq n x) atTop (𝓝 (plannedExposure F x)) := by
      have hdiff0 : Tendsto (fun n ↦ B0_seq n x - b₀_seq n x) atTop (𝓝 0) := by
        have hub : Tendsto (fun n ↦ (3 * K) * η_seq n * b₀_seq n x) atTop (𝓝 0) := by
          simpa using (hη_lim.const_mul (3 * K)).mul hb₀_lim
        refine squeeze_zero_norm' ?_ hub
        filter_upwards [hx₀_lim.eventually (gt_mem_nhds hx.1)] with n hn
        rw [Real.norm_eq_abs]
        exact (hB0_props n x ⟨hn, hx.2⟩).2.2
      simpa using hdiff0.add hb₀_lim
    -- 3. `(B0_seq n x - b₀_seq n x) / η_seq n → x * d x - ∫ t in F.θMin..x, d t`
    have hB0_quot : Tendsto (fun n ↦ (B0_seq n x - b₀_seq n x) / η_seq n) atTop
        (𝓝 (x * d x - ∫ t in F.θMin..x, d t)) := by
      let d' : ℝ → ℝ := fun t ↦ (δ t * F.survivalFn t + F.f t * D t) / F.survivalFn t ^ 2
      have hibp : ∫ t in Ioo F.θMin x, t * d' t = x * d x - ∫ t in F.θMin..x, d t := by
        have hd_cont : ContinuousOn d [[F.θMin, x]] := by
          rw [uIcc_of_le hx.1.le]
          exact (hD_cont.mono fun t ht ↦
            ⟨ht.1, (ofReal_lt_θMax_iff F hMax).mpr (ht.2.trans_lt hx.2) |>.le⟩).div
            F.continuous_survivalFn.continuousOn fun t ht ↦
              (F.survivalFn_pos ((ofReal_lt_θMax_iff F hMax).mpr (ht.2.trans_lt hx.2))).ne'
        have hd_deriv : ∀ t ∈ Ioo (min F.θMin x) (max F.θMin x), HasDerivAt d (d' t) t := by
          intro t ht
          rw [min_eq_left hx.1.le, max_eq_right hx.1.le] at ht
          have ht_int := hsub_x ht
          exact ((hD_deriv t ht_int).div (hasDerivAt_survivalFn F ht_int)
            (F.survivalFn_pos ht_int.2).ne').congr_deriv (by dsimp [d']; ring)
        have hd'_iv : IntervalIntegrable d' volume F.θMin x := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
          have hcont_d' : ContinuousOn d' (Ioo F.θMin x) :=
            (((hδ_cont.mono hsub_x).mul F.continuous_survivalFn.continuousOn).add
              ((F.f_continuousOn.mono hsub_x).mul
                (hD_cont.mono fun t ht ↦ ⟨(hsub_x ht).1.le, (hsub_x ht).2.le⟩))).div
              (F.continuous_survivalFn.continuousOn.pow 2) fun t ht ↦
                pow_ne_zero 2 (F.survivalFn_pos (hsub_x ht).2).ne'
          refine ((F.integrableOn_f.mono_set hsub_x).const_mul (2 * K / F.survivalFn x)).mono'
            (hcont_d'.aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht_int := hsub_x ht
          have hSt_pos := F.survivalFn_pos ht_int.2
          have hf_pos := F.f_pos t ht_int.1 ht_int.2
          have hSt_ge : F.survivalFn x ≤ F.survivalFn t :=
            sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hSt_pos)]
          have hnum : |δ t * F.survivalFn t + F.f t * D t| ≤ 2 * K * F.f t * F.survivalFn t := by
            calc |δ t * F.survivalFn t + F.f t * D t|
                ≤ |δ t| * F.survivalFn t + F.f t * |D t| := by
                  refine (abs_add_le _ _).trans_eq ?_
                  rw [abs_mul, abs_mul, abs_of_pos hSt_pos, abs_of_pos hf_pos]
              _ ≤ (K * F.f t) * F.survivalFn t + F.f t * (K * F.survivalFn t) :=
                  add_le_add (mul_le_mul_of_nonneg_right (hδ_bdd t ht_int) hSt_pos.le)
                    (mul_le_mul_of_nonneg_left (hD_bounds t ⟨ht_int.1.le, ht_int.2.le⟩).2 hf_pos.le)
              _ = 2 * K * F.f t * F.survivalFn t := by ring
          calc |δ t * F.survivalFn t + F.f t * D t| / F.survivalFn t ^ 2
              ≤ (2 * K * F.f t * F.survivalFn t) / F.survivalFn t ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = 2 * K * F.f t / F.survivalFn t := by field_simp [hSt_pos.ne']
            _ ≤ 2 * K * F.f t / F.survivalFn x :=
                div_le_div_of_nonneg_left (by positivity) hSx_pos hSt_ge
            _ = 2 * K / F.survivalFn x * F.f t := by ring
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le]
        have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
          (u := fun t : ℝ ↦ t) continuousOn_id hd_cont (fun t _ ↦ hasDerivAt_id t)
          hd_deriv intervalIntegrable_const hd'_iv
        have hd_min : d F.θMin = 0 := by dsimp [d, D]; rw [hD_min, zero_div]
        rw [hparts, hd_min, mul_zero, sub_zero]
        simp only [one_mul]
      have hdom_q : IntegrableOn (fun t ↦ (3 * K * B / F.survivalFn x) * F.f t)
          (Ioo F.θMin x) volume :=
        (F.integrableOn_f.mono_set hsub_x).const_mul (3 * K * B / F.survivalFn x)
      have hdct := tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Ioo F.θMin x))
        (F := fun n ↦ (Ioo (x₀_seq n) x).indicator fun t ↦
          y₀_seq n t * ((a_n n t - a₀ t) / η_seq n))
        (f := fun t ↦ t * d' t) (fun t ↦ (3 * K * B / F.survivalFn x) * F.f t)
        (fun n ↦ by
          by_cases hlt : x₀_seq n < x
          · obtain ⟨hi0, hin⟩ := hya_int n x ⟨hlt, hx.2⟩
            have hi_sub : IntegrableOn (fun t ↦ y₀_seq n t * ((a_n n t - a₀ t) / η_seq n))
                (Ioo (x₀_seq n) x) volume :=
              IntegrableOn.congr_fun ((hin.sub hi0).div_const (η_seq n))
                (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo
            rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
              Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_left.mpr (Ioo_subset_Ioo_left (hdis0 n).1.1)]
            exact hi_sub.aestronglyMeasurable
          · have hemp : Ioo (x₀_seq n) x = ∅ := Ioo_eq_empty hlt
            rw [hemp, indicator_empty]; exact aestronglyMeasurable_zero)
        hdom_q
        (fun n ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht_int := hsub_x ht
          have hf_nn := (F.f_pos t ht_int.1 ht_int.2).le
          by_cases ht_U : t ∈ Ioo (x₀_seq n) x
          · simp only [indicator_of_mem ht_U, Real.norm_eq_abs]
            have hyt := ((hdis0 n).2.1 t ⟨ht_U.1, ht.2.trans hx.2⟩).1
            have hSt_pos := F.survivalFn_pos ht_int.2
            have hSt_ge : F.survivalFn x ≤ F.survivalFn t :=
              sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
            have hab := (ha_bounds n t ⟨ht.1, ht.2.trans hx.2⟩).2.2.1
            have hq_le : |(a_n n t - a₀ t) / η_seq n| ≤ 3 * K * a₀ t := by
              rw [abs_div, abs_of_pos (hη_mem n).1, div_le_iff₀ (hη_mem n).1]
              exact hab.trans_eq (by ring)
            rw [abs_mul, abs_of_nonneg (F.θMin_nonneg.trans hyt.1.le)]
            calc y₀_seq n t * |(a_n n t - a₀ t) / η_seq n|
                ≤ B * (3 * K * a₀ t) :=
                  mul_le_mul hyt.2.le hq_le (abs_nonneg _) hB.le
              _ = 3 * K * B * (F.f t / F.survivalFn t) := by dsimp [a₀]; ring
              _ ≤ 3 * K * B * (F.f t / F.survivalFn x) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left hf_nn hSx_pos hSt_ge) (by positivity)
              _ = 3 * K * B / F.survivalFn x * F.f t := by ring
          · simp only [indicator_of_notMem ht_U, norm_zero]
            exact mul_nonneg (div_nonneg (by positivity) hSx_pos.le) hf_nn)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht_int := hsub_x ht
          have hSt_pos := F.survivalFn_pos ht_int.2
          have hSη_lim : Tendsto (fun n ↦ (F_can (η_seq n)).survivalFn t)
              atTop (𝓝 (F.survivalFn t)) := by
            have h1 : Tendsto (fun n ↦ F.survivalFn t - η_seq n * D t)
                atTop (𝓝 (F.survivalFn t)) := by
              simpa using (tendsto_const_nhds (x := F.survivalFn t)).sub (hη_lim.mul_const (D t))
            exact h1.congr fun n ↦
              ((hF_can (η_seq n) (hη_Ioo n)).2.2.2.2.2 t ⟨ht_int.1.le, ht_int.2.le⟩).2.symm
          have hq_lim : Tendsto (fun n ↦ (a_n n t - a₀ t) / η_seq n) atTop (𝓝 (d' t)) := by
            have h1 : Tendsto
                (fun n ↦ (δ t * F.survivalFn t + F.f t * D t) /
                  ((F_can (η_seq n)).survivalFn t * F.survivalFn t))
                atTop (𝓝 (d' t)) := by
              have hden := hSη_lim.mul_const (F.survivalFn t)
              rw [← sq] at hden
              exact tendsto_const_nhds.div hden (pow_ne_zero 2 hSt_pos.ne')
            refine h1.congr fun n ↦ ?_
            rw [(ha_bounds n t ⟨ht.1, ht.2.trans hx.2⟩).2.2.2,
              mul_div_cancel_left₀ _ (hη_mem n).1.ne']
          have hprod := (hy₀_lim t ⟨ht.1, ht.2.trans hx.2⟩).mul hq_lim
          refine hprod.congr' ?_
          filter_upwards [hx₀_lim.eventually (gt_mem_nhds ht.1)] with n hn
          exact (indicator_of_mem (show t ∈ Ioo (x₀_seq n) x from ⟨hn, ht.2⟩)
            (fun s ↦ y₀_seq n s * ((a_n n s - a₀ s) / η_seq n))).symm)
      rw [hibp] at hdct
      refine hdct.congr' ?_
      filter_upwards [hx₀_lim.eventually (gt_mem_nhds hx.1)] with n hn
      obtain ⟨hi0, hin⟩ := hya_int n x ⟨hn, hx.2⟩
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_left (hdis0 n).1.1)]
      dsimp only [B0_seq, b₀_seq]
      rw [intervalIntegral.integral_of_le hn.le, intervalIntegral.integral_of_le hn.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_sub hin hi0,
        ← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    -- 4. Combine terms to get `qA n x → g_stageA x`
    have hexp_quot : Tendsto
        (fun n ↦ (Real.exp (-B0_seq n x) - Real.exp (-b₀_seq n x)) / η_seq n)
        atTop (𝓝 (-Real.exp (-plannedExposure F x) * (x * d x - ∫ t in F.θMin..x, d t))) := by
      have h := tendsto_quot_moving_of_hasDerivAt (g := fun z ↦ Real.exp (-z))
        (g' := fun z ↦ -Real.exp (-z)) isOpen_univ (mem_univ (plannedExposure F x))
        (fun w _ ↦ ((hasDerivAt_id' w).neg.exp).congr_deriv (by simp))
        (by fun_prop : Continuous fun z ↦ -Real.exp (-z)).continuousAt
        hb₀_lim hB0_lim hB0_quot
      exact h
    have hw_lim : Tendsto (fun n ↦ w_F (y₀_seq n x)) atTop (𝓝 (w_F x)) :=
      (hy₀_lim x hx).mul ((F.continuous_survivalFn.tendsto x).comp (hy₀_lim x hx))
    have hexp_B0_lim : Tendsto (fun n ↦ Real.exp (-B0_seq n x)) atTop
        (𝓝 (Real.exp (-plannedExposure F x))) :=
      (Real.continuous_exp.tendsto _).comp hB0_lim.neg
    have hcomb := ((hw_lim.mul_const (δ x)).mul hexp_B0_lim).add
      ((hw_lim.mul_const (F.f x)).mul hexp_quot)
    have hlim_eq : w_F x * δ x * Real.exp (-plannedExposure F x) +
        w_F x * F.f x * (-Real.exp (-plannedExposure F x) * (x * d x - ∫ t in F.θMin..x, d t)) =
        g_stageA x := by dsimp [g_stageA]; ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hx₀_lim.eventually (gt_mem_nhds hx.1)] with n hn
    have hx_U : x ∈ Ioo (x₀_seq n) B := ⟨hn, hx.2⟩
    have hfη_eq : (F_can (η_seq n)).f x = F.f x + η_seq n * δ x := by
      rw [(hF_can (η_seq n) (hη_Ioo n)).2.2.2.1]
    simp only [qA, indicator_of_mem hx_U, Φ_mid, Φ_0]
    rw [hfη_eq]; field_simp [(hη_mem n).1.ne']; ring
  -- Measurability & integrability of `qA n` and `g_stageA`, then DCT!
  have hqA_meas : ∀ n, AEStronglyMeasurable (qA n) (volume.restrict (Ioo F.θMin B)) := by
    intro n
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_left (hdis0 n).1.1)]
    exact (((hΦ_int n).1.sub (hΦ_int n).2).div_const (η_seq n)).aestronglyMeasurable
  have hdom_F : IntegrableOn (fun x ↦ (7 * K * F.mean) * F.f x) (Ioo F.θMin B) volume :=
    (hint_F ▸ F.integrableOn_f).const_mul (7 * K * F.mean)
  have hgA_int : IntegrableOn g_stageA F.interiorInterval volume := by
    rw [hint_F]
    refine hdom_F.mono' (aestronglyMeasurable_of_tendsto_ae atTop hqA_meas hqA_lim) ?_
    have hall : ∀ᵐ x ∂volume.restrict (Ioo F.θMin B),
        (∀ n, ‖qA n x‖ ≤ (7 * K * F.mean) * F.f x) ∧
          Tendsto (fun n ↦ qA n x) atTop (𝓝 (g_stageA x)) :=
      (ae_all_iff.mpr hqA_bound).and hqA_lim
    filter_upwards [hall] with x ⟨hb, hl⟩
    exact le_of_tendsto hl.norm (Eventually.of_forall hb)
  have hdct_tot := tendsto_integral_of_dominated_convergence
    (fun x ↦ (7 * K * F.mean) * F.f x) hqA_meas hdom_F hqA_bound hqA_lim
  exact ⟨fun n ↦ (hΦ_int n).1, hgA_int,
    (hdct_tot.congr fun n ↦ (hqA_eq n).symm).trans (by rw [hint_F])⟩

/-! ## 4. Stage B: Matching Interpolation Holding `(f_η, a_η)` Fixed -/

private theorem aligned_stageB_interp_curve (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    {η_seq a_seq j_seq : ℕ → ℝ} {C_j : ℝ}
    (hCj_nn : 0 ≤ C_j)
    (hη_mem : ∀ n, η_seq n ∈ Ioo (0 : ℝ) ηBar)
    (hCj_bdd : ∀ n, |j_seq n| ≤ C_j * η_seq n)
    (halign : ∀ n,
      F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (a_seq n + j_seq n)) =
        (F_can (η_seq n)).quantileFn
          (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn
            (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n))) :
    let B := F.θMax.toReal
    let R_η : ℝ → ℝ → ℝ := fun η x ↦ Real.log (F.survivalFn x / (F_can η).survivalFn x)
    let J_η : ℝ → ℝ → ℝ := fun η x ↦
      R_η η x / x - ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
    let κ_seq : ℕ → ℝ := fun n ↦ matchingShift (F_can (η_seq n)).quantileFn F.quantileFn
    let x₀_seq : ℕ → ℝ := fun n ↦
      (F_can (η_seq n)).quantileFn
        (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn (κ_seq n + a_seq n))
    let y₀_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch F.quantileFn F.quantileFn (a_seq n + j_seq n) (F.cdfFn x))
    let y₁_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch (F_can (η_seq n)).quantileFn F.quantileFn
        (κ_seq n + a_seq n) ((F_can (η_seq n)).cdfFn x))
    let G_dom : ℝ → ℝ := fun y ↦ ∫ z in F.θMin..y, (F.survivalFn z + z * F.f z)
    let C_dom : ℝ := ∫ z in F.interiorInterval, (F.survivalFn z + z * F.f z)
    let C_0 : ℝ := 3 * (4 * K + B * C_j)
    IntegrableOn (fun z ↦ F.survivalFn z + z * F.f z) F.interiorInterval volume ∧
      ContinuousOn G_dom (Ico F.θMin B) ∧
      G_dom F.θMin = 0 ∧
      MonotoneOn G_dom (Ico F.θMin B) ∧
      (∀ y ∈ Ico F.θMin B, G_dom y ≤ C_dom) ∧
      (∀ y ∈ Ioo F.θMin B, HasDerivAt G_dom (F.survivalFn y + y * F.f y) y) ∧
      Tendsto (fun n : ℕ ↦ G_dom (F.quantileFn (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 C_dom) ∧
      ∀ n,
        let U_n := Ioo (x₀_seq n) B
        ∃ (y_s dy_ds dy_dt : ℝ → ℝ → ℝ),
          ContinuousOn (Function.uncurry y_s) (Icc 0 1 ×ˢ U_n) ∧
          ContinuousOn (Function.uncurry dy_ds) (Icc 0 1 ×ˢ U_n) ∧
          ContinuousOn (Function.uncurry dy_dt) (Icc 0 1 ×ˢ U_n) ∧
          (∀ s t, dy_ds s t =
            (J_η (η_seq n) t - j_seq n) * (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))) ∧
          (∀ t ∈ U_n, y_s 0 t = y₀_seq n t ∧ y_s 1 t = y₁_seq n t ∧
            ∀ s ∈ Icc (0 : ℝ) 1,
              y_s s t ∈ Ioo F.θMin B ∧
              min (y₀_seq n t) (y₁_seq n t) ≤ y_s s t ∧
              y_s s t ≤ max (y₀_seq n t) (y₁_seq n t) ∧
              HasDerivAt (fun s' ↦ y_s s' t) (dy_ds s t) s ∧
              HasDerivAt (fun t' ↦ y_s s t') (dy_dt s t) t ∧
              0 < dy_dt s t ∧
              |dy_ds s t| * ((F_can (η_seq n)).f t / (F_can (η_seq n)).survivalFn t) ≤
                C_0 * η_seq n * dy_dt s t) := by
  intro B R_η J_η κ_seq x₀_seq y₀_seq y₁_seq G_dom C_dom C_0
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hho_F : F.halfOpenSupport = Ico F.θMin B := halfOpenSupport_eq_Ico F hMax
  have hm := F.isOpen_interiorInterval.measurableSet
  have hη_Ioo : ∀ n, η_seq n ∈ Ioo (-ηBar) ηBar := fun n ↦
    ⟨(neg_lt_zero.mpr hηBar_pos).trans (hη_mem n).1, (hη_mem n).2⟩
  obtain ⟨hxf_int, _⟩ := integrableOn_mul_f_and_mean F
  obtain ⟨hS_int, _, _⟩ := integrableOn_survivalFn_and_mul_le_tail F
  obtain ⟨hL_deriv_eq, hL_cont, hL_mono, _, hshift_props⟩ :=
    type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  obtain ⟨L_inv, _, hL_inv_left, hL_inv_right, hL_inv_mono, hL_inv_reg⟩ :=
    matchingIndex_type_inv_props F
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  let L_F : ℝ → ℝ := fun x ↦ ∫ t in F.quantileFn (1 / 2)..x, F.f t / (t * F.survivalFn t)
  -- Properties of `G_dom`
  have hdom_int : IntegrableOn (fun z ↦ F.survivalFn z + z * F.f z) F.interiorInterval volume :=
    hS_int.add hxf_int
  have hdom_iv : ∀ y ∈ Ico F.θMin B,
      IntervalIntegrable (fun z ↦ F.survivalFn z + z * F.f z) volume F.θMin y := fun y hy ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1).mpr
      (hdom_int.mono_set fun z hz ↦ hint_F.symm ▸ ⟨hz.1, hz.2.trans_le hy.2.le⟩)
  have hG_dom_cont : ContinuousOn G_dom (Ico F.θMin B) := by
    intro y hy
    let y₁ := (y + B) / 2
    have hy₁_Ico : y₁ ∈ Ico F.θMin B :=
      ⟨by dsimp [y₁]; linarith [hy.1, hy.2], by dsimp [y₁]; linarith [hy.2]⟩
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (hdom_iv y₁ hy₁_Ico) left_mem_uIcc
    rw [uIcc_of_le hy₁_Ico.1] at hprim
    refine (hprim y ⟨hy.1, by dsimp [y₁]; linarith [hy.2]⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio y₁, isOpen_Iio, show y < y₁ by dsimp [y₁]; linarith [hy.2],
      fun z hz ↦ ⟨hz.2.1, hz.1.le⟩⟩
  have hG_dom_min : G_dom F.θMin = 0 := intervalIntegral.integral_same
  have hG_dom_mono : MonotoneOn G_dom (Ico F.θMin B) := by
    intro y₁ hy₁ y₂ hy₂ hle
    dsimp only [G_dom]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hdom_iv y₁ hy₁)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
        (hdom_int.mono_set fun z hz ↦ hint_F.symm ▸ ⟨hy₁.1.trans_lt hz.1, hz.2.trans hy₂.2⟩))]
    have hnn : 0 ≤ ∫ z in y₁..y₂, (F.survivalFn z + z * F.f z) := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun z hz ↦ ?_
      have hz_int : z ∈ F.interiorInterval := hint_F.symm ▸ ⟨hy₁.1.trans_lt hz.1, hz.2.trans hy₂.2⟩
      exact add_nonneg (F.survivalFn_pos hz_int.2).le
        (mul_nonneg (F.θMin_nonneg.trans hz_int.1.le) (F.f_pos z hz_int.1 hz_int.2).le)
    linarith
  have hG_dom_le_C : ∀ y ∈ Ico F.θMin B, G_dom y ≤ C_dom := by
    intro y hy
    dsimp only [G_dom, C_dom]
    rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hdom_int
      (ae_restrict_iff' hm |>.mpr (Eventually.of_forall fun z hz ↦
        add_nonneg (F.survivalFn_pos hz.2).le
          (mul_nonneg (F.θMin_nonneg.trans hz.1.le) (F.f_pos z hz.1 hz.2).le)))
      (show Ioo F.θMin y ⊆ F.interiorInterval from fun z hz ↦
        hint_F.symm ▸ ⟨hz.1, hz.2.trans hy.2⟩).eventuallyLE
  have hG_dom_deriv : ∀ y ∈ Ioo F.θMin B, HasDerivAt G_dom (F.survivalFn y + y * F.f y) y := by
    intro y hy
    have hy_int : y ∈ F.interiorInterval := hint_F.symm ▸ hy
    have hcont : ContinuousOn (fun z ↦ F.survivalFn z + z * F.f z) F.interiorInterval :=
      F.continuous_survivalFn.continuousOn.add (continuousOn_id.mul F.f_continuousOn)
    exact intervalIntegral.integral_hasDerivAt_right (hdom_iv y ⟨hy.1.le, hy.2⟩)
      (hcont.stronglyMeasurableAtFilter F.isOpen_interiorInterval y hy_int)
      (hcont.continuousAt (F.isOpen_interiorInterval.mem_nhds hy_int))
  have hG_dom_top : Tendsto (fun n : ℕ ↦ G_dom (F.quantileFn (1 - 1 / ((n : ℝ) + 2))))
      atTop (𝓝 C_dom) := by
    let r_seq : ℕ → ℝ := fun n ↦ F.quantileFn (1 - 1 / ((n : ℝ) + 2))
    have hu_mem : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact ⟨by linarith [(div_lt_one (zero_lt_one.trans hd)).mpr hd],
        by linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
    have hr_int : ∀ n, r_seq n ∈ F.interiorInterval := fun n ↦
      F.quantileFn_mem_interiorInterval (hu_mem n)
    have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    let f_dom := fun z ↦ F.survivalFn z + z * F.f z
    have hrew : ∀ n, G_dom (r_seq n) =
        ∫ z in F.interiorInterval, (Ioo F.θMin (r_seq n)).indicator f_dom z := by
      intro n
      have hsub : Ioo F.θMin (r_seq n) ⊆ F.interiorInterval := fun z hz ↦
        hint_F.symm ▸ ⟨hz.1, hz.2.trans (hint_F ▸ hr_int n).2⟩
      dsimp only [G_dom, f_dom]
      rw [intervalIntegral.integral_of_le (hr_int n).1.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
    refine Tendsto.congr' (Eventually.of_forall fun n ↦ (hrew n).symm) ?_
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖f_dom z‖)
      (fun _ ↦ hdom_int.aestronglyMeasurable.indicator measurableSet_Ioo) hdom_int.norm
      (fun _ ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self _ z) ?_
    filter_upwards [ae_restrict_mem hm] with z hz
    have hp : 0 < 1 - F.cdfFn z := sub_pos.mpr (F.cdfFn_lt_one hz.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv_lim.eventually (gt_mem_nhds hp)] with n hn
    have hlt : z < r_seq n := by
      have hq := F.strictMonoOn_quantileFn (a := F.cdfFn z) (b := 1 - 1 / ((n : ℝ) + 2))
        ⟨ProbabilityTheory.cdf_nonneg F.μ z, F.cdfFn_lt_one hz.2⟩
        ⟨(hu_mem n).1.le, (hu_mem n).2⟩ (by linarith)
      rwa [F.quantileFn_cdfFn ⟨hz.1.le, hz.2.le⟩] at hq
    exact (indicator_of_mem (show z ∈ Ioo F.θMin (r_seq n) from ⟨hz.1, hlt⟩) f_dom).symm
  -- Per-`n` interpolation curve `y_s`
  refine ⟨hdom_int, hG_dom_cont, hG_dom_min, hG_dom_mono, hG_dom_le_C, hG_dom_deriv, hG_dom_top,
    fun n ↦ ?_⟩
  let η := η_seq n
  let a := a_seq n
  let j := j_seq n
  let h := a + j
  let U_n := Ioo (x₀_seq n) B
  have hηp : 0 < η := (hη_mem n).1
  have hη_i : η ∈ Ioo (-ηBar) ηBar := hη_Ioo n
  have hfp1 := shiftedDisaster_type_formula (F_can η) F
    (hF_can η hη_i).2.1 (hF_can η hη_i).2.2.1 hMax (κ_seq n + a)
  have hfp0 := shiftedDisaster_type_formula F F rfl rfl hMax h
  have hx₀_Ico : x₀_seq n ∈ Ico F.θMin B := hfp1.2.1
  have hU_sub : U_n ⊆ F.interiorInterval := fun x hx ↦
    hint_F.symm ▸ ⟨hx₀_Ico.1.trans_lt hx.1, hx.2⟩
  have hy0_eq : ∀ t ∈ U_n, y₀_seq n t ∈ F.interiorInterval ∧ L_F (y₀_seq n t) = L_F t + h := by
    intro t ht
    have ht' : t ∈ Ioo (F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn h)) B := by
      rw [halign n]; exact ht
    have h1 := hfp0.2.2.2.2.1 t ht'
    exact ⟨hint_F.symm ▸ h1.1, h1.2.1.trans (by rw [(hL_deriv_eq t (hU_sub ht)).2])⟩
  have hy1_eq : ∀ t ∈ U_n, y₁_seq n t ∈ F.interiorInterval ∧
      L_F (y₁_seq n t) = L_F t + a + J_η η t := by
    intro t ht
    have h1 := hfp1.2.2.2.2.1 t ht
    have hid := (hshift_props η hη_i t (hU_sub ht)).2.2.2.2.2
    refine ⟨hint_F.symm ▸ h1.1, ?_⟩
    have hrew : matchingIndex (F_can η).quantileFn ((F_can η).cdfFn t) + (κ_seq n + a) =
        L_F t + a + J_η η t := by
      dsimp only [κ_seq, L_F, J_η, R_η] at hid ⊢; linarith
    exact h1.2.1.trans hrew
  let ΔJ : ℝ → ℝ := fun t ↦ J_η η t - j
  let y_s : ℝ → ℝ → ℝ := fun s t ↦ L_inv (L_F t + h + s * ΔJ t)
  let dy_ds : ℝ → ℝ → ℝ := fun s t ↦
    ΔJ t * (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))
  let dy_dt : ℝ → ℝ → ℝ := fun s t ↦
    ((1 - s) * (F.f t / (t * F.survivalFn t)) +
      s * ((F_can η).f t / (t * (F_can η).survivalFn t))) *
      (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))
  have hz_in_RL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U_n,
      L_F t + h + s * ΔJ t ∈ L_F '' F.interiorInterval ∧
        L_F t + h + s * ΔJ t ∈ [[L_F (y₀_seq n t), L_F (y₁_seq n t)]] := by
    intro s hs t ht
    obtain ⟨hy0_i, hLy0⟩ := hy0_eq t ht
    obtain ⟨hy1_i, hLy1⟩ := hy1_eq t ht
    have hcomb : L_F t + h + s * ΔJ t = (1 - s) * L_F (y₀_seq n t) + s * L_F (y₁_seq n t) := by
      rw [hLy0, hLy1]; dsimp only [ΔJ, h]; ring
    have hmem_uIcc : L_F t + h + s * ΔJ t ∈ [[L_F (y₀_seq n t), L_F (y₁_seq n t)]] := by
      rw [hcomb]
      rcases le_total (L_F (y₀_seq n t)) (L_F (y₁_seq n t)) with hle | hge
      · rw [uIcc_of_le hle]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
      · rw [uIcc_of_ge hge]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have huIcc_sub : [[y₀_seq n t, y₁_seq n t]] ⊆ F.interiorInterval :=
      F.convex_interiorInterval.ordConnected.uIcc_subset hy0_i hy1_i
    exact ⟨image_mono huIcc_sub (intermediate_value_uIcc (hL_cont.mono huIcc_sub) hmem_uIcc),
      hmem_uIcc⟩
  have hΔJ_cont : ContinuousOn ΔJ U_n :=
    (show ContinuousOn (J_η η) U_n from fun z hz ↦
      (hshift_props η hη_i z (hU_sub hz)).2.2.2.2.1.continuousAt.continuousWithinAt).sub
      continuousOn_const
  have harg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ L_F p.2 + h + p.1 * ΔJ p.2) (Icc 0 1 ×ˢ U_n) :=
    (((hL_cont.mono hU_sub).comp continuousOn_snd fun _ hp ↦ hp.2).add continuousOn_const).add
      (continuousOn_fst.mul (hΔJ_cont.comp continuousOn_snd fun _ hp ↦ hp.2))
  have hy_s_cont : ContinuousOn (Function.uncurry y_s) (Icc 0 1 ×ˢ U_n) :=
    (show ContinuousOn L_inv (L_F '' F.interiorInterval) from
      fun z hz ↦ (hL_inv_reg z hz).1.continuousWithinAt).comp harg_cont
      fun p hp ↦ (hz_in_RL p.1 hp.1 p.2 hp.2).1
  have hy_s_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ U_n, y_s p.1 p.2 ∈ F.interiorInterval :=
    fun p hp ↦ (hL_inv_right _ (hz_in_RL p.1 hp.1 p.2 hp.2).1).1
  have hinv_factor_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ y_s p.1 p.2 * F.survivalFn (y_s p.1 p.2) / F.f (y_s p.1 p.2))
      (Icc 0 1 ×ˢ U_n) :=
    (hy_s_cont.mul (F.continuous_survivalFn.comp_continuousOn hy_s_cont)).div
      (F.f_continuousOn.comp hy_s_cont hy_s_mem)
      fun p hp ↦ (F.f_pos _ (hy_s_mem p hp).1 (hy_s_mem p hp).2).ne'
  have hdy_ds_cont : ContinuousOn (Function.uncurry dy_ds) (Icc 0 1 ×ˢ U_n) :=
    (hΔJ_cont.comp continuousOn_snd fun _ hp ↦ hp.2).mul hinv_factor_cont
  have hdy_dt_cont : ContinuousOn (Function.uncurry dy_dt) (Icc 0 1 ×ˢ U_n) := by
    have h1 : ContinuousOn (fun t ↦ F.f t / (t * F.survivalFn t)) U_n :=
      (F.f_continuousOn.div (continuousOn_id.mul F.continuous_survivalFn.continuousOn) fun t ht ↦
        (mul_pos (F.θMin_nonneg.trans_lt ht.1) (F.survivalFn_pos ht.2)).ne').mono hU_sub
    have h2 : ContinuousOn (fun t ↦ (F_can η).f t / (t * (F_can η).survivalFn t)) U_n := by
      have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
        unfold RegularValueDist.interiorInterval
        rw [(hF_can η hη_i).2.1, (hF_can η hη_i).2.2.1]
      exact ((F_can η).f_continuousOn.div
        (continuousOn_id.mul (F_can η).continuous_survivalFn.continuousOn) fun t ht ↦ by
          change t ∈ (F_can η).interiorInterval at ht
          rw [hint_eq] at ht
          have hp : 0 < (F_can η).survivalFn t := by
            linarith [(hf_surv_bounds η hη_i t ht).2.2.1, F.survivalFn_pos ht.2]
          exact (mul_pos (F.θMin_nonneg.trans_lt ht.1) hp).ne').mono
            (hU_sub.trans hint_eq.symm.subset)
    exact (((continuousOn_const.sub continuousOn_fst).mul
      (h1.comp continuousOn_snd fun _ hp ↦ hp.2)).add
      (continuousOn_fst.mul (h2.comp continuousOn_snd fun _ hp ↦ hp.2))).mul hinv_factor_cont
  refine ⟨y_s, dy_ds, dy_dt, hy_s_cont, hdy_ds_cont, hdy_dt_cont, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
  have ht_int := hU_sub ht
  obtain ⟨hy0_i, hLy0⟩ := hy0_eq t ht
  obtain ⟨hy1_i, hLy1⟩ := hy1_eq t ht
  have hy0_0 : y_s 0 t = y₀_seq n t := by
    dsimp only [y_s]; rw [zero_mul, add_zero, ← hLy0, hL_inv_left _ hy0_i]
  have hy1_1 : y_s 1 t = y₁_seq n t := by
    dsimp only [y_s]
    rw [one_mul, show L_F t + h + ΔJ t = L_F (y₁_seq n t) by rw [hLy1]; dsimp [h, ΔJ]; ring,
      hL_inv_left _ hy1_i]
  refine ⟨hy0_0, hy1_1, fun s hs ↦ ?_⟩
  obtain ⟨hz_RL, hz_uIcc⟩ := hz_in_RL s hs t ht
  have hys_int : y_s s t ∈ F.interiorInterval := (hL_inv_right _ hz_RL).1
  have hys_bounds : min (y₀_seq n t) (y₁_seq n t) ≤ y_s s t ∧
      y_s s t ≤ max (y₀_seq n t) (y₁_seq n t) := by
    have h0_RL : L_F (y₀_seq n t) ∈ L_F '' F.interiorInterval := ⟨y₀_seq n t, hy0_i, rfl⟩
    have h1_RL : L_F (y₁_seq n t) ∈ L_F '' F.interiorInterval := ⟨y₁_seq n t, hy1_i, rfl⟩
    have hl0 : L_inv (L_F (y₀_seq n t)) = y₀_seq n t := hL_inv_left _ hy0_i
    have hl1 : L_inv (L_F (y₁_seq n t)) = y₁_seq n t := hL_inv_left _ hy1_i
    dsimp only [y_s]
    rcases le_total (y₀_seq n t) (y₁_seq n t) with hle | hge
    · have hL_le := hL_mono.monotoneOn hy0_i hy1_i hle
      rw [uIcc_of_le hL_le] at hz_uIcc
      rw [min_eq_left hle, max_eq_right hle]
      have hlo := hL_inv_mono.monotoneOn h0_RL hz_RL hz_uIcc.1
      have hhi := hL_inv_mono.monotoneOn hz_RL h1_RL hz_uIcc.2
      rw [hl0] at hlo; rw [hl1] at hhi
      exact ⟨hlo, hhi⟩
    · have hL_ge := hL_mono.monotoneOn hy1_i hy0_i hge
      rw [uIcc_of_ge hL_ge] at hz_uIcc
      rw [min_eq_right hge, max_eq_left hge]
      have hlo := hL_inv_mono.monotoneOn h1_RL hz_RL hz_uIcc.1
      have hhi := hL_inv_mono.monotoneOn hz_RL h0_RL hz_uIcc.2
      rw [hl1] at hlo; rw [hl0] at hhi
      exact ⟨hlo, hhi⟩
  have hd_s : HasDerivAt (fun s' ↦ y_s s' t) (dy_ds s t) s := by
    have hd_in : HasDerivAt (fun s' ↦ L_F t + h + s' * ΔJ t) (ΔJ t) s :=
      ((hasDerivAt_const s (L_F t + h)).add ((hasDerivAt_id s).mul_const (ΔJ t))).congr_deriv
        (by ring)
    exact ((hL_inv_reg _ hz_RL).2.comp s hd_in).congr_deriv (by dsimp [dy_ds, y_s]; ring)
  have hd_t : HasDerivAt (fun t' ↦ y_s s t') (dy_dt s t) t := by
    have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht_int.1
    have hd_ΔJ : HasDerivAt ΔJ
        (((F_can η).f t / (F_can η).survivalFn t - F.f t / F.survivalFn t) / t) t :=
      (hshift_props η hη_i t ht_int).2.2.2.2.1.sub_const j
    have hd_in : HasDerivAt (fun t' ↦ L_F t' + h + s * ΔJ t')
        ((1 - s) * (F.f t / (t * F.survivalFn t)) +
          s * ((F_can η).f t / (t * (F_can η).survivalFn t))) t :=
      (((hL_deriv_eq t ht_int).1.add_const h).add (hd_ΔJ.const_mul s)).congr_deriv
        (by field_simp [ht_pos.ne']; ring)
    exact ((hL_inv_reg _ hz_RL).2.comp t hd_in).congr_deriv (by dsimp [dy_dt, y_s]; ring)
  have hfb := hf_surv_bounds η hη_i t ht_int
  have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht_int.1
  have hf_pos := F.f_pos t ht_int.1 ht_int.2
  have hS_pos := F.survivalFn_pos ht_int.2
  have hSη_pos : 0 < (F_can η).survivalFn t := by linarith [hfb.2.2.1]
  have hinv_pos : 0 < y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t) :=
    div_pos (mul_pos (F.θMin_nonneg.trans_lt hys_int.1) (F.survivalFn_pos hys_int.2))
      (F.f_pos _ hys_int.1 hys_int.2)
  have hrat_lo : (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) ≤
      (F_can η).f t / (t * (F_can η).survivalFn t) := by
    rw [le_div_iff₀ (mul_pos ht_pos hSη_pos)]
    have hle_S : t * (F_can η).survivalFn t ≤ (5 / 4 : ℝ) * (t * F.survivalFn t) := by
      nlinarith [hfb.2.2.2]
    calc (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) * (t * (F_can η).survivalFn t)
        ≤ (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) * ((5 / 4 : ℝ) * (t * F.survivalFn t)) :=
          mul_le_mul_of_nonneg_left hle_S (by positivity)
      _ = (3 / 4 : ℝ) * F.f t := by field_simp [(mul_pos ht_pos hS_pos).ne']
      _ ≤ (F_can η).f t := hfb.1
  have hcomb_lo : (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) ≤
      (1 - s) * (F.f t / (t * F.survivalFn t)) +
        s * ((F_can η).f t / (t * (F_can η).survivalFn t)) := by
    have hbase_pos : 0 < F.f t / (t * F.survivalFn t) := div_pos hf_pos (mul_pos ht_pos hS_pos)
    have hs_mul := mul_le_mul_of_nonneg_left hrat_lo hs.1
    have h1s : (3 / 5 : ℝ) * (1 - s) * (F.f t / (t * F.survivalFn t)) ≤
        (1 - s) * (F.f t / (t * F.survivalFn t)) := by nlinarith [hs.2, hbase_pos]
    linarith
  have hdy_dt_ge : (3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) *
      (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t)) ≤ dy_dt s t :=
    mul_le_mul_of_nonneg_right hcomb_lo hinv_pos.le
  have hdy_dt_pos : 0 < dy_dt s t :=
    (mul_pos (mul_pos (by norm_num) (div_pos hf_pos (mul_pos ht_pos hS_pos))) hinv_pos).trans_le
      hdy_dt_ge
  have hΔJ_le : |ΔJ t| ≤ (4 * K + B * C_j) * η / t := by
    have h4K := (hshift_props η hη_i t ht_int).2.2.2.1
    rw [abs_of_pos hηp] at h4K
    have ht_le_B : t ≤ B := ht.2.le
    rw [le_div_iff₀ ht_pos]
    have hprod : |ΔJ t| * t = |t * J_η η t - t * j| := by
      have hm := abs_mul (ΔJ t) t
      rw [abs_of_pos ht_pos] at hm
      rw [← hm]; congr 1; dsimp [ΔJ]; ring
    rw [hprod]
    calc |t * J_η η t - t * j|
        ≤ |t * J_η η t| + |t * j| := abs_sub _ _
      _ = |t * J_η η t| + t * |j| := by rw [abs_mul t j, abs_of_pos ht_pos]
      _ ≤ 4 * K * η + B * (C_j * η) :=
          add_le_add h4K (mul_le_mul ht_le_B (hCj_bdd n) (abs_nonneg _) hB.le)
      _ = (4 * K + B * C_j) * η := by ring
  have haη_le : (F_can η).f t / (F_can η).survivalFn t ≤
      (5 / 3 : ℝ) * (F.f t / F.survivalFn t) := by
    rw [div_le_iff₀ hSη_pos]
    calc (F_can η).f t ≤ (5 / 4 : ℝ) * F.f t := hfb.2.1
      _ = (5 / 3 : ℝ) * (F.f t / F.survivalFn t) * ((3 / 4 : ℝ) * F.survivalFn t) := by
          field_simp [hS_pos.ne']
      _ ≤ (5 / 3 : ℝ) * (F.f t / F.survivalFn t) * (F_can η).survivalFn t :=
          mul_le_mul_of_nonneg_left hfb.2.2.1 (by positivity)
  have hC0_bound : |dy_ds s t| * ((F_can η).f t / (F_can η).survivalFn t) ≤
      C_0 * η * dy_dt s t := by
    dsimp only [dy_ds]
    rw [abs_mul, abs_of_pos hinv_pos]
    have hKeff_nn : 0 ≤ 4 * K + B * C_j := by positivity
    calc |ΔJ t| * (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t)) *
            ((F_can η).f t / (F_can η).survivalFn t)
        = (|ΔJ t| * ((F_can η).f t / (F_can η).survivalFn t)) *
            (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t)) := by ring
      _ ≤ (((4 * K + B * C_j) * η / t) * ((5 / 3 : ℝ) * (F.f t / F.survivalFn t))) *
            (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t)) := by
          refine mul_le_mul_of_nonneg_right ?_ hinv_pos.le
          exact mul_le_mul hΔJ_le haη_le (div_nonneg (by linarith [hfb.1]) hSη_pos.le)
            (div_nonneg (mul_nonneg hKeff_nn hηp.le) ht_pos.le)
      _ = (25 / 9 : ℝ) * (4 * K + B * C_j) * η *
            ((3 / 5 : ℝ) * (F.f t / (t * F.survivalFn t)) *
              (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))) := by ring
      _ ≤ (25 / 9 : ℝ) * (4 * K + B * C_j) * η * dy_dt s t :=
          mul_le_mul_of_nonneg_left hdy_dt_ge (by positivity)
      _ ≤ C_0 * η * dy_dt s t := by
          dsimp only [C_0]
          have hnn : 0 ≤ (4 * K + B * C_j) * η * dy_dt s t :=
            mul_nonneg (mul_nonneg hKeff_nn hηp.le) hdy_dt_pos.le
          linarith
  exact ⟨hint_F ▸ hys_int, hys_bounds.1, hys_bounds.2, hd_s, hd_t, hdy_dt_pos, hC0_bound⟩

private theorem aligned_stageB_per_n_bounds (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    {η_seq a_seq j_seq : ℕ → ℝ} {C_j : ℝ}
    (hCj_nn : 0 ≤ C_j)
    (hη_mem : ∀ n, η_seq n ∈ Ioo (0 : ℝ) ηBar)
    (hCj_bdd : ∀ n, |j_seq n| ≤ C_j * η_seq n)
    (halign : ∀ n,
      F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (a_seq n + j_seq n)) =
        (F_can (η_seq n)).quantileFn
          (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn
            (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n))) :
    let B := F.θMax.toReal
    let κ_seq : ℕ → ℝ := fun n ↦ matchingShift (F_can (η_seq n)).quantileFn F.quantileFn
    let x₀_seq : ℕ → ℝ := fun n ↦
      (F_can (η_seq n)).quantileFn
        (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn (κ_seq n + a_seq n))
    let y₀_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch F.quantileFn F.quantileFn (a_seq n + j_seq n) (F.cdfFn x))
    let y₁_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch (F_can (η_seq n)).quantileFn F.quantileFn
        (κ_seq n + a_seq n) ((F_can (η_seq n)).cdfFn x))
    let a_n : ℕ → ℝ → ℝ := fun n t ↦ (F_can (η_seq n)).f t / (F_can (η_seq n)).survivalFn t
    let b₁_seq : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in x₀_seq n..x, y₁_seq n t * a_n n t
    let B0_seq : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in x₀_seq n..x, y₀_seq n t * a_n n t
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let Φ₁ : ℕ → ℝ → ℝ := fun n x ↦
      w_F (y₁_seq n x) * (F_can (η_seq n)).f x * Real.exp (-b₁_seq n x)
    let Φ₀ : ℕ → ℝ → ℝ := fun n x ↦
      w_F (y₀_seq n x) * (F_can (η_seq n)).f x * Real.exp (-B0_seq n x)
    let G_dom : ℝ → ℝ := fun y ↦ ∫ z in F.θMin..y, (F.survivalFn z + z * F.f z)
    let C_dom : ℝ := ∫ z in F.interiorInterval, (F.survivalFn z + z * F.f z)
    let C_0 : ℝ := 3 * (4 * K + B * C_j)
    ∀ n,
      let U_n := Ioo (x₀_seq n) B
      IntegrableOn (Φ₁ n) U_n volume ∧
      IntegrableOn (Φ₀ n) U_n volume ∧
      (∀ x ∈ U_n,
        IntegrableOn (fun t ↦ y₁_seq n t * a_n n t) (Ioo (x₀_seq n) x) volume ∧
        IntegrableOn (fun t ↦ y₀_seq n t * a_n n t) (Ioo (x₀_seq n) x) volume ∧
        0 ≤ b₁_seq n x ∧ 0 ≤ B0_seq n x ∧
        |b₁_seq n x - B0_seq n x| ≤ C_0 * η_seq n * (max (y₀_seq n x) (y₁_seq n x) - F.θMin)) ∧
      (∀ R ∈ U_n,
        ∫ x in Ioo R B, |Φ₁ n x - Φ₀ n x| ≤
          C_0 * η_seq n * (C_dom - G_dom (min (y₀_seq n R) (y₁_seq n R))) +
            (5 / 4 : ℝ) * C_0 * η_seq n * F.mean * F.survivalFn R) ∧
      (∀ R_low ∈ U_n,
        ∫ x in Ioo (x₀_seq n) R_low, |Φ₁ n x - Φ₀ n x| ≤
          C_0 * η_seq n * G_dom (max (y₀_seq n R_low) (y₁_seq n R_low)) +
            C_0 * η_seq n * F.mean * (max (y₀_seq n R_low) (y₁_seq n R_low) - F.θMin)) := by
  intro B κ_seq x₀_seq y₀_seq y₁_seq a_n b₁_seq B0_seq w_F Φ₁ Φ₀ G_dom C_dom C_0 n U_n
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hho_F : F.halfOpenSupport = Ico F.θMin B := halfOpenSupport_eq_Ico F hMax
  have hC0_nn : 0 ≤ C_0 := by dsimp [C_0]; positivity
  let η := η_seq n
  have hηp : 0 < η := (hη_mem n).1
  have hη_i : η ∈ Ioo (-ηBar) ηBar := ⟨(neg_lt_zero.mpr hηBar_pos).trans hηp, (hη_mem n).2⟩
  obtain ⟨_, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  obtain ⟨_, _, hG_dom_min, hG_dom_mono, hG_dom_le_C, hG_dom_deriv, _, hcurve⟩ :=
    aligned_stageB_interp_curve F δ hMax hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
      hCj_nn hη_mem hCj_bdd halign
  obtain ⟨y_s, dy_ds, dy_dt, hy_s_cont, hdy_ds_cont, hdy_dt_cont, _, hys_pt⟩ := hcurve n
  have hfp1 := shiftedDisaster_type_formula (F_can η) F
    (hF_can η hη_i).2.1 (hF_can η hη_i).2.2.1 hMax (κ_seq n + a_seq n)
  have hx₀_Ico : x₀_seq n ∈ Ico F.θMin B := hfp1.2.1
  have hU_sub : U_n ⊆ F.interiorInterval := fun x hx ↦
    hint_F.symm ▸ ⟨hx₀_Ico.1.trans_lt hx.1, hx.2⟩
  have hint_eq : (F_can η).interiorInterval = F.interiorInterval := by
    unfold RegularValueDist.interiorInterval
    rw [(hF_can η hη_i).2.1, (hF_can η hη_i).2.2.1]
  have ha_η_cont : ContinuousOn (a_n n) U_n :=
    ((F_can η).f_continuousOn.div (F_can η).continuous_survivalFn.continuousOn fun t ht ↦
      ((F_can η).survivalFn_pos ht.2).ne').mono (hU_sub.trans hint_eq.symm.subset)
  have hy0_cont_U : ContinuousOn (y₀_seq n) U_n :=
    (hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht⟩).congr fun t ht ↦ (hys_pt t ht).1.symm
  have hy1_cont_U : ContinuousOn (y₁_seq n) U_n :=
    (hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨⟨zero_le_one, le_rfl⟩, ht⟩).congr fun t ht ↦ (hys_pt t ht).2.1.symm
  have hy0_mem_U : ∀ t ∈ U_n, y₀_seq n t ∈ Ioo F.θMin B := fun t ht ↦ by
    have h0 : y_s 0 t = y₀_seq n t := (hys_pt t ht).1
    rw [← h0]; exact ((hys_pt t ht).2.2 0 ⟨le_rfl, zero_le_one⟩).1
  have hy1_mem_U : ∀ t ∈ U_n, y₁_seq n t ∈ Ioo F.θMin B := fun t ht ↦ by
    have h1 : y_s 1 t = y₁_seq n t := (hys_pt t ht).2.1
    rw [← h1]; exact ((hys_pt t ht).2.2 1 ⟨zero_le_one, le_rfl⟩).1
  -- Compact subinterval `[x₁, x] ⊆ U_n` exposure difference bound
  have hsub_int_bound : ∀ x₁ x : ℝ, x₁ ∈ U_n → x ∈ U_n → x₁ ≤ x →
      ∫ t in x₁..x, |y₁_seq n t - y₀_seq n t| * a_n n t ≤
        C_0 * η * (max (y₀_seq n x) (y₁_seq n x) - F.θMin) := by
    intro x₁ x hx₁ hx hle
    have hIcc_U : Icc x₁ x ⊆ U_n := fun t ht ↦ ⟨hx₁.1.trans_le ht.1, ht.2.trans_lt hx.2⟩
    have hrect_sub : Icc (0 : ℝ) 1 ×ˢ Icc x₁ x ⊆ Icc (0 : ℝ) 1 ×ˢ U_n := prod_mono Subset.rfl hIcc_U
    have hpt_t : ∀ t ∈ Icc x₁ x,
        |y₁_seq n t - y₀_seq n t| * a_n n t ≤ C_0 * η * ∫ s in (0 : ℝ)..1, dy_dt s t := by
      intro t ht
      have ht_U := hIcc_U ht
      obtain ⟨hy0, hy1, hst⟩ := hys_pt t ht_U
      have hs_cont : ContinuousOn (fun s ↦ y_s s t) [[(0 : ℝ), 1]] := by
        rw [uIcc_of_le zero_le_one]
        exact hy_s_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, ht_U⟩
      have hds_cont : ContinuousOn (fun s ↦ dy_ds s t) [[(0 : ℝ), 1]] := by
        rw [uIcc_of_le zero_le_one]
        exact hdy_ds_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, ht_U⟩
      have hdt_cont : ContinuousOn (fun s ↦ dy_dt s t) [[(0 : ℝ), 1]] := by
        rw [uIcc_of_le zero_le_one]
        exact hdy_dt_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, ht_U⟩
      have hftc_s := intervalIntegral.integral_eq_sub_of_hasDeriv_right hs_cont
        (fun s hs ↦ by
          rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
          exact (hst s ⟨hs.1.le, hs.2.le⟩).2.2.2.1.hasDerivWithinAt)
        (hds_cont.intervalIntegrable (μ := volume))
      rw [hy1, hy0] at hftc_s
      have ht_G₁ : t ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub ht_U
      have ha_nn : 0 ≤ a_n n t :=
        div_nonneg ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le ((F_can η).survivalFn_pos ht_G₁.2).le
      rw [← hftc_s, ← Real.norm_eq_abs]
      have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
        (f := fun s ↦ dy_ds s t)
      calc ‖∫ s in (0 : ℝ)..1, dy_ds s t‖ * a_n n t
          ≤ (∫ s in (0 : ℝ)..1, |dy_ds s t|) * a_n n t := by
            simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hle1 ha_nn
        _ = ∫ s in (0 : ℝ)..1, |dy_ds s t| * a_n n t :=
            (intervalIntegral.integral_mul_const _ _).symm
        _ ≤ ∫ s in (0 : ℝ)..1, C_0 * η * dy_dt s t := by
            refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
              (((continuous_abs.comp_continuousOn hds_cont).mul
                continuousOn_const).intervalIntegrable)
              ((hdt_cont.const_mul _).intervalIntegrable)
              fun s hs ↦ (hst s hs).2.2.2.2.2.2
        _ = C_0 * η * ∫ s in (0 : ℝ)..1, dy_dt s t := intervalIntegral.integral_const_mul _ _
    have hlhs_iv : IntervalIntegrable (fun t ↦ |y₁_seq n t - y₀_seq n t| * a_n n t) volume x₁ x :=
      (uIcc_of_le hle ▸ (continuous_abs.comp_continuousOn
        ((hy1_cont_U.mono hIcc_U).sub (hy0_cont_U.mono hIcc_U))).mul (ha_η_cont.mono hIcc_U))
        |>.intervalIntegrable
    have hdy_dt_swap : ContinuousOn (Function.uncurry fun t s ↦ dy_dt s t)
        (Icc x₁ x ×ˢ Icc (0 : ℝ) 1) :=
      (hdy_dt_cont.mono hrect_sub).comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have hrhs_iv : IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..1, dy_dt s t) volume x₁ x :=
      (uIcc_of_le hle ▸ (continuousOn_rect_intervalIntegral hle zero_le_one hdy_dt_swap).1)
        |>.intervalIntegrable
    have hmono_int := intervalIntegral.integral_mono_on hle hlhs_iv
      (hrhs_iv.const_mul (C_0 * η)) hpt_t
    rw [intervalIntegral.integral_const_mul,
      swap_rect_intervalIntegral zero_le_one hle (hdy_dt_cont.mono hrect_sub)] at hmono_int
    have hinner_le : ∀ s ∈ Icc (0 : ℝ) 1,
        ∫ t in x₁..x, dy_dt s t ≤ max (y₀_seq n x) (y₁_seq n x) - F.θMin := by
      intro s hs
      have hyt_cont : ContinuousOn (fun t ↦ y_s s t) [[x₁, x]] := by
        rw [uIcc_of_le hle]
        exact hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hs, hIcc_U ht⟩
      have hdt_cont_x : ContinuousOn (fun t ↦ dy_dt s t) [[x₁, x]] := by
        rw [uIcc_of_le hle]
        exact hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨hs, hIcc_U ht⟩
      have hftc_t := intervalIntegral.integral_eq_sub_of_hasDeriv_right hyt_cont
        (fun t ht ↦ by
          rw [min_eq_left hle, max_eq_right hle] at ht
          exact ((hys_pt t (hIcc_U ⟨ht.1.le, ht.2.le⟩)).2.2 s hs).2.2.2.2.1.hasDerivWithinAt)
        (hdt_cont_x.intervalIntegrable (μ := volume))
      rw [hftc_t]
      have hhi := ((hys_pt x hx).2.2 s hs).2.2.1
      have hlo := ((hys_pt x₁ hx₁).2.2 s hs).1.1.le
      linarith
    have houter_cont := (continuousOn_rect_intervalIntegral zero_le_one hle
      (hdy_dt_cont.mono hrect_sub)).1
    have houter_le : ∫ s in (0 : ℝ)..1, ∫ t in x₁..x, dy_dt s t ≤
        max (y₀_seq n x) (y₁_seq n x) - F.θMin := by
      calc ∫ s in (0 : ℝ)..1, ∫ t in x₁..x, dy_dt s t
          ≤ ∫ _ in (0 : ℝ)..1, (max (y₀_seq n x) (y₁_seq n x) - F.θMin) :=
            intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
              ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ houter_cont).intervalIntegrable)
              intervalIntegrable_const hinner_le
        _ = max (y₀_seq n x) (y₁_seq n x) - F.θMin := by simp
    exact hmono_int.trans (mul_le_mul_of_nonneg_left houter_le (by positivity))
  -- Integrability of `y₁_seq n t * a_n n t` and `y₀_seq n t * a_n n t` on `Ioo (x₀_seq n) x`
  have hy_a_int : ∀ x ∈ U_n,
      IntegrableOn (fun t ↦ y₁_seq n t * a_n n t) (Ioo (x₀_seq n) x) volume ∧
        IntegrableOn (fun t ↦ y₀_seq n t * a_n n t) (Ioo (x₀_seq n) x) volume ∧
        0 ≤ b₁_seq n x ∧ 0 ≤ B0_seq n x := by
    intro x hx
    have hsub_U : Ioo (x₀_seq n) x ⊆ U_n := Ioo_subset_Ioo_right hx.2.le
    have hsub_int : Ioo (x₀_seq n) x ⊆ (F_can η).interiorInterval :=
      hsub_U.trans (hU_sub.trans hint_eq.symm.subset)
    have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub hx
    have hSx_pos : 0 < (F_can η).survivalFn x := (F_can η).survivalFn_pos hx_G₁.2
    have hdom_x : IntegrableOn (fun t ↦ (B / (F_can η).survivalFn x) * (F_can η).f t)
        (Ioo (x₀_seq n) x) volume :=
      ((F_can η).integrableOn_f.mono_set hsub_int).const_mul (B / (F_can η).survivalFn x)
    have hi1 : IntegrableOn (fun t ↦ y₁_seq n t * a_n n t) (Ioo (x₀_seq n) x) volume := by
      refine hdom_x.mono'
        (((hy1_cont_U.mono hsub_U).mul (ha_η_cont.mono hsub_U)).aestronglyMeasurable
          measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_U := hsub_U ht
      have ht_G₁ := hsub_int ht
      have hSt_pos := (F_can η).survivalFn_pos ht_G₁.2
      have hSt_ge : (F_can η).survivalFn x ≤ (F_can η).survivalFn t :=
        sub_le_sub_left ((cdf (F_can η).μ).mono ht.2.le) 1
      have hyt := hy1_mem_U t ht_U
      have hft_nn : 0 ≤ (F_can η).f t := ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
      dsimp only [a_n]
      rw [Real.norm_of_nonneg (mul_nonneg (F.θMin_nonneg.trans hyt.1.le)
        (div_nonneg hft_nn hSt_pos.le)),
        show y₁_seq n t * ((F_can η).f t / (F_can η).survivalFn t) =
          (y₁_seq n t / (F_can η).survivalFn t) * (F_can η).f t by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ hB.le hyt.2.le hSx_pos hSt_ge) hft_nn
    have hi0 : IntegrableOn (fun t ↦ y₀_seq n t * a_n n t) (Ioo (x₀_seq n) x) volume := by
      refine hdom_x.mono'
        (((hy0_cont_U.mono hsub_U).mul (ha_η_cont.mono hsub_U)).aestronglyMeasurable
          measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_U := hsub_U ht
      have ht_G₁ := hsub_int ht
      have hSt_pos := (F_can η).survivalFn_pos ht_G₁.2
      have hSt_ge : (F_can η).survivalFn x ≤ (F_can η).survivalFn t :=
        sub_le_sub_left ((cdf (F_can η).μ).mono ht.2.le) 1
      have hyt := hy0_mem_U t ht_U
      have hft_nn : 0 ≤ (F_can η).f t := ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
      dsimp only [a_n]
      rw [Real.norm_of_nonneg (mul_nonneg (F.θMin_nonneg.trans hyt.1.le)
        (div_nonneg hft_nn hSt_pos.le)),
        show y₀_seq n t * ((F_can η).f t / (F_can η).survivalFn t) =
          (y₀_seq n t / (F_can η).survivalFn t) * (F_can η).f t by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ hB.le hyt.2.le hSx_pos hSt_ge) hft_nn
    have hb1_nn : 0 ≤ b₁_seq n x := by
      dsimp only [b₁_seq]
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
      have ht_G₁ := hsub_int ht
      exact mul_nonneg (F.θMin_nonneg.trans (hy1_mem_U t (hsub_U ht)).1.le)
        (div_nonneg ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le ((F_can η).survivalFn_pos ht_G₁.2).le)
    have hB0_nn : 0 ≤ B0_seq n x := by
      dsimp only [B0_seq]
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
      have ht_G₁ := hsub_int ht
      exact mul_nonneg (F.θMin_nonneg.trans (hy0_mem_U t (hsub_U ht)).1.le)
        (div_nonneg ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le ((F_can η).survivalFn_pos ht_G₁.2).le)
    exact ⟨hi1, hi0, hb1_nn, hB0_nn⟩
  have hinv_seq_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
  have hlow_tail_lim : ∀ c ∈ U_n, ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioo (x₀_seq n) c) volume →
      Tendsto (fun k : ℕ ↦ ∫ t in (x₀_seq n + (c - x₀_seq n) / ((k : ℝ) + 2))..c, g t)
        atTop (𝓝 (∫ t in x₀_seq n..c, g t)) ∧
      Tendsto (fun k : ℕ ↦ ∫ t in x₀_seq n..(x₀_seq n + (c - x₀_seq n) / ((k : ℝ) + 2)), g t)
        atTop (𝓝 0) := by
    intro c hc g hg_int
    let x₁_seq : ℕ → ℝ := fun k ↦ x₀_seq n + (c - x₀_seq n) / ((k : ℝ) + 2)
    have hx₁_mem : ∀ k : ℕ, x₁_seq k ∈ Ioo (x₀_seq n) c := fun k ↦ by
      have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hpos : 0 < c - x₀_seq n := sub_pos.mpr hc.1
      exact ⟨by dsimp [x₁_seq]; linarith [div_pos hpos (zero_lt_one.trans hd)],
        by dsimp [x₁_seq]; linarith [div_lt_self hpos hd]⟩
    have hx₁_lim' : Tendsto x₁_seq atTop (𝓝 (x₀_seq n)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (c - x₀_seq n) * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using hinv_seq_lim.const_mul (c - x₀_seq n)
      have hsum : Tendsto (fun k : ℕ ↦ x₀_seq n + (c - x₀_seq n) * (1 / ((k : ℝ) + 2)))
          atTop (𝓝 (x₀_seq n)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := x₀_seq n)).add h0
      exact hsum.congr fun k ↦ by dsimp [x₁_seq]; ring
    have hrew1 : ∀ k, ∫ t in x₁_seq k..c, g t =
        ∫ t in Ioo (x₀_seq n) c, (Ioo (x₁_seq k) c).indicator g t := fun k ↦ by
      rw [intervalIntegral.integral_of_le (hx₁_mem k).2.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_left (hx₁_mem k).1.le)]
    have hlim1 : Tendsto (fun k : ℕ ↦ ∫ t in x₁_seq k..c, g t)
        atTop (𝓝 (∫ t in x₀_seq n..c, g t)) := by
      simp_rw [hrew1]
      rw [intervalIntegral.integral_of_le hc.1.le, integral_Ioc_eq_integral_Ioo]
      refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖g t‖)
        (fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioo) hg_int.norm
        (fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self g t) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx₁_lim'.eventually (gt_mem_nhds ht.1)] with k hk
      exact (indicator_of_mem (show t ∈ Ioo (x₁_seq k) c from ⟨hk, ht.2⟩) g).symm
    have hlim2 : Tendsto (fun k : ℕ ↦ ∫ t in x₀_seq n..x₁_seq k, g t) atTop (𝓝 0) := by
      have hsplit : ∀ k, ∫ t in x₀_seq n..x₁_seq k, g t =
          (∫ t in x₀_seq n..c, g t) - ∫ t in x₁_seq k..c, g t := fun k ↦ by
        have hiv1 : IntervalIntegrable g volume (x₀_seq n) (x₁_seq k) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (hx₁_mem k).1.le).mpr
            (hg_int.mono_set (Ioo_subset_Ioo_right (hx₁_mem k).2.le))
        have hiv2 : IntervalIntegrable g volume (x₁_seq k) c :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (hx₁_mem k).2.le).mpr
            (hg_int.mono_set (Ioo_subset_Ioo_left (hx₁_mem k).1.le))
        linarith [intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2]
      simp_rw [hsplit]
      simpa using (tendsto_const_nhds (x := ∫ t in x₀_seq n..c, g t)).sub hlim1
    exact ⟨hlim1, hlim2⟩
  -- 1. Pointwise exposure difference bound on `U_n`
  have hb_diff_bound : ∀ x ∈ U_n,
      |b₁_seq n x - B0_seq n x| ≤ C_0 * η * (max (y₀_seq n x) (y₁_seq n x) - F.θMin) := by
    intro x hx
    obtain ⟨hi1, hi0, _, _⟩ := hy_a_int x hx
    have hdiff_eq : b₁_seq n x - B0_seq n x =
        ∫ t in x₀_seq n..x, (y₁_seq n t - y₀_seq n t) * a_n n t := by
      dsimp only [b₁_seq, B0_seq]
      rw [← intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr hi1)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr hi0)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    let x₁_seq : ℕ → ℝ := fun k ↦ x₀_seq n + (x - x₀_seq n) / ((k : ℝ) + 2)
    have hx₁_mem : ∀ k : ℕ, x₁_seq k ∈ U_n ∧ x₁_seq k ≤ x := fun k ↦ by
      have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hpos : 0 < x - x₀_seq n := sub_pos.mpr hx.1
      have hlt : x₁_seq k < x := by dsimp [x₁_seq]; linarith [div_lt_self hpos hd]
      exact ⟨⟨by dsimp [x₁_seq]; linarith [div_pos hpos (zero_lt_one.trans hd)],
        hlt.trans hx.2⟩, hlt.le⟩
    have hg_sub_int : IntegrableOn (fun t ↦ (y₁_seq n t - y₀_seq n t) * a_n n t)
        (Ioo (x₀_seq n) x) volume :=
      IntegrableOn.congr_fun (hi1.sub hi0) (fun t _ ↦ by dsimp; ring) measurableSet_Ioo
    have hlim_sub := (hlow_tail_lim x hx hg_sub_int).1
    rw [← hdiff_eq] at hlim_sub
    refine le_of_tendsto ((continuous_abs.tendsto _).comp hlim_sub)
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← Real.norm_eq_abs]
    calc ‖∫ t in x₁_seq k..x, (y₁_seq n t - y₀_seq n t) * a_n n t‖
        ≤ ∫ t in x₁_seq k..x, ‖(y₁_seq n t - y₀_seq n t) * a_n n t‖ :=
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (hx₁_mem k).2
      _ = ∫ t in x₁_seq k..x, |y₁_seq n t - y₀_seq n t| * a_n n t := by
          refine intervalIntegral.integral_congr ?_
          rw [uIcc_of_le (hx₁_mem k).2]
          intro t ht
          have ht_G₁ : t ∈ (F_can η).interiorInterval :=
            hint_eq.symm ▸ hU_sub ⟨(hx₁_mem k).1.1.trans_le ht.1, ht.2.trans_lt hx.2⟩
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg
            ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le ((F_can η).survivalFn_pos ht_G₁.2).le)]
      _ ≤ C_0 * η * (max (y₀_seq n x) (y₁_seq n x) - F.θMin) :=
          hsub_int_bound (x₁_seq k) x (hx₁_mem k).1 hx (hx₁_mem k).2
  -- 2. Integrability of `Φ₁ n` and `Φ₀ n` on `U_n`
  have hb₁_cont_U : ContinuousOn (b₁_seq n) U_n := by
    intro x hx
    let x₂ := (x + B) / 2
    have hx₂_U : x₂ ∈ U_n :=
      ⟨by dsimp [x₂]; linarith [hx.1, hx.2], by dsimp [x₂]; linarith [hx.2]⟩
    have hlt : x < x₂ := by dsimp [x₂]; linarith [hx.2]
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx₂_U.1.le).mpr (hy_a_int x₂ hx₂_U).1)
      left_mem_uIcc
    rw [uIcc_of_le hx₂_U.1.le] at hprim
    refine (hprim x ⟨hx.1.le, hlt.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Ioo (x₀_seq n) x₂, isOpen_Ioo, ⟨hx.1, hlt⟩, fun z hz ↦ ⟨hz.1.1.le, hz.1.2.le⟩⟩
  have hB0_cont_U : ContinuousOn (B0_seq n) U_n := by
    intro x hx
    let x₂ := (x + B) / 2
    have hx₂_U : x₂ ∈ U_n :=
      ⟨by dsimp [x₂]; linarith [hx.1, hx.2], by dsimp [x₂]; linarith [hx.2]⟩
    have hlt : x < x₂ := by dsimp [x₂]; linarith [hx.2]
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx₂_U.1.le).mpr (hy_a_int x₂ hx₂_U).2.1)
      left_mem_uIcc
    rw [uIcc_of_le hx₂_U.1.le] at hprim
    refine (hprim x ⟨hx.1.le, hlt.le⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Ioo (x₀_seq n) x₂, isOpen_Ioo, ⟨hx.1, hlt⟩, fun z hz ↦ ⟨hz.1.1.le, hz.1.2.le⟩⟩
  have hfη_cont_U : ContinuousOn (F_can η).f U_n :=
    (F_can η).f_continuousOn.mono (hU_sub.trans hint_eq.symm.subset)
  have hΦ₁_cont_U : ContinuousOn (Φ₁ n) U_n :=
    ((hy1_cont_U.mul (F.continuous_survivalFn.comp_continuousOn hy1_cont_U)).mul hfη_cont_U).mul
      (Real.continuous_exp.comp_continuousOn hb₁_cont_U.neg)
  have hΦ₀_cont_U : ContinuousOn (Φ₀ n) U_n :=
    ((hy0_cont_U.mul (F.continuous_survivalFn.comp_continuousOn hy0_cont_U)).mul hfη_cont_U).mul
      (Real.continuous_exp.comp_continuousOn hB0_cont_U.neg)
  have hdom_U : IntegrableOn (fun x ↦ F.mean * (F_can η).f x) U_n volume :=
    ((F_can η).integrableOn_f.mono_set (hU_sub.trans hint_eq.symm.subset)).const_mul F.mean
  have hΦ₁_int_U : IntegrableOn (Φ₁ n) U_n volume := by
    refine hdom_U.mono' (hΦ₁_cont_U.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub hx
    have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
    have hy1 := hint_F.symm ▸ hy1_mem_U x hx
    have hnn : 0 ≤ Φ₁ n x :=
      mul_nonneg (mul_nonneg (mul_nonneg (F.θMin_nonneg.trans hy1.1.le)
        (F.survivalFn_pos hy1.2).le) hfη_nn) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hmean_le _ ⟨hy1.1.le, hy1.2⟩) hfη_nn)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hy_a_int x hx).2.2.1)) (Real.exp_pos _).le
      (mul_nonneg F.mean_nonneg hfη_nn)).trans_eq (mul_one _)
  have hΦ₀_int_U : IntegrableOn (Φ₀ n) U_n volume := by
    refine hdom_U.mono' (hΦ₀_cont_U.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub hx
    have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
    have hy0 := hint_F.symm ▸ hy0_mem_U x hx
    have hnn : 0 ≤ Φ₀ n x :=
      mul_nonneg (mul_nonneg (mul_nonneg (F.θMin_nonneg.trans hy0.1.le)
        (F.survivalFn_pos hy0.2).le) hfη_nn) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hmean_le _ ⟨hy0.1.le, hy0.2⟩) hfη_nn)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hy_a_int x hx).2.2.2)) (Real.exp_pos _).le
      (mul_nonneg F.mean_nonneg hfη_nn)).trans_eq (mul_one _)
  have hΦ_diff_int_U : IntegrableOn (fun x ↦ |Φ₁ n x - Φ₀ n x|) U_n volume :=
    IntegrableOn.congr_fun ((hΦ₁_int_U.sub hΦ₀_int_U).norm)
      (fun _ _ ↦ Real.norm_eq_abs _) measurableSet_Ioo
  -- 3. Compact `[a, b] ⊆ U_n` interpolation bounds
  have hrect_ab : ∀ a b : ℝ, a ∈ U_n → b ∈ U_n → a ≤ b →
      (∫ x in a..b, |Φ₁ n x - Φ₀ n x| ≤
        C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
            G_dom (min (y₀_seq n a) (y₁_seq n a))) +
          (5 / 4 : ℝ) * C_0 * η * F.mean * F.survivalFn a) ∧
      (∫ x in a..b, |Φ₁ n x - Φ₀ n x| ≤
        C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
            G_dom (min (y₀_seq n a) (y₁_seq n a))) +
          C_0 * η * F.mean * (max (y₀_seq n b) (y₁_seq n b) - F.θMin)) := by
    intro a b ha hb hab
    have hcut_ab : ∀ x₁ ∈ U_n, x₁ ≤ a →
        let B_cut : ℝ → ℝ → ℝ := fun s x ↦ ∫ t in x₁..x, y_s s t * a_n n t
        let H_cut : ℝ → ℝ → ℝ := fun s x ↦
          w_F (y_s s x) * (F_can η).f x * Real.exp (-B_cut s x)
        (∫ x in a..b, |H_cut 1 x - H_cut 0 x| ≤
          C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
              G_dom (min (y₀_seq n a) (y₁_seq n a))) +
            (5 / 4 : ℝ) * C_0 * η * F.mean * F.survivalFn a) ∧
        (∫ x in a..b, |H_cut 1 x - H_cut 0 x| ≤
          C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
              G_dom (min (y₀_seq n a) (y₁_seq n a))) +
            C_0 * η * F.mean * (max (y₀_seq n b) (y₁_seq n b) - F.θMin)) := by
      intro x₁ hx₁ hx₁a B_cut_let H_cut_let
      have hx₁b : x₁ ≤ b := hx₁a.trans hab
      have hIcc_x₁b : Icc x₁ b ⊆ U_n := fun t ht ↦ ⟨hx₁.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
      have hIcc_ab : Icc a b ⊆ Icc x₁ b := Icc_subset_Icc_left hx₁a
      have hIcc_ab_U : Icc a b ⊆ U_n := hIcc_ab.trans hIcc_x₁b
      have hrect_x₁b : Icc (0 : ℝ) 1 ×ˢ Icc x₁ b ⊆ Icc (0 : ℝ) 1 ×ˢ U_n :=
        prod_mono Subset.rfl hIcc_x₁b
      have hya_cont : ContinuousOn (Function.uncurry fun s t ↦ y_s s t * a_n n t)
          (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
        (hy_s_cont.mono hrect_x₁b).mul
          ((ha_η_cont.mono hIcc_x₁b).comp continuousOn_snd fun _ hp ↦ hp.2)
      have hdysa_cont : ContinuousOn (Function.uncurry fun s t ↦ dy_ds s t * a_n n t)
          (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
        (hdy_ds_cont.mono hrect_x₁b).mul
          ((ha_η_cont.mono hIcc_x₁b).comp continuousOn_snd fun _ hp ↦ hp.2)
      obtain ⟨B_cut, hB_cut_def, hB_cut_cont⟩ :
          ∃ B_cut : ℝ → ℝ → ℝ,
            (∀ s x, B_cut s x = ∫ t in x₁..x, y_s s t * a_n n t) ∧
            ContinuousOn (Function.uncurry B_cut) (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
        ⟨fun s x ↦ ∫ t in x₁..x, y_s s t * a_n n t, fun _ _ ↦ rfl,
          (continuousOn_rect_intervalIntegral zero_le_one hx₁b hya_cont).2⟩
      obtain ⟨dB_ds, hdB_ds_def, hdB_ds_cont⟩ :
          ∃ dB_ds : ℝ → ℝ → ℝ,
            (∀ s x, dB_ds s x = ∫ t in x₁..x, dy_ds s t * a_n n t) ∧
            ContinuousOn (Function.uncurry dB_ds) (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
        ⟨fun s x ↦ ∫ t in x₁..x, dy_ds s t * a_n n t, fun _ _ ↦ rfl,
          (continuousOn_rect_intervalIntegral zero_le_one hx₁b hdysa_cont).2⟩
      have hfη_cont_x₁b : ContinuousOn (F_can η).f (Icc x₁ b) :=
        (F_can η).f_continuousOn.mono (hIcc_x₁b.trans (hU_sub.trans hint_eq.symm.subset))
      have hys_mem_int : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc x₁ b, y_s p.1 p.2 ∈ F.interiorInterval :=
        fun p hp ↦ hint_F.symm ▸ ((hys_pt p.2 (hIcc_x₁b hp.2)).2.2 p.1 hp.1).1
      have hw_ys_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w_F (y_s p.1 p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
        (hy_s_cont.mono hrect_x₁b).mul
          (F.continuous_survivalFn.comp_continuousOn (hy_s_cont.mono hrect_x₁b))
      obtain ⟨H_cut, hH_cut_def, hH_cut_cont⟩ :
          ∃ H_cut : ℝ → ℝ → ℝ,
            (∀ s x, H_cut s x = w_F (y_s s x) * (F_can η).f x * Real.exp (-B_cut s x)) ∧
            ContinuousOn (Function.uncurry H_cut) (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
        ⟨fun s x ↦ w_F (y_s s x) * (F_can η).f x * Real.exp (-B_cut s x), fun _ _ ↦ rfl,
          (hw_ys_cont.mul (hfη_cont_x₁b.comp continuousOn_snd fun _ hp ↦ hp.2)).mul
            (Real.continuous_exp.comp_continuousOn hB_cut_cont.neg)⟩
      obtain ⟨dH_ds, hdH_ds_def, hdH_ds_cont⟩ :
          ∃ dH_ds : ℝ → ℝ → ℝ,
            (∀ s x, dH_ds s x =
              ((F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)) * dy_ds s x -
                w_F (y_s s x) * dB_ds s x) * (F_can η).f x * Real.exp (-B_cut s x)) ∧
            ContinuousOn (Function.uncurry dH_ds) (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) := by
        refine ⟨_, fun _ _ ↦ rfl, ?_⟩
        have hwf' : ContinuousOn
            (fun p : ℝ × ℝ ↦ F.survivalFn (y_s p.1 p.2) - y_s p.1 p.2 * F.f (y_s p.1 p.2))
            (Icc (0 : ℝ) 1 ×ˢ Icc x₁ b) :=
          (F.continuous_survivalFn.comp_continuousOn (hy_s_cont.mono hrect_x₁b)).sub
            ((hy_s_cont.mono hrect_x₁b).mul
              (F.f_continuousOn.comp (hy_s_cont.mono hrect_x₁b) hys_mem_int))
        exact (((hwf'.mul (hdy_ds_cont.mono hrect_x₁b)).sub
          (hw_ys_cont.mul hdB_ds_cont)).mul
            (hfη_cont_x₁b.comp continuousOn_snd fun _ hp ↦ hp.2)).mul
              (Real.continuous_exp.comp_continuousOn hB_cut_cont.neg)
      have hH_let_eq : ∀ s x, H_cut_let s x = H_cut s x := fun s x ↦ by
        dsimp only [H_cut_let, B_cut_let]; rw [hH_cut_def, hB_cut_def]
      have hB_cut_deriv_s : ∀ x ∈ Icc x₁ b, ∀ s ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun s' ↦ B_cut s' x) (dB_ds s x) s := by
        intro x hx s hs
        have hx₁x : x₁ ≤ x := hx.1
        have hdB_s_cont : ContinuousOn (fun u ↦ dB_ds u x) (Icc (0 : ℝ) 1) :=
          hdB_ds_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, hx⟩
        have hB_eq : ∀ u ∈ Icc (0 : ℝ) 1,
            B_cut u x = B_cut 0 x + ∫ v in (0 : ℝ)..u, dB_ds v x := by
          intro u hu
          have hrect_ux : Icc (0 : ℝ) u ×ˢ Icc x₁ x ⊆ Icc (0 : ℝ) 1 ×ˢ Icc x₁ b :=
            prod_mono (Icc_subset_Icc_right hu.2) (Icc_subset_Icc_right hx.2)
          simp_rw [hdB_ds_def _ x]
          rw [show ∫ v in (0 : ℝ)..u, ∫ t in x₁..x, dy_ds v t * a_n n t =
              ∫ t in x₁..x, ∫ v in (0 : ℝ)..u, dy_ds v t * a_n n t from
            (swap_rect_intervalIntegral hu.1 hx₁x (hdysa_cont.mono hrect_ux)).symm]
          have hcongr : ∫ t in x₁..x, (∫ v in (0 : ℝ)..u, dy_ds v t * a_n n t) =
              ∫ t in x₁..x, (y_s u t * a_n n t - y_s 0 t * a_n n t) := by
            refine intervalIntegral.integral_congr ?_
            rw [uIcc_of_le hx₁x]
            intro t ht
            have ht_U := hIcc_x₁b ⟨ht.1, ht.2.trans hx.2⟩
            have hys_u_cont : ContinuousOn (fun v ↦ y_s v t) [[(0 : ℝ), u]] := by
              rw [uIcc_of_le hu.1]
              exact hy_s_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun v hv ↦ ⟨⟨hv.1, hv.2.trans hu.2⟩, ht_U⟩
            have hdys_u_cont : ContinuousOn (fun v ↦ dy_ds v t) [[(0 : ℝ), u]] := by
              rw [uIcc_of_le hu.1]
              exact hdy_ds_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun v hv ↦ ⟨⟨hv.1, hv.2.trans hu.2⟩, ht_U⟩
            have hftc_u := intervalIntegral.integral_eq_sub_of_hasDeriv_right hys_u_cont
              (fun v hv ↦ by
                rw [min_eq_left hu.1, max_eq_right hu.1] at hv
                exact ((hys_pt t ht_U).2.2 v ⟨hv.1.le, hv.2.le.trans hu.2⟩)
                  |>.2.2.2.1.hasDerivWithinAt)
              (hdys_u_cont.intervalIntegrable (μ := volume))
            dsimp only
            rw [intervalIntegral.integral_mul_const, hftc_u]; ring
          rw [hcongr]
          have hc_u : ContinuousOn (fun t ↦ y_s u t * a_n n t) [[x₁, x]] := by
            rw [uIcc_of_le hx₁x]
            exact hya_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun t ht ↦ ⟨hu, ht.1, ht.2.trans hx.2⟩
          have hc_0 : ContinuousOn (fun t ↦ y_s 0 t * a_n n t) [[x₁, x]] := by
            rw [uIcc_of_le hx₁x]
            exact hya_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun t ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht.1, ht.2.trans hx.2⟩
          rw [intervalIntegral.integral_sub hc_u.intervalIntegrable hc_0.intervalIntegrable,
            hB_cut_def u x, hB_cut_def 0 x]; ring
        have hd_prim : HasDerivAt (fun s' ↦ ∫ v in (0 : ℝ)..s', dB_ds v x) (dB_ds s x) s :=
          intervalIntegral.integral_hasDerivAt_right
            ((uIcc_of_le hs.1.le ▸ hdB_s_cont.mono (Icc_subset_Icc_right hs.2.le))
              |>.intervalIntegrable)
            (hdB_s_cont.mono Ioo_subset_Icc_self |>.stronglyMeasurableAtFilter isOpen_Ioo s hs)
            (hdB_s_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
        exact ((hasDerivAt_const s (B_cut 0 x)).add hd_prim).congr_of_eventuallyEq
          (eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hB_eq) |>.congr_deriv (zero_add _)
      have hH_diff_le : ∀ x ∈ Icc a b,
          |H_cut 1 x - H_cut 0 x| ≤ ∫ s in (0 : ℝ)..1, |dH_ds s x| := by
        intro x hx
        have hx_x₁b := hIcc_ab hx
        have hx_U := hIcc_ab_U hx
        have hH_s_cont : ContinuousOn (fun s ↦ H_cut s x) [[(0 : ℝ), 1]] := by
          rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
          exact hH_cut_cont.comp
            ((continuousOn_id (s := Icc (0 : ℝ) 1)).prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, hx_x₁b⟩
        have hdH_s_cont : ContinuousOn (fun s ↦ dH_ds s x) [[(0 : ℝ), 1]] := by
          rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
          exact hdH_ds_cont.comp
            ((continuousOn_id (s := Icc (0 : ℝ) 1)).prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, hx_x₁b⟩
        have hftc_H := intervalIntegral.integral_eq_sub_of_hasDeriv_right hH_s_cont
          (fun s hs ↦ by
            rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
            have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
            have hys_int := hint_F.symm ▸ ((hys_pt x hx_U).2.2 s hs_Icc).1
            have hd_ys := ((hys_pt x hx_U).2.2 s hs_Icc).2.2.2.1
            have hd_w : HasDerivAt w_F (F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x))
                (y_s s x) :=
              ((hasDerivAt_id (y_s s x)).mul (hasDerivAt_survivalFn F hys_int)).congr_deriv
                (by dsimp; ring)
            have hd_H : HasDerivAt (fun s' ↦ H_cut s' x) (dH_ds s x) s :=
              ((((hd_w.comp s hd_ys).mul_const ((F_can η).f x)).mul
                ((hB_cut_deriv_s x hx_x₁b s hs).neg).exp).congr_of_eventuallyEq
                (Eventually.of_forall fun s' ↦ hH_cut_def s' x)).congr_deriv
                (by rw [hdH_ds_def s x]; dsimp [w_F]; ring)
            exact hd_H.hasDerivWithinAt)
          (hdH_s_cont.intervalIntegrable (μ := volume))
        rw [← hftc_H, ← Real.norm_eq_abs]
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
            (f := fun s ↦ dH_ds s x)
      have hrect_ab_sub : Icc (0 : ℝ) 1 ×ˢ Icc a b ⊆ Icc (0 : ℝ) 1 ×ˢ Icc x₁ b :=
        prod_mono Subset.rfl hIcc_ab
      have habs_dH_cont : ContinuousOn (Function.uncurry fun s x ↦ |dH_ds s x|)
          (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
        continuous_abs.comp_continuousOn (hdH_ds_cont.mono hrect_ab_sub)
      have habs_dH_swap : ContinuousOn (Function.uncurry fun x s ↦ |dH_ds s x|)
          (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
        habs_dH_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
      have hlhs_H_iv : IntervalIntegrable (fun x ↦ |H_cut 1 x - H_cut 0 x|) volume a b := by
        have hc1 : ContinuousOn (fun x ↦ H_cut 1 x) (Icc a b) :=
          hH_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨⟨zero_le_one, le_rfl⟩, hIcc_ab hx⟩
        have hc0 : ContinuousOn (fun x ↦ H_cut 0 x) (Icc a b) :=
          hH_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨⟨le_rfl, zero_le_one⟩, hIcc_ab hx⟩
        exact (uIcc_of_le hab ▸ (continuous_abs.comp_continuousOn (hc1.sub hc0)))
          |>.intervalIntegrable
      have hrhs_H_iv : IntervalIntegrable (fun x ↦ ∫ s in (0 : ℝ)..1, |dH_ds s x|) volume a b :=
        (uIcc_of_le hab ▸ (continuousOn_rect_intervalIntegral hab zero_le_one habs_dH_swap).1)
          |>.intervalIntegrable
      have hstep1 : ∫ x in a..b, |H_cut 1 x - H_cut 0 x| ≤
          ∫ s in (0 : ℝ)..1, ∫ x in a..b, |dH_ds s x| := by
        rw [← swap_rect_intervalIntegral zero_le_one hab habs_dH_cont]
        exact intervalIntegral.integral_mono_on hab hlhs_H_iv hrhs_H_iv hH_diff_le
      have hs_inner_bounds : ∀ s ∈ Icc (0 : ℝ) 1,
          (∫ x in a..b, |dH_ds s x| ≤
            C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
                G_dom (min (y₀_seq n a) (y₁_seq n a))) +
              (5 / 4 : ℝ) * C_0 * η * F.mean * F.survivalFn a) ∧
          (∫ x in a..b, |dH_ds s x| ≤
            C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
                G_dom (min (y₀_seq n a) (y₁_seq n a))) +
              C_0 * η * F.mean * (max (y₀_seq n b) (y₁_seq n b) - F.θMin)) := by
        intro s hs
        let termA : ℝ → ℝ := fun x ↦
          C_0 * η * ((F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x)) * dy_dt s x)
        let termB_up : ℝ → ℝ := fun x ↦
          (5 / 4 : ℝ) * C_0 * η * F.mean * F.survivalFn a *
            (y_s s x * a_n n x * Real.exp (-B_cut s x))
        let termB_lo : ℝ → ℝ := fun x ↦
          C_0 * η * F.mean * (max (y₀_seq n b) (y₁_seq n b) - F.θMin) * (F_can η).f x
        have hB_cut_nn : ∀ x ∈ Icc x₁ b, 0 ≤ B_cut s x := by
          intro x hx
          rw [hB_cut_def s x]
          refine intervalIntegral.integral_nonneg hx.1 fun t ht ↦ ?_
          have ht_U := hIcc_x₁b ⟨ht.1, ht.2.trans hx.2⟩
          have hys_t := ((hys_pt t ht_U).2.2 s hs).1
          have ht_G₁ : t ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub ht_U
          exact mul_nonneg (F.θMin_nonneg.trans hys_t.1.le)
            (div_nonneg ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
              ((F_can η).survivalFn_pos ht_G₁.2).le)
        have hdB_le : ∀ x ∈ Icc a b, |dB_ds s x| ≤ C_0 * η * (y_s s x - y_s s x₁) := by
          intro x hx
          have hx_x₁b := hIcc_ab hx
          have hx₁x : x₁ ≤ x := hx_x₁b.1
          have hdysa_t_cont : ContinuousOn (fun t ↦ dy_ds s t * a_n n t) (Icc x₁ x) :=
            hdysa_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun t ht ↦ ⟨hs, ht.1, ht.2.trans hx_x₁b.2⟩
          have hdt_t_cont : ContinuousOn (fun t ↦ dy_dt s t) [[x₁, x]] := by
            rw [uIcc_of_le hx₁x]
            exact hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun t ht ↦ ⟨hs, hIcc_x₁b ⟨ht.1, ht.2.trans hx_x₁b.2⟩⟩
          have hys_t_cont : ContinuousOn (fun t ↦ y_s s t) [[x₁, x]] := by
            rw [uIcc_of_le hx₁x]
            exact hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun t ht ↦ ⟨hs, hIcc_x₁b ⟨ht.1, ht.2.trans hx_x₁b.2⟩⟩
          have hftc_y := intervalIntegral.integral_eq_sub_of_hasDeriv_right hys_t_cont
            (fun t ht ↦ by
              rw [min_eq_left hx₁x, max_eq_right hx₁x] at ht
              exact ((hys_pt t (hIcc_x₁b ⟨ht.1.le, ht.2.le.trans hx_x₁b.2⟩)).2.2 s hs)
                |>.2.2.2.2.1.hasDerivWithinAt)
            (hdt_t_cont.intervalIntegrable (μ := volume))
          rw [hdB_ds_def s x, ← Real.norm_eq_abs]
          calc ‖∫ t in x₁..x, dy_ds s t * a_n n t‖
              ≤ ∫ t in x₁..x, ‖dy_ds s t * a_n n t‖ :=
                intervalIntegral.norm_integral_le_integral_norm (μ := volume) hx₁x
            _ ≤ ∫ t in x₁..x, C_0 * η * dy_dt s t := by
                refine intervalIntegral.integral_mono_on hx₁x
                  ((uIcc_of_le hx₁x ▸ hdysa_t_cont.norm).intervalIntegrable)
                  ((hdt_t_cont.const_mul _).intervalIntegrable) fun t ht ↦ ?_
                have ht_U := hIcc_x₁b ⟨ht.1, ht.2.trans hx_x₁b.2⟩
                have ht_G₁ : t ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub ht_U
                have ha_nn : 0 ≤ a_n n t := div_nonneg ((F_can η).f_pos t ht_G₁.1 ht_G₁.2).le
                  ((F_can η).survivalFn_pos ht_G₁.2).le
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha_nn]
                exact ((hys_pt t ht_U).2.2 s hs).2.2.2.2.2.2
            _ = C_0 * η * (y_s s x - y_s s x₁) := by
                rw [intervalIntegral.integral_const_mul, hftc_y]
        have hpt_split : ∀ x ∈ Icc a b,
            |dH_ds s x| ≤ termA x +
              w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) := by
          intro x hx
          have hx_U := hIcc_ab_U hx
          have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub hx_U
          have hys_int := hint_F.symm ▸ ((hys_pt x hx_U).2.2 s hs).1
          have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
          have hSη_pos : 0 < (F_can η).survivalFn x := (F_can η).survivalFn_pos hx_G₁.2
          have hSη_le1 : (F_can η).survivalFn x ≤ 1 :=
            sub_le_self 1 (ProbabilityTheory.cdf_nonneg (F_can η).μ x)
          have hexp_pos : 0 ≤ Real.exp (-B_cut s x) := (Real.exp_pos _).le
          have hexp_le1 : Real.exp (-B_cut s x) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB_cut_nn x (hIcc_ab hx)))
          have hw_nn : 0 ≤ w_F (y_s s x) :=
            mul_nonneg (F.θMin_nonneg.trans hys_int.1.le) (F.survivalFn_pos hys_int.2).le
          have hwf'_le : |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| ≤
              F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x) := by
            have h1 : 0 ≤ F.survivalFn (y_s s x) := (F.survivalFn_pos hys_int.2).le
            have h2 : 0 ≤ y_s s x * F.f (y_s s x) :=
              mul_nonneg (F.θMin_nonneg.trans hys_int.1.le) (F.f_pos _ hys_int.1 hys_int.2).le
            exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
          have hf_le_a : (F_can η).f x * Real.exp (-B_cut s x) ≤ a_n n x := by
            calc (F_can η).f x * Real.exp (-B_cut s x)
                ≤ (F_can η).f x * 1 := mul_le_mul_of_nonneg_left hexp_le1 hfη_nn
              _ = (F_can η).f x := mul_one _
              _ ≤ (F_can η).f x / (F_can η).survivalFn x := by
                  rw [le_div_iff₀ hSη_pos]
                  exact (mul_le_mul_of_nonneg_left hSη_le1 hfη_nn).trans_eq (mul_one _)
          have hA_le : |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| *
              (F_can η).f x * Real.exp (-B_cut s x) ≤ termA x := by
            have hsum_nn : 0 ≤ F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x) :=
              add_nonneg (F.survivalFn_pos hys_int.2).le
                (mul_nonneg (F.θMin_nonneg.trans hys_int.1.le)
                  (F.f_pos _ hys_int.1 hys_int.2).le)
            calc |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| *
                    (F_can η).f x * Real.exp (-B_cut s x)
                = |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| *
                    (|dy_ds s x| * ((F_can η).f x * Real.exp (-B_cut s x))) := by ring
              _ ≤ (F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x)) *
                    (|dy_ds s x| * a_n n x) :=
                  mul_le_mul hwf'_le (mul_le_mul_of_nonneg_left hf_le_a (abs_nonneg _))
                    (mul_nonneg (abs_nonneg _) (mul_nonneg hfη_nn hexp_pos)) hsum_nn
              _ ≤ (F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x)) *
                    (C_0 * η * dy_dt s x) :=
                  mul_le_mul_of_nonneg_left (((hys_pt x hx_U).2.2 s hs).2.2.2.2.2.2) hsum_nn
              _ = termA x := by dsimp [termA]; ring
          rw [hdH_ds_def s x, abs_mul, abs_mul, abs_of_nonneg hfη_nn, abs_of_nonneg hexp_pos]
          have htri : |(F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)) * dy_ds s x -
              w_F (y_s s x) * dB_ds s x| ≤
            |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| +
              w_F (y_s s x) * |dB_ds s x| :=
            (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hw_nn])
          calc |(F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)) * dy_ds s x -
                  w_F (y_s s x) * dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x)
              ≤ (|F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| +
                  w_F (y_s s x) * |dB_ds s x|) * ((F_can η).f x * Real.exp (-B_cut s x)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right htri (mul_nonneg hfη_nn hexp_pos)
            _ = |F.survivalFn (y_s s x) - y_s s x * F.f (y_s s x)| * |dy_ds s x| *
                  (F_can η).f x * Real.exp (-B_cut s x) +
                  w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) := by ring
            _ ≤ termA x +
                  w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) := by
                linarith [hA_le]
        have hpt_up : ∀ x ∈ Icc a b, |dH_ds s x| ≤ termA x + termB_up x := by
          intro x hx
          have hx_U := hIcc_ab_U hx
          have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub hx_U
          have hys_int := hint_F.symm ▸ ((hys_pt x hx_U).2.2 s hs).1
          have hys_x₁_nn : 0 ≤ y_s s x₁ := F.θMin_nonneg.trans ((hys_pt x₁ hx₁).2.2 s hs).1.1.le
          have hw_le : w_F (y_s s x) ≤ F.mean := hmean_le _ ⟨hys_int.1.le, hys_int.2⟩
          have hSη_le : (F_can η).survivalFn x ≤ (5 / 4 : ℝ) * F.survivalFn a :=
            (sub_le_sub_left ((cdf (F_can η).μ).mono hx.1) 1).trans
              (hf_surv_bounds η hη_i a (hU_sub ha)).2.2.2
          have hSη_pos : 0 < (F_can η).survivalFn x := (F_can η).survivalFn_pos hx_G₁.2
          have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
          have hexp_nn : 0 ≤ Real.exp (-B_cut s x) := (Real.exp_pos _).le
          have hB_le : w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) ≤
              termB_up x := by
            have hdB_x : |dB_ds s x| ≤ C_0 * η * y_s s x :=
              (hdB_le x hx).trans (mul_le_mul_of_nonneg_left
                (sub_le_self _ hys_x₁_nn) (by positivity))
            calc w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x)
                ≤ F.mean * (C_0 * η * y_s s x) * ((F_can η).f x * Real.exp (-B_cut s x)) := by
                  rw [mul_assoc (w_F _ * _)]
                  refine mul_le_mul_of_nonneg_right (mul_le_mul hw_le hdB_x (abs_nonneg _)
                    F.mean_nonneg) (mul_nonneg hfη_nn hexp_nn)
              _ = C_0 * η * F.mean * (F_can η).survivalFn x *
                    (y_s s x * a_n n x * Real.exp (-B_cut s x)) := by
                  dsimp [a_n, η] at hSη_pos ⊢; field_simp [hSη_pos.ne']
              _ ≤ C_0 * η * F.mean * ((5 / 4 : ℝ) * F.survivalFn a) *
                    (y_s s x * a_n n x * Real.exp (-B_cut s x)) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hSη_le
                      (mul_nonneg (by positivity) F.mean_nonneg)) ?_
                  exact mul_nonneg (mul_nonneg (F.θMin_nonneg.trans hys_int.1.le)
                    (div_nonneg hfη_nn hSη_pos.le)) hexp_nn
              _ = termB_up x := by dsimp [termB_up]; ring
          linarith [hpt_split x hx, hB_le]
        have hpt_lo : ∀ x ∈ Icc a b, |dH_ds s x| ≤ termA x + termB_lo x := by
          intro x hx
          have hx_U := hIcc_ab_U hx
          have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub hx_U
          have hys_int := hint_F.symm ▸ ((hys_pt x hx_U).2.2 s hs).1
          have hw_le : w_F (y_s s x) ≤ F.mean := hmean_le _ ⟨hys_int.1.le, hys_int.2⟩
          have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
          have hexp_nn : 0 ≤ Real.exp (-B_cut s x) := (Real.exp_pos _).le
          have hexp_le1 : Real.exp (-B_cut s x) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB_cut_nn x (hIcc_ab hx)))
          have hys_xb : y_s s x ≤ y_s s b := by
            have hys_cont_xb : ContinuousOn (fun t ↦ y_s s t) [[x, b]] := by
              rw [uIcc_of_le hx.2]
              exact hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun t ht ↦ ⟨hs, hIcc_ab_U ⟨hx.1.trans ht.1, ht.2⟩⟩
            have hdt_cont_xb : ContinuousOn (fun t ↦ dy_dt s t) [[x, b]] := by
              rw [uIcc_of_le hx.2]
              exact hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun t ht ↦ ⟨hs, hIcc_ab_U ⟨hx.1.trans ht.1, ht.2⟩⟩
            have hftc_xb := intervalIntegral.integral_eq_sub_of_hasDeriv_right hys_cont_xb
              (fun t ht ↦ by
                rw [min_eq_left hx.2, max_eq_right hx.2] at ht
                exact ((hys_pt t (hIcc_ab_U ⟨hx.1.trans ht.1.le, ht.2.le⟩)).2.2 s hs)
                  |>.2.2.2.2.1.hasDerivWithinAt)
              (hdt_cont_xb.intervalIntegrable (μ := volume))
            have hnn_xb : 0 ≤ ∫ t in x..b, dy_dt s t :=
              intervalIntegral.integral_nonneg hx.2 fun t ht ↦
                ((hys_pt t (hIcc_ab_U ⟨hx.1.trans ht.1, ht.2⟩)).2.2 s hs).2.2.2.2.2.1.le
            linarith
          have hdiff_y_le : y_s s x - y_s s x₁ ≤ max (y₀_seq n b) (y₁_seq n b) - F.θMin := by
            have hhi := ((hys_pt b hb).2.2 s hs).2.2.1
            have hlo := ((hys_pt x₁ hx₁).2.2 s hs).1.1.le
            linarith
          have hmax_sub_nn : 0 ≤ max (y₀_seq n b) (y₁_seq n b) - F.θMin := by
            linarith [(hy0_mem_U b hb).1.le, le_max_left (y₀_seq n b) (y₁_seq n b)]
          have hB_le : w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x) ≤
              termB_lo x := by
            have hdB_x : |dB_ds s x| ≤ C_0 * η * (max (y₀_seq n b) (y₁_seq n b) - F.θMin) :=
              (hdB_le x hx).trans (mul_le_mul_of_nonneg_left hdiff_y_le (by positivity))
            calc w_F (y_s s x) * |dB_ds s x| * (F_can η).f x * Real.exp (-B_cut s x)
                ≤ F.mean * (C_0 * η * (max (y₀_seq n b) (y₁_seq n b) - F.θMin)) *
                    ((F_can η).f x * 1) := by
                  rw [mul_assoc (w_F _ * _)]
                  exact mul_le_mul (mul_le_mul hw_le hdB_x (abs_nonneg _) F.mean_nonneg)
                    (mul_le_mul_of_nonneg_left hexp_le1 hfη_nn)
                    (mul_nonneg hfη_nn hexp_nn) (mul_nonneg F.mean_nonneg (by positivity))
              _ = termB_lo x := by dsimp [termB_lo]; ring
          linarith [hpt_split x hx, hB_le]
        have hys_ab_cont : ContinuousOn (fun x ↦ y_s s x) (Icc a b) :=
          hy_s_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨hs, hIcc_ab_U hx⟩
        have htermA_cont : ContinuousOn termA (Icc a b) :=
          (((F.continuous_survivalFn.comp_continuousOn hys_ab_cont).add
            (hys_ab_cont.mul (F.f_continuousOn.comp hys_ab_cont fun x hx ↦
              show y_s s x ∈ F.interiorInterval from
                hint_F.symm ▸ ((hys_pt x (hIcc_ab_U hx)).2.2 s hs).1))).mul
            (hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun x hx ↦ ⟨hs, hIcc_ab_U hx⟩)).const_mul _
        have hint_termA : ∫ x in a..b, termA x ≤
            C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
              G_dom (min (y₀_seq n a) (y₁_seq n a))) := by
          have hG_comp_cont : ContinuousOn (fun x ↦ G_dom (y_s s x)) [[a, b]] := by
            rw [uIcc_of_le hab]
            have hG_cont : ContinuousOn G_dom (Ioo F.θMin B) := fun y hy ↦
              (hG_dom_deriv y hy).continuousAt.continuousWithinAt
            exact hG_cont.comp hys_ab_cont fun x hx ↦ ((hys_pt x (hIcc_ab_U hx)).2.2 s hs).1
          have hderiv_G_cont : ContinuousOn
              (fun x ↦ (F.survivalFn (y_s s x) + y_s s x * F.f (y_s s x)) * dy_dt s x)
              [[a, b]] := by
            rw [uIcc_of_le hab]
            exact ((F.continuous_survivalFn.comp_continuousOn hys_ab_cont).add
              (hys_ab_cont.mul (F.f_continuousOn.comp hys_ab_cont fun x hx ↦
                show y_s s x ∈ F.interiorInterval from
                  hint_F.symm ▸ ((hys_pt x (hIcc_ab_U hx)).2.2 s hs).1))).mul
              (hdy_dt_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun x hx ↦ ⟨hs, hIcc_ab_U hx⟩)
          have hftc_G := intervalIntegral.integral_eq_sub_of_hasDeriv_right hG_comp_cont
            (fun x hx ↦ by
              rw [min_eq_left hab, max_eq_right hab] at hx
              have hxb := (hys_pt x (hIcc_ab_U ⟨hx.1.le, hx.2.le⟩)).2.2 s hs
              exact ((hG_dom_deriv _ hxb.1).comp x hxb.2.2.2.2.1).hasDerivWithinAt)
            (hderiv_G_cont.intervalIntegrable (μ := volume))
          dsimp only [termA]
          rw [intervalIntegral.integral_const_mul, hftc_G]
          have hys_a := (hys_pt a ha).2.2 s hs
          have hys_b := (hys_pt b hb).2.2 s hs
          have hmin_Ico : min (y₀_seq n a) (y₁_seq n a) ∈ Ico F.θMin B := by
            rcases min_choice (y₀_seq n a) (y₁_seq n a) with h | h <;> rw [h]
            · exact ⟨(hy0_mem_U a ha).1.le, (hy0_mem_U a ha).2⟩
            · exact ⟨(hy1_mem_U a ha).1.le, (hy1_mem_U a ha).2⟩
          have hmax_Ico : max (y₀_seq n b) (y₁_seq n b) ∈ Ico F.θMin B := by
            rcases max_choice (y₀_seq n b) (y₁_seq n b) with h | h <;> rw [h]
            · exact ⟨(hy0_mem_U b hb).1.le, (hy0_mem_U b hb).2⟩
            · exact ⟨(hy1_mem_U b hb).1.le, (hy1_mem_U b hb).2⟩
          have hGa : G_dom (min (y₀_seq n a) (y₁_seq n a)) ≤ G_dom (y_s s a) :=
            hG_dom_mono hmin_Ico ⟨hys_a.1.1.le, hys_a.1.2⟩ hys_a.2.1
          have hGb : G_dom (y_s s b) ≤ G_dom (max (y₀_seq n b) (y₁_seq n b)) :=
            hG_dom_mono ⟨hys_b.1.1.le, hys_b.1.2⟩ hmax_Ico hys_b.2.2.1
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have htermB_up_cont : ContinuousOn termB_up (Icc a b) :=
          ((hya_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨hs, hIcc_ab hx⟩).mul
            (Real.continuous_exp.comp_continuousOn
              ((hB_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun x hx ↦ ⟨hs, hIcc_ab hx⟩).neg))).const_mul _
        have hint_termB_up : ∫ x in a..b, termB_up x ≤
            (5 / 4 : ℝ) * C_0 * η * F.mean * F.survivalFn a := by
          have hexp_B_cont : ContinuousOn (fun x ↦ -Real.exp (-B_cut s x)) [[a, b]] := by
            rw [uIcc_of_le hab]
            exact (Real.continuous_exp.comp_continuousOn
              ((hB_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun x hx ↦ ⟨hs, hIcc_ab hx⟩).neg)).neg
          have hderiv_B_cont : ContinuousOn
              (fun x ↦ y_s s x * a_n n x * Real.exp (-B_cut s x)) [[a, b]] := by
            rw [uIcc_of_le hab]
            exact (hya_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun x hx ↦ ⟨hs, hIcc_ab hx⟩).mul
              (Real.continuous_exp.comp_continuousOn
                ((hB_cut_cont.comp (continuousOn_const.prodMk continuousOn_id)
                  fun x hx ↦ ⟨hs, hIcc_ab hx⟩).neg))
          have hftc_exp := intervalIntegral.integral_eq_sub_of_hasDeriv_right hexp_B_cont
            (fun x hx ↦ by
              rw [min_eq_left hab, max_eq_right hab] at hx
              have hx_Icc : x ∈ Icc x₁ b := hIcc_ab ⟨hx.1.le, hx.2.le⟩
              have hya_x_cont : ContinuousOn (fun t ↦ y_s s t * a_n n t) (Icc x₁ b) :=
                hya_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hs, ht⟩
              have hx_in_Ioo : x ∈ Ioo x₁ b := ⟨lt_of_le_of_lt hx₁a hx.1, hx.2⟩
              have hd_Bx : HasDerivAt (fun x' ↦ B_cut s x') (y_s s x * a_n n x) x :=
                (intervalIntegral.integral_hasDerivAt_right
                  ((uIcc_of_le hx_Icc.1 ▸ hya_x_cont.mono
                    (Icc_subset_Icc_right hx_Icc.2)).intervalIntegrable)
                  (hya_x_cont.mono Ioo_subset_Icc_self
                    |>.stronglyMeasurableAtFilter isOpen_Ioo x hx_in_Ioo)
                  (hya_x_cont.continuousAt
                    (Icc_mem_nhds hx_in_Ioo.1 hx_in_Ioo.2))).congr_of_eventuallyEq
                  (Eventually.of_forall fun x' ↦ hB_cut_def s x')
              exact (((hd_Bx.neg).exp).neg).congr_deriv (by dsimp; ring) |>.hasDerivWithinAt)
            (hderiv_B_cont.intervalIntegrable (μ := volume))
          dsimp only [termB_up]
          rw [intervalIntegral.integral_const_mul, hftc_exp]
          have hexp_a_le1 : Real.exp (-B_cut s a) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hB_cut_nn a (hIcc_ab ⟨le_rfl, hab⟩)))
          have hexp_b_nn : 0 ≤ Real.exp (-B_cut s b) := (Real.exp_pos _).le
          have hSa_nn : 0 ≤ F.survivalFn a := (F.survivalFn_pos (hU_sub ha).2).le
          exact (mul_le_mul_of_nonneg_left
            (by linarith : -Real.exp (-B_cut s b) - -Real.exp (-B_cut s a) ≤ 1)
            (mul_nonneg (mul_nonneg (by positivity) F.mean_nonneg) hSa_nn)).trans_eq (mul_one _)
        have htermB_lo_cont : ContinuousOn termB_lo (Icc a b) :=
          (hfη_cont_x₁b.mono hIcc_ab).const_mul _
        have hint_termB_lo : ∫ x in a..b, termB_lo x ≤
            C_0 * η * F.mean * (max (y₀_seq n b) (y₁_seq n b) - F.θMin) := by
          have hf_int_le1 : ∫ x in a..b, (F_can η).f x ≤ 1 := by
            have hftc_f := intervalIntegral.integral_eq_sub_of_hasDeriv_right
              ((F_can η).continuous_cdfFn.continuousOn)
              (fun x hx ↦ by
                rw [min_eq_left hab, max_eq_right hab] at hx
                exact ((F_can η).hasDerivAt_cdfFn
                  (hint_eq.symm ▸ hU_sub (hIcc_ab_U ⟨hx.1.le, hx.2.le⟩))).hasDerivWithinAt)
              ((uIcc_of_le hab ▸ hfη_cont_x₁b.mono hIcc_ab).intervalIntegrable)
            rw [hftc_f]
            have h1 : (F_can η).cdfFn b ≤ 1 := ProbabilityTheory.cdf_le_one _ _
            have h2 : 0 ≤ (F_can η).cdfFn a := ProbabilityTheory.cdf_nonneg _ _
            linarith
          dsimp only [termB_lo]
          rw [intervalIntegral.integral_const_mul]
          have hmax_sub_nn : 0 ≤ max (y₀_seq n b) (y₁_seq n b) - F.θMin := by
            linarith [(hy0_mem_U b hb).1.le, le_max_left (y₀_seq n b) (y₁_seq n b)]
          exact (mul_le_mul_of_nonneg_left hf_int_le1
            (mul_nonneg (mul_nonneg (by positivity) F.mean_nonneg) hmax_sub_nn)).trans_eq
            (mul_one _)
        have hdH_ab_iv : IntervalIntegrable (fun x ↦ |dH_ds s x|) volume a b :=
          (uIcc_of_le hab ▸ (habs_dH_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨hs, hx⟩)).intervalIntegrable
        have hA_iv : IntervalIntegrable termA volume a b :=
          (uIcc_of_le hab ▸ htermA_cont).intervalIntegrable
        have hB_up_iv : IntervalIntegrable termB_up volume a b :=
          (uIcc_of_le hab ▸ htermB_up_cont).intervalIntegrable
        have hB_lo_iv : IntervalIntegrable termB_lo volume a b :=
          (uIcc_of_le hab ▸ htermB_lo_cont).intervalIntegrable
        refine ⟨?_, ?_⟩
        · calc ∫ x in a..b, |dH_ds s x|
              ≤ ∫ x in a..b, (termA x + termB_up x) :=
                intervalIntegral.integral_mono_on hab hdH_ab_iv (hA_iv.add hB_up_iv) hpt_up
            _ = (∫ x in a..b, termA x) + ∫ x in a..b, termB_up x :=
                intervalIntegral.integral_add hA_iv hB_up_iv
            _ ≤ C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
                  G_dom (min (y₀_seq n a) (y₁_seq n a))) +
                  (5 / 4 : ℝ) * C_0 * η * F.mean * F.survivalFn a :=
                add_le_add hint_termA hint_termB_up
        · calc ∫ x in a..b, |dH_ds s x|
              ≤ ∫ x in a..b, (termA x + termB_lo x) :=
                intervalIntegral.integral_mono_on hab hdH_ab_iv (hA_iv.add hB_lo_iv) hpt_lo
            _ = (∫ x in a..b, termA x) + ∫ x in a..b, termB_lo x :=
                intervalIntegral.integral_add hA_iv hB_lo_iv
            _ ≤ C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
                  G_dom (min (y₀_seq n a) (y₁_seq n a))) +
                  C_0 * η * F.mean * (max (y₀_seq n b) (y₁_seq n b) - F.θMin) :=
                add_le_add hint_termA hint_termB_lo
      have houter_dH_iv : IntervalIntegrable (fun s ↦ ∫ x in a..b, |dH_ds s x|) volume 0 1 :=
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
          (continuousOn_rect_intervalIntegral zero_le_one hab habs_dH_cont).1).intervalIntegrable
      simp_rw [hH_let_eq 1, hH_let_eq 0]
      refine ⟨hstep1.trans ?_, hstep1.trans ?_⟩
      · calc ∫ s in (0 : ℝ)..1, ∫ x in a..b, |dH_ds s x|
            ≤ ∫ _ in (0 : ℝ)..1,
                (C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
                    G_dom (min (y₀_seq n a) (y₁_seq n a))) +
                  (5 / 4 : ℝ) * C_0 * η * F.mean * F.survivalFn a) :=
              intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) houter_dH_iv
                intervalIntegrable_const fun s hs ↦ (hs_inner_bounds s hs).1
          _ = _ := by rw [intervalIntegral.integral_const, sub_zero, one_smul]
      · calc ∫ s in (0 : ℝ)..1, ∫ x in a..b, |dH_ds s x|
            ≤ ∫ _ in (0 : ℝ)..1,
                (C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
                    G_dom (min (y₀_seq n a) (y₁_seq n a))) +
                  C_0 * η * F.mean * (max (y₀_seq n b) (y₁_seq n b) - F.θMin)) :=
              intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) houter_dH_iv
                intervalIntegrable_const fun s hs ↦ (hs_inner_bounds s hs).2
          _ = _ := by rw [intervalIntegral.integral_const, sub_zero, one_smul]
    -- Pass `x₁_k → x₀_seq n` via scalar factorization
    let x₁_seq : ℕ → ℝ := fun k ↦ x₀_seq n + (a - x₀_seq n) / ((k : ℝ) + 2)
    have hx₁_mem : ∀ k : ℕ, x₁_seq k ∈ U_n ∧ x₁_seq k ≤ a := fun k ↦ by
      have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hpos : 0 < a - x₀_seq n := sub_pos.mpr ha.1
      have hlt : x₁_seq k < a := by dsimp [x₁_seq]; linarith [div_lt_self hpos hd]
      exact ⟨⟨by dsimp [x₁_seq]; linarith [div_pos hpos (zero_lt_one.trans hd)],
        hlt.trans ha.2⟩, hlt.le⟩
    obtain ⟨hi1_a, hi0_a, _, _⟩ := hy_a_int a ha
    let δ₁_seq : ℕ → ℝ := fun k ↦ ∫ t in x₀_seq n..x₁_seq k, y₁_seq n t * a_n n t
    let δ₀_seq : ℕ → ℝ := fun k ↦ ∫ t in x₀_seq n..x₁_seq k, y₀_seq n t * a_n n t
    have hδ₁_lim : Tendsto δ₁_seq atTop (𝓝 0) := (hlow_tail_lim a ha hi1_a).2
    have hδ₀_lim : Tendsto δ₀_seq atTop (𝓝 0) := (hlow_tail_lim a ha hi0_a).2
    have hIcc_U : Icc a b ⊆ U_n := fun t ht ↦ ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    have hΦ₁_ab : ContinuousOn (Φ₁ n) (Icc a b) := hΦ₁_cont_U.mono hIcc_U
    have hΦ₀_ab : ContinuousOn (Φ₀ n) (Icc a b) := hΦ₀_cont_U.mono hIcc_U
    have hΦ_diff_iv : IntervalIntegrable (fun x ↦ |Φ₁ n x - Φ₀ n x|) volume a b :=
      (uIcc_of_le hab ▸ (continuous_abs.comp_continuousOn (hΦ₁_ab.sub hΦ₀_ab))).intervalIntegrable
    have hΦ₁_iv : IntervalIntegrable (Φ₁ n) volume a b :=
      (uIcc_of_le hab ▸ hΦ₁_ab).intervalIntegrable
    have hΦ₀_iv : IntervalIntegrable (Φ₀ n) volume a b :=
      (uIcc_of_le hab ▸ hΦ₀_ab).intervalIntegrable
    have happrox_le : ∀ k : ℕ,
        ∫ x in a..b, |Φ₁ n x - Φ₀ n x| ≤
          (∫ x in a..b,
            |w_F (y_s 1 x) * (F_can η).f x *
                Real.exp (-(∫ t in x₁_seq k..x, y_s 1 t * a_n n t)) -
              w_F (y_s 0 x) * (F_can η).f x *
                Real.exp (-(∫ t in x₁_seq k..x, y_s 0 t * a_n n t))|) +
            |Real.exp (δ₁_seq k) - 1| * (∫ x in a..b, Φ₁ n x) +
            |Real.exp (δ₀_seq k) - 1| * (∫ x in a..b, Φ₀ n x) := by
      intro k
      let H₁_k : ℝ → ℝ := fun x ↦
        w_F (y_s 1 x) * (F_can η).f x * Real.exp (-(∫ t in x₁_seq k..x, y_s 1 t * a_n n t))
      let H₀_k : ℝ → ℝ := fun x ↦
        w_F (y_s 0 x) * (F_can η).f x * Real.exp (-(∫ t in x₁_seq k..x, y_s 0 t * a_n n t))
      have hH₁_eq : ∀ x ∈ Icc a b, H₁_k x = Real.exp (δ₁_seq k) * Φ₁ n x := by
        intro x hx
        obtain ⟨hi1_x, _, _, _⟩ := hy_a_int x (hIcc_U hx)
        have hx₁_lt : x₀_seq n < x₁_seq k := (hx₁_mem k).1.1
        have hx₁_le_x : x₁_seq k ≤ x := (hx₁_mem k).2.trans hx.1
        have hiv1 : IntervalIntegrable (fun t ↦ y₁_seq n t * a_n n t) volume
            (x₀_seq n) (x₁_seq k) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁_lt.le).mpr
            (hi1_x.mono_set (Ioo_subset_Ioo_right hx₁_le_x))
        have hiv2 : IntervalIntegrable (fun t ↦ y₁_seq n t * a_n n t) volume (x₁_seq k) x :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁_le_x).mpr
            (hi1_x.mono_set (Ioo_subset_Ioo_left hx₁_lt.le))
        have hys1_c : ∫ t in x₁_seq k..x, y_s 1 t * a_n n t =
            ∫ t in x₁_seq k..x, y₁_seq n t * a_n n t := by
          refine intervalIntegral.integral_congr ?_
          rw [uIcc_of_le hx₁_le_x]
          intro t ht; dsimp only
          rw [(hys_pt t ⟨hx₁_lt.trans_le ht.1, ht.2.trans_lt (hIcc_U hx).2⟩).2.1]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2
        dsimp only [H₁_k, Φ₁, δ₁_seq, b₁_seq]
        rw [(hys_pt x (hIcc_U hx)).2.1, hys1_c,
          show -(∫ t in x₁_seq k..x, y₁_seq n t * a_n n t) =
            (∫ t in x₀_seq n..x₁_seq k, y₁_seq n t * a_n n t) +
              -(∫ t in x₀_seq n..x, y₁_seq n t * a_n n t) by linarith [hsplit],
          Real.exp_add]
        ring
      have hH₀_eq : ∀ x ∈ Icc a b, H₀_k x = Real.exp (δ₀_seq k) * Φ₀ n x := by
        intro x hx
        obtain ⟨_, hi0_x, _, _⟩ := hy_a_int x (hIcc_U hx)
        have hx₁_lt : x₀_seq n < x₁_seq k := (hx₁_mem k).1.1
        have hx₁_le_x : x₁_seq k ≤ x := (hx₁_mem k).2.trans hx.1
        have hiv1 : IntervalIntegrable (fun t ↦ y₀_seq n t * a_n n t) volume
            (x₀_seq n) (x₁_seq k) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁_lt.le).mpr
            (hi0_x.mono_set (Ioo_subset_Ioo_right hx₁_le_x))
        have hiv2 : IntervalIntegrable (fun t ↦ y₀_seq n t * a_n n t) volume (x₁_seq k) x :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁_le_x).mpr
            (hi0_x.mono_set (Ioo_subset_Ioo_left hx₁_lt.le))
        have hys0_c : ∫ t in x₁_seq k..x, y_s 0 t * a_n n t =
            ∫ t in x₁_seq k..x, y₀_seq n t * a_n n t := by
          refine intervalIntegral.integral_congr ?_
          rw [uIcc_of_le hx₁_le_x]
          intro t ht; dsimp only
          rw [(hys_pt t ⟨hx₁_lt.trans_le ht.1, ht.2.trans_lt (hIcc_U hx).2⟩).1]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hiv1 hiv2
        dsimp only [H₀_k, Φ₀, δ₀_seq, B0_seq]
        rw [(hys_pt x (hIcc_U hx)).1, hys0_c,
          show -(∫ t in x₁_seq k..x, y₀_seq n t * a_n n t) =
            (∫ t in x₀_seq n..x₁_seq k, y₀_seq n t * a_n n t) +
              -(∫ t in x₀_seq n..x, y₀_seq n t * a_n n t) by linarith [hsplit],
          Real.exp_add]
        ring
      have hH_diff_iv : IntervalIntegrable (fun x ↦ |H₁_k x - H₀_k x|) volume a b := by
        have hc : ContinuousOn (fun x ↦ |H₁_k x - H₀_k x|) (Icc a b) :=
          continuous_abs.comp_continuousOn
            (((hΦ₁_ab.const_mul (Real.exp (δ₁_seq k))).congr fun x hx ↦ hH₁_eq x hx).sub
              ((hΦ₀_ab.const_mul (Real.exp (δ₀_seq k))).congr fun x hx ↦ hH₀_eq x hx))
        exact (uIcc_of_le hab ▸ hc).intervalIntegrable
      have hpt_tri : ∀ x ∈ Icc a b,
          |Φ₁ n x - Φ₀ n x| ≤ |H₁_k x - H₀_k x| +
            |Real.exp (δ₁_seq k) - 1| * Φ₁ n x + |Real.exp (δ₀_seq k) - 1| * Φ₀ n x := by
        intro x hx
        have hx_U := hIcc_U hx
        have hx_G₁ : x ∈ (F_can η).interiorInterval := hint_eq.symm ▸ hU_sub hx_U
        have hfη_nn : 0 ≤ (F_can η).f x := ((F_can η).f_pos x hx_G₁.1 hx_G₁.2).le
        have hΦ₁_nn : 0 ≤ Φ₁ n x :=
          mul_nonneg (mul_nonneg
            (mul_nonneg (F.θMin_nonneg.trans (hy1_mem_U x hx_U).1.le)
              (F.survivalFn_pos (hint_F.symm ▸ hy1_mem_U x hx_U).2).le) hfη_nn) (Real.exp_pos _).le
        have hΦ₀_nn : 0 ≤ Φ₀ n x :=
          mul_nonneg (mul_nonneg
            (mul_nonneg (F.θMin_nonneg.trans (hy0_mem_U x hx_U).1.le)
              (F.survivalFn_pos (hint_F.symm ▸ hy0_mem_U x hx_U).2).le) hfη_nn) (Real.exp_pos _).le
        rw [hH₁_eq x hx, hH₀_eq x hx]
        have hdecomp : Φ₁ n x - Φ₀ n x =
            (Real.exp (δ₁_seq k) * Φ₁ n x - Real.exp (δ₀_seq k) * Φ₀ n x) -
              (Real.exp (δ₁_seq k) - 1) * Φ₁ n x + (Real.exp (δ₀_seq k) - 1) * Φ₀ n x := by ring
        calc |Φ₁ n x - Φ₀ n x|
            ≤ |Real.exp (δ₁_seq k) * Φ₁ n x - Real.exp (δ₀_seq k) * Φ₀ n x -
                (Real.exp (δ₁_seq k) - 1) * Φ₁ n x| +
                |(Real.exp (δ₀_seq k) - 1) * Φ₀ n x| := by rw [hdecomp]; exact abs_add_le _ _
          _ ≤ |Real.exp (δ₁_seq k) * Φ₁ n x - Real.exp (δ₀_seq k) * Φ₀ n x| +
                |(Real.exp (δ₁_seq k) - 1) * Φ₁ n x| +
                |(Real.exp (δ₀_seq k) - 1) * Φ₀ n x| := by
              linarith [abs_sub (Real.exp (δ₁_seq k) * Φ₁ n x - Real.exp (δ₀_seq k) * Φ₀ n x)
                ((Real.exp (δ₁_seq k) - 1) * Φ₁ n x)]
          _ = _ := by rw [abs_mul, abs_of_nonneg hΦ₁_nn, abs_mul, abs_of_nonneg hΦ₀_nn]
      have hint_mono := intervalIntegral.integral_mono_on hab hΦ_diff_iv
        ((hH_diff_iv.add (hΦ₁_iv.const_mul _)).add (hΦ₀_iv.const_mul _)) hpt_tri
      rwa [intervalIntegral.integral_add (hH_diff_iv.add (hΦ₁_iv.const_mul _))
        (hΦ₀_iv.const_mul _), intervalIntegral.integral_add hH_diff_iv (hΦ₁_iv.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
    have herr_lim : Tendsto (fun k : ℕ ↦
        |Real.exp (δ₁_seq k) - 1| * (∫ x in a..b, Φ₁ n x) +
          |Real.exp (δ₀_seq k) - 1| * (∫ x in a..b, Φ₀ n x)) atTop (𝓝 0) := by
      have he1 : Tendsto (fun k : ℕ ↦ |Real.exp (δ₁_seq k) - 1|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.exp_zero, sub_self, abs_zero] using
          (continuous_abs.tendsto (Real.exp 0 - 1)).comp
            (((Real.continuous_exp.tendsto 0).comp hδ₁_lim).sub (tendsto_const_nhds (x := (1 : ℝ))))
      have he0 : Tendsto (fun k : ℕ ↦ |Real.exp (δ₀_seq k) - 1|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.exp_zero, sub_self, abs_zero] using
          (continuous_abs.tendsto (Real.exp 0 - 1)).comp
            (((Real.continuous_exp.tendsto 0).comp hδ₀_lim).sub (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using (he1.mul_const (∫ x in a..b, Φ₁ n x)).add (he0.mul_const (∫ x in a..b, Φ₀ n x))
    refine ⟨?_, ?_⟩
    · let C_up := C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
          G_dom (min (y₀_seq n a) (y₁_seq n a))) +
          (5 / 4 : ℝ) * C_0 * η * F.mean * F.survivalFn a
      have hrhs_lim : Tendsto (fun k : ℕ ↦ C_up +
          (|Real.exp (δ₁_seq k) - 1| * (∫ x in a..b, Φ₁ n x) +
            |Real.exp (δ₀_seq k) - 1| * (∫ x in a..b, Φ₀ n x))) atTop (𝓝 C_up) := by
        simpa using tendsto_const_nhds.add herr_lim
      exact ge_of_tendsto hrhs_lim (Eventually.of_forall fun k ↦ by
        have hc := (hcut_ab (x₁_seq k) (hx₁_mem k).1 (hx₁_mem k).2).1
        dsimp only [C_up] at hc ⊢
        linarith [hc, happrox_le k])
    · let C_lo := C_0 * η * (G_dom (max (y₀_seq n b) (y₁_seq n b)) -
          G_dom (min (y₀_seq n a) (y₁_seq n a))) +
          C_0 * η * F.mean * (max (y₀_seq n b) (y₁_seq n b) - F.θMin)
      have hrhs_lim : Tendsto (fun k : ℕ ↦ C_lo +
          (|Real.exp (δ₁_seq k) - 1| * (∫ x in a..b, Φ₁ n x) +
            |Real.exp (δ₀_seq k) - 1| * (∫ x in a..b, Φ₀ n x))) atTop (𝓝 C_lo) := by
        simpa using tendsto_const_nhds.add herr_lim
      exact ge_of_tendsto hrhs_lim (Eventually.of_forall fun k ↦ by
        have hc := (hcut_ab (x₁_seq k) (hx₁_mem k).1 (hx₁_mem k).2).2
        dsimp only [C_lo] at hc ⊢
        linarith [hc, happrox_le k])
  -- 4. Upper-tail bound (`R ∈ U_n`)
  have hupper_tail : ∀ R ∈ U_n,
      ∫ x in Ioo R B, |Φ₁ n x - Φ₀ n x| ≤
        C_0 * η * (C_dom - G_dom (min (y₀_seq n R) (y₁_seq n R))) +
          (5 / 4 : ℝ) * C_0 * η * F.mean * F.survivalFn R := by
    intro R hR
    have hTR_sub : Ioo R B ⊆ U_n := Ioo_subset_Ioo_left hR.1.le
    have hΦ_TR : IntegrableOn (fun x ↦ |Φ₁ n x - Φ₀ n x|) (Ioo R B) volume :=
      hΦ_diff_int_U.mono_set hTR_sub
    let r_seq : ℕ → ℝ := fun k ↦ B - (B - R) / ((k : ℝ) + 2)
    have hr_mem : ∀ k : ℕ, r_seq k ∈ Ioo R B := fun k ↦ by
      have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hpos : 0 < B - R := sub_pos.mpr hR.2
      exact ⟨by dsimp [r_seq]; linarith [div_lt_self hpos hd],
        by dsimp [r_seq]; linarith [div_pos hpos (zero_lt_one.trans hd)]⟩
    have hr_lim : Tendsto r_seq atTop (𝓝 B) := by
      have h0 : Tendsto (fun k : ℕ ↦ (B - R) * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using hinv_seq_lim.const_mul (B - R)
      have hs : Tendsto (fun k : ℕ ↦ B - (B - R) * (1 / ((k : ℝ) + 2))) atTop (𝓝 B) := by
        simpa using (tendsto_const_nhds (x := B)).sub h0
      exact hs.congr fun k ↦ by dsimp [r_seq]; ring
    have hlim_TR : Tendsto (fun k : ℕ ↦
        ∫ x in Ioo R B, (Ioo R (r_seq k)).indicator (fun z ↦ |Φ₁ n z - Φ₀ n z|) x)
        atTop (𝓝 (∫ x in Ioo R B, |Φ₁ n x - Φ₀ n x|)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖|Φ₁ n x - Φ₀ n x|‖)
        (fun _ ↦ hΦ_TR.aestronglyMeasurable.indicator measurableSet_Ioo) hΦ_TR.norm
        (fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr_lim.eventually (lt_mem_nhds hx.2)] with k hk
      exact (indicator_of_mem (show x ∈ Ioo R (r_seq k) from ⟨hx.1, hk⟩)
        (fun z ↦ |Φ₁ n z - Φ₀ n z|)).symm
    refine le_of_tendsto hlim_TR (Eventually.of_forall fun k ↦ ?_)
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_right (hr_mem k).2.le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hr_mem k).1.le]
    have hr_U : r_seq k ∈ U_n := ⟨hR.1.trans (hr_mem k).1, (hr_mem k).2⟩
    have hb_max_Ico : max (y₀_seq n (r_seq k)) (y₁_seq n (r_seq k)) ∈ Ico F.θMin B := by
      rcases max_choice (y₀_seq n (r_seq k)) (y₁_seq n (r_seq k)) with h | h <;> rw [h]
      · exact ⟨(hy0_mem_U _ hr_U).1.le, (hy0_mem_U _ hr_U).2⟩
      · exact ⟨(hy1_mem_U _ hr_U).1.le, (hy1_mem_U _ hr_U).2⟩
    have hG_le := hG_dom_le_C _ hb_max_Ico
    refine ((hrect_ab R (r_seq k) hR hr_U (hr_mem k).1.le).1).trans ?_
    have hmul_G := mul_le_mul_of_nonneg_left
      (by linarith : G_dom (max (y₀_seq n (r_seq k)) (y₁_seq n (r_seq k))) -
        G_dom (min (y₀_seq n R) (y₁_seq n R)) ≤ C_dom - G_dom (min (y₀_seq n R) (y₁_seq n R)))
      (by positivity : 0 ≤ C_0 * η)
    linarith
  -- 5. Lower-tail bound (`R_low ∈ U_n`)
  have hlower_tail : ∀ R_low ∈ U_n,
      ∫ x in Ioo (x₀_seq n) R_low, |Φ₁ n x - Φ₀ n x| ≤
        C_0 * η * G_dom (max (y₀_seq n R_low) (y₁_seq n R_low)) +
          C_0 * η * F.mean * (max (y₀_seq n R_low) (y₁_seq n R_low) - F.θMin) := by
    intro R_low hR
    have hΦ_lo := hΦ_diff_int_U.mono_set (Ioo_subset_Ioo_right hR.2.le)
    have hlim_lo := (hlow_tail_lim R_low hR hΦ_lo).1
    rw [intervalIntegral.integral_of_le hR.1.le, integral_Ioc_eq_integral_Ioo] at hlim_lo
    refine le_of_tendsto hlim_lo (Eventually.of_forall fun k ↦ ?_)
    let a_k := x₀_seq n + (R_low - x₀_seq n) / ((k : ℝ) + 2)
    have ha_k_mem : a_k ∈ U_n ∧ a_k ≤ R_low := by
      have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hpos : 0 < R_low - x₀_seq n := sub_pos.mpr hR.1
      have hlt : a_k < R_low := by dsimp [a_k]; linarith [div_lt_self hpos hd]
      exact ⟨⟨by dsimp [a_k]; linarith [div_pos hpos (zero_lt_one.trans hd)],
        hlt.trans hR.2⟩, hlt.le⟩
    have ha_min_Ico : min (y₀_seq n a_k) (y₁_seq n a_k) ∈ Ico F.θMin B := by
      rcases min_choice (y₀_seq n a_k) (y₁_seq n a_k) with h | h <;> rw [h]
      · exact ⟨(hy0_mem_U _ ha_k_mem.1).1.le, (hy0_mem_U _ ha_k_mem.1).2⟩
      · exact ⟨(hy1_mem_U _ ha_k_mem.1).1.le, (hy1_mem_U _ ha_k_mem.1).2⟩
    have hG_nn : 0 ≤ G_dom (min (y₀_seq n a_k) (y₁_seq n a_k)) :=
      hG_dom_min ▸ hG_dom_mono ⟨le_rfl, θMin_lt_toReal_θMax F hMax⟩ ha_min_Ico ha_min_Ico.1
    refine ((hrect_ab a_k R_low ha_k_mem.1 hR ha_k_mem.2).2).trans ?_
    have hmul_G := mul_le_mul_of_nonneg_left
      (by linarith : G_dom (max (y₀_seq n R_low) (y₁_seq n R_low)) -
        G_dom (min (y₀_seq n a_k) (y₁_seq n a_k)) ≤ G_dom (max (y₀_seq n R_low) (y₁_seq n R_low)))
      (by positivity : 0 ≤ C_0 * η)
    linarith
  exact ⟨hΦ₁_int_U, hΦ₀_int_U, fun x hx ↦
    ⟨(hy_a_int x hx).1, (hy_a_int x hx).2.1, (hy_a_int x hx).2.2.1, (hy_a_int x hx).2.2.2,
      hb_diff_bound x hx⟩,
    hupper_tail, hlower_tail⟩

private theorem aligned_stageB_compact_lip (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    {η_seq a_seq j_seq : ℕ → ℝ} {C_j : ℝ}
    (hCj_nn : 0 ≤ C_j)
    (hη_mem : ∀ n, η_seq n ∈ Ioo (0 : ℝ) ηBar)
    (hη_lim : Tendsto η_seq atTop (𝓝 0))
    (ha_lim : Tendsto a_seq atTop (𝓝 0))
    (hCj_bdd : ∀ n, |j_seq n| ≤ C_j * η_seq n)
    (hx₀_lim : Tendsto (fun n ↦
      (F_can (η_seq n)).quantileFn
        (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn
          (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n)))
      atTop (𝓝 F.θMin))
    (halign : ∀ n,
      F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (a_seq n + j_seq n)) =
        (F_can (η_seq n)).quantileFn
          (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn
            (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n)))
    {a b : ℝ} (hab : a < b) (ha : a ∈ Ioo F.θMin F.θMax.toReal)
    (hb : b ∈ Ioo F.θMin F.θMax.toReal) :
    let κ_seq : ℕ → ℝ := fun n ↦ matchingShift (F_can (η_seq n)).quantileFn F.quantileFn
    let x₀_seq : ℕ → ℝ := fun n ↦
      (F_can (η_seq n)).quantileFn
        (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn (κ_seq n + a_seq n))
    let y₀_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch F.quantileFn F.quantileFn (a_seq n + j_seq n) (F.cdfFn x))
    let y₁_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch (F_can (η_seq n)).quantileFn F.quantileFn
        (κ_seq n + a_seq n) ((F_can (η_seq n)).cdfFn x))
    let a_n : ℕ → ℝ → ℝ := fun n t ↦ (F_can (η_seq n)).f t / (F_can (η_seq n)).survivalFn t
    let b₁_seq : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in x₀_seq n..x, y₁_seq n t * a_n n t
    let B0_seq : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in x₀_seq n..x, y₀_seq n t * a_n n t
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    ∃ N_ab : ℕ, ∃ C_ab ≥ 0, ∀ n ≥ N_ab,
      x₀_seq n < a ∧
      (∀ t ∈ Icc a b, |y₁_seq n t - y₀_seq n t| * a_n n t ≤ C_ab * η_seq n) ∧
      (∀ x ∈ Icc a b,
        |w_F (y₁_seq n x) * (F_can (η_seq n)).f x * Real.exp (-b₁_seq n x) -
          w_F (y₀_seq n x) * (F_can (η_seq n)).f x * Real.exp (-B0_seq n x)| ≤
          C_ab * η_seq n) := by
  intro κ_seq x₀_seq y₀_seq y₁_seq a_n b₁_seq B0_seq w_F
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hη_Ioo : ∀ n, η_seq n ∈ Ioo (-ηBar) ηBar := fun n ↦
    ⟨(neg_lt_zero.mpr hηBar_pos).trans (hη_mem n).1, (hη_mem n).2⟩
  obtain ⟨_, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  obtain ⟨hL_deriv_eq, _, hL_mono, _, hshift_props⟩ :=
    type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  obtain ⟨_, _, _, _, _, _, _, hcurve⟩ :=
    aligned_stageB_interp_curve F δ hMax hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
      hCj_nn hη_mem hCj_bdd halign
  have hper_n := aligned_stageB_per_n_bounds F δ hMax hK hηBar_pos hηBar_leK hδ_bdd hD_cont
    hD_bounds hF_can hCj_nn hη_mem hCj_bdd halign
  let L_F : ℝ → ℝ := fun x ↦ ∫ t in F.quantileFn (1 / 2)..x, F.f t / (t * F.survivalFn t)
  let R_η : ℝ → ℝ → ℝ := fun η x ↦ Real.log (F.survivalFn x / (F_can η).survivalFn x)
  let J_η : ℝ → ℝ → ℝ := fun η x ↦
    R_η η x / x - ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
  let a_lo := (F.θMin + a) / 2
  let b_hi := (b + B) / 2
  have ha_lo_lt : a_lo < a := by dsimp [a_lo]; linarith [ha.1]
  have hb_lt_hi : b < b_hi := by dsimp [b_hi]; linarith [hb.2]
  have ha_lo_int : a_lo ∈ F.interiorInterval :=
    hint_F.symm ▸ ⟨by dsimp [a_lo]; linarith [ha.1], ha_lo_lt.trans ha.2⟩
  have hb_hi_int : b_hi ∈ F.interiorInterval :=
    hint_F.symm ▸ ⟨hb.1.trans hb_lt_hi, by dsimp [b_hi]; linarith [hb.2]⟩
  have ha_lo_le_hi : a_lo ≤ b_hi := (ha_lo_lt.trans (hab.trans hb_lt_hi)).le
  have hIcc_wide : Icc a_lo b_hi ⊆ F.interiorInterval := fun z hz ↦
    hint_F.symm ▸ ⟨(hint_F ▸ ha_lo_int).1.trans_le hz.1, hz.2.trans_lt (hint_F ▸ hb_hi_int).2⟩
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ha_lo_le_hi) (F.f_continuousOn.mono hIcc_wide)
  obtain ⟨z_max, _, hz_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ha_lo_le_hi) (F.f_continuousOn.mono hIcc_wide)
  let m_f := F.f z_min
  let M_f := F.f z_max
  have hm_f_pos : 0 < m_f := F.f_pos z_min (hIcc_wide hz_min_mem).1 (hIcc_wide hz_min_mem).2
  have hM_f_nn : 0 ≤ M_f := hm_f_pos.le.trans (hz_max hz_min_mem)
  have ha_pos : 0 < a := F.θMin_nonneg.trans_lt ha.1
  have hb_hi_pos : 0 < b_hi := F.θMin_nonneg.trans_lt (hint_F ▸ hb_hi_int).1
  have hSb_pos : 0 < F.survivalFn b := F.survivalFn_pos (hint_F.symm ▸ hb).2
  let gap := min (L_F a - L_F a_lo) (L_F b_hi - L_F b)
  have hgap_pos : 0 < gap := lt_min
    (sub_pos.mpr (hL_mono ha_lo_int (hint_F.symm ▸ ha) ha_lo_lt))
    (sub_pos.mpr (hL_mono (hint_F.symm ▸ hb) hb_hi_int hb_lt_hi))
  have hj_lim : Tendsto j_seq atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (Real.norm_eq_abs (j_seq n)).trans_le (hCj_bdd n))
      (by simpa using hη_lim.const_mul C_j)
  have hh_lim : Tendsto (fun n ↦ a_seq n + j_seq n) atTop (𝓝 0) := by
    simpa using ha_lim.add hj_lim
  obtain ⟨N_ab, hN_ab⟩ := eventually_atTop.mp
    (((hx₀_lim.eventually (gt_mem_nhds ha.1)).and
      (hh_lim.eventually (Metric.ball_mem_nhds 0 hgap_pos))).and
      ((ha_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hgap_pos))).and
        (hη_lim.eventually (gt_mem_nhds (show (0 : ℝ) < a * gap / (8 * (K + 1)) by
          exact div_pos (mul_pos ha_pos hgap_pos) (by positivity))))))
  let C_0 := 3 * (4 * K + B * C_j)
  let C_y := (4 * K + B * C_j) * b_hi / (a * m_f)
  let C_haz := (5 / 3 : ℝ) * M_f / F.survivalFn b
  let C_w := 1 + b_hi * M_f
  let C_f := (5 / 4 : ℝ) * M_f
  let C_b := C_0 * (b_hi - F.θMin)
  let C_ab := max (C_y * C_haz) (C_w * C_y * C_f + F.mean * C_f * C_b)
  have hC0_nn : 0 ≤ C_0 := by dsimp [C_0]; positivity
  have hC_ab_nn : 0 ≤ C_ab := le_max_of_le_left (by positivity)
  refine ⟨N_ab, C_ab, hC_ab_nn, fun n hn ↦ ?_⟩
  obtain ⟨⟨hx₀_lt_a, hh_ball⟩, ⟨ha_ball, hη_gap⟩⟩ := hN_ab n hn
  rw [Real.dist_eq, sub_zero] at hh_ball ha_ball
  let η := η_seq n
  have hηp : 0 < η := (hη_mem n).1
  have hη_i := hη_Ioo n
  obtain ⟨y_s, dy_ds, _, hy_s_cont, hdy_ds_cont, _, hdy_ds_eq, hys_pt⟩ := hcurve n
  have hfp1 := shiftedDisaster_type_formula (F_can η) F
    (hF_can η hη_i).2.1 (hF_can η hη_i).2.2.1 hMax (κ_seq n + a_seq n)
  have hfp0 := shiftedDisaster_type_formula F F rfl rfl hMax (a_seq n + j_seq n)
  have hy_wide_all : ∀ t ∈ Icc a b,
      t ∈ Ioo (x₀_seq n) B ∧
      y₀_seq n t ∈ Icc a_lo b_hi ∧
      y₁_seq n t ∈ Icc a_lo b_hi ∧
      |y₁_seq n t - y₀_seq n t| ≤ C_y * η := by
    intro t ht
    have ht_U : t ∈ Ioo (x₀_seq n) B := ⟨hx₀_lt_a.trans_le ht.1, ht.2.trans_lt hb.2⟩
    have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    have ht0 : t ∈ Ioo (F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn
        (a_seq n + j_seq n))) B := by rw [halign n]; exact ht_U
    have hp0 := hfp0.2.2.2.2.1 t ht0
    have hp1 := hfp1.2.2.2.2.1 t ht_U
    have hy0_int : y₀_seq n t ∈ F.interiorInterval := hint_F.symm ▸ hp0.1
    have hy1_int : y₁_seq n t ∈ F.interiorInterval := hint_F.symm ▸ hp1.1
    have hLy0 : L_F (y₀_seq n t) = L_F t + (a_seq n + j_seq n) :=
      hp0.2.1.trans (by rw [(hL_deriv_eq t ht_int).2])
    have hLy1 : L_F (y₁_seq n t) = L_F t + a_seq n + J_η η t := by
      have hid := (hshift_props η hη_i t ht_int).2.2.2.2.2
      refine hp1.2.1.trans ?_
      dsimp only [κ_seq, L_F, J_η, R_η] at hid ⊢; linarith
    have hLa_le : L_F a ≤ L_F t := hL_mono.monotoneOn (hint_F.symm ▸ ha) ht_int ht.1
    have hLt_le : L_F t ≤ L_F b := hL_mono.monotoneOn ht_int (hint_F.symm ▸ hb) ht.2
    have hJ_lt : |J_η η t| < gap / 2 := by
      have h4K := (hshift_props η hη_i t ht_int).2.2.2.1
      rw [abs_of_pos hηp] at h4K
      have h1 : a * |J_η η t| ≤ |t * J_η η t| := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact mul_le_mul_of_nonneg_right ht.1 (abs_nonneg _)
      have h2 : 4 * K * η < a * (gap / 2) := by
        have hK1 : 4 * K * η ≤ 4 * (K + 1) * η := by nlinarith
        have h3 : 8 * (K + 1) * η < a * gap :=
          (lt_div_iff₀' (by positivity : (0 : ℝ) < 8 * (K + 1))).mp hη_gap
        linarith
      exact lt_of_mul_lt_mul_left (by linarith : a * |J_η η t| < a * (gap / 2)) ha_pos.le
    have hmem_wide : ∀ y ∈ F.interiorInterval, |L_F y - L_F t| < gap → y ∈ Icc a_lo b_hi := by
      intro y hy hdist
      have hL_gt : L_F a_lo < L_F y := by
        have hg1 : gap ≤ L_F a - L_F a_lo := min_le_left _ _
        linarith [(abs_lt.mp hdist).1]
      have hL_lt : L_F y < L_F b_hi := by
        have hg2 : gap ≤ L_F b_hi - L_F b := min_le_right _ _
        linarith [(abs_lt.mp hdist).2]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact not_le_of_gt hL_gt (hL_mono.monotoneOn hy ha_lo_int (not_le.mp hlt).le)
      · by_contra hgt
        exact not_le_of_gt hL_lt (hL_mono.monotoneOn hb_hi_int hy (not_le.mp hgt).le)
    have hy0_wide : y₀_seq n t ∈ Icc a_lo b_hi :=
      hmem_wide _ hy0_int (by rw [hLy0, add_sub_cancel_left]; exact hh_ball)
    have hy1_wide : y₁_seq n t ∈ Icc a_lo b_hi :=
      hmem_wide _ hy1_int (by
        rw [hLy1, show L_F t + a_seq n + J_η η t - L_F t = a_seq n + J_η η t by ring]
        exact (abs_add_le _ _).trans_lt (by linarith))
    have hys'_cont : ContinuousOn (fun s ↦ y_s s t) [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one]
      exact hy_s_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, ht_U⟩
    have hdys'_cont : ContinuousOn (fun s ↦ dy_ds s t) [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one]
      exact hdy_ds_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, ht_U⟩
    have hftc_s := intervalIntegral.integral_eq_sub_of_hasDeriv_right hys'_cont
      (fun s hs ↦ by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
        exact ((hys_pt t ht_U).2.2 s ⟨hs.1.le, hs.2.le⟩).2.2.2.1.hasDerivWithinAt)
      (hdys'_cont.intervalIntegrable (μ := volume))
    rw [(hys_pt t ht_U).2.1, (hys_pt t ht_U).1] at hftc_s
    have hpt_dys : ∀ s ∈ Icc (0 : ℝ) 1, |dy_ds s t| ≤ C_y * η := by
      intro s hs
      have hb_ys := (hys_pt t ht_U).2.2 s hs
      have hys_wide : y_s s t ∈ Icc a_lo b_hi :=
        ⟨le_trans (le_min hy0_wide.1 hy1_wide.1) hb_ys.2.1,
          le_trans hb_ys.2.2.1 (max_le hy0_wide.2 hy1_wide.2)⟩
      have hf_ge : m_f ≤ F.f (y_s s t) := hz_min hys_wide
      have hΔJ_le : |J_η η t - j_seq n| ≤ (4 * K + B * C_j) * η / a := by
        have h4K := (hshift_props η hη_i t ht_int).2.2.2.1
        rw [abs_of_pos hηp] at h4K
        rw [le_div_iff₀ ha_pos]
        have h1 : |J_η η t - j_seq n| * a ≤ |J_η η t - j_seq n| * t :=
          mul_le_mul_of_nonneg_left ht.1 (abs_nonneg _)
        have hm := abs_mul (J_η η t - j_seq n) t
        rw [abs_of_pos ht_pos] at hm
        have h2 : |J_η η t - j_seq n| * t = |t * J_η η t - t * j_seq n| := by
          rw [← hm]; congr 1; ring
        calc |J_η η t - j_seq n| * a ≤ |t * J_η η t - t * j_seq n| := h2 ▸ h1
          _ ≤ |t * J_η η t| + |t * j_seq n| := abs_sub _ _
          _ = |t * J_η η t| + t * |j_seq n| := by rw [abs_mul t (j_seq n), abs_of_pos ht_pos]
          _ ≤ 4 * K * η + B * (C_j * η) :=
              add_le_add h4K (mul_le_mul ht_U.2.le (hCj_bdd n) (abs_nonneg _) hB.le)
          _ = (4 * K + B * C_j) * η := by ring
      have hys_int := hint_F.symm ▸ hb_ys.1
      have hfac_nn : 0 ≤ y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t) :=
        div_nonneg (mul_nonneg (F.θMin_nonneg.trans hys_int.1.le)
          (F.survivalFn_pos hys_int.2).le) (F.f_pos _ hys_int.1 hys_int.2).le
      have hfac_le : y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t) ≤ b_hi / m_f := by
        have hnum_le : y_s s t * F.survivalFn (y_s s t) ≤ b_hi := by
          calc y_s s t * F.survivalFn (y_s s t) ≤ y_s s t * 1 :=
                mul_le_mul_of_nonneg_left (sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ _))
                  (F.θMin_nonneg.trans hys_int.1.le)
            _ = y_s s t := mul_one _
            _ ≤ b_hi := hys_wide.2
        exact div_le_div₀ hb_hi_pos.le hnum_le hm_f_pos hf_ge
      rw [hdy_ds_eq s t, abs_mul, abs_of_nonneg hfac_nn]
      calc |J_η η t - j_seq n| * (y_s s t * F.survivalFn (y_s s t) / F.f (y_s s t))
          ≤ ((4 * K + B * C_j) * η / a) * (b_hi / m_f) :=
            mul_le_mul hΔJ_le hfac_le hfac_nn (div_nonneg (by positivity) ha_pos.le)
        _ = C_y * η := by dsimp [C_y]; ring
    have hy_diff_le : |y₁_seq n t - y₀_seq n t| ≤ C_y * η := by
      rw [← hftc_s, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      calc ∫ s in (0 : ℝ)..1, ‖dy_ds s t‖
          ≤ ∫ _ in (0 : ℝ)..1, (C_y * η) :=
            intervalIntegral.integral_mono_on zero_le_one
              (hdys'_cont.norm.intervalIntegrable (μ := volume)) intervalIntegrable_const
              fun s hs ↦ by rw [Real.norm_eq_abs]; exact hpt_dys s hs
        _ = C_y * η := by simp
    exact ⟨ht_U, hy0_wide, hy1_wide, hy_diff_le⟩
  refine ⟨hx₀_lt_a, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨_, _, _, hy_diff_le⟩ := hy_wide_all t ht
    have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    have ht_wide : t ∈ Icc a_lo b_hi := ⟨ha_lo_lt.le.trans ht.1, ht.2.trans hb_lt_hi.le⟩
    have hfb := hf_surv_bounds η hη_i t ht_int
    have hSη_pos : 0 < (F_can η).survivalFn t := by linarith [hfb.2.2.1, F.survivalFn_pos ht_int.2]
    have hSt_ge : F.survivalFn b ≤ F.survivalFn t := sub_le_sub_left ((cdf F.μ).mono ht.2) 1
    have hhaz_le : a_n n t ≤ C_haz := by
      dsimp only [a_n, C_haz]
      rw [div_le_iff₀ hSη_pos]
      calc (F_can η).f t ≤ (5 / 4 : ℝ) * F.f t := hfb.2.1
        _ ≤ (5 / 4 : ℝ) * M_f := mul_le_mul_of_nonneg_left (hz_max ht_wide) (by positivity)
        _ = (5 / 3 : ℝ) * M_f / F.survivalFn b * ((3 / 4 : ℝ) * F.survivalFn b) := by
            field_simp [hSb_pos.ne']
        _ ≤ (5 / 3 : ℝ) * M_f / F.survivalFn b * ((3 / 4 : ℝ) * F.survivalFn t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSt_ge (by positivity))
              (by positivity)
        _ ≤ (5 / 3 : ℝ) * M_f / F.survivalFn b * (F_can η).survivalFn t :=
            mul_le_mul_of_nonneg_left hfb.2.2.1 (by positivity)
    have hhaz_nn : 0 ≤ a_n n t :=
      div_nonneg (by linarith [hfb.1, F.f_pos t ht_int.1 ht_int.2]) hSη_pos.le
    calc |y₁_seq n t - y₀_seq n t| * a_n n t
        ≤ (C_y * η) * C_haz := mul_le_mul hy_diff_le hhaz_le hhaz_nn (by positivity)
      _ = (C_y * C_haz) * η := by ring
      _ ≤ C_ab * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hηp.le
  · obtain ⟨hx_U, hy0_wide, hy1_wide, hy_diff_le⟩ := hy_wide_all x hx
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    have hx_wide : x ∈ Icc a_lo b_hi := ⟨ha_lo_lt.le.trans hx.1, hx.2.trans hb_lt_hi.le⟩
    have hfb := hf_surv_bounds η hη_i x hx_int
    have hfη_nn : 0 ≤ (F_can η).f x := by linarith [hfb.1, F.f_pos x hx_int.1 hx_int.2]
    have hfη_le : (F_can η).f x ≤ C_f :=
      hfb.2.1.trans (mul_le_mul_of_nonneg_left (hz_max hx_wide) (by positivity))
    -- Lipschitz bound on `w_F` over `Icc a_lo b_hi`
    have hwf_lip : |w_F (y₁_seq n x) - w_F (y₀_seq n x)| ≤ C_w * |y₁_seq n x - y₀_seq n x| := by
      have hu_sub : [[y₀_seq n x, y₁_seq n x]] ⊆ Icc a_lo b_hi :=
        ordConnected_Icc.uIcc_subset hy0_wide hy1_wide
      have hw_c : ContinuousOn w_F [[y₀_seq n x, y₁_seq n x]] :=
        continuousOn_id.mul F.continuous_survivalFn.continuousOn
      have hw'_c : ContinuousOn (fun z ↦ F.survivalFn z - z * F.f z) [[y₀_seq n x, y₁_seq n x]] :=
        F.continuous_survivalFn.continuousOn.sub
          (continuousOn_id.mul (F.f_continuousOn.mono (hu_sub.trans hIcc_wide)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hw_c
        (fun z hz ↦ by
          have hz_i := hIcc_wide (hu_sub (Ioo_subset_Icc_self hz))
          exact ((hasDerivAt_id z).mul (hasDerivAt_survivalFn F hz_i)).congr_deriv
            (by dsimp; ring) |>.hasDerivWithinAt)
        hw'_c.intervalIntegrable
      rw [← hftc, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_w) fun z hz ↦ ?_).trans
        (by rw [mul_comm])
      have hz_wide : z ∈ Icc a_lo b_hi := hu_sub (uIoc_subset_uIcc hz)
      have hz_int := hIcc_wide hz_wide
      rw [Real.norm_eq_abs]
      have hS_nn : 0 ≤ F.survivalFn z := (F.survivalFn_pos hz_int.2).le
      have hS_le1 : F.survivalFn z ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ z)
      have hzf_nn : 0 ≤ z * F.f z :=
        mul_nonneg (F.θMin_nonneg.trans hz_int.1.le) (F.f_pos z hz_int.1 hz_int.2).le
      calc |F.survivalFn z - z * F.f z|
          ≤ F.survivalFn z + z * F.f z :=
            (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hS_nn, abs_of_nonneg hzf_nn])
        _ ≤ 1 + b_hi * M_f :=
            add_le_add hS_le1 (mul_le_mul hz_wide.2 (hz_max hz_wide)
              (F.f_pos z hz_int.1 hz_int.2).le hb_hi_pos.le)
    obtain ⟨_, _, hb1_nn, hB0_nn, hb_diff⟩ := (hper_n n).2.2.1 x hx_U
    have hb_exp_le : |Real.exp (-b₁_seq n x) - Real.exp (-B0_seq n x)| ≤ C_b * η := by
      have hexp := exp_neg_sub_abs_le hb1_nn hB0_nn
      have hmax_le : max (y₀_seq n x) (y₁_seq n x) - F.θMin ≤ b_hi - F.θMin :=
        sub_le_sub_right (max_le hy0_wide.2 hy1_wide.2) _
      calc |Real.exp (-b₁_seq n x) - Real.exp (-B0_seq n x)|
          ≤ C_0 * η * (max (y₀_seq n x) (y₁_seq n x) - F.θMin) := hexp.trans hb_diff
        _ ≤ C_0 * η * (b_hi - F.θMin) := mul_le_mul_of_nonneg_left hmax_le (by positivity)
        _ = C_b * η := by dsimp [C_b]; ring
    have hexp_b1_le1 : Real.exp (-b₁_seq n x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb1_nn)
    have hy0_int := hIcc_wide hy0_wide
    have hw0_nn : 0 ≤ w_F (y₀_seq n x) :=
      mul_nonneg (F.θMin_nonneg.trans hy0_int.1.le) (F.survivalFn_pos hy0_int.2).le
    have hw0_le : w_F (y₀_seq n x) ≤ F.mean := hmean_le _ ⟨hy0_int.1.le, hy0_int.2⟩
    have hsplit : w_F (y₁_seq n x) * (F_can η).f x * Real.exp (-b₁_seq n x) -
        w_F (y₀_seq n x) * (F_can η).f x * Real.exp (-B0_seq n x) =
      (w_F (y₁_seq n x) - w_F (y₀_seq n x)) * (F_can η).f x * Real.exp (-b₁_seq n x) +
        w_F (y₀_seq n x) * (F_can η).f x * (Real.exp (-b₁_seq n x) - Real.exp (-B0_seq n x)) := by
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hfη_nn, abs_of_pos (Real.exp_pos _),
      abs_mul, abs_mul, abs_of_nonneg hw0_nn, abs_of_nonneg hfη_nn]
    have hp1 : |w_F (y₁_seq n x) - w_F (y₀_seq n x)| * (F_can η).f x * Real.exp (-b₁_seq n x) ≤
        (C_w * C_y * C_f) * η := by
      have hw_η : |w_F (y₁_seq n x) - w_F (y₀_seq n x)| ≤ C_w * (C_y * η) :=
        hwf_lip.trans (mul_le_mul_of_nonneg_left hy_diff_le (by positivity))
      calc |w_F (y₁_seq n x) - w_F (y₀_seq n x)| * (F_can η).f x * Real.exp (-b₁_seq n x)
          ≤ (C_w * (C_y * η)) * C_f * 1 :=
            mul_le_mul (mul_le_mul hw_η hfη_le hfη_nn (by positivity)) hexp_b1_le1
              (Real.exp_pos _).le (by positivity)
        _ = (C_w * C_y * C_f) * η := by ring
    have hp2 : w_F (y₀_seq n x) * (F_can η).f x *
        |Real.exp (-b₁_seq n x) - Real.exp (-B0_seq n x)| ≤ (F.mean * C_f * C_b) * η := by
      calc w_F (y₀_seq n x) * (F_can η).f x *
            |Real.exp (-b₁_seq n x) - Real.exp (-B0_seq n x)|
          ≤ (F.mean * C_f) * (C_b * η) :=
            mul_le_mul (mul_le_mul hw0_le hfη_le hfη_nn F.mean_nonneg) hb_exp_le
              (abs_nonneg _) (mul_nonneg F.mean_nonneg (by positivity))
        _ = (F.mean * C_f * C_b) * η := by ring
    calc |w_F (y₁_seq n x) - w_F (y₀_seq n x)| * (F_can η).f x * Real.exp (-b₁_seq n x) +
          w_F (y₀_seq n x) * (F_can η).f x *
            |Real.exp (-b₁_seq n x) - Real.exp (-B0_seq n x)|
        ≤ (C_w * C_y * C_f + F.mean * C_f * C_b) * η := by linarith
      _ ≤ C_ab * η := mul_le_mul_of_nonneg_right (le_max_right _ _) hηp.le

private theorem aligned_stageB_pointwise (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    {η_seq a_seq j_seq : ℕ → ℝ} {j_star C_j : ℝ}
    (hCj_nn : 0 ≤ C_j)
    (hη_mem : ∀ n, η_seq n ∈ Ioo (0 : ℝ) ηBar)
    (hη_lim : Tendsto η_seq atTop (𝓝 0))
    (ha_lim : Tendsto a_seq atTop (𝓝 0))
    (hj_quot : Tendsto (fun n ↦ j_seq n / η_seq n) atTop (𝓝 j_star))
    (hCj_bdd : ∀ n, |j_seq n| ≤ C_j * η_seq n)
    (hx₀_lim : Tendsto (fun n ↦
      (F_can (η_seq n)).quantileFn
        (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn
          (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n)))
      atTop (𝓝 F.θMin))
    (halign : ∀ n,
      F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (a_seq n + j_seq n)) =
        (F_can (η_seq n)).quantileFn
          (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn
            (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n))) :
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let H_D : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
    let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
    let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
    let κ_seq : ℕ → ℝ := fun n ↦ matchingShift (F_can (η_seq n)).quantileFn F.quantileFn
    let x₀_seq : ℕ → ℝ := fun n ↦
      (F_can (η_seq n)).quantileFn
        (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn (κ_seq n + a_seq n))
    let y₀_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch F.quantileFn F.quantileFn (a_seq n + j_seq n) (F.cdfFn x))
    let y₁_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch (F_can (η_seq n)).quantileFn F.quantileFn
        (κ_seq n + a_seq n) ((F_can (η_seq n)).cdfFn x))
    let a_n : ℕ → ℝ → ℝ := fun n t ↦ (F_can (η_seq n)).f t / (F_can (η_seq n)).survivalFn t
    let b₁_seq : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in x₀_seq n..x, y₁_seq n t * a_n n t
    let B0_seq : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in x₀_seq n..x, y₀_seq n t * a_n n t
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let g_stageB : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (w_F x * (F.survivalFn x - x * F.f x) * (J_dot x - j_star) -
          w_F x * F.f x *
            ((∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t))
    ∀ x ∈ F.interiorInterval,
      Tendsto (fun n ↦ y₀_seq n x) atTop (𝓝 x) ∧
      Tendsto (fun n ↦ y₁_seq n x) atTop (𝓝 x) ∧
      Tendsto (fun n ↦
        (w_F (y₁_seq n x) * (F_can (η_seq n)).f x * Real.exp (-b₁_seq n x) -
          w_F (y₀_seq n x) * (F_can (η_seq n)).f x * Real.exp (-B0_seq n x)) / η_seq n)
        atTop (𝓝 (g_stageB x)) := by
  intro D d H_D B_D J_dot κ_seq x₀_seq y₀_seq y₁_seq a_n b₁_seq B0_seq w_F g_stageB
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hη_Ioo : ∀ n, η_seq n ∈ Ioo (-ηBar) ηBar := fun n ↦
    ⟨(neg_lt_zero.mpr hηBar_pos).trans (hη_mem n).1, (hη_mem n).2⟩
  obtain ⟨hd_cont, _, hd_bdd, hH_props, hH_cont, _, _, _, _⟩ :=
    nonlocal_shift_kernels_props F δ hK hD_min hD_cont hD_bounds
  obtain ⟨hL_deriv_eq, _, _, _, hshift_props⟩ :=
    type_matchingIndex_and_shift_identity F δ hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
  obtain ⟨L_inv, hRL_open, hL_inv_left, hL_inv_right, _, hL_inv_reg⟩ :=
    matchingIndex_type_inv_props F
  have hf_surv_bounds := perturbed_f_surv_bounds F δ hK hηBar_leK hδ_bdd hD_bounds hF_can
  have hper_n := aligned_stageB_per_n_bounds F δ hMax hK hηBar_pos hηBar_leK hδ_bdd hD_cont
    hD_bounds hF_can hCj_nn hη_mem hCj_bdd halign
  obtain ⟨_, _, _, _, _, _, _, hcurve⟩ :=
    aligned_stageB_interp_curve F δ hMax hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
      hCj_nn hη_mem hCj_bdd halign
  let L_F : ℝ → ℝ := fun z ↦ ∫ t in F.quantileFn (1 / 2)..z, F.f t / (t * F.survivalFn t)
  let R_η : ℝ → ℝ → ℝ := fun η z ↦ Real.log (F.survivalFn z / (F_can η).survivalFn z)
  let J_η : ℝ → ℝ → ℝ := fun η z ↦
    R_η η z / z - ∫ t in {t : ℝ | z < t ∧ ENNReal.ofReal t < F.θMax}, R_η η t / t ^ 2
  have hj_lim : Tendsto j_seq atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (Real.norm_eq_abs (j_seq n)).trans_le (hCj_bdd n))
      (by simpa using hη_lim.const_mul C_j)
  have hh_lim : Tendsto (fun n ↦ a_seq n + j_seq n) atTop (𝓝 0) := by
    simpa using ha_lim.add hj_lim
  -- Step 1: Pointwise limits of `J_η`, `y₀_seq`, `y₁_seq`, and `(y₁_seq - y₀_seq) / η_seq`
  have hy_quot_all : ∀ z ∈ F.interiorInterval,
      Tendsto (fun n ↦ y₀_seq n z) atTop (𝓝 z) ∧
      Tendsto (fun n ↦ y₁_seq n z) atTop (𝓝 z) ∧
      Tendsto (fun n ↦ (y₁_seq n z - y₀_seq n z) / η_seq n) atTop
        (𝓝 ((z * F.survivalFn z / F.f z) * (J_dot z - j_star))) := by
    intro z hz
    have hz_Ioo : z ∈ Ioo F.θMin B := hint_F ▸ hz
    have hz_pos : 0 < z := F.θMin_nonneg.trans_lt hz.1
    obtain ⟨hd_inv2_int, _, _, _⟩ := hH_props z hz
    have hJ_quot : Tendsto (fun n ↦ J_η (η_seq n) z / η_seq n) atTop (𝓝 (J_dot z)) := by
      rw [← tendsto_sub_nhds_zero_iff]
      have hub : Tendsto (fun n ↦ (4 * K ^ 2 / z) * η_seq n) atTop (𝓝 0) := by
        simpa using hη_lim.const_mul (4 * K ^ 2 / z)
      refine squeeze_zero_norm (fun n ↦ ?_) hub
      let η := η_seq n
      have hηp : 0 < η := (hη_mem n).1
      have hη_i := hη_Ioo n
      let T_z := {t : ℝ | z < t ∧ ENNReal.ofReal t < F.θMax}
      have hTz_meas : MeasurableSet T_z :=
        measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      have hR_int := (hshift_props η hη_i z hz).2.2.1
      have hR_quad : ∀ t ∈ F.interiorInterval, |R_η η t / η - d t| ≤ 2 * K ^ 2 * η := by
        intro t ht
        have hq := (hshift_props η hη_i t ht).2.1
        have hdt_le : (d t) ^ 2 ≤ K ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hK]; exact hd_bdd t ⟨ht.1.le, ht.2⟩)
        have h1 : |R_η η t / η - d t| * η = |R_η η t - η * d t| := by
          have hm := abs_mul (R_η η t / η - d t) η
          rw [abs_of_pos hηp] at hm
          rw [← hm]; congr 1; field_simp [hηp.ne']
        have h2 : 2 * η ^ 2 * (d t) ^ 2 ≤ (2 * K ^ 2 * η) * η := by
          calc 2 * η ^ 2 * (d t) ^ 2 ≤ 2 * η ^ 2 * K ^ 2 :=
                mul_le_mul_of_nonneg_left hdt_le (by positivity)
            _ = (2 * K ^ 2 * η) * η := by ring
        exact le_of_mul_le_mul_right (by linarith [h1, hq, h2]) hηp
      have hrpow_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi z) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hz_pos
      have hrpow_Tz : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) T_z volume :=
        hrpow_Ioi.mono_set fun _ ht ↦ ht.1
      have hrpow_le : ∫ t in T_z, t ^ (-2 : ℝ) ≤ 1 / z := by
        have heq := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hz_pos
        have hval : -z ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) = 1 / z := by
          rw [show (-2 : ℝ) + 1 = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le,
            Real.rpow_natCast, pow_one, one_div]; ring
        rw [hval] at heq; rw [← heq]
        exact setIntegral_mono_set hrpow_Ioi
          (ae_restrict_iff' measurableSet_Ioi |>.mpr (Eventually.of_forall fun t ht ↦
            Real.rpow_nonneg (hz_pos.trans ht).le _))
          (show T_z ⊆ Ioi z from fun _ ht ↦ ht.1).eventuallyLE
      have htail_diff : |((∫ t in T_z, R_η η t / t ^ 2) / η) - H_D z| ≤ (2 * K ^ 2 / z) * η := by
        have hdiv_eq : (∫ t in T_z, R_η η t / t ^ 2) / η - H_D z =
            ∫ t in T_z, (R_η η t / η - d t) / t ^ 2 := by
          dsimp only [H_D]
          rw [← integral_div, ← integral_sub (hR_int.div_const η) hd_inv2_int]
          exact setIntegral_congr_fun hTz_meas fun t _ ↦ by
            dsimp only [R_η, d, D]; field_simp [hηp.ne']
        rw [hdiv_eq, ← Real.norm_eq_abs]
        calc ‖∫ t in T_z, (R_η η t / η - d t) / t ^ 2‖
            ≤ ∫ t in T_z, ‖(R_η η t / η - d t) / t ^ 2‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in T_z, (2 * K ^ 2 * η) * t ^ (-2 : ℝ) := by
              refine setIntegral_mono_on
                (IntegrableOn.congr_fun ((hR_int.div_const η).sub hd_inv2_int)
                  (fun t _ ↦ by dsimp only [Pi.sub_apply, R_η, d, D]; field_simp [hηp.ne'])
                  hTz_meas).norm
                (hrpow_Tz.const_mul _) hTz_meas fun t ht ↦ ?_
              have ht_pos : 0 < t := hz_pos.trans ht.1
              have hrpow_eq : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
                  Real.rpow_natCast]
              rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos), hrpow_eq,
                div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (hR_quad t ⟨hz.1.trans ht.1, ht.2⟩)
                (inv_nonneg.mpr (sq_nonneg t))
          _ = (2 * K ^ 2 * η) * ∫ t in T_z, t ^ (-2 : ℝ) := integral_const_mul _ _
          _ ≤ (2 * K ^ 2 * η) * (1 / z) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          _ = (2 * K ^ 2 / z) * η := by ring
      have hpt_diff : |(R_η η z / z) / η - d z / z| ≤ (2 * K ^ 2 / z) * η := by
        rw [show (R_η η z / z) / η - d z / z = (R_η η z / η - d z) / z by field_simp [hηp.ne'],
          abs_div, abs_of_pos hz_pos]
        calc |R_η η z / η - d z| / z ≤ (2 * K ^ 2 * η) / z :=
              div_le_div_of_nonneg_right (hR_quad z hz) hz_pos.le
          _ = (2 * K ^ 2 / z) * η := by ring
      rw [Real.norm_eq_abs]
      have hsplit_J : J_η η z / η - J_dot z =
          ((R_η η z / z) / η - d z / z) - (((∫ t in T_z, R_η η t / t ^ 2) / η) - H_D z) := by
        dsimp only [J_η, J_dot]; ring
      rw [hsplit_J, show (4 * K ^ 2 / z) * η = (2 * K ^ 2 / z) * η + (2 * K ^ 2 / z) * η by ring]
      exact (abs_sub _ _).trans (add_le_add hpt_diff htail_diff)
    have hJ_zero : Tendsto (fun n ↦ J_η (η_seq n) z) atTop (𝓝 0) := by
      have hprod : Tendsto (fun n ↦ (J_η (η_seq n) z / η_seq n) * η_seq n) atTop (𝓝 0) := by
        simpa using hJ_quot.mul hη_lim
      exact hprod.congr fun n ↦ div_mul_cancel₀ _ (hη_mem n).1.ne'
    let u_seq : ℕ → ℝ := fun n ↦ L_F z + (a_seq n + j_seq n)
    let v_seq : ℕ → ℝ := fun n ↦ L_F z + a_seq n + J_η (η_seq n) z
    have hu_lim : Tendsto u_seq atTop (𝓝 (L_F z)) := by
      simpa using (tendsto_const_nhds (x := L_F z)).add hh_lim
    have hv_lim : Tendsto v_seq atTop (𝓝 (L_F z)) := by
      simpa using ((tendsto_const_nhds (x := L_F z)).add ha_lim).add hJ_zero
    have huv_quot : Tendsto (fun n ↦ (v_seq n - u_seq n) / η_seq n) atTop
        (𝓝 (J_dot z - j_star)) :=
      (hJ_quot.sub hj_quot).congr fun n ↦ by dsimp [u_seq, v_seq]; ring
    have hLz_RL : L_F z ∈ L_F '' F.interiorInterval := ⟨z, hz, rfl⟩
    have hLinv_eq_ev : ∀ᶠ n in atTop,
        L_inv (u_seq n) = y₀_seq n z ∧ L_inv (v_seq n) = y₁_seq n z := by
      filter_upwards [hx₀_lim.eventually (gt_mem_nhds hz.1)] with n hn
      have hz_U : z ∈ Ioo (x₀_seq n) B := ⟨hn, hz_Ioo.2⟩
      have hfp1 := shiftedDisaster_type_formula (F_can (η_seq n)) F
        (hF_can (η_seq n) (hη_Ioo n)).2.1 (hF_can (η_seq n) (hη_Ioo n)).2.2.1 hMax
        (κ_seq n + a_seq n)
      have hfp0 := shiftedDisaster_type_formula F F rfl rfl hMax (a_seq n + j_seq n)
      have hz0 : z ∈ Ioo (F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn
          (a_seq n + j_seq n))) B := by rw [halign n]; exact hz_U
      have hp0 := hfp0.2.2.2.2.1 z hz0
      have hp1 := hfp1.2.2.2.2.1 z hz_U
      have hLy0 : L_F (y₀_seq n z) = u_seq n := hp0.2.1.trans (by rw [(hL_deriv_eq z hz).2])
      have hLy1 : L_F (y₁_seq n z) = v_seq n := by
        have hid := (hshift_props (η_seq n) (hη_Ioo n) z hz).2.2.2.2.2
        refine hp1.2.1.trans ?_
        dsimp only [κ_seq, L_F, J_η, R_η, v_seq] at hid ⊢; linarith
      exact ⟨by rw [← hLy0, hL_inv_left _ (hint_F.symm ▸ hp0.1)],
        by rw [← hLy1, hL_inv_left _ (hint_F.symm ▸ hp1.1)]⟩
    have hy0_lim : Tendsto (fun n ↦ y₀_seq n z) atTop (𝓝 z) := by
      have h := ((hL_inv_reg (L_F z) hLz_RL).1.tendsto.comp hu_lim)
      rw [hL_inv_left z hz] at h
      exact h.congr' (hLinv_eq_ev.mono fun _ h' ↦ h'.1)
    have hy1_lim : Tendsto (fun n ↦ y₁_seq n z) atTop (𝓝 z) := by
      have h := ((hL_inv_reg (L_F z) hLz_RL).1.tendsto.comp hv_lim)
      rw [hL_inv_left z hz] at h
      exact h.congr' (hLinv_eq_ev.mono fun _ h' ↦ h'.2)
    have hLinv_deriv_cont : ContinuousAt
        (fun w ↦ L_inv w * F.survivalFn (L_inv w) / F.f (L_inv w)) (L_F z) := by
      have hcL : ContinuousAt L_inv (L_F z) := (hL_inv_reg (L_F z) hLz_RL).1
      have hcf : ContinuousAt (fun w ↦ F.f (L_inv w)) (L_F z) :=
        (F.f_continuousOn.continuousAt (F.isOpen_interiorInterval.mem_nhds
          (by rwa [hL_inv_left z hz]))).comp hcL
      exact (hcL.mul (F.continuous_survivalFn.continuousAt.comp hcL)).div hcf
        (by rw [hL_inv_left z hz]; exact (F.f_pos z hz.1 hz.2).ne')
    have hy_quot : Tendsto (fun n ↦ (y₁_seq n z - y₀_seq n z) / η_seq n) atTop
        (𝓝 ((z * F.survivalFn z / F.f z) * (J_dot z - j_star))) := by
      have h := tendsto_quot_moving_of_hasDerivAt hRL_open hLz_RL
        (fun w hw ↦ (hL_inv_reg w hw).2) hLinv_deriv_cont hu_lim hv_lim huv_quot
      rw [hL_inv_left z hz] at h
      exact h.congr' (hLinv_eq_ev.mono fun n h' ↦ by rw [h'.1, h'.2])
    exact ⟨hy0_lim, hy1_lim, hy_quot⟩
  -- Step 2: Fix `x ∈ F.interiorInterval`
  intro x hx
  have hx_Ioo : x ∈ Ioo F.θMin B := hint_F ▸ hx
  obtain ⟨hy0_x, hy1_x, hy_quot_x⟩ := hy_quot_all x hx
  have hd_iv_x : IntervalIntegrable d volume F.θMin x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
    have hsub : Ioo F.θMin x ⊆ F.halfOpenSupport := fun t ht ↦
      ⟨ht.1.le, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
    have hfin : volume (Ioo F.θMin x) < ⊤ := by simp
    refine (integrableOn_const (hs := hfin.ne) (C := K)).mono'
      ((hd_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact hd_bdd t (hsub ht)
  have htH_iv_x : IntervalIntegrable (fun t ↦ t * H_D t) volume F.θMin x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
    have hsub : Ioo F.θMin x ⊆ F.interiorInterval := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
    have hfin : volume (Ioo F.θMin x) < ⊤ := by simp
    refine (integrableOn_const (hs := hfin.ne) (C := K)).mono'
      (((continuousOn_id.mul hH_cont).mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact (hH_props t (hsub ht)).2.2.1
  have ht_iv_x : IntervalIntegrable (fun t : ℝ ↦ j_star * t) volume F.θMin x :=
    (by fun_prop : Continuous fun t : ℝ ↦ j_star * t).intervalIntegrable _ _
  -- Exposure difference quotient limit
  have hb_quot_x : Tendsto (fun n ↦ (b₁_seq n x - B0_seq n x) / η_seq n) atTop
      (𝓝 ((∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t)) := by
    have htarget_eq : (∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t =
        ∫ t in F.θMin..x, (d t - t * H_D t - j_star * t) := by
      dsimp only [B_D]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hd_iv_x htH_iv_x,
        ← intervalIntegral.integral_sub (hd_iv_x.sub htH_iv_x) ht_iv_x]
    rw [htarget_eq, Metric.tendsto_atTop]
    intro ε hε
    let C_0 := 3 * (4 * K + B * C_j)
    let M_b := 2 * K + |j_star| * B + 1
    have hC0_nn : 0 ≤ C_0 := by dsimp [C_0]; positivity
    have hMb_pos : 0 < M_b := by dsimp [M_b]; positivity
    let step := min ((x - F.θMin) / 2) (ε / (12 * (M_b + C_0 + 1)))
    have hstep_pos : 0 < step :=
      lt_min (half_pos (sub_pos.mpr hx.1)) (div_pos hε (by positivity))
    let r := F.θMin + step
    have hstep_le1 : step ≤ (x - F.θMin) / 2 := min_le_left _ _
    have hstep_le2 : step ≤ ε / (12 * (M_b + C_0 + 1)) := min_le_right _ _
    have hr_Ioo : r ∈ Ioo F.θMin x :=
      ⟨by dsimp [r]; linarith, by dsimp [r]; linarith [hx.1, hstep_le1]⟩
    have hr_B : r ∈ Ioo F.θMin B := ⟨hr_Ioo.1, hr_Ioo.2.trans hx_Ioo.2⟩
    have hr_int : r ∈ F.interiorInterval := hint_F.symm ▸ hr_B
    have hr_sub_le : r - F.θMin ≤ ε / (12 * (M_b + C_0 + 1)) := by
      dsimp [r]; linarith [hstep_le2]
    obtain ⟨N_rx, C_rx, _, hlip_rx⟩ := aligned_stageB_compact_lip F δ hMax hK hηBar_pos hηBar_leK
      hδ_bdd hD_cont hD_bounds hF_can hCj_nn hη_mem hη_lim ha_lim hCj_bdd hx₀_lim halign
      hr_Ioo.2 hr_B hx_Ioo
    have hmid_lim : Tendsto
        (fun n ↦ ∫ t in r..x, ((y₁_seq n t - y₀_seq n t) / η_seq n) * a_n n t)
        atTop (𝓝 (∫ t in r..x, (d t - t * H_D t - j_star * t))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ C_rx) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [eventually_ge_atTop N_rx] with n hn
        have hx₀_lt_r : x₀_seq n < r := (hlip_rx n hn).1
        have hIcc_U : Icc r x ⊆ Ioo (x₀_seq n) B := fun t ht ↦
          ⟨hx₀_lt_r.trans_le ht.1, ht.2.trans_lt hx_Ioo.2⟩
        obtain ⟨y_s, _, _, hy_s_c, _, _, _, hys_p⟩ := hcurve n
        have hy0_c : ContinuousOn (y₀_seq n) (Icc r x) :=
          (hy_s_c.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨⟨le_rfl, zero_le_one⟩, hIcc_U ht⟩).congr
            fun t ht ↦ (hys_p t (hIcc_U ht)).1.symm
        have hy1_c : ContinuousOn (y₁_seq n) (Icc r x) :=
          (hy_s_c.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨⟨zero_le_one, le_rfl⟩, hIcc_U ht⟩).congr
            fun t ht ↦ (hys_p t (hIcc_U ht)).2.1.symm
        have hint_eq : (F_can (η_seq n)).interiorInterval = F.interiorInterval := by
          unfold RegularValueDist.interiorInterval
          rw [(hF_can (η_seq n) (hη_Ioo n)).2.1, (hF_can (η_seq n) (hη_Ioo n)).2.2.1]
        have ha_c : ContinuousOn (a_n n) (Icc r x) :=
          ((F_can (η_seq n)).f_continuousOn.div (F_can (η_seq n)).continuous_survivalFn.continuousOn
            fun t ht ↦ ((F_can (η_seq n)).survivalFn_pos ht.2).ne').mono fun t ht ↦
              show t ∈ (F_can (η_seq n)).interiorInterval from
                hint_eq.symm ▸ hint_F.symm ▸ ⟨hr_B.1.trans_le ht.1, ht.2.trans_lt hx_Ioo.2⟩
        exact ((((hy1_c.sub hy0_c).div_const (η_seq n)).mul ha_c).mono
          (uIoc_of_le hr_Ioo.2.le ▸ Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [eventually_ge_atTop N_rx] with n hn
        obtain ⟨_, hlip_t, _⟩ := hlip_rx n hn
        have hηp : 0 < η_seq n := (hη_mem n).1
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [uIoc_of_le hr_Ioo.2.le] at ht
        have ht_Icc : t ∈ Icc r x := ⟨ht.1.le, ht.2⟩
        have ht_int : t ∈ F.interiorInterval :=
          hint_F.symm ▸ ⟨hr_B.1.trans_le ht_Icc.1, ht_Icc.2.trans_lt hx_Ioo.2⟩
        have hfb := hf_surv_bounds (η_seq n) (hη_Ioo n) t ht_int
        have ha_nn : 0 ≤ a_n n t := div_nonneg (by linarith [hfb.1, F.f_pos t ht_int.1 ht_int.2])
          (by linarith [hfb.2.2.1, F.survivalFn_pos ht_int.2])
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hηp, abs_of_nonneg ha_nn,
          div_mul_eq_mul_div, div_le_iff₀ hηp]
        exact hlip_t t ht_Icc
      · refine Eventually.of_forall fun t ht ↦ ?_
        rw [uIoc_of_le hr_Ioo.2.le] at ht
        have ht_int : t ∈ F.interiorInterval :=
          hint_F.symm ▸ ⟨hr_B.1.trans ht.1, ht.2.trans_lt hx_Ioo.2⟩
        have ht_pos : 0 < t := F.θMin_nonneg.trans_lt ht_int.1
        have hf_pos := F.f_pos t ht_int.1 ht_int.2
        have hS_pos := F.survivalFn_pos ht_int.2
        obtain ⟨_, _, hy_q_t⟩ := hy_quot_all t ht_int
        have ha_lim_t : Tendsto (fun n ↦ a_n n t) atTop (𝓝 (F.f t / F.survivalFn t)) := by
          have hf_l : Tendsto (fun n ↦ F.f t + η_seq n * δ t) atTop (𝓝 (F.f t)) := by
            simpa using (tendsto_const_nhds (x := F.f t)).add (hη_lim.mul_const (δ t))
          have hS_l : Tendsto (fun n ↦ F.survivalFn t - η_seq n * D t) atTop
              (𝓝 (F.survivalFn t)) := by
            simpa using (tendsto_const_nhds (x := F.survivalFn t)).sub (hη_lim.mul_const (D t))
          exact (hf_l.div hS_l hS_pos.ne').congr fun n ↦ by
            dsimp only [a_n, D]
            rw [(hF_can (η_seq n) (hη_Ioo n)).2.2.2.1,
              ((hF_can (η_seq n) (hη_Ioo n)).2.2.2.2.2 t ⟨ht_int.1.le, ht_int.2.le⟩).2]
            rfl
        have hmul_l := hy_q_t.mul ha_lim_t
        have hval : ((t * F.survivalFn t / F.f t) * (J_dot t - j_star)) *
            (F.f t / F.survivalFn t) = d t - t * H_D t - j_star * t := by
          dsimp [J_dot]; field_simp [hf_pos.ne', hS_pos.ne', ht_pos.ne']
        rwa [hval] at hmul_l
    have hlo_target : |∫ t in F.θMin..r, (d t - t * H_D t - j_star * t)| < ε / 3 := by
      have hfin_r : volume (Ioo F.θMin r) < ⊤ := by simp
      have hiv_r : IntervalIntegrable (fun t ↦ d t - t * H_D t - j_star * t) volume F.θMin r :=
        ((hd_iv_x.sub htH_iv_x).sub ht_iv_x).mono_set
          (uIcc_of_le hr_Ioo.1.le ▸ uIcc_of_le hx.1.le ▸ Icc_subset_Icc_right hr_Ioo.2.le)
      rw [intervalIntegral.integral_of_le hr_Ioo.1.le, integral_Ioc_eq_integral_Ioo,
        ← Real.norm_eq_abs]
      calc ‖∫ t in Ioo F.θMin r, (d t - t * H_D t - j_star * t)‖
          ≤ ∫ t in Ioo F.θMin r, ‖d t - t * H_D t - j_star * t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo F.θMin r, M_b := by
            refine setIntegral_mono_on
              (((intervalIntegrable_iff_integrableOn_Ioo_of_le hr_Ioo.1.le).mp hiv_r).norm)
              (integrableOn_const (hs := hfin_r.ne)) measurableSet_Ioo fun t ht ↦ ?_
            have ht_i : t ∈ F.interiorInterval := hint_F.symm ▸ ⟨ht.1, ht.2.trans hr_B.2⟩
            have ht_nn : 0 ≤ t := F.θMin_nonneg.trans ht.1.le
            have ht_le_B : t ≤ B := (ht.2.trans hr_B.2).le
            rw [Real.norm_eq_abs]
            have h1 := abs_sub (d t - t * H_D t) (j_star * t)
            have h2 := abs_sub (d t) (t * H_D t)
            have h3 : |j_star * t| ≤ |j_star| * B := by
              rw [abs_mul, abs_of_nonneg ht_nn]
              exact mul_le_mul_of_nonneg_left ht_le_B (abs_nonneg _)
            dsimp [M_b]
            linarith [hd_bdd t ⟨ht_i.1.le, ht_i.2⟩, (hH_props t ht_i).2.2.1]
        _ = M_b * (r - F.θMin) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hr_Ioo.1.le), smul_eq_mul, mul_comm]
        _ ≤ M_b * (ε / (12 * (M_b + C_0 + 1))) := mul_le_mul_of_nonneg_left hr_sub_le hMb_pos.le
        _ < ε / 3 := by
            have hlt : M_b / (12 * (M_b + C_0 + 1)) < 1 / 3 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
            calc M_b * (ε / (12 * (M_b + C_0 + 1)))
                = ε * (M_b / (12 * (M_b + C_0 + 1))) := by ring
              _ < ε * (1 / 3) := mul_lt_mul_of_pos_left hlt hε
              _ = ε / 3 := by ring
    obtain ⟨hy0_r, hy1_r, _⟩ := hy_quot_all r hr_int
    obtain ⟨N_tot, hN_tot⟩ := eventually_atTop.mp
      (((eventually_ge_atTop N_rx).and
        ((Metric.tendsto_nhds.mp hy0_r (r - F.θMin) (sub_pos.mpr hr_Ioo.1)).and
          (Metric.tendsto_nhds.mp hy1_r (r - F.θMin) (sub_pos.mpr hr_Ioo.1)))).and
        (Metric.tendsto_nhds.mp hmid_lim (ε / 3) (by linarith)))
    refine ⟨N_tot, fun n hn ↦ ?_⟩
    obtain ⟨⟨hn_rx, ⟨hy0_d, hy1_d⟩⟩, hmid_d⟩ := hN_tot n hn
    have hηp : 0 < η_seq n := (hη_mem n).1
    have hx₀_lt_r : x₀_seq n < r := (hlip_rx n hn_rx).1
    have hr_U : r ∈ Ioo (x₀_seq n) B := ⟨hx₀_lt_r, hr_B.2⟩
    have hx_U : x ∈ Ioo (x₀_seq n) B := ⟨hx₀_lt_r.trans hr_Ioo.2, hx_Ioo.2⟩
    have hlo_n : |(b₁_seq n r - B0_seq n r) / η_seq n| < ε / 3 := by
      have hb_r := (hper_n n).2.2.1 r hr_U |>.2.2.2.2
      rw [Real.dist_eq] at hy0_d hy1_d
      have hmax_le : max (y₀_seq n r) (y₁_seq n r) - F.θMin ≤ 2 * (r - F.θMin) := by
        have h0 : y₀_seq n r ≤ 2 * r - F.θMin := by linarith [(abs_lt.mp hy0_d).2]
        have h1 : y₁_seq n r ≤ 2 * r - F.θMin := by linarith [(abs_lt.mp hy1_d).2]
        linarith [max_le h0 h1]
      rw [abs_div, abs_of_pos hηp, div_lt_iff₀ hηp]
      calc |b₁_seq n r - B0_seq n r|
          ≤ C_0 * η_seq n * (max (y₀_seq n r) (y₁_seq n r) - F.θMin) := hb_r
        _ ≤ C_0 * η_seq n * (2 * (r - F.θMin)) :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
        _ ≤ (2 * C_0 * η_seq n) * (ε / (12 * (M_b + C_0 + 1))) := by
            rw [show C_0 * η_seq n * (2 * (r - F.θMin)) = (2 * C_0 * η_seq n) * (r - F.θMin) by
              ring]
            exact mul_le_mul_of_nonneg_left hr_sub_le (by positivity)
        _ < (ε / 3) * η_seq n := by
            have hlt : 2 * C_0 / (12 * (M_b + C_0 + 1)) < 1 / 3 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
            calc (2 * C_0 * η_seq n) * (ε / (12 * (M_b + C_0 + 1)))
                = (ε * η_seq n) * (2 * C_0 / (12 * (M_b + C_0 + 1))) := by ring
              _ < (ε * η_seq n) * (1 / 3) := mul_lt_mul_of_pos_left hlt (mul_pos hε hηp)
              _ = (ε / 3) * η_seq n := by ring
    have hsplit_n : (b₁_seq n x - B0_seq n x) / η_seq n =
        (b₁_seq n r - B0_seq n r) / η_seq n +
          ∫ t in r..x, ((y₁_seq n t - y₀_seq n t) / η_seq n) * a_n n t := by
      obtain ⟨hi1_x, hi0_x, _, _, _⟩ := (hper_n n).2.2.1 x hx_U
      have hiv1_lo : IntervalIntegrable (fun t ↦ y₁_seq n t * a_n n t) volume (x₀_seq n) r :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₀_lt_r.le).mpr
          (hi1_x.mono_set (Ioo_subset_Ioo_right hr_Ioo.2.le))
      have hiv1_hi : IntervalIntegrable (fun t ↦ y₁_seq n t * a_n n t) volume r x :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr_Ioo.2.le).mpr
          (hi1_x.mono_set (Ioo_subset_Ioo_left hx₀_lt_r.le))
      have hiv0_lo : IntervalIntegrable (fun t ↦ y₀_seq n t * a_n n t) volume (x₀_seq n) r :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₀_lt_r.le).mpr
          (hi0_x.mono_set (Ioo_subset_Ioo_right hr_Ioo.2.le))
      have hiv0_hi : IntervalIntegrable (fun t ↦ y₀_seq n t * a_n n t) volume r x :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr_Ioo.2.le).mpr
          (hi0_x.mono_set (Ioo_subset_Ioo_left hx₀_lt_r.le))
      have hs1 := intervalIntegral.integral_add_adjacent_intervals hiv1_lo hiv1_hi
      have hs0 := intervalIntegral.integral_add_adjacent_intervals hiv0_lo hiv0_hi
      have hmid_eq : ((∫ t in r..x, y₁_seq n t * a_n n t) -
            ∫ t in r..x, y₀_seq n t * a_n n t) / η_seq n =
          ∫ t in r..x, ((y₁_seq n t - y₀_seq n t) / η_seq n) * a_n n t := by
        rw [← intervalIntegral.integral_sub hiv1_hi hiv0_hi, ← intervalIntegral.integral_div]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      dsimp only [b₁_seq, B0_seq]
      rw [← hs1, ← hs0, ← hmid_eq]; ring
    have hsplit_t : ∫ t in F.θMin..x, (d t - t * H_D t - j_star * t) =
        (∫ t in F.θMin..r, (d t - t * H_D t - j_star * t)) +
          ∫ t in r..x, (d t - t * H_D t - j_star * t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (((hd_iv_x.sub htH_iv_x).sub ht_iv_x).mono_set
          (uIcc_of_le hr_Ioo.1.le ▸ uIcc_of_le hx.1.le ▸ Icc_subset_Icc_right hr_Ioo.2.le))
        (((hd_iv_x.sub htH_iv_x).sub ht_iv_x).mono_set
          (uIcc_of_le hr_Ioo.2.le ▸ uIcc_of_le hx.1.le ▸ Icc_subset_Icc_left hr_Ioo.1.le))).symm
    rw [Real.dist_eq, hsplit_n, hsplit_t]
    rw [Real.dist_eq] at hmid_d
    have h1 := abs_add_le
      ((b₁_seq n r - B0_seq n r) / η_seq n - ∫ t in F.θMin..r, (d t - t * H_D t - j_star * t))
      ((∫ t in r..x, ((y₁_seq n t - y₀_seq n t) / η_seq n) * a_n n t) -
        ∫ t in r..x, (d t - t * H_D t - j_star * t))
    have h2 := abs_sub ((b₁_seq n r - B0_seq n r) / η_seq n)
      (∫ t in F.θMin..r, (d t - t * H_D t - j_star * t))
    have hre : (b₁_seq n r - B0_seq n r) / η_seq n +
        (∫ t in r..x, ((y₁_seq n t - y₀_seq n t) / η_seq n) * a_n n t) -
        ((∫ t in F.θMin..r, (d t - t * H_D t - j_star * t)) +
          ∫ t in r..x, (d t - t * H_D t - j_star * t)) =
      ((b₁_seq n r - B0_seq n r) / η_seq n -
          ∫ t in F.θMin..r, (d t - t * H_D t - j_star * t)) +
        ((∫ t in r..x, ((y₁_seq n t - y₀_seq n t) / η_seq n) * a_n n t) -
          ∫ t in r..x, (d t - t * H_D t - j_star * t)) := by ring
    rw [hre]; linarith
  -- Convergence `B0_seq n x → plannedExposure F x` and `b₁_seq n x → plannedExposure F x`
  have hB0_lim : Tendsto (fun n ↦ B0_seq n x) atTop (𝓝 (plannedExposure F x)) := by
    have hSx_pos : 0 < F.survivalFn x := F.survivalFn_pos hx.2
    let dom_x : ℝ → ℝ := fun t ↦ ((5 / 3 : ℝ) * B / F.survivalFn x) * F.f t
    have hdom_int : IntegrableOn dom_x (Ioo F.θMin x) volume :=
      (F.integrableOn_f.mono_set fun t ht ↦ hint_F.symm ▸ ⟨ht.1, ht.2.trans hx_Ioo.2⟩).const_mul _
    have htarget : ∫ t in Ioo F.θMin x, t * (F.f t / F.survivalFn t) = plannedExposure F x := by
      unfold plannedExposure RegularValueDist.hazardRate
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    rw [← htarget]
    have hdct := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo F.θMin x))
      (F := fun n ↦ (Ioo (x₀_seq n) x).indicator (fun t ↦ y₀_seq n t * a_n n t))
      dom_x
      (fun n ↦ by
        by_cases hlt : x₀_seq n < x
        · have hx_U : x ∈ Ioo (x₀_seq n) B := ⟨hlt, hx_Ioo.2⟩
          rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.mpr (Ioo_subset_Ioo_left
              (shiftedDisaster_type_formula (F_can (η_seq n)) F
                (hF_can (η_seq n) (hη_Ioo n)).2.1 (hF_can (η_seq n) (hη_Ioo n)).2.2.1 hMax
                (κ_seq n + a_seq n)).2.1.1)]
          exact (hper_n n).2.2.1 x hx_U |>.2.1.aestronglyMeasurable
        · have hempty : Ioo (x₀_seq n) x = ∅ := Ioo_eq_empty hlt
          rw [hempty, indicator_empty]
          exact aestronglyMeasurable_const)
      hdom_int
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases ht_in : t ∈ Ioo (x₀_seq n) x
        · rw [indicator_of_mem ht_in]
          have hx_U : x ∈ Ioo (x₀_seq n) B := ⟨ht_in.1.trans ht_in.2, hx_Ioo.2⟩
          have ht_U : t ∈ Ioo (x₀_seq n) B := ⟨ht_in.1, ht_in.2.trans hx_Ioo.2⟩
          have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ⟨ht.1, ht.2.trans hx_Ioo.2⟩
          obtain ⟨y_s, _, _, _, _, _, _, hys_p⟩ := hcurve n
          have hyt_Ioo : y₀_seq n t ∈ Ioo F.θMin B := by
            have h0 : y_s 0 t = y₀_seq n t := (hys_p t ht_U).1
            rw [← h0]; exact ((hys_p t ht_U).2.2 0 ⟨le_rfl, zero_le_one⟩).1
          have hfb := hf_surv_bounds (η_seq n) (hη_Ioo n) t ht_int
          have hSη_pos : 0 < (F_can (η_seq n)).survivalFn t := by
            linarith [hfb.2.2.1, F.survivalFn_pos ht_int.2]
          have hSt_ge : F.survivalFn x ≤ F.survivalFn t :=
            sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
          have hf_nn : 0 ≤ F.f t := (F.f_pos t ht_int.1 ht_int.2).le
          have ha_nn : 0 ≤ a_n n t := div_nonneg (by linarith [hfb.1, hf_nn]) hSη_pos.le
          have ha_le : a_n n t ≤ (5 / 3 : ℝ) * (F.f t / F.survivalFn x) := by
            dsimp only [a_n]
            rw [div_le_iff₀ hSη_pos]
            calc (F_can (η_seq n)).f t ≤ (5 / 4 : ℝ) * F.f t := hfb.2.1
              _ = (5 / 3 : ℝ) * (F.f t / F.survivalFn x) * ((3 / 4 : ℝ) * F.survivalFn x) := by
                  field_simp [hSx_pos.ne']
              _ ≤ (5 / 3 : ℝ) * (F.f t / F.survivalFn x) * ((3 / 4 : ℝ) * F.survivalFn t) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSt_ge (by positivity))
                    (by positivity)
              _ ≤ (5 / 3 : ℝ) * (F.f t / F.survivalFn x) * (F_can (η_seq n)).survivalFn t :=
                  mul_le_mul_of_nonneg_left hfb.2.2.1 (by positivity)
          rw [Real.norm_of_nonneg (mul_nonneg (F.θMin_nonneg.trans hyt_Ioo.1.le) ha_nn)]
          calc y₀_seq n t * a_n n t ≤ B * ((5 / 3 : ℝ) * (F.f t / F.survivalFn x)) :=
                mul_le_mul hyt_Ioo.2.le ha_le ha_nn hB.le
            _ = dom_x t := by dsimp [dom_x]; ring
        · rw [indicator_of_notMem ht_in, norm_zero]
          have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ⟨ht.1, ht.2.trans hx_Ioo.2⟩
          dsimp [dom_x]
          exact mul_nonneg (by positivity) (F.f_pos t ht_int.1 ht_int.2).le)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht_int : t ∈ F.interiorInterval := hint_F.symm ▸ ⟨ht.1, ht.2.trans hx_Ioo.2⟩
        have hS_pos := F.survivalFn_pos ht_int.2
        have ha_lim_t : Tendsto (fun n ↦ a_n n t) atTop (𝓝 (F.f t / F.survivalFn t)) := by
          have hf_l : Tendsto (fun n ↦ F.f t + η_seq n * δ t) atTop (𝓝 (F.f t)) := by
            simpa using (tendsto_const_nhds (x := F.f t)).add (hη_lim.mul_const (δ t))
          have hS_l : Tendsto (fun n ↦ F.survivalFn t - η_seq n * D t) atTop
              (𝓝 (F.survivalFn t)) := by
            simpa using (tendsto_const_nhds (x := F.survivalFn t)).sub (hη_lim.mul_const (D t))
          exact (hf_l.div hS_l hS_pos.ne').congr fun n ↦ by
            dsimp only [a_n, D]
            rw [(hF_can (η_seq n) (hη_Ioo n)).2.2.2.1,
              ((hF_can (η_seq n) (hη_Ioo n)).2.2.2.2.2 t ⟨ht_int.1.le, ht_int.2.le⟩).2]
            rfl
        refine ((hy_quot_all t ht_int).1.mul ha_lim_t).congr' ?_
        filter_upwards [hx₀_lim.eventually (gt_mem_nhds ht.1)] with n hn
        exact (indicator_of_mem (show t ∈ Ioo (x₀_seq n) x from ⟨hn, ht.2⟩)
          (fun s ↦ y₀_seq n s * a_n n s)).symm)
    refine hdct.congr' ?_
    filter_upwards [hx₀_lim.eventually (gt_mem_nhds hx.1)] with n hn
    have hx₀_ge := (shiftedDisaster_type_formula (F_can (η_seq n)) F
      (hF_can (η_seq n) (hη_Ioo n)).2.1 (hF_can (η_seq n) (hη_Ioo n)).2.2.1 hMax
      (κ_seq n + a_seq n)).2.1.1
    dsimp only [B0_seq]
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left hx₀_ge),
      intervalIntegral.integral_of_le hn.le, integral_Ioc_eq_integral_Ioo]
  have hb₁_lim : Tendsto (fun n ↦ b₁_seq n x) atTop (𝓝 (plannedExposure F x)) := by
    have hdiff0 : Tendsto (fun n ↦ b₁_seq n x - B0_seq n x) atTop (𝓝 0) := by
      have hp : Tendsto (fun n ↦ ((b₁_seq n x - B0_seq n x) / η_seq n) * η_seq n)
          atTop (𝓝 0) := by
        simpa using hb_quot_x.mul hη_lim
      exact hp.congr fun n ↦ div_mul_cancel₀ _ (hη_mem n).1.ne'
    have hsum : Tendsto (fun n ↦ B0_seq n x + (b₁_seq n x - B0_seq n x))
        atTop (𝓝 (plannedExposure F x)) := by
      simpa using hB0_lim.add hdiff0
    exact hsum.congr fun n ↦ by ring
  -- Combine via `tendsto_quot_moving_of_hasDerivAt` for `w_F` and `Real.exp (- ·)`
  have hw_quot : Tendsto (fun n ↦ (w_F (y₁_seq n x) - w_F (y₀_seq n x)) / η_seq n) atTop
      (𝓝 ((F.survivalFn x - x * F.f x) *
        ((x * F.survivalFn x / F.f x) * (J_dot x - j_star)))) :=
    tendsto_quot_moving_of_hasDerivAt F.isOpen_interiorInterval hx
      (fun z hz ↦ ((hasDerivAt_id z).mul (hasDerivAt_survivalFn F hz)).congr_deriv
        (by dsimp; ring))
      ((F.continuous_survivalFn.continuousOn.sub (continuousOn_id.mul F.f_continuousOn))
        |>.continuousAt (F.isOpen_interiorInterval.mem_nhds hx))
      hy0_x hy1_x hy_quot_x
  have hexp_quot : Tendsto
      (fun n ↦ (Real.exp (-b₁_seq n x) - Real.exp (-B0_seq n x)) / η_seq n) atTop
      (𝓝 (-Real.exp (-plannedExposure F x) *
        ((∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t))) :=
    tendsto_quot_moving_of_hasDerivAt isOpen_univ (mem_univ (plannedExposure F x))
      (fun w _ ↦ ((hasDerivAt_id' w).neg.exp).congr_deriv (by simp))
      (by fun_prop : Continuous fun z ↦ -Real.exp (-z)).continuousAt
      hB0_lim hb₁_lim hb_quot_x
  have hf_lim : Tendsto (fun n ↦ (F_can (η_seq n)).f x) atTop (𝓝 (F.f x)) := by
    have h : Tendsto (fun n ↦ F.f x + η_seq n * δ x) atTop (𝓝 (F.f x)) := by
      simpa using (tendsto_const_nhds (x := F.f x)).add (hη_lim.mul_const (δ x))
    exact h.congr fun n ↦ by rw [(hF_can (η_seq n) (hη_Ioo n)).2.2.2.1]
  have hexp_b1_lim : Tendsto (fun n ↦ Real.exp (-b₁_seq n x)) atTop
      (𝓝 (Real.exp (-plannedExposure F x))) :=
    (Real.continuous_exp.tendsto _).comp hb₁_lim.neg
  have hw0_lim : Tendsto (fun n ↦ w_F (y₀_seq n x)) atTop (𝓝 (w_F x)) :=
    hy0_x.mul ((F.continuous_survivalFn.tendsto x).comp hy0_x)
  have hcomb := ((hw_quot.mul hf_lim).mul hexp_b1_lim).add ((hw0_lim.mul hf_lim).mul hexp_quot)
  have hf_ne : F.f x ≠ 0 := (F.f_pos x hx.1 hx.2).ne'
  have hlim_eq :
      (F.survivalFn x - x * F.f x) * ((x * F.survivalFn x / F.f x) * (J_dot x - j_star)) *
          F.f x * Real.exp (-plannedExposure F x) +
        w_F x * F.f x *
          (-Real.exp (-plannedExposure F x) *
            ((∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t)) =
      g_stageB x := by
    dsimp only [g_stageB, w_F]; field_simp [hf_ne]; ring
  rw [hlim_eq] at hcomb
  refine ⟨hy0_x, hy1_x, hcomb.congr fun n ↦ ?_⟩
  field_simp [(hη_mem n).1.ne']; ring

private theorem aligned_stageB_integrable (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K : ℝ} (hK : 0 ≤ K)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (j_star : ℝ) :
    let B := F.θMax.toReal
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let H_D : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
    let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
    let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let g_stageB : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (w_F x * (F.survivalFn x - x * F.f x) * (J_dot x - j_star) -
          w_F x * F.f x *
            ((∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t))
    IntegrableOn g_stageB F.interiorInterval volume ∧
      ∀ x ∈ F.interiorInterval,
        |g_stageB x| ≤
          ((2 * K + B * |j_star|) * (F.mean + 1) + 1) * (F.survivalFn x + x * F.f x) := by
  intro B D d H_D B_D J_dot w_F g_stageB
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hho_F : F.halfOpenSupport = Ico F.θMin B := halfOpenSupport_eq_Ico F hMax
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨_, _, hβ_nn, hβ_cont⟩ := plannedExposure_props F
  obtain ⟨hS_int, _, hmean_le⟩ := integrableOn_survivalFn_and_mul_le_tail F
  obtain ⟨hxf_int, _⟩ := integrableOn_mul_f_and_mean F
  obtain ⟨hd_cont, _, hd_bdd, hH_props, hH_cont, hB_cont, _, hB_bdd, _⟩ :=
    nonlocal_shift_kernels_props F δ hK hD_min hD_cont hD_bounds
  let M_0 : ℝ := (2 * K + B * |j_star|) * (F.mean + 1) + 1
  have hgB_bound : ∀ x ∈ F.interiorInterval,
      |g_stageB x| ≤ M_0 * (F.survivalFn x + x * F.f x) := by
    intro x hx
    have hx_Ioo : x ∈ Ioo F.θMin B := hint_F ▸ hx
    have hx_pos : 0 < x := F.θMin_nonneg.trans_lt hx.1
    have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx.2).le
    have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
    have hf_nn : 0 ≤ F.f x := (F.f_pos x hx.1 hx.2).le
    have hxf_nn : 0 ≤ x * F.f x := mul_nonneg hx_pos.le hf_nn
    have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx.1.le, hx.2⟩))
    have ht1 : |w_F x * (F.survivalFn x - x * F.f x) * (J_dot x - j_star)| ≤
        (2 * K + B * |j_star|) * (F.survivalFn x + x * F.f x) := by
      have heq : w_F x * (F.survivalFn x - x * F.f x) * (J_dot x - j_star) =
          (x * J_dot x - x * j_star) * F.survivalFn x * (F.survivalFn x - x * F.f x) := by
        dsimp [w_F]; ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg hS_nn]
      have hxJ : |x * J_dot x - x * j_star| ≤ 2 * K + B * |j_star| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul x j_star, abs_of_pos hx_pos]
        exact add_le_add (hH_props x hx).2.2.2
          (mul_le_mul_of_nonneg_right hx_Ioo.2.le (abs_nonneg _))
      have hsub_le : |F.survivalFn x - x * F.f x| ≤ F.survivalFn x + x * F.f x :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hS_nn, abs_of_nonneg hxf_nn])
      calc |x * J_dot x - x * j_star| * F.survivalFn x * |F.survivalFn x - x * F.f x|
          ≤ (2 * K + B * |j_star|) * 1 * (F.survivalFn x + x * F.f x) :=
            mul_le_mul (mul_le_mul hxJ hS_le1 hS_nn (by positivity)) hsub_le (abs_nonneg _)
              (by positivity)
        _ = (2 * K + B * |j_star|) * (F.survivalFn x + x * F.f x) := by ring
    have hd_int_le : |∫ t in F.θMin..x, d t| ≤ K * x := by
      have hsub : Ioo F.θMin x ⊆ F.halfOpenSupport := fun t ht ↦
        ⟨ht.1.le, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
      have hfin : volume (Ioo F.θMin x) < ⊤ := by simp
      have hd_i : IntegrableOn d (Ioo F.θMin x) volume :=
        (integrableOn_const (hs := hfin.ne) (C := K)).mono'
          ((hd_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo)
          (ae_restrict_iff' measurableSet_Ioo |>.mpr (Eventually.of_forall fun t ht ↦ by
            rw [Real.norm_eq_abs]; exact hd_bdd t (hsub ht)))
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        ← Real.norm_eq_abs]
      calc ‖∫ t in Ioo F.θMin x, d t‖
          ≤ ∫ t in Ioo F.θMin x, ‖d t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioo F.θMin x, K :=
            setIntegral_mono_on hd_i.norm (integrableOn_const (hs := hfin.ne)) measurableSet_Ioo
              fun t ht ↦ by rw [Real.norm_eq_abs]; exact hd_bdd t (hsub ht)
        _ = K * (x - F.θMin) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1.le), smul_eq_mul, mul_comm]
        _ ≤ K * x := mul_le_mul_of_nonneg_left (by linarith [F.θMin_nonneg]) hK
    have ht_int_le : |j_star * ∫ t in F.θMin..x, t| ≤ B * |j_star| * x := by
      have hval : ∫ t in F.θMin..x, t = (x ^ 2 - F.θMin ^ 2) / 2 := integral_id
      rw [hval, abs_mul]
      have hnn : 0 ≤ (x ^ 2 - F.θMin ^ 2) / 2 := by
        have : F.θMin ^ 2 ≤ x ^ 2 := by nlinarith [F.θMin_nonneg, hx.1]
        linarith
      rw [abs_of_nonneg hnn]
      have hle : (x ^ 2 - F.θMin ^ 2) / 2 ≤ B * x := by
        nlinarith [F.θMin_nonneg, hx_Ioo.2, hx_pos]
      calc |j_star| * ((x ^ 2 - F.θMin ^ 2) / 2) ≤ |j_star| * (B * x) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = B * |j_star| * x := by ring
    have hB_le : |B_D x| ≤ K * x :=
      (hB_bdd x ⟨hx.1.le, hx.2⟩).trans
        (mul_le_mul_of_nonneg_left (by linarith [F.θMin_nonneg]) hK)
    have ht2 : |w_F x * F.f x *
          ((∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t)| ≤
        (2 * K + B * |j_star|) * F.mean * (F.survivalFn x + x * F.f x) := by
      have hw_nn : 0 ≤ w_F x := mul_nonneg hx_pos.le hS_nn
      have hw_le : w_F x ≤ F.mean := hmean_le x ⟨hx.1.le, hx.2⟩
      have hdiff_le : |(∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t| ≤
          (2 * K + B * |j_star|) * x := by
        have h1 := abs_sub ((∫ t in F.θMin..x, d t) - B_D x) (j_star * ∫ t in F.θMin..x, t)
        have h2 := abs_sub (∫ t in F.θMin..x, d t) (B_D x)
        linarith
      rw [abs_mul, abs_mul, abs_of_nonneg hw_nn, abs_of_nonneg hf_nn]
      calc w_F x * F.f x * |(∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t|
          ≤ F.mean * F.f x * ((2 * K + B * |j_star|) * x) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hw_le hf_nn) hdiff_le (abs_nonneg _)
              (mul_nonneg F.mean_nonneg hf_nn)
        _ = (2 * K + B * |j_star|) * F.mean * (x * F.f x) := by ring
        _ ≤ (2 * K + B * |j_star|) * F.mean * (F.survivalFn x + x * F.f x) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) F.mean_nonneg)
    dsimp only [g_stageB]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcoef : (2 * K + B * |j_star|) + (2 * K + B * |j_star|) * F.mean ≤ M_0 := by
      dsimp [M_0]; linarith
    calc Real.exp (-plannedExposure F x) *
            |w_F x * (F.survivalFn x - x * F.f x) * (J_dot x - j_star) -
              w_F x * F.f x *
                ((∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t)|
        ≤ 1 * ((2 * K + B * |j_star|) * (F.survivalFn x + x * F.f x) +
            (2 * K + B * |j_star|) * F.mean * (F.survivalFn x + x * F.f x)) :=
          mul_le_mul hexp_le1 ((abs_sub _ _).trans (add_le_add ht1 ht2)) (abs_nonneg _) zero_le_one
      _ = ((2 * K + B * |j_star|) + (2 * K + B * |j_star|) * F.mean) *
            (F.survivalFn x + x * F.f x) := by ring
      _ ≤ M_0 * (F.survivalFn x + x * F.f x) :=
          mul_le_mul_of_nonneg_right hcoef (add_nonneg hS_nn hxf_nn)
  have hgB_cont : ContinuousOn g_stageB F.interiorInterval := by
    have hprim_d : ContinuousOn (fun x ↦ ∫ t in F.θMin..x, d t) F.interiorInterval := by
      intro x hx
      have hx_Ioo : x ∈ Ioo F.θMin B := hint_F ▸ hx
      let x₁ := (x + B) / 2
      have hx₁_Ioo : x₁ ∈ Ioo F.θMin B :=
        ⟨by dsimp [x₁]; linarith [hx_Ioo.1, hx_Ioo.2], by dsimp [x₁]; linarith [hx_Ioo.2]⟩
      have hd_iv : IntervalIntegrable d volume F.θMin x₁ :=
        (hd_cont.mono (uIcc_of_le hx₁_Ioo.1.le ▸ fun z hz ↦
          hho_F.symm ▸ ⟨hz.1, hz.2.trans_lt hx₁_Ioo.2⟩)).intervalIntegrable
      have hprim := intervalIntegral.continuousOn_primitive_interval' hd_iv left_mem_uIcc
      rw [uIcc_of_le hx₁_Ioo.1.le] at hprim
      refine (hprim x ⟨hx_Ioo.1.le, by dsimp [x₁]; linarith [hx_Ioo.2]⟩).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨Ioo F.θMin x₁, isOpen_Ioo, ⟨hx_Ioo.1, by dsimp [x₁]; linarith [hx_Ioo.2]⟩,
        fun z hz ↦ ⟨hz.1.1.le, hz.1.2.le⟩⟩
    have hprim_t : ContinuousOn (fun x ↦ ∫ t in F.θMin..x, t) F.interiorInterval :=
      ((by fun_prop : Continuous fun x : ℝ ↦ (x ^ 2 - F.θMin ^ 2) / 2).continuousOn).congr
        fun x _ ↦ integral_id (a := F.θMin) (b := x)
    have hJ_cont : ContinuousOn J_dot F.interiorInterval :=
      ((hd_cont.mono fun x hx ↦ ⟨hx.1.le, hx.2⟩).div continuousOn_id fun x hx ↦
        (F.θMin_nonneg.trans_lt hx.1).ne').sub hH_cont
    have hw_cont : ContinuousOn w_F F.interiorInterval :=
      continuousOn_id.mul F.continuous_survivalFn.continuousOn
    exact (Real.continuous_exp.comp_continuousOn
      (hβ_cont.mono fun x hx ↦ ⟨hx.1.le, hx.2⟩).neg).mul
      (((hw_cont.mul (F.continuous_survivalFn.continuousOn.sub
        (continuousOn_id.mul F.f_continuousOn))).mul (hJ_cont.sub continuousOn_const)).sub
        ((hw_cont.mul F.f_continuousOn).mul
          ((hprim_d.sub (hB_cont.mono fun x hx ↦ ⟨hx.1.le, hx.2⟩)).sub
            (continuousOn_const.mul hprim_t))))
  exact ⟨((hS_int.add hxf_int).const_mul M_0).mono' (hgB_cont.aestronglyMeasurable hm)
    (ae_restrict_iff' hm |>.mpr (Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hgB_bound x hx)), hgB_bound⟩

private theorem aligned_stageB_limit (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    {η_seq a_seq j_seq : ℕ → ℝ} {j_star C_j : ℝ}
    (hCj_nn : 0 ≤ C_j)
    (hη_mem : ∀ n, η_seq n ∈ Ioo (0 : ℝ) ηBar)
    (hη_lim : Tendsto η_seq atTop (𝓝 0))
    (ha_lim : Tendsto a_seq atTop (𝓝 0))
    (hj_quot : Tendsto (fun n ↦ j_seq n / η_seq n) atTop (𝓝 j_star))
    (hCj_bdd : ∀ n, |j_seq n| ≤ C_j * η_seq n)
    (hx₀_lim : Tendsto (fun n ↦
      (F_can (η_seq n)).quantileFn
        (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn
          (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n)))
      atTop (𝓝 F.θMin))
    (halign : ∀ n,
      F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (a_seq n + j_seq n)) =
        (F_can (η_seq n)).quantileFn
          (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn
            (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n))) :
    let B := F.θMax.toReal
    let D := directionCdfShift F δ
    let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
    let H_D : ℝ → ℝ := fun x ↦
      ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
    let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
    let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
    let κ_seq : ℕ → ℝ := fun n ↦ matchingShift (F_can (η_seq n)).quantileFn F.quantileFn
    let x₀_seq : ℕ → ℝ := fun n ↦
      (F_can (η_seq n)).quantileFn
        (shiftedLowestRank₁ (F_can (η_seq n)).quantileFn F.quantileFn (κ_seq n + a_seq n))
    let y₀_seq : ℕ → ℝ → ℝ := fun n x ↦
      F.quantileFn (shiftedRankMatch F.quantileFn F.quantileFn (a_seq n + j_seq n) (F.cdfFn x))
    let a_n : ℕ → ℝ → ℝ := fun n t ↦ (F_can (η_seq n)).f t / (F_can (η_seq n)).survivalFn t
    let B0_seq : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in x₀_seq n..x, y₀_seq n t * a_n n t
    let w_F : ℝ → ℝ := fun y ↦ y * F.survivalFn y
    let g_stageB : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (w_F x * (F.survivalFn x - x * F.f x) * (J_dot x - j_star) -
          w_F x * F.f x *
            ((∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t))
    IntegrableOn g_stageB F.interiorInterval volume ∧
      Tendsto (fun n ↦
        ((1 - shiftedPeaceProb expTech (F_can (η_seq n)) F (κ_seq n + a_seq n)) -
          ∫ x in Ioo (x₀_seq n) B,
            w_F (y₀_seq n x) * (F_can (η_seq n)).f x * Real.exp (-B0_seq n x)) / η_seq n)
        atTop (𝓝 (∫ x in F.interiorInterval, g_stageB x)) := by
  intro B D d H_D B_D J_dot κ_seq x₀_seq y₀_seq a_n B0_seq w_F g_stageB
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hη_Ioo : ∀ n, η_seq n ∈ Ioo (-ηBar) ηBar := fun n ↦
    ⟨(neg_lt_zero.mpr hηBar_pos).trans (hη_mem n).1, (hη_mem n).2⟩
  obtain ⟨hgB_int, hgB_bound0⟩ :=
    aligned_stageB_integrable F δ hMax hK hD_min hD_cont hD_bounds j_star
  obtain ⟨hdom_int, hG_dom_cont, hG_dom_min, hG_dom_mono, _, _, hG_dom_top, _⟩ :=
    aligned_stageB_interp_curve F δ hMax hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
      hCj_nn hη_mem hCj_bdd halign
  have hper_n := aligned_stageB_per_n_bounds F δ hMax hK hηBar_pos hηBar_leK hδ_bdd hD_cont
    hD_bounds hF_can hCj_nn hη_mem hCj_bdd halign
  have hpt := aligned_stageB_pointwise F δ hMax hK hηBar_pos hηBar_leK hδ_bdd hD_min hD_cont
    hD_bounds hF_can hCj_nn hη_mem hη_lim ha_lim hj_quot hCj_bdd hx₀_lim halign
  let G_dom : ℝ → ℝ := fun y ↦ ∫ z in F.θMin..y, (F.survivalFn z + z * F.f z)
  let C_dom : ℝ := ∫ z in F.interiorInterval, (F.survivalFn z + z * F.f z)
  let C_0 : ℝ := 3 * (4 * K + B * C_j)
  have hC0_nn : 0 ≤ C_0 := by dsimp [C_0]; positivity
  let M_tot : ℝ := max ((2 * K + B * |j_star|) * (F.mean + 1) + 1)
    ((5 / 4 : ℝ) * C_0 * (F.mean + 1) + 1)
  have hFm_nn : 0 ≤ F.mean := F.mean_nonneg
  have hM_pos : 0 < M_tot := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let y₁_seq : ℕ → ℝ → ℝ := fun n x ↦
    F.quantileFn (shiftedRankMatch (F_can (η_seq n)).quantileFn F.quantileFn
      (κ_seq n + a_seq n) ((F_can (η_seq n)).cdfFn x))
  let b₁_seq : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in x₀_seq n..x, y₁_seq n t * a_n n t
  let Φ₁ : ℕ → ℝ → ℝ := fun n x ↦
    w_F (y₁_seq n x) * (F_can (η_seq n)).f x * Real.exp (-b₁_seq n x)
  let Φ₀ : ℕ → ℝ → ℝ := fun n x ↦
    w_F (y₀_seq n x) * (F_can (η_seq n)).f x * Real.exp (-B0_seq n x)
  have hgB_bound : ∀ x ∈ F.interiorInterval,
      |g_stageB x| ≤ M_tot * (F.survivalFn x + x * F.f x) := fun x hx ↦
    (hgB_bound0 x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (F.survivalFn_pos hx.2).le
        (mul_nonneg (F.θMin_nonneg.trans hx.1.le) (F.f_pos x hx.1 hx.2).le)))
  refine ⟨hgB_int, ?_⟩
  have hrew_n : ∀ n,
      ((1 - shiftedPeaceProb expTech (F_can (η_seq n)) F (κ_seq n + a_seq n)) -
        ∫ x in Ioo (x₀_seq n) B, Φ₀ n x) / η_seq n =
      ((∫ x in Ioo (x₀_seq n) B, Φ₁ n x) - ∫ x in Ioo (x₀_seq n) B, Φ₀ n x) / η_seq n := by
    intro n
    have hfp1 := shiftedDisaster_type_formula (F_can (η_seq n)) F
      (hF_can (η_seq n) (hη_Ioo n)).2.1 (hF_can (η_seq n) (hη_Ioo n)).2.2.1 hMax (κ_seq n + a_seq n)
    rw [hfp1.2.2.2.2.2]
  refine Tendsto.congr (fun n ↦ (hrew_n n).symm) ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ_tail := ε / (16 * M_tot)
  have hδ_tail_pos : 0 < δ_tail := div_pos hε (mul_pos (by norm_num) hM_pos)
  have hM_δ : M_tot * δ_tail = ε / 16 := by dsimp [δ_tail]; field_simp [hM_pos.ne']
  -- Choose upper cutoff `R ∈ Ioo F.θMin B`
  let r_n : ℕ → ℝ := fun k ↦ F.quantileFn (1 - 1 / ((k : ℝ) + 2))
  have hr_n_props : ∀ k : ℕ, r_n k ∈ F.interiorInterval ∧
      F.survivalFn (r_n k) = 1 / ((k : ℝ) + 2) := by
    intro k
    have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hd0 : (0 : ℝ) < (k : ℝ) + 2 := zero_lt_one.trans hd
    have hu : 1 - 1 / ((k : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [div_lt_self zero_lt_one hd], by linarith [div_pos zero_lt_one hd0]⟩
    refine ⟨F.quantileFn_mem_interiorInterval hu, ?_⟩
    change 1 - F.cdfFn (F.quantileFn (1 - 1 / ((k : ℝ) + 2))) = _
    rw [F.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩]; ring
  have hsurv_rn_lim : Tendsto (fun k : ℕ ↦ F.survivalFn (r_n k)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    exact h0.congr fun k ↦ (hr_n_props k).2.symm
  have hG_rn_sub : Tendsto (fun k : ℕ ↦ C_dom - G_dom (r_n k)) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := C_dom)).sub hG_dom_top
    rwa [show C_dom - ∫ z in F.interiorInterval, (F.survivalFn z + z * F.f z) = 0 from
      sub_self C_dom] at hsub
  obtain ⟨N_R, hN_G, hN_S⟩ := ((hG_rn_sub.eventually (gt_mem_nhds hδ_tail_pos)).and
    (hsurv_rn_lim.eventually (gt_mem_nhds hδ_tail_pos))).exists
  let R := r_n N_R
  have hR_int : R ∈ F.interiorInterval := (hr_n_props N_R).1
  have hR_Ioo : R ∈ Ioo F.θMin B := hint_F ▸ hR_int
  -- Choose lower cutoff `R_low ∈ Ioo F.θMin R`
  let z_n : ℕ → ℝ := fun k ↦ F.θMin + (R - F.θMin) / ((k : ℝ) + 2)
  have hz_n_mem : ∀ k : ℕ, z_n k ∈ Ioo F.θMin R := fun k ↦ by
    have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hpos : 0 < R - F.θMin := sub_pos.mpr hR_Ioo.1
    exact ⟨by dsimp [z_n]; linarith [div_pos hpos (zero_lt_one.trans hd)],
      by dsimp [z_n]; linarith [div_lt_self hpos hd]⟩
  have hz_n_lim : Tendsto z_n atTop (𝓝 F.θMin) := by
    have h0 : Tendsto (fun k : ℕ ↦ (R - F.θMin) * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
      have hi : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
      simpa using hi.const_mul (R - F.θMin)
    have hs : Tendsto (fun k : ℕ ↦ F.θMin + (R - F.θMin) * (1 / ((k : ℝ) + 2)))
        atTop (𝓝 F.θMin) := by
      simpa using (tendsto_const_nhds (x := F.θMin)).add h0
    exact hs.congr fun k ↦ by dsimp [z_n]; ring
  have hG_zn_lim : Tendsto (fun k : ℕ ↦ G_dom (z_n k)) atTop (𝓝 0) := by
    rw [← hG_dom_min]
    exact (hG_dom_cont F.θMin ⟨le_rfl, θMin_lt_toReal_θMax F hMax⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz_n_lim, Eventually.of_forall fun k ↦
        ⟨(hz_n_mem k).1.le, (hz_n_mem k).2.trans hR_Ioo.2⟩⟩)
  have hsub_zn_lim : Tendsto (fun k : ℕ ↦ z_n k - F.θMin) atTop (𝓝 0) := by
    simpa using hz_n_lim.sub (tendsto_const_nhds (x := F.θMin))
  obtain ⟨M_lo, hM_G, hM_sub⟩ := ((hG_zn_lim.eventually (gt_mem_nhds hδ_tail_pos)).and
    (hsub_zn_lim.eventually (gt_mem_nhds hδ_tail_pos))).exists
  let R_low := z_n M_lo
  have hR_low_Ioo : R_low ∈ Ioo F.θMin R := hz_n_mem M_lo
  have hR_low_B : R_low ∈ Ioo F.θMin B := ⟨hR_low_Ioo.1, hR_low_Ioo.2.trans hR_Ioo.2⟩
  have hR_low_int : R_low ∈ F.interiorInterval := hint_F.symm ▸ hR_low_B
  -- Target tail bounds on `Ioo F.θMin R_low` and `Ioo R B`
  have hgB_lo_lt : |∫ x in Ioo F.θMin R_low, g_stageB x| < ε / 8 := by
    have hdom_lo : IntegrableOn (fun z ↦ F.survivalFn z + z * F.f z) (Ioo F.θMin R_low) volume :=
      (hint_F ▸ hdom_int).mono_set (Ioo_subset_Ioo_right hR_low_B.2.le)
    have hG_eq : ∫ z in Ioo F.θMin R_low, (F.survivalFn z + z * F.f z) = G_dom R_low := by
      dsimp only [G_dom]
      rw [intervalIntegral.integral_of_le hR_low_Ioo.1.le, integral_Ioc_eq_integral_Ioo]
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in Ioo F.θMin R_low, g_stageB x‖
        ≤ ∫ x in Ioo F.θMin R_low, ‖g_stageB x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioo F.θMin R_low, M_tot * (F.survivalFn x + x * F.f x) :=
          setIntegral_mono_on
            (((hint_F ▸ hgB_int).mono_set (Ioo_subset_Ioo_right hR_low_B.2.le)).norm)
            (hdom_lo.const_mul M_tot) measurableSet_Ioo fun x hx ↦ by
              rw [Real.norm_eq_abs]
              exact hgB_bound x (hint_F.symm ▸ ⟨hx.1, hx.2.trans hR_low_B.2⟩)
      _ = M_tot * G_dom R_low := by rw [integral_const_mul, hG_eq]
      _ < M_tot * δ_tail := mul_lt_mul_of_pos_left hM_G hM_pos
      _ = ε / 16 := hM_δ
      _ < ε / 8 := by linarith
  have hgB_hi_lt : |∫ x in Ioo R B, g_stageB x| < ε / 8 := by
    have hsp := setIntegral_split_Ioo hR_Ioo.1.le hR_Ioo.2.le (hint_F ▸ hdom_int)
    have hG_R_eq : ∫ z in Ioo F.θMin R, (F.survivalFn z + z * F.f z) = G_dom R := by
      dsimp only [G_dom]
      rw [intervalIntegral.integral_of_le hR_Ioo.1.le, integral_Ioc_eq_integral_Ioo]
    have hTR_dom_eq : ∫ z in Ioo R B, (F.survivalFn z + z * F.f z) = C_dom - G_dom R := by
      have hC_eq : C_dom = ∫ z in Ioo F.θMin B, (F.survivalFn z + z * F.f z) := by
        dsimp [C_dom]; rw [hint_F]
      linarith
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in Ioo R B, g_stageB x‖
        ≤ ∫ x in Ioo R B, ‖g_stageB x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioo R B, M_tot * (F.survivalFn x + x * F.f x) :=
          setIntegral_mono_on (((hint_F ▸ hgB_int).mono_set (Ioo_subset_Ioo_left hR_Ioo.1.le)).norm)
            (((hint_F ▸ hdom_int).mono_set (Ioo_subset_Ioo_left hR_Ioo.1.le)).const_mul M_tot)
            measurableSet_Ioo fun x hx ↦ by
              rw [Real.norm_eq_abs]
              exact hgB_bound x (hint_F.symm ▸ ⟨hR_Ioo.1.trans hx.1, hx.2⟩)
      _ = M_tot * (C_dom - G_dom R) := by rw [integral_const_mul, hTR_dom_eq]
      _ < M_tot * δ_tail := mul_lt_mul_of_pos_left hN_G hM_pos
      _ = ε / 16 := hM_δ
      _ < ε / 8 := by linarith
  -- Compact middle `[R_low, R]` convergence via DCT
  obtain ⟨N_mid, C_mid, _, hlip_mid⟩ := aligned_stageB_compact_lip F δ hMax hK hηBar_pos hηBar_leK
    hδ_bdd hD_cont hD_bounds hF_can hCj_nn hη_mem hη_lim ha_lim hCj_bdd hx₀_lim halign
    hR_low_Ioo.2 hR_low_B hR_Ioo
  have hmid_lim : Tendsto
      (fun n ↦ ∫ x in Ioo R_low R, (Φ₁ n x - Φ₀ n x) / η_seq n)
      atTop (𝓝 (∫ x in Ioo R_low R, g_stageB x)) := by
    have hfin_mid : volume (Ioo R_low R) < ⊤ := by simp
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_mid) ?_ ?_
      (integrableOn_const (hs := hfin_mid.ne)) ?_
    · filter_upwards [eventually_ge_atTop N_mid] with n hn
      have hx₀_lt := (hlip_mid n hn).1
      have hsub_U : Ioo R_low R ⊆ Ioo (x₀_seq n) B :=
        Ioo_subset_Ioo hx₀_lt.le hR_Ioo.2.le
      exact ((((hper_n n).1.mono_set hsub_U).sub ((hper_n n).2.1.mono_set hsub_U)).div_const
        (η_seq n)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop N_mid] with n hn
      have hηp : 0 < η_seq n := (hη_mem n).1
      have hΦ_lip := (hlip_mid n hn).2.2
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hηp, div_le_iff₀ hηp]
      exact hΦ_lip x ⟨hx.1.le, hx.2.le⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (hpt x (hint_F.symm ▸ ⟨hR_low_B.1.trans hx.1, hx.2.trans hR_Ioo.2⟩)).2.2
  -- Eventual tail bounds for `n`
  have hG_at_R : ContinuousAt G_dom R :=
    (hG_dom_cont.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hR_Ioo)
  have hG_at_Rlow : ContinuousAt G_dom R_low :=
    (hG_dom_cont.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hR_low_B)
  have hmin_R_lim : Tendsto (fun n ↦ C_dom - G_dom (min (y₀_seq n R) (y₁_seq n R)))
      atTop (𝓝 (C_dom - G_dom R)) := by
    have hmR : Tendsto (fun n ↦ min (y₀_seq n R) (y₁_seq n R)) atTop (𝓝 R) := by
      simpa [min_self] using (hpt R hR_int).1.min (hpt R hR_int).2.1
    exact (tendsto_const_nhds (x := C_dom)).sub (hG_at_R.tendsto.comp hmR)
  have hmax_Rlow_lim : Tendsto (fun n ↦ G_dom (max (y₀_seq n R_low) (y₁_seq n R_low)))
      atTop (𝓝 (G_dom R_low)) := by
    have hmL : Tendsto (fun n ↦ max (y₀_seq n R_low) (y₁_seq n R_low)) atTop (𝓝 R_low) := by
      simpa [max_self] using (hpt R_low hR_low_int).1.max (hpt R_low hR_low_int).2.1
    exact hG_at_Rlow.tendsto.comp hmL
  have hmax_sub_lim : Tendsto (fun n ↦ max (y₀_seq n R_low) (y₁_seq n R_low) - F.θMin)
      atTop (𝓝 (R_low - F.θMin)) := by
    have hmL : Tendsto (fun n ↦ max (y₀_seq n R_low) (y₁_seq n R_low)) atTop (𝓝 R_low) := by
      simpa [max_self] using (hpt R_low hR_low_int).1.max (hpt R_low hR_low_int).2.1
    exact hmL.sub (tendsto_const_nhds (x := F.θMin))
  obtain ⟨N_fin, hN_fin⟩ := eventually_atTop.mp
    ((((eventually_ge_atTop N_mid).and (hmin_R_lim.eventually (gt_mem_nhds hN_G))).and
      ((hmax_Rlow_lim.eventually (gt_mem_nhds hM_G)).and
        (hmax_sub_lim.eventually (gt_mem_nhds hM_sub)))).and
      (Metric.tendsto_nhds.mp hmid_lim (ε / 4) (by linarith)))
  refine ⟨N_fin, fun n hn ↦ ?_⟩
  obtain ⟨⟨⟨hn_mid, hn_upG⟩, ⟨hn_loG, hn_losub⟩⟩, hmid_dist⟩ := hN_fin n hn
  have hηp : 0 < η_seq n := (hη_mem n).1
  have hx₀_lt_Rlow : x₀_seq n < R_low := (hlip_mid n hn_mid).1
  have hRlow_U : R_low ∈ Ioo (x₀_seq n) B := ⟨hx₀_lt_Rlow, hR_low_B.2⟩
  have hR_U : R ∈ Ioo (x₀_seq n) B := ⟨hx₀_lt_Rlow.trans hR_low_Ioo.2, hR_Ioo.2⟩
  have hΦ₁_int := (hper_n n).1
  have hΦ₀_int := (hper_n n).2.1
  have hΦ_sub_int : IntegrableOn (fun x ↦ Φ₁ n x - Φ₀ n x) (Ioo (x₀_seq n) B) volume :=
    hΦ₁_int.sub hΦ₀_int
  have hsplit_U1 := setIntegral_split_Ioo hx₀_lt_Rlow.le hR_low_B.2.le hΦ_sub_int
  have hsplit_U2 := setIntegral_split_Ioo hR_low_Ioo.2.le hR_Ioo.2.le
    (hΦ_sub_int.mono_set (Ioo_subset_Ioo_left hx₀_lt_Rlow.le))
  have hquot_U_eq :
      ((∫ x in Ioo (x₀_seq n) B, Φ₁ n x) - ∫ x in Ioo (x₀_seq n) B, Φ₀ n x) / η_seq n =
        (∫ x in Ioo (x₀_seq n) R_low, (Φ₁ n x - Φ₀ n x)) / η_seq n +
          (∫ x in Ioo R_low R, (Φ₁ n x - Φ₀ n x) / η_seq n) +
          (∫ x in Ioo R B, (Φ₁ n x - Φ₀ n x)) / η_seq n := by
    rw [← integral_sub hΦ₁_int hΦ₀_int, hsplit_U1, hsplit_U2, integral_div]; ring
  have hsplit_F1 := setIntegral_split_Ioo hR_low_Ioo.1.le hR_low_B.2.le (hint_F ▸ hgB_int)
  have hsplit_F2 := setIntegral_split_Ioo hR_low_Ioo.2.le hR_Ioo.2.le
    ((hint_F ▸ hgB_int).mono_set (Ioo_subset_Ioo_left hR_low_Ioo.1.le))
  have hint_F_eq : ∫ x in F.interiorInterval, g_stageB x =
      (∫ x in Ioo F.θMin R_low, g_stageB x) + (∫ x in Ioo R_low R, g_stageB x) +
        ∫ x in Ioo R B, g_stageB x := by
    rw [hint_F, hsplit_F1, hsplit_F2, add_assoc]
  have hc0_le : C_0 ≤ M_tot := by
    refine le_trans ?_ (le_max_right _ _)
    have h1 : C_0 ≤ (5 / 4 : ℝ) * C_0 := by linarith only [hC0_nn]
    have h2 : (5 / 4 : ℝ) * C_0 * 1 ≤ (5 / 4 : ℝ) * C_0 * (F.mean + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hFm_nn]) (by positivity)
    linarith only [h1, h2]
  have hc0_mean_le : (5 / 4 : ℝ) * C_0 * F.mean ≤ M_tot := by
    refine le_trans ?_ (le_max_right _ _)
    have h1 : (5 / 4 : ℝ) * C_0 * F.mean ≤ (5 / 4 : ℝ) * C_0 * (F.mean + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hFm_nn]) (by positivity)
    linarith only [h1]
  have hc2 : C_0 * F.mean ≤ M_tot :=
    (mul_le_mul_of_nonneg_right (by linarith only [hC0_nn]) hFm_nn).trans hc0_mean_le
  have hn_lo_lt : |(∫ x in Ioo (x₀_seq n) R_low, (Φ₁ n x - Φ₀ n x)) / η_seq n| ≤ ε / 8 := by
    have hb_lo := (hper_n n).2.2.2.2 R_low hRlow_U
    rw [abs_div, abs_of_pos hηp, div_le_iff₀ hηp]
    have h1 : |∫ x in Ioo (x₀_seq n) R_low, (Φ₁ n x - Φ₀ n x)| ≤
        ∫ x in Ioo (x₀_seq n) R_low, |Φ₁ n x - Φ₀ n x| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ Φ₁ n x - Φ₀ n x)
          (μ := volume.restrict (Ioo (x₀_seq n) R_low))
    have hfp1 := shiftedDisaster_type_formula (F_can (η_seq n)) F
      (hF_can (η_seq n) (hη_Ioo n)).2.1 (hF_can (η_seq n) (hη_Ioo n)).2.2.1 hMax (κ_seq n + a_seq n)
    have hfp0 := shiftedDisaster_type_formula F F rfl rfl hMax (a_seq n + j_seq n)
    have hy0_m := (hfp0.2.2.2.2.1 R_low (by rw [halign n]; exact hRlow_U)).1
    have hy1_m := (hfp1.2.2.2.2.1 R_low hRlow_U).1
    have hmax_Ico : max (y₀_seq n R_low) (y₁_seq n R_low) ∈ Ico F.θMin B := by
      rcases max_choice (y₀_seq n R_low) (y₁_seq n R_low) with h | h <;> rw [h]
      · exact ⟨hy0_m.1.le, hy0_m.2⟩
      · exact ⟨hy1_m.1.le, hy1_m.2⟩
    have hG_nn : 0 ≤ G_dom (max (y₀_seq n R_low) (y₁_seq n R_low)) :=
      hG_dom_min ▸ hG_dom_mono ⟨le_rfl, θMin_lt_toReal_θMax F hMax⟩ hmax_Ico hmax_Ico.1
    have hsub_nn : 0 ≤ max (y₀_seq n R_low) (y₁_seq n R_low) - F.θMin := sub_nonneg.mpr hmax_Ico.1
    have h12 : |∫ x in Ioo (x₀_seq n) R_low, (Φ₁ n x - Φ₀ n x)| ≤
        C_0 * η_seq n * G_dom (max (y₀_seq n R_low) (y₁_seq n R_low)) +
          C_0 * η_seq n * F.mean * (max (y₀_seq n R_low) (y₁_seq n R_low) - F.θMin) := by
      dsimp only [Φ₁, Φ₀, b₁_seq, B0_seq, y₁_seq, y₀_seq, a_n, x₀_seq, κ_seq, w_F,
        G_dom, C_dom, C_0, B] at h1 hb_lo ⊢
      exact h1.trans hb_lo
    calc |∫ x in Ioo (x₀_seq n) R_low, (Φ₁ n x - Φ₀ n x)|
        ≤ C_0 * η_seq n * G_dom (max (y₀_seq n R_low) (y₁_seq n R_low)) +
            C_0 * η_seq n * F.mean * (max (y₀_seq n R_low) (y₁_seq n R_low) - F.θMin) := h12
      _ ≤ M_tot * δ_tail * η_seq n + M_tot * δ_tail * η_seq n := by
          have hp1 := mul_le_mul_of_nonneg_right
            (mul_le_mul hc0_le hn_loG.le hG_nn hM_pos.le) hηp.le
          have hp2 := mul_le_mul_of_nonneg_right
            (mul_le_mul hc2 hn_losub.le hsub_nn hM_pos.le) hηp.le
          linarith only [hp1, hp2]
      _ = (ε / 8) * η_seq n := by rw [hM_δ]; ring
  have hn_hi_lt : |(∫ x in Ioo R B, (Φ₁ n x - Φ₀ n x)) / η_seq n| ≤ ε / 8 := by
    have hb_hi := (hper_n n).2.2.2.1 R hR_U
    rw [abs_div, abs_of_pos hηp, div_le_iff₀ hηp]
    have h1 : |∫ x in Ioo R B, (Φ₁ n x - Φ₀ n x)| ≤ ∫ x in Ioo R B, |Φ₁ n x - Φ₀ n x| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x ↦ Φ₁ n x - Φ₀ n x) (μ := volume.restrict (Ioo R B))
    have hfp1 := shiftedDisaster_type_formula (F_can (η_seq n)) F
      (hF_can (η_seq n) (hη_Ioo n)).2.1 (hF_can (η_seq n) (hη_Ioo n)).2.2.1 hMax (κ_seq n + a_seq n)
    have hfp0 := shiftedDisaster_type_formula F F rfl rfl hMax (a_seq n + j_seq n)
    have hy0_m := (hfp0.2.2.2.2.1 R (by rw [halign n]; exact hR_U)).1
    have hy1_m := (hfp1.2.2.2.2.1 R hR_U).1
    have hmin_Ico : min (y₀_seq n R) (y₁_seq n R) ∈ Ico F.θMin B := by
      rcases min_choice (y₀_seq n R) (y₁_seq n R) with h | h <;> rw [h]
      · exact ⟨hy0_m.1.le, hy0_m.2⟩
      · exact ⟨hy1_m.1.le, hy1_m.2⟩
    have hCG_nn : 0 ≤ C_dom - G_dom (min (y₀_seq n R) (y₁_seq n R)) := by
      have hsp := setIntegral_split_Ioo hmin_Ico.1 hmin_Ico.2.le (hint_F ▸ hdom_int)
      have hGm : ∫ z in Ioo F.θMin (min (y₀_seq n R) (y₁_seq n R)),
          (F.survivalFn z + z * F.f z) = G_dom (min (y₀_seq n R) (y₁_seq n R)) := by
        dsimp only [G_dom]
        rw [intervalIntegral.integral_of_le hmin_Ico.1, integral_Ioc_eq_integral_Ioo]
      have hTR_nn : 0 ≤ ∫ z in Ioo (min (y₀_seq n R) (y₁_seq n R)) B,
          (F.survivalFn z + z * F.f z) :=
        setIntegral_nonneg measurableSet_Ioo fun z hz ↦ by
          have hz_int : z ∈ F.interiorInterval := hint_F.symm ▸ ⟨hmin_Ico.1.trans_lt hz.1, hz.2⟩
          exact add_nonneg (F.survivalFn_pos hz_int.2).le
            (mul_nonneg (F.θMin_nonneg.trans hz_int.1.le) (F.f_pos z hz_int.1 hz_int.2).le)
      have hC_eq : C_dom = ∫ z in Ioo F.θMin B, (F.survivalFn z + z * F.f z) := by
        dsimp [C_dom]; rw [hint_F]
      linarith only [hsp, hGm, hTR_nn, hC_eq]
    have h12 : |∫ x in Ioo R B, (Φ₁ n x - Φ₀ n x)| ≤
        C_0 * η_seq n * (C_dom - G_dom (min (y₀_seq n R) (y₁_seq n R))) +
          (5 / 4 : ℝ) * C_0 * η_seq n * F.mean * F.survivalFn R := by
      dsimp only [Φ₁, Φ₀, b₁_seq, B0_seq, y₁_seq, y₀_seq, a_n, x₀_seq, κ_seq, w_F,
        G_dom, C_dom, C_0, B] at h1 hb_hi ⊢
      exact h1.trans hb_hi
    calc |∫ x in Ioo R B, (Φ₁ n x - Φ₀ n x)|
        ≤ C_0 * η_seq n * (C_dom - G_dom (min (y₀_seq n R) (y₁_seq n R))) +
            (5 / 4 : ℝ) * C_0 * η_seq n * F.mean * F.survivalFn R := h12
      _ ≤ M_tot * δ_tail * η_seq n + M_tot * δ_tail * η_seq n := by
          have hp1 := mul_le_mul_of_nonneg_right
            (mul_le_mul hc0_le hn_upG.le hCG_nn hM_pos.le) hηp.le
          have hp2 := mul_le_mul_of_nonneg_right
            (mul_le_mul hc0_mean_le hN_S.le (F.survivalFn_pos hR_int.2).le hM_pos.le) hηp.le
          linarith only [hp1, hp2]
      _ = (ε / 8) * η_seq n := by rw [hM_δ]; ring
  rw [Real.dist_eq, hquot_U_eq, hint_F_eq]
  rw [Real.dist_eq] at hmid_dist
  set A1 := (∫ x in Ioo (x₀_seq n) R_low, (Φ₁ n x - Φ₀ n x)) / η_seq n
  set A2 := ∫ x in Ioo R_low R, (Φ₁ n x - Φ₀ n x) / η_seq n
  set A3 := (∫ x in Ioo R B, (Φ₁ n x - Φ₀ n x)) / η_seq n
  set B1 := ∫ x in Ioo F.θMin R_low, g_stageB x
  set B2 := ∫ x in Ioo R_low R, g_stageB x
  set B3 := ∫ x in Ioo R B, g_stageB x
  have heq : (A1 + A2 + A3) - (B1 + B2 + B3) = (A1 - B1) + (A2 - B2) + (A3 - B3) := by ring
  rw [heq]
  have h12 := abs_add_le ((A1 - B1) + (A2 - B2)) (A3 - B3)
  have h1 := abs_add_le (A1 - B1) (A2 - B2)
  have hs1 := abs_sub A1 B1
  have hs3 := abs_sub A3 B3
  linarith only [h12, h1, hs1, hs3, hn_lo_lt, hgB_lo_lt, hmid_dist, hn_hi_lt, hgB_hi_lt, hε]

/-! ## 5. Shift-Kernel IBP, Aligned-Shift Expansion `(OB.6)`, and Theorem 3(i) -/

private theorem shift_kernel_ibp (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    let g_shift : ℝ → ℝ := fun x ↦
      Real.exp (-plannedExposure F x) *
        (-x * F.survivalFn x * (F.survivalFn x - x * F.f x) +
          x * F.survivalFn x * F.f x * ∫ t in F.θMin..x, t)
    IntegrableOn g_shift F.interiorInterval volume ∧
      ∫ x in F.interiorInterval, g_shift x = (F.θMin ^ 2 / 2) * peaceProb expTech F := by
  intro g_shift
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hint_F : F.interiorInterval = Ioo F.θMin B := interiorInterval_eq_Ioo F hMax
  have hho_F : F.halfOpenSupport = Ico F.θMin B := halfOpenSupport_eq_Ico F hMax
  have hm := F.isOpen_interiorInterval.measurableSet
  obtain ⟨_, _, hβ_nn, hβ_cont⟩ := plannedExposure_props F
  obtain ⟨hint1_F, _, hp_F, _, _, _⟩ := peaceProb_and_tail_type_formulas F
  -- Integrability of `g_shift` on `Ioo F.θMin B`
  have hg_cont : ContinuousOn g_shift F.interiorInterval := by
    have hprim_t : ContinuousOn (fun x ↦ ∫ t in F.θMin..x, t) F.interiorInterval :=
      ((by fun_prop : Continuous fun x : ℝ ↦ (x ^ 2 - F.θMin ^ 2) / 2).continuousOn).congr
        fun x _ ↦ integral_id (a := F.θMin) (b := x)
    exact (Real.continuous_exp.comp_continuousOn
      (hβ_cont.mono fun x hx ↦ ⟨hx.1.le, hx.2⟩).neg).mul
      ((((continuousOn_id.neg.mul F.continuous_survivalFn.continuousOn).mul
        (F.continuous_survivalFn.continuousOn.sub (continuousOn_id.mul F.f_continuousOn))).add
        (((continuousOn_id.mul F.continuous_survivalFn.continuousOn).mul F.f_continuousOn).mul
          hprim_t)))
  have hg_int : IntegrableOn g_shift F.interiorInterval volume := by
    rw [hint_F]
    have hfin : volume (Ioo F.θMin B) < ⊤ := by simp
    have hdom : IntegrableOn (fun x ↦ B + (B ^ 2 + B ^ 3) * F.f x) (Ioo F.θMin B) volume :=
      (integrableOn_const (hs := hfin.ne)).add ((hint_F ▸ F.integrableOn_f).const_mul _)
    refine hdom.mono' ((hint_F ▸ hg_cont).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ hx
    have hx_nn : 0 ≤ x := F.θMin_nonneg.trans hx.1.le
    have hS_nn : 0 ≤ F.survivalFn x := (F.survivalFn_pos hx_int.2).le
    have hS_le1 : F.survivalFn x ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ x)
    have hf_nn : 0 ≤ F.f x := (F.f_pos x hx_int.1 hx_int.2).le
    have hexp_le1 : Real.exp (-plannedExposure F x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn x ⟨hx_int.1.le, hx_int.2⟩))
    have ht_eq : ∫ t in F.θMin..x, t = (x ^ 2 - F.θMin ^ 2) / 2 := integral_id
    have ht_nn : 0 ≤ (x ^ 2 - F.θMin ^ 2) / 2 := by nlinarith [F.θMin_nonneg, hx.1]
    have ht_le : (x ^ 2 - F.θMin ^ 2) / 2 ≤ B ^ 2 := by nlinarith [F.θMin_nonneg, hx.2, hB]
    have h1 : |-x * F.survivalFn x * (F.survivalFn x - x * F.f x)| ≤ B + B ^ 2 * F.f x := by
      have hsub : |F.survivalFn x - x * F.f x| ≤ 1 + B * F.f x := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hS_nn, abs_of_nonneg (mul_nonneg hx_nn hf_nn)]
        exact add_le_add hS_le1 (mul_le_mul_of_nonneg_right hx.2.le hf_nn)
      rw [show -x * F.survivalFn x * (F.survivalFn x - x * F.f x) =
          -(x * F.survivalFn x) * (F.survivalFn x - x * F.f x) by ring,
        abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hx_nn hS_nn)]
      have hxS : x * F.survivalFn x ≤ B :=
        (mul_le_mul_of_nonneg_left hS_le1 hx_nn).trans (by linarith [hx.2])
      calc (x * F.survivalFn x) * |F.survivalFn x - x * F.f x|
          ≤ B * (1 + B * F.f x) := mul_le_mul hxS hsub (abs_nonneg _) hB.le
        _ = B + B ^ 2 * F.f x := by ring
    have h2 : |x * F.survivalFn x * F.f x * ∫ t in F.θMin..x, t| ≤ B ^ 3 * F.f x := by
      rw [ht_eq, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx_nn hS_nn) hf_nn) ht_nn)]
      have hxS : x * F.survivalFn x ≤ B :=
        (mul_le_mul_of_nonneg_left hS_le1 hx_nn).trans (by linarith [hx.2])
      calc x * F.survivalFn x * F.f x * ((x ^ 2 - F.θMin ^ 2) / 2)
          ≤ B * F.f x * B ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hxS hf_nn) ht_le ht_nn (mul_nonneg hB.le hf_nn)
        _ = B ^ 3 * F.f x := by ring
    rw [Real.norm_eq_abs]
    dsimp only [g_shift]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-plannedExposure F x) *
            |-x * F.survivalFn x * (F.survivalFn x - x * F.f x) +
              x * F.survivalFn x * F.f x * ∫ t in F.θMin..x, t|
        ≤ 1 * ((B + B ^ 2 * F.f x) + B ^ 3 * F.f x) :=
          mul_le_mul hexp_le1 ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) zero_le_one
      _ = B + (B ^ 2 + B ^ 3) * F.f x := by ring
  -- Primitive `W_comb` on `Ico F.θMin B` with `W_comb' = -g_shift` on `Ioo F.θMin B`
  let g0 : ℝ → ℝ := fun t ↦ F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
  let Theta_F : ℝ → ℝ := fun x ↦ ∫ t in Ioo x B, g0 t
  let W_comb : ℝ → ℝ := fun x ↦
    F.θMin ^ 2 * Theta_F x +
      ((x ^ 2 - F.θMin ^ 2) / 2) * F.survivalFn x ^ 2 * Real.exp (-plannedExposure F x)
  have hg0_int : IntegrableOn g0 (Ioo F.θMin B) volume := hint_F ▸ hint1_F
  have hTheta_split : ∀ x ∈ Ico F.θMin B,
      Theta_F x = Theta_F F.θMin - ∫ t in F.θMin..x, g0 t := by
    intro x hx
    have hsp := setIntegral_split_Ioo hx.1 hx.2.le hg0_int
    dsimp only [Theta_F]
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    linarith
  have hTheta_cont : ContinuousOn Theta_F (Ico F.θMin B) := by
    intro x hx
    let x₁ := (x + B) / 2
    have hx₁_Ico : x₁ ∈ Ico F.θMin B :=
      ⟨by dsimp [x₁]; linarith [hx.1, hx.2], by dsimp [x₁]; linarith [hx.2]⟩
    have hg0_iv : IntervalIntegrable g0 volume F.θMin x₁ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁_Ico.1).mpr
        (hg0_int.mono_set (Ioo_subset_Ioo_right hx₁_Ico.2.le))
    have hprim := intervalIntegral.continuousOn_primitive_interval' hg0_iv left_mem_uIcc
    rw [uIcc_of_le hx₁_Ico.1] at hprim
    have hsub_c : ContinuousWithinAt (fun z ↦ Theta_F F.θMin - ∫ t in F.θMin..z, g0 t)
        (Icc F.θMin x₁) x :=
      continuousWithinAt_const.sub (hprim x ⟨hx.1, by dsimp [x₁]; linarith [hx.2]⟩)
    refine ContinuousWithinAt.congr ?_ (fun z hz ↦ hTheta_split z hz) (hTheta_split x hx)
    refine hsub_c.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Iio x₁, isOpen_Iio, show x < x₁ by dsimp [x₁]; linarith [hx.2],
      fun z hz ↦ ⟨hz.2.1, hz.1.le⟩⟩
  have hW_cont : ContinuousOn W_comb (Ico F.θMin B) :=
    (continuousOn_const.mul hTheta_cont).add
      ((((((continuousOn_id.pow 2).sub continuousOn_const).div_const 2).mul
        (F.continuous_survivalFn.continuousOn.pow 2)).mul
        (Real.continuous_exp.comp_continuousOn (hho_F ▸ hβ_cont).neg)))
  have hW_deriv : ∀ x ∈ Ioo F.θMin B, HasDerivAt W_comb (-g_shift x) x := by
    intro x hx
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ hx
    have hS_ne : F.survivalFn x ≠ 0 := (F.survivalFn_pos hx_int.2).ne'
    -- Derivative of `Theta_F`
    have hg0_cont : ContinuousOn g0 (Ioo F.θMin B) :=
      (F.continuous_survivalFn.continuousOn.mul (hint_F ▸ F.f_continuousOn)).mul
        (Real.continuous_exp.comp_continuousOn ((hho_F ▸ hβ_cont).mono Ioo_subset_Ico_self).neg)
    have hg0_iv : IntervalIntegrable g0 volume F.θMin x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr
        (hg0_int.mono_set (Ioo_subset_Ioo_right hx.2.le))
    have hTh_d : HasDerivAt Theta_F (-g0 x) x := by
      have hprim := intervalIntegral.integral_hasDerivAt_right hg0_iv
        (hg0_cont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hg0_cont.continuousAt (isOpen_Ioo.mem_nhds hx))
      have hd : HasDerivAt (fun z ↦ Theta_F F.θMin - ∫ t in F.θMin..z, g0 t) (-g0 x) x :=
        ((hasDerivAt_const x (Theta_F F.θMin)).sub hprim).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun z hz ↦ hTheta_split z ⟨hz.1.le, hz.2⟩)
    -- Derivative of `plannedExposure F` at `x`
    have hβ_d : HasDerivAt (plannedExposure F) (x * (F.f x / F.survivalFn x)) x := by
      have hβ_int : IntervalIntegrable (fun t ↦ t * F.hazardRate t) volume F.θMin x := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
        have hsub : Ioo F.θMin x ⊆ F.interiorInterval := fun t ht ↦
          hint_F.symm ▸ ⟨ht.1, ht.2.trans hx.2⟩
        have hc : ContinuousOn (fun t ↦ t * F.hazardRate t) (Ioo F.θMin x) :=
          continuousOn_id.mul ((F.f_continuousOn.div F.continuous_survivalFn.continuousOn
            fun t ht ↦ (F.survivalFn_pos ht.2).ne').mono hsub)
        refine ((F.integrableOn_f.mono_set hsub).const_mul (B / F.survivalFn x)).mono'
          (hc.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht_i := hsub ht
        have hf_nn : 0 ≤ F.f t := (F.f_pos t ht_i.1 ht_i.2).le
        have hSt_pos : 0 < F.survivalFn t := F.survivalFn_pos ht_i.2
        have hSt_ge : F.survivalFn x ≤ F.survivalFn t := sub_le_sub_left ((cdf F.μ).mono ht.2.le) 1
        dsimp only [RegularValueDist.hazardRate]
        rw [Real.norm_of_nonneg (mul_nonneg (F.θMin_nonneg.trans ht.1.le)
          (div_nonneg hf_nn hSt_pos.le)),
          show t * (F.f t / F.survivalFn t) = (t / F.survivalFn t) * F.f t by ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_div₀ hB.le (ht.2.trans hx.2).le (F.survivalFn_pos hx_int.2) hSt_ge) hf_nn
      have hβ_c : ContinuousOn (fun t ↦ t * F.hazardRate t) (Ioo F.θMin B) :=
        continuousOn_id.mul ((F.f_continuousOn.div F.continuous_survivalFn.continuousOn
          fun t ht ↦ (F.survivalFn_pos ht.2).ne').mono hint_F.symm.subset)
      exact intervalIntegral.integral_hasDerivAt_right hβ_int
        (hβ_c.stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hβ_c.continuousAt (isOpen_Ioo.mem_nhds hx))
    have h1_d := hTh_d.const_mul (F.θMin ^ 2)
    have hpoly_d : HasDerivAt (fun z : ℝ ↦ (z ^ 2 - F.θMin ^ 2) / 2) x x :=
      ((((hasDerivAt_pow 2 x).sub_const (F.θMin ^ 2)).div_const 2)).congr_deriv
        (by push_cast; ring)
    have hS2_d : HasDerivAt (fun z ↦ F.survivalFn z ^ 2) (2 * F.survivalFn x * (-F.f x)) x :=
      ((hasDerivAt_survivalFn F hx_int).pow 2).congr_deriv (by push_cast; ring)
    have hexp_d : HasDerivAt (fun z ↦ Real.exp (-plannedExposure F z))
        (Real.exp (-plannedExposure F x) * (-(x * (F.f x / F.survivalFn x)))) x :=
      hβ_d.neg.exp
    have htot := h1_d.add ((hpoly_d.mul hS2_d).mul hexp_d)
    refine htot.congr_deriv ?_
    have ht_eq : ∫ t in F.θMin..x, t = (x ^ 2 - F.θMin ^ 2) / 2 := integral_id
    dsimp only [g_shift, g0, Pi.mul_apply]
    rw [ht_eq]
    field_simp [hS_ne]
    ring
  -- Pass `r_n = F.quantileFn (1 - 1 / (n + 2)) ↑ B`
  let r_n : ℕ → ℝ := fun k ↦ F.quantileFn (1 - 1 / ((k : ℝ) + 2))
  have hr_n_props : ∀ k : ℕ, r_n k ∈ Ioo F.θMin B ∧
      F.survivalFn (r_n k) = 1 / ((k : ℝ) + 2) := by
    intro k
    have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hd0 : (0 : ℝ) < (k : ℝ) + 2 := zero_lt_one.trans hd
    have hu : 1 - 1 / ((k : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [div_lt_self zero_lt_one hd], by linarith [div_pos zero_lt_one hd0]⟩
    refine ⟨hint_F ▸ F.quantileFn_mem_interiorInterval hu, ?_⟩
    change 1 - F.cdfFn (F.quantileFn (1 - 1 / ((k : ℝ) + 2))) = _
    rw [F.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩]; ring
  have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
  have hW_top_lim : Tendsto (fun k ↦ W_comb (r_n k)) atTop (𝓝 0) := by
    have hdom_lim : Tendsto (fun k : ℕ ↦ (F.θMin ^ 2 + B ^ 2) * (1 / ((k : ℝ) + 2)))
        atTop (𝓝 0) := by
      simpa using hinv_lim.const_mul (F.θMin ^ 2 + B ^ 2)
    refine squeeze_zero_norm (fun k ↦ ?_) hdom_lim
    have hr := (hr_n_props k).1
    have hS_eq := (hr_n_props k).2
    have hS_nn : 0 ≤ F.survivalFn (r_n k) := (F.survivalFn_pos (hint_F.symm ▸ hr).2).le
    have hS_le1 : F.survivalFn (r_n k) ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ _)
    have hTh_nn : 0 ≤ Theta_F (r_n k) :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦ by
        have ht_i : t ∈ F.interiorInterval := hint_F.symm ▸ ⟨hr.1.trans ht.1, ht.2⟩
        exact mul_nonneg (mul_nonneg (F.survivalFn_pos ht_i.2).le
          (F.f_pos t ht_i.1 ht_i.2).le) (Real.exp_pos _).le
    have hTh_le : Theta_F (r_n k) ≤ F.survivalFn (r_n k) := by
      have hsp_f := setIntegral_split_Ioo hr.1.le hr.2.le (hint_F ▸ F.integrableOn_f)
      have hcdf_r : ∫ t in Ioo F.θMin (r_n k), F.f t = F.cdfFn (r_n k) := by
        rw [F.cdfFn_eq_integral ⟨hr.1.le, (hint_F.symm ▸ hr).2.le⟩,
          intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
      have htot_f : ∫ t in Ioo F.θMin B, F.f t = 1 := hint_F ▸ F.integral_f_eq_one
      have htail_f : ∫ t in Ioo (r_n k) B, F.f t = F.survivalFn (r_n k) := by
        change ∫ t in Ioo (r_n k) B, F.f t = 1 - F.cdfFn (r_n k); linarith
      rw [← htail_f]
      refine setIntegral_mono_on (hg0_int.mono_set (Ioo_subset_Ioo_left hr.1.le))
        ((hint_F ▸ F.integrableOn_f).mono_set (Ioo_subset_Ioo_left hr.1.le)) measurableSet_Ioo
        fun t ht ↦ ?_
      have ht_i : t ∈ F.interiorInterval := hint_F.symm ▸ ⟨hr.1.trans ht.1, ht.2⟩
      have hf_nn : 0 ≤ F.f t := (F.f_pos t ht_i.1 ht_i.2).le
      have hSt_le1 : F.survivalFn t ≤ 1 := sub_le_self 1 (ProbabilityTheory.cdf_nonneg F.μ t)
      have hexp_le1 : Real.exp (-plannedExposure F t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn t ⟨ht_i.1.le, ht_i.2⟩))
      dsimp only [g0]
      calc F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
          ≤ 1 * F.f t * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hSt_le1 hf_nn) hexp_le1 (Real.exp_pos _).le
              (by positivity)
        _ = F.f t := by ring
    have hpoly_nn : 0 ≤ ((r_n k) ^ 2 - F.θMin ^ 2) / 2 := by nlinarith [F.θMin_nonneg, hr.1]
    have hpoly_le : ((r_n k) ^ 2 - F.θMin ^ 2) / 2 ≤ B ^ 2 := by
      nlinarith [F.θMin_nonneg, hr.1, hr.2, hB]
    have hW_nn : 0 ≤ W_comb (r_n k) :=
      add_nonneg (mul_nonneg (sq_nonneg _) hTh_nn)
        (mul_nonneg (mul_nonneg hpoly_nn (sq_nonneg _)) (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg hW_nn]
    have hS2_le : F.survivalFn (r_n k) ^ 2 ≤ F.survivalFn (r_n k) := by nlinarith
    have hexp_le1 : Real.exp (-plannedExposure F (r_n k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hβ_nn _ ⟨hr.1.le, (hint_F.symm ▸ hr).2⟩))
    have ht1 : F.θMin ^ 2 * Theta_F (r_n k) ≤ F.θMin ^ 2 * F.survivalFn (r_n k) :=
      mul_le_mul_of_nonneg_left hTh_le (sq_nonneg _)
    have ht2 : ((r_n k) ^ 2 - F.θMin ^ 2) / 2 * F.survivalFn (r_n k) ^ 2 *
        Real.exp (-plannedExposure F (r_n k)) ≤ B ^ 2 * F.survivalFn (r_n k) :=
      (mul_le_mul (mul_le_mul hpoly_le hS2_le (sq_nonneg _) (sq_nonneg _)) hexp_le1
        (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    dsimp only [W_comb]
    rw [← hS_eq]; linarith
  have hW_min : W_comb F.θMin = (F.θMin ^ 2 / 2) * peaceProb expTech F := by
    dsimp only [W_comb, Theta_F]
    have hTh0 : ∫ t in Ioo F.θMin B, g0 t = peaceProb expTech F / 2 := by
      rw [hp_F, hint_F]; ring
    rw [hTh0]; ring
  have hftc_k : ∀ k : ℕ, ∫ x in Ioo F.θMin (r_n k), g_shift x = W_comb F.θMin - W_comb (r_n k) := by
    intro k
    have hr := (hr_n_props k).1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hW_cont.mono (uIcc_of_le hr.1.le ▸ fun z hz ↦ ⟨hz.1, hz.2.trans_lt hr.2⟩))
      (fun x hx ↦ by
        rw [min_eq_left hr.1.le, max_eq_right hr.1.le] at hx
        exact (hW_deriv x ⟨hx.1, hx.2.trans hr.2⟩).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr
        ((hint_F ▸ hg_int).neg.mono_set (Ioo_subset_Ioo_right hr.2.le)))
    simp only [Pi.neg_apply] at hftc
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  have hdct_lim : Tendsto (fun k ↦ ∫ x in Ioo F.θMin (r_n k), g_shift x) atTop
      (𝓝 (∫ x in F.interiorInterval, g_shift x)) := by
    rw [hint_F]
    have hrew : ∀ k, ∫ x in Ioo F.θMin (r_n k), g_shift x =
        ∫ x in Ioo F.θMin B, (Ioo F.θMin (r_n k)).indicator g_shift x := fun k ↦ by
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right (hr_n_props k).1.2.le)]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g_shift x‖)
      (fun _ ↦ (hint_F ▸ hg_int).aestronglyMeasurable.indicator measurableSet_Ioo)
      (hint_F ▸ hg_int).norm
      (fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_int : x ∈ F.interiorInterval := hint_F.symm ▸ hx
    have hp : 0 < 1 - F.cdfFn x := sub_pos.mpr (F.cdfFn_lt_one hx_int.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv_lim.eventually (gt_mem_nhds hp)] with k hk
    have hd : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hu : 1 - 1 / ((k : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [div_lt_self zero_lt_one hd],
        by linarith [div_pos zero_lt_one (zero_lt_one.trans hd)]⟩
    have hlt : x < r_n k := by
      have hq := F.strictMonoOn_quantileFn (a := F.cdfFn x) (b := 1 - 1 / ((k : ℝ) + 2))
        ⟨ProbabilityTheory.cdf_nonneg F.μ x, F.cdfFn_lt_one hx_int.2⟩ ⟨hu.1.le, hu.2⟩ (by linarith)
      rwa [F.quantileFn_cdfFn ⟨hx_int.1.le, hx_int.2.le⟩] at hq
    exact (indicator_of_mem (show x ∈ Ioo F.θMin (r_n k) from ⟨hx.1, hlt⟩) g_shift).symm
  have hlim2 : Tendsto (fun k ↦ ∫ x in Ioo F.θMin (r_n k), g_shift x) atTop
      (𝓝 ((F.θMin ^ 2 / 2) * peaceProb expTech F)) := by
    have h := (tendsto_const_nhds (x := W_comb F.θMin)).sub hW_top_lim
    rw [sub_zero] at h
    rw [← hW_min]
    exact h.congr fun k ↦ (hftc_k k).symm
  exact ⟨hg_int, tendsto_nhds_unique hdct_lim hlim2⟩

/-- **Aligned-shift expansion (eq. `(OB.6)` / `\eqref{aligned-shift}`)** (`online.tex`,
Online Appendix OB): for bounded support `F.θMax < ⊤` and sequences `η_n ↓ 0`, `a_n → 0`,
there exists a symmetric shift sequence `h_n → 0` such that
`(q[F_{η_n}, F; κ_{η_n} + a_n] - q[F, F; h_n]) / η_n → A > 0`. -/
private theorem aligned_shift_expansion (F : RegularValueDist) (δ : ℝ → ℝ)
    (hMax : F.θMax < ⊤) {K ηBar : ℝ} {F_can : ℝ → RegularValueDist}
    (hδ_cont : ContinuousOn δ F.interiorInterval)
    (hK : 0 ≤ K) (hηBar_pos : 0 < ηBar) (hηBar_leK : ηBar ≤ 1 / (4 * (K + 1)))
    (hδ_bdd : ∀ x ∈ F.interiorInterval, |δ x| ≤ K * F.f x)
    (hD_min : directionCdfShift F δ F.θMin = 0)
    (hD_cont : ContinuousOn (directionCdfShift F δ) F.supportInterval)
    (hD_deriv : ∀ x ∈ F.interiorInterval, HasDerivAt (directionCdfShift F δ) (δ x) x)
    (hD_bounds : ∀ x ∈ F.supportInterval,
      |directionCdfShift F δ x| ≤ K * F.cdfFn x ∧
        |directionCdfShift F δ x| ≤ K * F.survivalFn x)
    (hD_atom_int : 0 < F.θMin →
      IntegrableOn (fun x ↦ directionCdfShift F δ x / (x ^ 2 * F.survivalFn x))
        F.interiorInterval volume)
    (hF_can : ∀ η ∈ Ioo (-ηBar) ηBar,
      (F_can η).μ = perturbedDensityMeasure F δ η ∧
        (F_can η).θMin = F.θMin ∧ (F_can η).θMax = F.θMax ∧
        (F_can η).f = (fun x ↦ F.f x + η * δ x) ∧
        HasComparableUpperTails (F_can η) F ∧
        ∀ x ∈ F.supportInterval,
          (F_can η).cdfFn x = F.cdfFn x + η * directionCdfShift F δ x ∧
            (F_can η).survivalFn x = F.survivalFn x - η * directionCdfShift F δ x)
    {η_seq a_seq : ℕ → ℝ}
    (hη_mem : ∀ n, η_seq n ∈ Ioo (0 : ℝ) ηBar)
    (hη_lim : Tendsto η_seq atTop (𝓝 0))
    (ha_lim : Tendsto a_seq atTop (𝓝 0)) :
    ∃ h_seq : ℕ → ℝ,
      Tendsto h_seq atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        (shiftedPeaceProb expTech (F_can (η_seq n)) F
            (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n) -
          shiftedPeaceProb expTech F F (h_seq n)) / η_seq n)
        atTop (𝓝 (∫ x in F.interiorInterval,
          directionCdfShift F δ x *
            (∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
              F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)) / F.survivalFn x)) := by
  let B := F.θMax.toReal
  let D := directionCdfShift F δ
  let d : ℝ → ℝ := fun x ↦ D x / F.survivalFn x
  let H_D : ℝ → ℝ := fun x ↦
    ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax}, d t / t ^ 2
  let B_D : ℝ → ℝ := fun x ↦ ∫ t in F.θMin..x, t * H_D t
  let J_dot : ℝ → ℝ := fun x ↦ d x / x - H_D x
  let Theta_F : ℝ → ℝ := fun x ↦
    ∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
      F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)
  obtain ⟨j_seq, j_star, C_j, hCj_nn, hx₀_lim, hj_quot, hCj_bdd, hh_lim, halign, hj_pos⟩ :=
    cutoff_alignment_seq F δ hMax hK hηBar_pos hηBar_leK hδ_bdd hD_cont hD_bounds hF_can
      hη_mem hη_lim ha_lim
  let h_seq : ℕ → ℝ := fun n ↦ a_seq n + j_seq n
  have hx₀'_lim : Tendsto
      (fun n ↦ F.quantileFn (shiftedLowestRank₁ F.quantileFn F.quantileFn (h_seq n)))
      atTop (𝓝 F.θMin) :=
    hx₀_lim.congr fun n ↦ (halign n).symm
  obtain ⟨_, hgA_int, hstageA⟩ := aligned_stageA_limit F δ hMax hδ_cont hK hηBar_pos hηBar_leK
    hδ_bdd hD_min hD_cont hD_deriv hD_bounds hF_can hη_mem hη_lim hh_lim hx₀'_lim
  obtain ⟨hgB_int, hstageB⟩ := aligned_stageB_limit F δ hMax hK hηBar_pos hηBar_leK hδ_bdd
    hD_min hD_cont hD_bounds hF_can hCj_nn hη_mem hη_lim ha_lim hj_quot hCj_bdd hx₀_lim halign
  obtain ⟨hg_shift_int, hg_shift_val⟩ := shift_kernel_ibp F hMax
  have hibp_L0 := interior_firstVariation_ibp F δ hδ_cont hK hδ_bdd hD_min hD_cont hD_deriv
    hD_bounds hD_atom_int
  let g_stageA : ℝ → ℝ := fun x ↦
    Real.exp (-plannedExposure F x) *
      (x * F.survivalFn x * δ x -
        x * F.survivalFn x * F.f x * (x * d x - ∫ t in F.θMin..x, d t))
  let g_stageB : ℝ → ℝ := fun x ↦
    Real.exp (-plannedExposure F x) *
      (x * F.survivalFn x * (F.survivalFn x - x * F.f x) * (J_dot x - j_star) -
        x * F.survivalFn x * F.f x *
          ((∫ t in F.θMin..x, d t) - B_D x - j_star * ∫ t in F.θMin..x, t))
  let g_L0 : ℝ → ℝ := fun x ↦
    Real.exp (-plannedExposure F x) *
      (x * F.survivalFn x * δ x +
        x * F.survivalFn x * (F.survivalFn x - x * F.f x) * J_dot x -
        x * F.survivalFn x * F.f x * (x * d x - B_D x))
  let g_shift : ℝ → ℝ := fun x ↦
    Real.exp (-plannedExposure F x) *
      (-x * F.survivalFn x * (F.survivalFn x - x * F.f x) +
        x * F.survivalFn x * F.f x * ∫ t in F.θMin..x, t)
  have hsum_pt : ∀ x, g_stageA x + g_stageB x = g_L0 x + j_star * g_shift x := fun x ↦ by
    dsimp only [g_stageA, g_stageB, g_L0, g_shift]; ring
  have hgL0_int : IntegrableOn g_L0 F.interiorInterval volume :=
    IntegrableOn.congr_fun ((hgA_int.add hgB_int).sub (hg_shift_int.const_mul j_star))
      (fun x _ ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; linarith [hsum_pt x])
      F.isOpen_interiorInterval.measurableSet
  have hsum_int : (∫ x in F.interiorInterval, g_stageA x) +
      (∫ x in F.interiorInterval, g_stageB x) =
      -(∫ x in F.interiorInterval, D x * Theta_F x / F.survivalFn x) := by
    have h1 : (∫ x in F.interiorInterval, g_stageA x) +
        (∫ x in F.interiorInterval, g_stageB x) =
        (∫ x in F.interiorInterval, g_L0 x) +
          j_star * ∫ x in F.interiorInterval, g_shift x := by
      rw [← integral_add hgA_int hgB_int,
        setIntegral_congr_fun F.isOpen_interiorInterval.measurableSet fun x _ ↦ hsum_pt x,
        integral_add hgL0_int (hg_shift_int.const_mul j_star), integral_const_mul]
    rw [h1, hibp_L0, hg_shift_val]
    by_cases hθ : 0 < F.θMin
    · rw [if_pos hθ, if_pos hθ, hj_pos hθ]; ring
    · have hθ0 : F.θMin = 0 := le_antisymm (not_lt.mp hθ) F.θMin_nonneg
      rw [if_neg hθ, hθ0]; ring
  have hadd := hstageB.add hstageA
  have hsum_lim : Tendsto (fun n ↦
      ((1 - shiftedPeaceProb expTech (F_can (η_seq n)) F
          (matchingShift (F_can (η_seq n)).quantileFn F.quantileFn + a_seq n)) -
        (1 - shiftedPeaceProb expTech F F (h_seq n))) / η_seq n)
      atTop (𝓝 (-(∫ x in F.interiorInterval, D x * Theta_F x / F.survivalFn x))) := by
    rw [← hsum_int, add_comm]
    refine hadd.congr fun n ↦ ?_
    dsimp only [h_seq]
    simp_rw [halign n]
    ring
  refine ⟨h_seq, hh_lim, ?_⟩
  have hneg := hsum_lim.neg
  rw [neg_neg] at hneg
  exact hneg.congr fun n ↦ by ring

/-- **Theorem 3(i) (full unequal wild-type probability form)** (`\ref{onesided}`, Local
improvements near symmetry; `main.tex`, Section 2.3; `online.tex`, Online Appendix OB):
matches the first conjunct of `thmLocalOnesidedAndReversalSpec` in
`Escalation/PaperInterface.lean`. -/
theorem thmLocalOnesidedPartOne_twoRate :
    ∀ (F : RegularValueDist) (δ : ℝ → ℝ),
      IsLocalOnesidedDirection F δ →
        (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
          let μ_η := perturbedDensityMeasure F δ η
          IsProbabilityMeasure μ_η ∧
            IsMeanPreservingSpread F.μ μ_η ∧
            μ_η ≠ F.μ) →
        ∃ ηBar > 0, ∃ ρ > 0, ∀ η ∈ Ioo (0 : ℝ) ηBar,
          (∃ F_η : RegularValueDist,
            F_η.μ = perturbedDensityMeasure F δ η ∧
              F_η.θMin = F.θMin ∧ F_η.θMax = F.θMax ∧
              EqOn F_η.f (fun x ↦ F.f x + η * δ x) F.interiorInterval) ∧
            ∀ (F_η : RegularValueDist) (G : EscalationTech),
              F_η.μ = perturbedDensityMeasure F δ η →
              HasComparableUpperTails F_η F ∧
                IsAsymWildTypeSelectedProfile G F_η F
                  (asymSelectedPhysicalStrategy₁ G F_η F)
                  (asymSelectedPhysicalStrategy₂ G F_η F) ∧
                (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                  (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F_η F c (s₁ c) (s₂ c)) →
                  Tendsto (fun c ↦ perturbedStrategyPeaceProb G F_η.μ F.μ c (s₁ c) (s₂ c))
                    (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F_η F))) ∧
                ∀ r : ℝ, 0 < r →
                  ∃ q_r : ℝ,
                    HasTwoRatePeaceLimit G F_η F r q_r ∧
                      (r = 1 → q_r = asymPeaceProb G F_η F) ∧
                      (|r - 1| < ρ → peaceProb G F < q_r) ∧
                      (F.θMax = ⊤ → peaceProb G F < q_r) := by
  intro F δ hδ hmps_ne
  have hmps_nt : ∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
      let μ_η := perturbedDensityMeasure F δ η
      IsProbabilityMeasure μ_η ∧
        IsMeanPreservingSpread F.μ μ_η ∧
        IsNontrivialComparison F.μ μ_η := by
    obtain ⟨η₁, hη₁, h⟩ := hmps_ne
    refine ⟨η₁, hη₁, fun η hη ↦ ?_⟩
    obtain ⟨hprob, hmps, hne⟩ := h η hη
    exact ⟨hprob, hmps, isNontrivialComparison_perturbed F δ η hne⟩
  obtain ⟨ηBar₁, hηBar₁_pos, hpart1⟩ := thmLocalOnesidedPartOne F δ hδ hmps_nt
  by_cases htop : F.θMax = ⊤
  · -- Branch 1: Unbounded support `F.θMax = ⊤` (shift `a = 0` for every `r > 0`)
    refine ⟨ηBar₁, hηBar₁_pos, 1, zero_lt_one, fun η hη ↦ ?_⟩
    obtain ⟨hex, hall⟩ := hpart1 η hη
    refine ⟨hex, fun F_η G hμ ↦ ?_⟩
    obtain ⟨htail, hsel, hconv, hlt⟩ := hall F_η G hμ
    refine ⟨htail, hsel, hconv, fun r hr ↦ ?_⟩
    have htop_η : F_η.θMax = ⊤ := htail.1.trans htop
    obtain ⟨_, hlim, _⟩ := hasTwoRatePeaceLimit_of_comparableUpperTails G F_η F htail hr
    obtain ⟨_, _, heq1⟩ := hasTwoRatePeaceLimit_of_comparableUpperTails G F_η F htail zero_lt_one
    have hq_eq : shiftedPeaceProb G F_η F
        (matchingShift F_η.quantileFn F.quantileFn +
          if F_η.θMax = ⊤ then 0 else Real.log r / F_η.θMax.toReal) =
        asymPeaceProb G F_η F := by
      have h1 := heq1 rfl
      simp only [htop_η, ↓reduceIte, add_zero] at h1 ⊢
      exact h1
    rw [hq_eq] at hlim
    exact ⟨asymPeaceProb G F_η F, hlim, fun _ ↦ rfl, fun _ ↦ hlt, fun _ ↦ hlt⟩
  · -- Branch 2: Bounded support `F.θMax < ⊤`
    have hMax : F.θMax < ⊤ := lt_top_iff_ne_top.mpr htop
    let B := F.θMax.toReal
    have hB : 0 < B := toReal_θMax_pos F hMax
    obtain ⟨hD_atom_int, K, ηBar₀, F_can, hK, hηBar₀_pos, hηBar₀_leK, hδ_bdd, _, _, _, _,
      hD_min, hD_cont, hD_deriv, hD_bounds, hM_nn, hM_cont, _, hM_pos, hF_can, _, _⟩ :=
      localDirection_props F δ hδ hmps_nt
    obtain ⟨hδ_cont, _, _, _⟩ := hδ
    obtain ⟨d₂, hd₂_pos, _, hd₂_eq, _⟩ := symmetric_twoSided_deriv_pos F δ hδ_cont hK
      hηBar₀_pos hηBar₀_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hM_nn hM_cont hM_pos hF_can
    let A : ℝ := ∫ x in F.interiorInterval,
      directionCdfShift F δ x *
        (∫ t in {t : ℝ | x < t ∧ ENNReal.ofReal t < F.θMax},
          F.survivalFn t * F.f t * Real.exp (-plannedExposure F t)) / F.survivalFn x
    have hA_pos : 0 < A := by dsimp [A]; linarith [hd₂_pos, hd₂_eq]
    obtain ⟨_, _, hsym_q0, ⟨δ_sym, hδ_sym_pos, hsym_lt⟩, _⟩ := propSymmetricMinimum F hMax
    have hsym_le : ∀ h : ℝ, |h| < δ_sym → peaceProb expTech F ≤ shiftedPeaceProb expTech F F h := by
      intro h hh
      by_cases h0 : h = 0
      · rw [h0, hsym_q0 expTech]
      · exact (hsym_lt h h0 hh expTech).le
    let ηBar_base := min ηBar₁ ηBar₀
    have hηBar_base_pos : 0 < ηBar_base := lt_min hηBar₁_pos hηBar₀_pos
    -- Strict inequality for `(F_can η, F)` on a uniform neighborhood `(0, ηBar) × (|r - 1| < ρ)`
    have hstrict_can : ∃ ηBar ∈ Ioo (0 : ℝ) ηBar_base, ∃ ρ > 0,
        ∀ η ∈ Ioo (0 : ℝ) ηBar, ∀ r : ℝ, 0 < r → |r - 1| < ρ →
          peaceProb expTech F <
            shiftedPeaceProb expTech (F_can η) F
              (matchingShift (F_can η).quantileFn F.quantileFn + Real.log r / B) := by
      by_contra hnot
      push Not at hnot
      have hseq_ex : ∀ n : ℕ, ∃ η ∈ Ioo (0 : ℝ) (min (ηBar_base / 2) (1 / ((n : ℝ) + 2))),
          ∃ r : ℝ, 0 < r ∧ |r - 1| < 1 / ((n : ℝ) + 2) ∧
            shiftedPeaceProb expTech (F_can η) F
              (matchingShift (F_can η).quantileFn F.quantileFn + Real.log r / B) ≤
              peaceProb expTech F := by
        intro n
        have hd : (0 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hcap_mem : min (ηBar_base / 2) (1 / ((n : ℝ) + 2)) ∈ Ioo (0 : ℝ) ηBar_base :=
          ⟨lt_min (half_pos hηBar_base_pos) (div_pos zero_lt_one hd),
            (min_le_left _ _).trans_lt (half_lt_self hηBar_base_pos)⟩
        exact hnot _ hcap_mem (1 / ((n : ℝ) + 2)) (div_pos zero_lt_one hd)
      choose η_seq hη_s r_seq hr_pos hr_dist hq_le using hseq_ex
      have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
      have hη_mem : ∀ n, η_seq n ∈ Ioo (0 : ℝ) ηBar₀ := fun n ↦
        ⟨(hη_s n).1, (hη_s n).2.trans_le
          ((min_le_left _ _).trans ((half_lt_self hηBar_base_pos).le.trans (min_le_right _ _)))⟩
      have hη_lim : Tendsto η_seq atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ (hη_s n).1.le) (fun n ↦ (hη_s n).2.le.trans (min_le_right _ _))
          hinv_lim
      have hr_lim : Tendsto r_seq atTop (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ by rw [Real.norm_eq_abs]; exact (hr_dist n).le) hinv_lim
      let a_seq : ℕ → ℝ := fun n ↦ Real.log (r_seq n) / B
      have ha_lim : Tendsto a_seq atTop (𝓝 0) := by
        have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hr_lim
        rw [Real.log_one] at hlog
        simpa [a_seq, zero_div] using hlog.div_const B
      obtain ⟨h_seq, hh_lim, hexp_lim⟩ := aligned_shift_expansion F δ hMax hδ_cont hK
        hηBar₀_pos hηBar₀_leK hδ_bdd hD_min hD_cont hD_deriv hD_bounds hD_atom_int hF_can
        hη_mem hη_lim ha_lim
      have hA_le_zero : A ≤ 0 := by
        refine le_of_tendsto hexp_lim ?_
        filter_upwards [hh_lim.eventually (Metric.ball_mem_nhds 0 hδ_sym_pos)] with n hn
        rw [Real.dist_eq, sub_zero] at hn
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hq_le n, hsym_le (h_seq n) hn])
          (hη_mem n).1.le
      linarith
    obtain ⟨ηBar, hηBar_mem, ρ, hρ_pos, hstrict⟩ := hstrict_can
    refine ⟨ηBar, hηBar_mem.1, ρ, hρ_pos, fun η hη ↦ ?_⟩
    have hη_part1 : η ∈ Ioo (0 : ℝ) ηBar₁ :=
      ⟨hη.1, hη.2.trans (hηBar_mem.2.trans_le (min_le_left _ _))⟩
    have hη_can : η ∈ Ioo (-ηBar₀) ηBar₀ :=
      ⟨(neg_lt_zero.mpr hηBar₀_pos).trans hη.1,
        hη.2.trans (hηBar_mem.2.trans_le (min_le_right _ _))⟩
    obtain ⟨hex, hall⟩ := hpart1 η hη_part1
    refine ⟨hex, fun F_η G hμ ↦ ?_⟩
    obtain ⟨htail, hsel, hconv, _⟩ := hall F_η G hμ
    refine ⟨htail, hsel, hconv, fun r hr ↦ ?_⟩
    obtain ⟨hadm, hlim, hr1⟩ := hasTwoRatePeaceLimit_of_comparableUpperTails G F_η F htail hr
    have hnot_top_η : F_η.θMax ≠ ⊤ := htail.1.symm ▸ htop
    have ha_eq : (if F_η.θMax = ⊤ then 0 else Real.log r / F_η.θMax.toReal) = Real.log r / B := by
      rw [if_neg hnot_top_η, htail.1]
    refine ⟨_, hlim, hr1, fun hr_near ↦ ?_, fun htop' ↦ absurd htop' htop⟩
    -- Transfer `shiftedPeaceProb G F_η F = shiftedPeaceProb expTech (F_can η) F` and `peaceProb`
    have hμ_eq : F_η.μ = (F_can η).μ := hμ.trans (hF_can η hη_can).1.symm
    have hQ_eq : F_η.quantileFn = (F_can η).quantileFn := by
      unfold RegularValueDist.quantileFn; rw [hμ_eq]
    let k := matchingShift (F_can η).quantileFn F.quantileFn + Real.log r / B
    have hk_eq : matchingShift F_η.quantileFn F.quantileFn +
        (if F_η.θMax = ⊤ then 0 else Real.log r / F_η.θMax.toReal) = k := by
      rw [ha_eq, hQ_eq]
    have hadm_can : IsAdmissibleShift (F_can η).quantileFn F.quantileFn k := by
      change IsAdmissibleShift F_η.quantileFn F.quantileFn _ at hadm
      rwa [hk_eq, hQ_eq] at hadm
    have hq_transfer : shiftedPeaceProb G F_η F
        (matchingShift F_η.quantileFn F.quantileFn +
          if F_η.θMax = ⊤ then 0 else Real.log r / F_η.θMax.toReal) =
        shiftedPeaceProb expTech (F_can η) F k := by
      have h1 := (lemmaDisasterFormula F_η F _ hadm G expTech).2.1
      have h2 := (lemmaDisasterFormula (F_can η) F k hadm_can expTech expTech).2.1
      rw [hk_eq, hQ_eq] at h1
      rw [hk_eq]
      linarith
    have hp_transfer : peaceProb G F = peaceProb expTech F := by
      have hadm0 := isAdmissibleShift_self_of_θMax_lt_top F hMax 0
      have h1 := (lemmaDisasterFormula F F 0 hadm0 G expTech).2.2.1
      have h2 := ((lemmaDisasterFormula F F 0 hadm0 G G).2.2.2.2 (fun _ _ ↦ rfl) rfl).1
      have h3 := ((lemmaDisasterFormula F F 0 hadm0 expTech expTech).2.2.2.2
        (fun _ _ ↦ rfl) rfl).1
      linarith
    rw [hq_transfer, hp_transfer]
    exact hstrict η hη r hr hr_near

end

end Escalation
