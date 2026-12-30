/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Proofs.AsymLimitMatching
import Escalation.Proofs.AsymPeaceFormula
import Escalation.Proofs.GlobalPeace
import Escalation.Proofs.NoInformation

/-!
# Unequal Wild-Type Probabilities, Ratio Shift, and Two-Rate Global Peace

Proves the unequal wild-type probability extensions (`main.tex`, Sections 2.2–2.3;
`online.tex`, Online Appendix OA, eqs. `\eqref{two-rate-matching}` & `\eqref{rate-shift}`):
1. **Existence, uniqueness, and rank matching (`(OA.10)`):** Every $(c_1, c_2) \in (0, 1)^2$
   admits a unique $(c_1, c_2)$-perturbed equilibrium on
   `F₁.posSupportInterval × F₂.posSupportInterval`, governed by $A_2(v) = A_1(u) + C(c_1, c_2)$;
2. **Two-rate sequential limits:** Along any $(c_{1,n}, c_{2,n}) \to (1, 1)$, finite shift limits
   $C(c_{1,n}, c_{2,n}) \to k$ converge to the admissible equilibrium $E_k$, while divergent shifts
   $C(c_{1,n}, c_{2,n}) \to \pm\infty$ yield peace tending to $1$;
3. **Ratio shift (`(OA.11)`):** When $\bar\theta_1 = \bar\theta_2 = \bar\theta$ and
   $C_c \to \kappa$, along `ratioWildTypeFilter r` ($p_1 / p_2 \to r > 0$),
   $C(c_1, c_2) \to \kappa + (\log r) / \bar\theta$ and
   `HasTwoRatePeaceLimit G F₁ F₂ r (shiftedPeaceProb G F₁ F₂ (κ + a))`;
4. **Upgraded Theorem 2 (`thmGlobalPeace_twoRate`):** Full two-rate and common-$c$
   `thmGlobalPeaceSpec`.
5. **Proposition OE.2** (`corAnyInfoBeatsNone_twoRate`): the strict harmonic-mean bound for
   all pairs of regular distributions, with no restriction on relative rates.
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ### Canonical Two-Rate Perturbed Equilibrium Objects -/

/-- Lower limit $A_{Q,c}(0^+) \in [-\infty, 0]$ in `EReal` of the two-rate matching index
$A_{Q,c}(w) = \int_{1/2}^w \frac{c\,ds}{Q(s)(1 - c s)}$. -/
def twoRateLowerMatchingLimit (Q : ℝ → ℝ) (c : ℝ) : EReal :=
  -((∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (c / (Q s * (1 - c * s)))) : EReal)

/-- Party 1's lowest escalating rank $u_0 \in [0, 1)$ in the $(c_1, c_2)$-perturbed game. -/
def twoRateLowestRank₁ (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ : ℝ) : ℝ :=
  sInf (insert (1 : ℝ)
    {u ∈ Ioo (0 : ℝ) 1 |
      twoRateLowerMatchingLimit Q₂ c₂ <
        ((twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂ : ℝ) : EReal)})

/-- Party 2's lowest escalating rank $v_0 \in [0, 1)$ in the $(c_1, c_2)$-perturbed game. -/
def twoRateLowestRank₂ (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ : ℝ) : ℝ :=
  twoRateLowestRank₁ Q₂ Q₁ c₂ c₁

/-- Explicit $(c_1, c_2)$-perturbed rank-matching bijection $v : [u_0, 1] \to [v_0, 1]$ solving
$A_2(v) = A_1(u) + C(c_1, c_2)$ (`online.tex`, eq. `\eqref{two-rate-matching}`). -/
def twoRateRankMatch (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ u : ℝ) : ℝ :=
  if u ≤ twoRateLowestRank₁ Q₁ Q₂ c₁ c₂ then twoRateLowestRank₂ Q₁ Q₂ c₁ c₂
  else if 1 ≤ u then 1
  else sInf {v ∈ Ioo (0 : ℝ) 1 |
    twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂ ≤
      twoRateMatchingIndex Q₂ c₂ v}

/-- Party 1's $(c_1, c_2)$-perturbed planned exposure in rank coordinates:
$b_1(u) = \int_{u_0}^u \frac{c_1\,Q_2(v(s))}{1 - c_1 s}\,ds$ for $u > u_0$, and $0$ for
$u \le u_0$. -/
def twoRateExposure₁ (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ u : ℝ) : ℝ :=
  if u ≤ twoRateLowestRank₁ Q₁ Q₂ c₁ c₂ then 0
  else ∫ s in twoRateLowestRank₁ Q₁ Q₂ c₁ c₂..u,
    c₁ * Q₂ (twoRateRankMatch Q₁ Q₂ c₁ c₂ s) / (1 - c₁ * s)

/-- Party 2's $(c_1, c_2)$-perturbed planned exposure in rank coordinates. -/
def twoRateExposure₂ (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ v : ℝ) : ℝ :=
  twoRateExposure₁ Q₂ Q₁ c₂ c₁ v

/-- Party 1's canonical $(c_1, c_2)$-perturbed physical strategy. -/
def twoRatePhysicalStrategy₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c₁ c₂ x : ℝ) : ℝ :=
  G.invHazardClock (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ (F₁.cdfFn x))

/-- Party 2's canonical $(c_1, c_2)$-perturbed physical strategy. -/
def twoRatePhysicalStrategy₂ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c₁ c₂ y : ℝ) : ℝ :=
  twoRatePhysicalStrategy₁ G F₂ F₁ c₂ c₁ y

/-- Party 1's canonical extended $(c_1, c_2)$-perturbed strategy `ℝ → ℝ≥0∞`. -/
def twoRateExtendedStrategy₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c₁ c₂ θ : ℝ) : ℝ≥0∞ :=
  if θ < F₁.θMin then 0
  else ENNReal.ofReal (twoRatePhysicalStrategy₁ G F₁ F₂ c₁ c₂ θ)

/-- Party 2's canonical extended $(c_1, c_2)$-perturbed strategy `ℝ → ℝ≥0∞`. -/
def twoRateExtendedStrategy₂ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c₁ c₂ θ : ℝ) : ℝ≥0∞ :=
  twoRateExtendedStrategy₁ G F₂ F₁ c₂ c₁ θ

/-! ### 1. Mean-Value, Quantile, and Two-Rate Matching-Index Foundations -/

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f a = f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hfc hfd
  have hsub : f b - f a = 0 :=
    (div_eq_zero_iff.mp hz.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
  linarith

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨z, hz_mem, hz⟩ := exists_hasDerivAt_eq_slope f f' hlt hfc hfd
  have hpos : 0 < b - a := sub_pos.mpr hlt
  have h0 : 0 ≤ (f b - f a) / (b - a) := hz ▸ hnn z hz_mem
  have hmul := mul_nonneg h0 hpos.le
  rw [div_mul_cancel₀ _ hpos.ne'] at hmul
  linarith

private lemma ge_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) :
    f b ≤ f a := by
  have h := le_of_hasDerivAt_nonneg hab hfc.neg (fun x hx ↦ (hfd x hx).neg)
    (fun x hx ↦ neg_nonneg.mpr (hnp x hx))
  simp only [Pi.neg_apply] at h
  linarith

private lemma quantileFn_pos (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < F.quantileFn u :=
  F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hu).1

private lemma quantileFn_nonneg_Ico (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 ≤ F.quantileFn u :=
  F.θMin_nonneg.trans (F.quantileFn_mem_halfOpenSupport hu).1

private lemma cdfFn_mem_Icc (F : RegularValueDist) (x : ℝ) : F.cdfFn x ∈ Icc (0 : ℝ) 1 :=
  ⟨ProbabilityTheory.cdf_nonneg F.μ x, ProbabilityTheory.cdf_le_one F.μ x⟩

private lemma cdfFn_mem_Ioc (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.posSupportInterval) :
    F.cdfFn x ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, ProbabilityTheory.cdf_le_one F.μ x⟩
  rw [← F.cdfFn_of_le_θMin le_rfl]
  exact F.strictMonoOn_cdfFn ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx.1.le, hx.2⟩ hx.1

private lemma cdfFn_mem_Ioo (F : RegularValueDist) {x : ℝ} (hx : x ∈ F.interiorInterval) :
    F.cdfFn x ∈ Ioo (0 : ℝ) 1 :=
  ⟨(cdfFn_mem_Ioc F ⟨hx.1, hx.2.le⟩).1, F.cdfFn_lt_one hx.2⟩

private lemma one_sub_mul_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ≤ 1) :
    0 < 1 - c * s := by
  nlinarith [hc.1, hc.2]

private def twoRateMatchingIntegrand (Q : ℝ → ℝ) (c s : ℝ) : ℝ :=
  c / (Q s * (1 - c * s))

private lemma twoRateMatchingIndex_eq_integral (Q : ℝ → ℝ) (c w : ℝ) :
    twoRateMatchingIndex Q c w = ∫ s in (1 / 2 : ℝ)..w, twoRateMatchingIntegrand Q c s := by
  unfold twoRateMatchingIndex perturbedMatchingIndex twoRateMatchingIntegrand
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

private lemma twoRateMatchingShift_symm (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ : ℝ) :
    twoRateMatchingShift Q₂ Q₁ c₂ c₁ = -twoRateMatchingShift Q₁ Q₂ c₁ c₂ := by
  unfold twoRateMatchingShift
  ring

private lemma twoRateMatchingIntegrand_pos (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < twoRateMatchingIntegrand F.quantileFn c s :=
  div_pos hc.1 (mul_pos (quantileFn_pos F hs) (one_sub_mul_pos hc hs.2.le))

private lemma continuousOn_twoRateMatchingIntegrand (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (twoRateMatchingIntegrand F.quantileFn c) (Ioo (0 : ℝ) 1) :=
  continuousOn_const.div
    ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
    fun _ hs ↦ (mul_pos (quantileFn_pos F hs) (one_sub_mul_pos hc hs.2.le)).ne'

private lemma integrableOn_twoRateMatchingIntegrand_Ioo (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Ioc (0 : ℝ) 1) (hw₂ : w₂ ∈ Ioc (0 : ℝ) 1)
    (hlt : w₁ < w₂) :
    IntegrableOn (twoRateMatchingIntegrand F.quantileFn c) (Ioo w₁ w₂) volume := by
  have hw₁_Ioo : w₁ ∈ Ioo (0 : ℝ) 1 := ⟨hw₁.1, hlt.trans_le hw₂.2⟩
  have hsub : Ioo w₁ w₂ ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦ ⟨hw₁.1.trans hs.1, hs.2.trans_le hw₂.2⟩
  have hmeas : AEStronglyMeasurable (twoRateMatchingIntegrand F.quantileFn c)
      (volume.restrict (Ioo w₁ w₂)) :=
    ((continuousOn_twoRateMatchingIntegrand F hc).mono hsub).aestronglyMeasurable measurableSet_Ioo
  let M := c / (F.quantileFn w₁ * (1 - c))
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioo w₁ w₂) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := hsub hs
  have hpos := twoRateMatchingIntegrand_pos F hc hs_Ioo
  rw [Real.norm_of_nonneg hpos.le]
  have hq_le : F.quantileFn w₁ ≤ F.quantileFn s :=
    F.strictMonoOn_quantileFn.monotoneOn ⟨hw₁_Ioo.1.le, hw₁_Ioo.2⟩ ⟨hs_Ioo.1.le, hs_Ioo.2⟩ hs.1.le
  have hc_le : 1 - c ≤ 1 - c * s := by nlinarith [hc.1, hs_Ioo.2]
  have hden_pos : 0 < F.quantileFn w₁ * (1 - c) :=
    mul_pos (quantileFn_pos F hw₁_Ioo) (sub_pos.mpr hc.2)
  exact div_le_div_of_nonneg_left hc.1.le hden_pos
    (mul_le_mul hq_le hc_le (sub_pos.mpr hc.2).le (quantileFn_pos F hs_Ioo).le)

private lemma intervalIntegrable_twoRateMatchingIntegrand (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (twoRateMatchingIntegrand F.quantileFn c) volume a b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
      (integrableOn_twoRateMatchingIntegrand_Ioo F hc ha hb hlt)
  · exact IntervalIntegrable.refl
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hgt.le).mpr
      (integrableOn_twoRateMatchingIntegrand_Ioo F hc hb ha hgt)).symm

private lemma continuousOn_twoRateMatchingIndex (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (twoRateMatchingIndex F.quantileFn c) (Ioc (0 : ℝ) 1) := by
  have heq : twoRateMatchingIndex F.quantileFn c =
      fun w ↦ ∫ s in (1 / 2 : ℝ)..w, twoRateMatchingIntegrand F.quantileFn c s :=
    funext (twoRateMatchingIndex_eq_integral F.quantileFn c)
  rw [heq]
  intro w hw
  let δ := min (w / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hw.1) (by norm_num)
  have hδ_lt_w : δ < w := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hw.1)
  have hδ_le_half : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
  have hδ_le_one : δ ≤ 1 := le_trans hδ_le_half (by norm_num)
  have hint := intervalIntegrable_twoRateMatchingIntegrand F hc
    ⟨hδ_pos, hδ_le_one⟩ ⟨zero_lt_one, le_rfl⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ uIcc δ 1 := by
    rw [uIcc_of_le hδ_le_one]
    exact ⟨hδ_le_half, by norm_num⟩
  have hcont_Icc : ContinuousOn
      (fun z ↦ ∫ s in (1 / 2 : ℝ)..z, twoRateMatchingIntegrand F.quantileFn c s) (Icc δ 1) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint hhalf_mem
    rwa [uIcc_of_le hδ_le_one] at hprim
  refine (hcont_Icc w ⟨hδ_lt_w.le, hw.2⟩).mono_of_mem_nhdsWithin ?_
  have hsub : Ioc (0 : ℝ) 1 ∩ Ici δ ⊆ Icc δ 1 := fun x hx ↦ ⟨hx.2, hx.1.2⟩
  exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ici_mem_nhds hδ_lt_w)) hsub

private lemma hasDerivAt_twoRateMatchingIndex (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (twoRateMatchingIndex F.quantileFn c)
      (c / (F.quantileFn w * (1 - c * w))) w := by
  have heq : twoRateMatchingIndex F.quantileFn c =
      fun z ↦ ∫ s in (1 / 2 : ℝ)..z, twoRateMatchingIntegrand F.quantileFn c s :=
    funext (twoRateMatchingIndex_eq_integral F.quantileFn c)
  rw [heq]
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hint := intervalIntegrable_twoRateMatchingIntegrand F hc hhalf ⟨hw.1, hw.2.le⟩
  have hcont_oo := continuousOn_twoRateMatchingIntegrand F hc
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo w hw)
    (hcont_oo.continuousAt (Ioo_mem_nhds hw.1 hw.2))

private lemma strictMonoOn_twoRateMatchingIndex (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (twoRateMatchingIndex F.quantileFn c) (Ioc (0 : ℝ) 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  rw [twoRateMatchingIndex_eq_integral, twoRateMatchingIndex_eq_integral]
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := intervalIntegrable_twoRateMatchingIntegrand F hc hhalf hw₁
  have h2 := intervalIntegrable_twoRateMatchingIntegrand F hc hw₁ hw₂
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hpos : 0 < ∫ s in w₁..w₂, twoRateMatchingIntegrand F.quantileFn c s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun s hs ↦ twoRateMatchingIntegrand_pos F hc
        ⟨lt_trans hw₁.1 hs.1, lt_of_lt_of_le hs.2 hw₂.2⟩)
      hlt
  linarith

private lemma twoRateMatchingIndex_half (Q : ℝ → ℝ) (c : ℝ) :
    twoRateMatchingIndex Q c (1 / 2) = 0 := by
  simp [twoRateMatchingIndex, perturbedMatchingIndex]

private lemma twoRateMatchingIndex_one_pos (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    0 < twoRateMatchingIndex F.quantileFn c 1 := by
  rw [← twoRateMatchingIndex_half F.quantileFn c]
  exact strictMonoOn_twoRateMatchingIndex F hc ⟨by norm_num, by norm_num⟩ ⟨zero_lt_one, le_rfl⟩
    (by norm_num)

private lemma twoRateLowerMatchingLimit_nonpos (Q : ℝ → ℝ) (c : ℝ) :
    twoRateLowerMatchingLimit Q c ≤ 0 := by
  unfold twoRateLowerMatchingLimit
  simpa using EReal.neg_strictAnti.antitone (EReal.coe_ennreal_nonneg _)

private lemma coe_twoRateMatchingIndex_eq_neg_lintegral (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) (1 / 2)) :
    ((twoRateMatchingIndex F.quantileFn c w : ℝ) : EReal) =
      -(((∫⁻ s in Ioo w (1 / 2),
          ENNReal.ofReal (twoRateMatchingIntegrand F.quantileFn c s)) : ℝ≥0∞) : EReal) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hw_Ioc : w ∈ Ioc (0 : ℝ) 1 := ⟨hw.1, le_trans hw.2 (by norm_num)⟩
  have hint_iv := intervalIntegrable_twoRateMatchingIntegrand F hc hw_Ioc hhalf
  have hint_oo : IntegrableOn (twoRateMatchingIntegrand F.quantileFn c) (Ioo w (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.2).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo w (1 / 2))] twoRateMatchingIntegrand F.quantileFn c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (twoRateMatchingIntegrand_pos F hc
      ⟨lt_trans hw.1 hs.1, lt_of_lt_of_le hs.2 (by norm_num)⟩).le
  have h_eq : twoRateMatchingIndex F.quantileFn c w =
      -∫ s in Ioo w (1 / 2), twoRateMatchingIntegrand F.quantileFn c s := by
    rw [twoRateMatchingIndex_eq_integral, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le hw.2, integral_Ioc_eq_integral_Ioo]
  have h_int_nn : 0 ≤ ∫ s in Ioo w (1 / 2), twoRateMatchingIntegrand F.quantileFn c s :=
    setIntegral_nonneg_of_ae_restrict hnn
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint_oo hnn
  rw [h_eq, EReal.coe_neg, ← h_ofReal, EReal.coe_ennreal_ofReal, max_eq_left h_int_nn]

private lemma twoRateLowerMatchingLimit_lt_coe (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) :
    twoRateLowerMatchingLimit F.quantileFn c <
      ((twoRateMatchingIndex F.quantileFn c w : ℝ) : EReal) := by
  let w' := min (w / 2) (1 / 4)
  have hw'_pos : 0 < w' := lt_min (half_pos hw.1) (by norm_num)
  have hw'_lt_w : w' < w := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hw.1)
  have hw'_half : w' ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
  have hmono_lint :
      (∫⁻ s in Ioo w' (1 / 2), ENNReal.ofReal (twoRateMatchingIntegrand F.quantileFn c s)) ≤
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (twoRateMatchingIntegrand F.quantileFn c s) :=
    lintegral_mono_set (Ioo_subset_Ioo_left hw'_pos.le)
  have hle : twoRateLowerMatchingLimit F.quantileFn c ≤
      ((twoRateMatchingIndex F.quantileFn c w' : ℝ) : EReal) := by
    rw [coe_twoRateMatchingIndex_eq_neg_lintegral F hc ⟨hw'_pos, hw'_half⟩]
    exact EReal.neg_strictAnti.antitone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmono_lint)
  have hlt : twoRateMatchingIndex F.quantileFn c w' < twoRateMatchingIndex F.quantileFn c w :=
    strictMonoOn_twoRateMatchingIndex F hc
      ⟨hw'_pos, le_trans hw'_half (by norm_num)⟩ hw hw'_lt_w
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hlt)

private lemma exists_twoRateMatchingIndex_lt_of_gt_limit (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {y : ℝ}
    (hy : twoRateLowerMatchingLimit F.quantileFn c < (y : EReal)) :
    ∃ v ∈ Ioo (0 : ℝ) (1 / 2), twoRateMatchingIndex F.quantileFn c v < y := by
  rcases le_or_gt 0 y with hy_nn | hy_neg
  · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hlt : twoRateMatchingIndex F.quantileFn c (1 / 4) <
        twoRateMatchingIndex F.quantileFn c (1 / 2) :=
      strictMonoOn_twoRateMatchingIndex F hc ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [twoRateMatchingIndex_half] at hlt
    linarith
  · let r := -y
    have hr_pos : 0 < r := neg_pos.mpr hy_neg
    have hy_coe : (y : EReal) = -((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr_pos.le, ← EReal.coe_neg, neg_neg]
    rw [hy_coe, twoRateLowerMatchingLimit] at hy
    have hr_lt : ENNReal.ofReal r <
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2),
          ENNReal.ofReal (twoRateMatchingIntegrand F.quantileFn c s) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.mp (EReal.neg_strictAnti.lt_iff_gt.mp hy)
    let ν := volume.withDensity
      (fun s ↦ ENNReal.ofReal (twoRateMatchingIntegrand F.quantileFn c s))
    let E : ℕ → Set ℝ := fun n ↦ Ioo (1 / ((n : ℝ) + 3)) (1 / 2)
    have hE_mono : Monotone E := by
      intro m n hmn s hs
      refine ⟨lt_of_le_of_lt ?_ hs.1, hs.2⟩
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn])
    have hE_union : (⋃ n, E n) = Ioo (0 : ℝ) (1 / 2) := by
      ext s
      simp only [mem_iUnion, mem_Ioo, E]
      refine ⟨fun ⟨_, hn⟩ ↦ ⟨lt_trans (by positivity) hn.1, hn.2⟩, fun hs ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / s)
      refine ⟨n, ?_, hs.2⟩
      have hgt : 1 / s < (n : ℝ) + 3 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr
        (by have := (div_lt_iff₀ hs.1).mp hgt; nlinarith)
    have htend : Tendsto (ν ∘ E) atTop (𝓝 (ν (Ioo (0 : ℝ) (1 / 2)))) := by
      rw [← hE_union]
      exact tendsto_measure_iUnion_atTop hE_mono
    have hν_lim : ν (Ioo (0 : ℝ) (1 / 2)) =
        ∫⁻ s in Ioo (0 : ℝ) (1 / 2),
          ENNReal.ofReal (twoRateMatchingIntegrand F.quantileFn c s) :=
      withDensity_apply _ measurableSet_Ioo
    rw [← hν_lim] at hr_lt
    obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hr_lt)).exists
    let v := 1 / ((n : ℝ) + 3)
    have hv_mem : v ∈ Ioo (0 : ℝ) (1 / 2) :=
      ⟨by positivity, by dsimp [v]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
    refine ⟨v, hv_mem, ?_⟩
    have hν_En : ν (E n) =
        ∫⁻ s in Ioo v (1 / 2), ENNReal.ofReal (twoRateMatchingIntegrand F.quantileFn c s) :=
      withDensity_apply _ measurableSet_Ioo
    have hlt_ereal : ((twoRateMatchingIndex F.quantileFn c v : ℝ) : EReal) < (y : EReal) := by
      rw [coe_twoRateMatchingIndex_eq_neg_lintegral F hc ⟨hv_mem.1, hv_mem.2.le⟩, hy_coe, ← hν_En]
      exact EReal.neg_strictAnti (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hn)
    exact EReal.coe_lt_coe_iff.mp hlt_ereal

/-! ### 2. Properties of `twoRateLowestRank₁/₂`, `twoRateRankMatch`, and Exposures -/

private def twoRateActiveSet (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ : ℝ) : Set ℝ :=
  {u ∈ Ioo (0 : ℝ) 1 |
    twoRateLowerMatchingLimit Q₂ c₂ <
      ((twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂ : ℝ) : EReal)}

private lemma twoRateLowestRank₁_mem_Ico (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂ ∈ Ico (0 : ℝ) 1 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let S := insert (1 : ℝ) (twoRateActiveSet Q₁ Q₂ c₁ c₂)
  have hbdd : BddBelow S :=
    ⟨0, fun u hu ↦ by rcases hu with rfl | huA; exacts [zero_le_one, huA.1.1.le]⟩
  have h0_le : 0 ≤ twoRateLowestRank₁ Q₁ Q₂ c₁ c₂ :=
    le_csInf (insert_nonempty _ _) fun u hu ↦ by
      rcases hu with rfl | huA
      · exact zero_le_one
      · exact huA.1.1.le
  have h1_pos : 0 < twoRateMatchingIndex Q₂ c₂ 1 := twoRateMatchingIndex_one_pos F₂ hc₂
  have hcont1 : ContinuousWithinAt
      (fun w ↦ twoRateMatchingIndex Q₁ c₁ w + twoRateMatchingShift Q₁ Q₂ c₁ c₂)
      (Ioc (0 : ℝ) 1) 1 :=
    (continuousOn_twoRateMatchingIndex F₁ hc₁ 1 ⟨zero_lt_one, le_rfl⟩).add
      continuousWithinAt_const
  have hval1 : twoRateMatchingIndex Q₁ c₁ 1 + twoRateMatchingShift Q₁ Q₂ c₁ c₂ =
      twoRateMatchingIndex Q₂ c₂ 1 := by
    unfold twoRateMatchingShift; ring
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont1
    (twoRateMatchingIndex Q₂ c₂ 1 / 2) (half_pos h1_pos)
  let u_hi := max (1 / 2) (1 - δ / 2)
  have hu_hi_mem : u_hi ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hu_hi_dist : dist u_hi 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_hi_mem.2)]
    have : 1 - δ / 2 ≤ u_hi := le_max_right _ _
    linarith
  have hclose := hδ ⟨hu_hi_mem.1, hu_hi_mem.2.le⟩ hu_hi_dist
  rw [Real.dist_eq, hval1] at hclose
  have hu_hi_pos : 0 < twoRateMatchingIndex Q₁ c₁ u_hi + twoRateMatchingShift Q₁ Q₂ c₁ c₂ := by
    linarith [abs_lt.mp hclose]
  have hu_hi_A : u_hi ∈ twoRateActiveSet Q₁ Q₂ c₁ c₂ :=
    ⟨hu_hi_mem, lt_of_le_of_lt (twoRateLowerMatchingLimit_nonpos Q₂ c₂)
      (EReal.coe_pos.mpr hu_hi_pos)⟩
  exact ⟨h0_le, lt_of_le_of_lt (csInf_le hbdd (Or.inr hu_hi_A)) hu_hi_mem.2⟩

private lemma twoRateLowerMatchingLimit_lt_iff_mem_Ioo (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    twoRateLowerMatchingLimit F₂.quantileFn c₂ <
      ((twoRateMatchingIndex F₁.quantileFn c₁ u +
          twoRateMatchingShift F₁.quantileFn F₂.quantileFn c₁ c₂ : ℝ) : EReal) ↔
      u ∈ Ioo (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let S := insert (1 : ℝ) (twoRateActiveSet Q₁ Q₂ c₁ c₂)
  have hbdd : BddBelow S :=
    ⟨0, fun x hx ↦ by rcases hx with rfl | hxA; exacts [zero_le_one, hxA.1.1.le]⟩
  refine ⟨fun hlt ↦ ⟨?_, hu.2⟩, fun ⟨hu₀_lt, _⟩ ↦ ?_⟩
  · obtain ⟨y, hy_lo, hy_hi⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hy_real : y < twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂ :=
      EReal.coe_lt_coe_iff.mp hy_hi
    have hcont : ContinuousAt
        (fun w ↦ twoRateMatchingIndex Q₁ c₁ w + twoRateMatchingShift Q₁ Q₂ c₁ c₂) u :=
      ((continuousOn_twoRateMatchingIndex F₁ hc₁).continuousAt
        (Ioc_mem_nhds hu.1 hu.2)).add continuousAt_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont
      ((twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂ - y) / 2) (by linarith)
    let u' := max (u / 2) (u - δ / 2)
    have hu'_Ioo : u' ∈ Ioo (0 : ℝ) u :=
      ⟨lt_of_lt_of_le (half_pos hu.1) (le_max_left _ _),
        max_lt (half_lt_self hu.1) (by linarith)⟩
    have hu'_dist : dist u' u < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu'_Ioo.2)]
      have : u - δ / 2 ≤ u' := le_max_right _ _
      linarith
    have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hδ hu'_dist)
    have hy_lt_u' : y < twoRateMatchingIndex Q₁ c₁ u' + twoRateMatchingShift Q₁ Q₂ c₁ c₂ := by
      linarith
    have hu'_A : u' ∈ twoRateActiveSet Q₁ Q₂ c₁ c₂ :=
      ⟨⟨hu'_Ioo.1, lt_trans hu'_Ioo.2 hu.2⟩, lt_trans hy_lo (EReal.coe_lt_coe_iff.mpr hy_lt_u')⟩
    exact lt_of_le_of_lt (csInf_le hbdd (Or.inr hu'_A)) hu'_Ioo.2
  · obtain ⟨x, hxS, hx_lt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hu₀_lt
    rcases hxS with rfl | hxA
    · linarith [hu.2]
    · have hmono : twoRateMatchingIndex Q₁ c₁ x < twoRateMatchingIndex Q₁ c₁ u :=
        strictMonoOn_twoRateMatchingIndex F₁ hc₁ ⟨hxA.1.1, hxA.1.2.le⟩ ⟨hu.1, hu.2.le⟩ hx_lt
      exact lt_trans hxA.2 (EReal.coe_lt_coe_iff.mpr (by linarith))

private lemma twoRateLowestRank_mul_eq_zero (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂ *
      twoRateLowestRank₂ F₁.quantileFn F₂.quantileFn c₁ c₂ = 0 := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
  let v₀ := twoRateLowestRank₂ Q₁ Q₂ c₁ c₂
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hv₀ := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  rcases hu₀.1.eq_or_lt with hu0 | hu_pos
  · rw [← hu0, zero_mul]
  · suffices hv0 : twoRateLowestRank₂ F₁.quantileFn F₂.quantileFn c₁ c₂ = 0 by rw [hv0, mul_zero]
    have hu₀_Ioo : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, hu₀.2⟩
    have hle_lim :
        ((twoRateMatchingIndex Q₁ c₁ u₀ + twoRateMatchingShift Q₁ Q₂ c₁ c₂ : ℝ) : EReal) ≤
          twoRateLowerMatchingLimit Q₂ c₂ := by
      refine not_lt.mp ?_
      rw [twoRateLowerMatchingLimit_lt_iff_mem_Ioo F₁ F₂ hc₁ hu₀_Ioo]
      exact fun h ↦ lt_irrefl u₀ h.1
    by_contra hv_ne
    have hv_pos : 0 < v₀ := lt_of_le_of_ne hv₀.1 (Ne.symm hv_ne)
    have hv₀_Ioo : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨hv_pos, hv₀.2⟩
    have hlt_v₀ : twoRateLowerMatchingLimit Q₂ c₂ <
        ((twoRateMatchingIndex Q₂ c₂ v₀ : ℝ) : EReal) :=
      twoRateLowerMatchingLimit_lt_coe F₂ hc₂ ⟨hv_pos, hv₀.2.le⟩
    have hineq_real : twoRateMatchingIndex Q₁ c₁ u₀ + twoRateMatchingShift Q₁ Q₂ c₁ c₂ <
        twoRateMatchingIndex Q₂ c₂ v₀ :=
      EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle_lim hlt_v₀)
    have hlt_Q₁ : twoRateLowerMatchingLimit Q₁ c₁ <
        ((twoRateMatchingIndex Q₂ c₂ v₀ + twoRateMatchingShift Q₂ Q₁ c₂ c₁ : ℝ) : EReal) := by
      refine lt_trans (twoRateLowerMatchingLimit_lt_coe F₁ hc₁ ⟨hu_pos, hu₀.2.le⟩) ?_
      rw [EReal.coe_lt_coe_iff, twoRateMatchingShift_symm]
      linarith
    have hv_in := (twoRateLowerMatchingLimit_lt_iff_mem_Ioo F₂ F₁ hc₂ hv₀_Ioo).mp hlt_Q₁
    exact lt_irrefl v₀ hv_in.1

private lemma twoRateRankMatch_mem_and_index_eq (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let v := twoRateRankMatch Q₁ Q₂ c₁ c₂ u
    v ∈ Ioo (twoRateLowestRank₂ Q₁ Q₂ c₁ c₂) 1 ∧
      twoRateMatchingIndex Q₂ c₂ v =
        twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂ := by
  intro Q₁ Q₂ v
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
  let y := twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂
  have hy_gt : twoRateLowerMatchingLimit Q₂ c₂ < (y : EReal) :=
    (twoRateLowerMatchingLimit_lt_iff_mem_Ioo F₁ F₂ hc₁ hu_Ioo).mpr hu
  have hy_lt1 : y < twoRateMatchingIndex Q₂ c₂ 1 := by
    have hlt : twoRateMatchingIndex Q₁ c₁ u < twoRateMatchingIndex Q₁ c₁ 1 :=
      strictMonoOn_twoRateMatchingIndex F₁ hc₁ ⟨hu_Ioo.1, hu.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hu.2
    dsimp [y, twoRateMatchingShift]
    linarith
  obtain ⟨v_lo, hv_lo_mem, hv_lo_lt⟩ := exists_twoRateMatchingIndex_lt_of_gt_limit F₂ hc₂ hy_gt
  have hv_lo_le1 : v_lo ≤ 1 := le_trans hv_lo_mem.2.le (by norm_num)
  have hcont_Icc : ContinuousOn (twoRateMatchingIndex Q₂ c₂) (Icc v_lo 1) :=
    (continuousOn_twoRateMatchingIndex F₂ hc₂).mono
      (fun s hs ↦ ⟨lt_of_lt_of_le hv_lo_mem.1 hs.1, hs.2⟩)
  obtain ⟨v_star, hv_star_Icc, hv_star_eq⟩ :=
    intermediate_value_Icc hv_lo_le1 hcont_Icc ⟨hv_lo_lt.le, hy_lt1.le⟩
  have hv_star_gt : v_lo < v_star := by
    refine lt_of_le_of_ne hv_star_Icc.1 fun h_eq ↦ ?_
    rw [← h_eq] at hv_star_eq
    exact hv_lo_lt.ne hv_star_eq
  have hv_star_lt1 : v_star < 1 := by
    refine lt_of_le_of_ne hv_star_Icc.2 fun h_eq ↦ ?_
    rw [h_eq] at hv_star_eq
    exact hy_lt1.ne hv_star_eq.symm
  have hv_star_Ioo : v_star ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hv_lo_mem.1 hv_star_gt, hv_star_lt1⟩
  have hset : {w ∈ Ioo (0 : ℝ) 1 | y ≤ twoRateMatchingIndex Q₂ c₂ w} = Ico v_star 1 := by
    ext w
    simp only [mem_Ioo, mem_Ico]
    refine ⟨fun ⟨hw, hyw⟩ ↦ ⟨?_, hw.2⟩,
      fun ⟨hvw, hw1⟩ ↦ ⟨⟨lt_of_lt_of_le hv_star_Ioo.1 hvw, hw1⟩, ?_⟩⟩
    · by_contra! hlt
      have hmono := strictMonoOn_twoRateMatchingIndex F₂ hc₂ ⟨hw.1, hw.2.le⟩
        ⟨hv_star_Ioo.1, hv_star_Ioo.2.le⟩ hlt
      linarith [hv_star_eq]
    · rw [← hv_star_eq]
      exact (strictMonoOn_twoRateMatchingIndex F₂ hc₂).monotoneOn
        ⟨hv_star_Ioo.1, hv_star_Ioo.2.le⟩ ⟨lt_of_lt_of_le hv_star_Ioo.1 hvw, hw1.le⟩ hvw
  have hv_eq : v = v_star := by
    dsimp [v, twoRateRankMatch]
    rw [if_neg (not_le.mpr hu.1), if_neg (not_le.mpr hu.2), hset, csInf_Ico hv_star_lt1]
  rw [hv_eq]
  refine ⟨?_, hv_star_eq⟩
  refine (twoRateLowerMatchingLimit_lt_iff_mem_Ioo F₂ F₁ hc₂ hv_star_Ioo).mp ?_
  have heq_u : twoRateMatchingIndex Q₂ c₂ v_star + twoRateMatchingShift Q₂ Q₁ c₂ c₁ =
      twoRateMatchingIndex Q₁ c₁ u := by
    rw [hv_star_eq, twoRateMatchingShift_symm]; dsimp [y]; ring
  rw [heq_u]
  exact twoRateLowerMatchingLimit_lt_coe F₁ hc₁ ⟨hu_Ioo.1, hu.2.le⟩

private lemma twoRateRankMatch_u₀ (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ : ℝ) :
    twoRateRankMatch Q₁ Q₂ c₁ c₂ (twoRateLowestRank₁ Q₁ Q₂ c₁ c₂) =
      twoRateLowestRank₂ Q₁ Q₂ c₁ c₂ := by
  simp [twoRateRankMatch]

private lemma twoRateRankMatch_one (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ 1 = 1 := by
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  unfold twoRateRankMatch
  rw [if_neg (not_le.mpr hu₀.2), if_pos le_rfl]

private lemma mapsTo_twoRateRankMatch (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    MapsTo (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂)
      (Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1)
      (Icc (twoRateLowestRank₂ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) := by
  intro u hu
  have hv₀ := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  rcases hu.1.eq_or_lt with rfl | hu_gt
  · rw [twoRateRankMatch_u₀]; exact ⟨le_rfl, hv₀.2.le⟩
  · rcases hu.2.eq_or_lt with rfl | hu_lt
    · rw [twoRateRankMatch_one F₁ F₂ hc₁ hc₂]; exact ⟨hv₀.2.le, le_rfl⟩
    · have hm := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ ⟨hu_gt, hu_lt⟩).1
      exact ⟨hm.1.le, hm.2.le⟩

private lemma twoRateMatchingIndex_twoRateRankMatch (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) :
    twoRateMatchingIndex F₂.quantileFn c₂ (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ u) =
      twoRateMatchingIndex F₁.quantileFn c₁ u +
        twoRateMatchingShift F₁.quantileFn F₂.quantileFn c₁ c₂ := by
  rcases hu.2.eq_or_lt with rfl | hu_lt
  · rw [twoRateRankMatch_one F₁ F₂ hc₁ hc₂]; unfold twoRateMatchingShift; ring
  · exact (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ ⟨hu.1, hu_lt⟩).2

private lemma leftInvOn_twoRateRankMatch (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    LeftInvOn (twoRateRankMatch F₂.quantileFn F₁.quantileFn c₂ c₁)
      (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂)
      (Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) := by
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hu_gt
  · rw [twoRateRankMatch_u₀]; exact twoRateRankMatch_u₀ F₂.quantileFn F₁.quantileFn c₂ c₁
  · rcases hu.2.eq_or_lt with rfl | hu_lt
    · rw [twoRateRankMatch_one F₁ F₂ hc₁ hc₂, twoRateRankMatch_one F₂ F₁ hc₂ hc₁]
    · obtain ⟨hv_mem, hv_eq⟩ := twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ ⟨hu_gt, hu_lt⟩
      obtain ⟨hu'_mem, hu'_eq⟩ := twoRateRankMatch_mem_and_index_eq F₂ F₁ hc₂ hc₁ hv_mem
      have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
      rw [hv_eq, twoRateMatchingShift_symm] at hu'_eq
      have h_idx_eq : twoRateMatchingIndex F₁.quantileFn c₁
          (twoRateRankMatch F₂.quantileFn F₁.quantileFn c₂ c₁
            (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ u)) =
          twoRateMatchingIndex F₁.quantileFn c₁ u := by linarith
      exact (strictMonoOn_twoRateMatchingIndex F₁ hc₁).injOn
        ⟨lt_of_le_of_lt hu₀.1 hu'_mem.1, hu'_mem.2.le⟩
        ⟨lt_of_le_of_lt hu₀.1 hu_gt, hu_lt.le⟩ h_idx_eq

private lemma strictMonoOn_twoRateRankMatch (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂)
      (Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hv₀ := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  rcases hu₁.1.eq_or_lt with rfl | hu₁_gt
  · rw [twoRateRankMatch_u₀]
    rcases hu₂.2.eq_or_lt with rfl | hu₂_lt
    · rw [twoRateRankMatch_one F₁ F₂ hc₁ hc₂]; exact hv₀.2
    · exact (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ ⟨hlt, hu₂_lt⟩).1.1
  · have hu₂_gt : twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂ < u₂ := lt_trans hu₁_gt hlt
    have hv₁_Ioc : twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ u₁ ∈ Ioc (0 : ℝ) 1 := by
      rcases hu₁.2.eq_or_lt with rfl | hu₁_lt
      · linarith [hu₂.2]
      · have hm := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ ⟨hu₁_gt, hu₁_lt⟩).1
        exact ⟨lt_of_le_of_lt hv₀.1 hm.1, hm.2.le⟩
    have hv₂_Ioc : twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ u₂ ∈ Ioc (0 : ℝ) 1 := by
      rcases hu₂.2.eq_or_lt with rfl | hu₂_lt
      · rw [twoRateRankMatch_one F₁ F₂ hc₁ hc₂]; exact ⟨zero_lt_one, le_rfl⟩
      · have hm := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ ⟨hu₂_gt, hu₂_lt⟩).1
        exact ⟨lt_of_le_of_lt hv₀.1 hm.1, hm.2.le⟩
    have hidx₁ := twoRateMatchingIndex_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hu₁_gt, hu₁.2⟩
    have hidx₂ := twoRateMatchingIndex_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hu₂_gt, hu₂.2⟩
    have hlt_idx : twoRateMatchingIndex F₁.quantileFn c₁ u₁ <
        twoRateMatchingIndex F₁.quantileFn c₁ u₂ :=
      strictMonoOn_twoRateMatchingIndex F₁ hc₁
        ⟨lt_of_le_of_lt hu₀.1 hu₁_gt, hu₁.2⟩ ⟨lt_of_le_of_lt hu₀.1 hu₂_gt, hu₂.2⟩ hlt
    have hlt_idx₂ : twoRateMatchingIndex F₂.quantileFn c₂
          (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ u₁) <
        twoRateMatchingIndex F₂.quantileFn c₂
          (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ u₂) := by linarith
    by_contra! hge
    have hle := (strictMonoOn_twoRateMatchingIndex F₂ hc₂).monotoneOn hv₂_Ioc hv₁_Ioc hge
    linarith

private lemma continuousOn_twoRateRankMatch (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂)
      (Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) := by
  let e : Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1 ≃o
      Icc (twoRateLowestRank₂ F₁.quantileFn F₂.quantileFn c₁ c₂) 1 :=
    { toFun := fun u ↦ ⟨twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ u.1,
        mapsTo_twoRateRankMatch F₁ F₂ hc₁ hc₂ u.2⟩
      invFun := fun v ↦ ⟨twoRateRankMatch F₂.quantileFn F₁.quantileFn c₂ c₁ v.1,
        mapsTo_twoRateRankMatch F₂ F₁ hc₂ hc₁ v.2⟩
      left_inv := fun u ↦ Subtype.ext (leftInvOn_twoRateRankMatch F₁ F₂ hc₁ hc₂ u.2)
      right_inv := fun v ↦ Subtype.ext (leftInvOn_twoRateRankMatch F₂ F₁ hc₂ hc₁ v.2)
      map_rel_iff' := fun {x y} ↦
        (strictMonoOn_twoRateRankMatch F₁ F₂ hc₁ hc₂).le_iff_le x.2 y.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.continuous

private lemma hasDerivAt_twoRateRankMatch (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let v := twoRateRankMatch Q₁ Q₂ c₁ c₂
    HasDerivAt v ((c₁ * Q₂ (v u) * (1 - c₂ * v u)) / (c₂ * Q₁ u * (1 - c₁ * u))) u := by
  intro Q₁ Q₂ v
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hv₀ := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
  have hv_mem := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ hu).1
  have hv_Ioo : v u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hv_mem.1, hv_mem.2⟩
  have hcont : ContinuousAt v u :=
    (continuousOn_twoRateRankMatch F₁ F₂ hc₁ hc₂).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hf := hasDerivAt_twoRateMatchingIndex F₂ hc₂ hv_Ioo
  have hh := (hasDerivAt_twoRateMatchingIndex F₁ hc₁ hu_Ioo).add_const
    (twoRateMatchingShift Q₁ Q₂ c₁ c₂)
  have hden₂ : Q₂ (v u) * (1 - c₂ * v u) ≠ 0 :=
    (mul_pos (quantileFn_pos F₂ hv_Ioo) (one_sub_mul_pos hc₂ hv_Ioo.2.le)).ne'
  have hden₁ : Q₁ u * (1 - c₁ * u) ≠ 0 :=
    (mul_pos (quantileFn_pos F₁ hu_Ioo) (one_sub_mul_pos hc₁ hu_Ioo.2.le)).ne'
  have hf_ne : c₂ / (Q₂ (v u) * (1 - c₂ * v u)) ≠ 0 := div_ne_zero hc₂.1.ne' hden₂
  have hcomp : twoRateMatchingIndex Q₂ c₂ ∘ v =ᶠ[𝓝 u]
      fun w ↦ twoRateMatchingIndex Q₁ c₁ w + twoRateMatchingShift Q₁ Q₂ c₁ c₂ := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
    exact twoRateMatchingIndex_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hw.1, hw.2.le⟩
  refine (HasDerivAt.of_comp_left hcont hf hh hf_ne hcomp).congr_deriv ?_
  dsimp [Q₁, Q₂] at hden₁ hden₂ ⊢
  field_simp [hc₂.1.ne', hden₁, hden₂]

private def twoRateExposureIntegrand₁ (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ s : ℝ) : ℝ :=
  c₁ * Q₂ (twoRateRankMatch Q₁ Q₂ c₁ c₂ s) / (1 - c₁ * s)

private lemma mapsTo_twoRateRankMatch_Ico (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    MapsTo (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂)
      (Ico (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) (Ico (0 : ℝ) 1) := by
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hv₀ := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  intro s hs
  refine ⟨hv₀.1.trans (mapsTo_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hs.1, hs.2.le⟩).1, ?_⟩
  rw [← twoRateRankMatch_one F₁ F₂ hc₁ hc₂]
  exact strictMonoOn_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hs.1, hs.2.le⟩ ⟨hu₀.2.le, le_rfl⟩ hs.2

private lemma continuousOn_twoRateExposureIntegrand₁ (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (twoRateExposureIntegrand₁ F₁.quantileFn F₂.quantileFn c₁ c₂)
      (Ico (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) :=
  (continuousOn_const.mul
    (F₂.continuousOn_quantileFn.comp
      ((continuousOn_twoRateRankMatch F₁ F₂ hc₁ hc₂).mono Ico_subset_Icc_self)
      (mapsTo_twoRateRankMatch_Ico F₁ F₂ hc₁ hc₂))).div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun _ hs ↦
      (one_sub_mul_pos hc₁ hs.2.le).ne'

private lemma twoRateExposureIntegrand₁_pos (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Ioo (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) :
    0 < twoRateExposureIntegrand₁ F₁.quantileFn F₂.quantileFn c₁ c₂ s := by
  have hv₀ := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  have hvs_mem := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ hs).1
  have hvs_Ioo : twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ s ∈ Ioo (0 : ℝ) 1 :=
    ⟨hv₀.1.trans_lt hvs_mem.1, hvs_mem.2⟩
  exact div_pos (mul_pos hc₁.1 (quantileFn_pos F₂ hvs_Ioo)) (one_sub_mul_pos hc₁ hs.2.le)

private lemma integrableOn_twoRateExposureIntegrand₁ (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (twoRateExposureIntegrand₁ F₁.quantileFn F₂.quantileFn c₁ c₂)
      (Ioo (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) volume := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
  let v := twoRateRankMatch Q₁ Q₂ c₁ c₂
  let v' : ℝ → ℝ := fun s ↦ (c₁ * Q₂ (v s) * (1 - c₂ * v s)) / (c₂ * Q₁ s * (1 - c₁ * s))
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hv₀ := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  have hv_cont : ContinuousOn v (uIcc u₀ 1) := by
    rw [uIcc_of_le hu₀.2.le]
    exact continuousOn_twoRateRankMatch F₁ F₂ hc₁ hc₂
  have hv_deriv : ∀ s ∈ Ioo (min u₀ 1) (max u₀ 1), HasDerivAt v (v' s) s := by
    rw [min_eq_left hu₀.2.le, max_eq_right hu₀.2.le]
    exact fun s hs ↦ hasDerivAt_twoRateRankMatch F₁ F₂ hc₁ hc₂ hs
  have hv'_nn : ∀ s ∈ Ioo (min u₀ 1) (max u₀ 1), 0 ≤ v' s := by
    rw [min_eq_left hu₀.2.le, max_eq_right hu₀.2.le]
    intro s hs
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans_lt hs.1, hs.2⟩
    have hvs_mem := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ hs).1
    have hvs_Ioo : v s ∈ Ioo (0 : ℝ) 1 := ⟨hv₀.1.trans_lt hvs_mem.1, hvs_mem.2⟩
    exact div_nonneg
      (mul_nonneg (mul_nonneg hc₁.1.le (quantileFn_pos F₂ hvs_Ioo).le)
        (one_sub_mul_pos hc₂ hvs_Ioo.2.le).le)
      (mul_nonneg (mul_nonneg hc₂.1.le (quantileFn_pos F₁ hs_Ioo).le)
        (one_sub_mul_pos hc₁ hs_Ioo.2.le).le)
  have hint_Q₂_iv : IntervalIntegrable Q₂ volume (v u₀) (v 1) := by
    dsimp [v, u₀]
    rw [twoRateRankMatch_u₀, twoRateRankMatch_one F₁ F₂ hc₁ hc₂]
    exact F₂.intervalIntegrable_quantileFn ⟨hv₀.1, hv₀.2.le⟩ ⟨zero_le_one, le_rfl⟩
  have hint_comp_iv : IntervalIntegrable (fun s ↦ (Q₂ ∘ v) s * v' s) volume u₀ 1 :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hv_cont hv_deriv
      hv'_nn).mpr hint_Q₂_iv
  have hint_Q₁_iv : IntervalIntegrable Q₁ volume u₀ 1 :=
    F₁.intervalIntegrable_quantileFn ⟨hu₀.1, hu₀.2.le⟩ ⟨zero_le_one, le_rfl⟩
  let m := min (1 - c₁) (1 - c₂)
  have hm_pos : 0 < m := lt_min (sub_pos.mpr hc₁.2) (sub_pos.mpr hc₂.2)
  let dom : ℝ → ℝ := fun s ↦ (1 / (2 * m)) * (c₁ * Q₁ s + c₂ * ((Q₂ ∘ v) s * v' s))
  have hdom : IntegrableOn dom (Ioo u₀ 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀.2.le).mp
      (((hint_Q₁_iv.const_mul c₁).add (hint_comp_iv.const_mul c₂)).const_mul (1 / (2 * m)))
  have hmeas : AEStronglyMeasurable (twoRateExposureIntegrand₁ Q₁ Q₂ c₁ c₂)
      (volume.restrict (Ioo u₀ 1)) :=
    ((continuousOn_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂).mono
      Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans_lt hs.1, hs.2⟩
  have hvs_mem := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ hs).1
  have hvs_Ioo : v s ∈ Ioo (0 : ℝ) 1 := ⟨hv₀.1.trans_lt hvs_mem.1, hvs_mem.2⟩
  have hpos := twoRateExposureIntegrand₁_pos F₁ F₂ hc₁ hc₂ hs
  rw [Real.norm_of_nonneg hpos.le]
  let A := c₁ * Q₁ s
  let B := c₂ * ((Q₂ ∘ v) s * v' s)
  let X := c₁ * Q₂ (v s) * m / (1 - c₁ * s)
  have hA_pos : 0 < A := mul_pos hc₁.1 (quantileFn_pos F₁ hs_Ioo)
  have hQ₁_pos : 0 < Q₁ s := quantileFn_pos F₁ hs_Ioo
  have hQ₂_pos : 0 < Q₂ (v s) := quantileFn_pos F₂ hvs_Ioo
  have h1c₁s_pos : 0 < 1 - c₁ * s := one_sub_mul_pos hc₁ hs_Ioo.2.le
  have h1c₂v_pos : 0 < 1 - c₂ * v s := one_sub_mul_pos hc₂ hvs_Ioo.2.le
  have hX_pos : 0 < X := div_pos (mul_pos (mul_pos hc₁.1 hQ₂_pos) hm_pos) h1c₁s_pos
  have hB_pos : 0 < B := mul_pos hc₂.1 (mul_pos hQ₂_pos
    (div_pos (mul_pos (mul_pos hc₁.1 hQ₂_pos) h1c₂v_pos)
      (mul_pos (mul_pos hc₂.1 hQ₁_pos) h1c₁s_pos)))
  have hAB : A * B = c₁ ^ 2 * Q₂ (v s) ^ 2 * (1 - c₂ * v s) / (1 - c₁ * s) := by
    dsimp [A, B, v']
    field_simp [hc₂.1.ne', hQ₁_pos.ne', h1c₁s_pos.ne']
  have hm_prod : m ^ 2 ≤ (1 - c₂ * v s) * (1 - c₁ * s) := by
    rw [sq]
    exact mul_le_mul ((min_le_right _ _).trans (by nlinarith [hc₂.1, hvs_Ioo.2]))
      ((min_le_left _ _).trans (by nlinarith [hc₁.1, hs_Ioo.2])) hm_pos.le h1c₂v_pos.le
  have hX2_le : X ^ 2 ≤ A * B := by
    have hdiff : A * B - X ^ 2 =
        (c₁ * Q₂ (v s)) ^ 2 / (1 - c₁ * s) ^ 2 * ((1 - c₂ * v s) * (1 - c₁ * s) - m ^ 2) := by
      rw [hAB]
      dsimp [X]
      field_simp [h1c₁s_pos.ne']
    have hnn : 0 ≤ A * B - X ^ 2 := by
      rw [hdiff]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr hm_prod)
    linarith
  have h2X_le : 2 * X ≤ A + B := by
    have hsq : 0 ≤ (A + B - 2 * X) * (A + B + 2 * X) := by nlinarith [sq_nonneg (A - B), hX2_le]
    nlinarith [hA_pos, hB_pos, hX_pos]
  have hf_eq : twoRateExposureIntegrand₁ Q₁ Q₂ c₁ c₂ s = (1 / (2 * m)) * (2 * X) := by
    dsimp [twoRateExposureIntegrand₁, X, Q₂, v]
    field_simp [hm_pos.ne', h1c₁s_pos.ne']
  rw [hf_eq]
  exact mul_le_mul_of_nonneg_left h2X_le (by positivity)

private lemma intervalIntegrable_twoRateExposureIntegrand₁ (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {a b : ℝ}
    (ha : a ∈ Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1)
    (hb : b ∈ Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) :
    IntervalIntegrable (twoRateExposureIntegrand₁ F₁.quantileFn F₂.quantileFn c₁ c₂)
      volume a b := by
  have hint := integrableOn_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hint.mono_set (Ioo_subset_Ioo ha.1 hb.2))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (hint.mono_set (Ioo_subset_Ioo hb.1 ha.2))).symm

private lemma twoRateExposure₁_of_le (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ : ℝ) {u : ℝ}
    (hu : u ≤ twoRateLowestRank₁ Q₁ Q₂ c₁ c₂) :
    twoRateExposure₁ Q₁ Q₂ c₁ c₂ u = 0 :=
  if_pos hu

private lemma twoRateExposure₁_eq_integral_on_Icc (Q₁ Q₂ : ℝ → ℝ) (c₁ c₂ : ℝ) {u : ℝ}
    (hu : twoRateLowestRank₁ Q₁ Q₂ c₁ c₂ ≤ u) :
    twoRateExposure₁ Q₁ Q₂ c₁ c₂ u =
      ∫ s in twoRateLowestRank₁ Q₁ Q₂ c₁ c₂..u, twoRateExposureIntegrand₁ Q₁ Q₂ c₁ c₂ s := by
  rcases hu.eq_or_lt with rfl | hgt
  · simp [twoRateExposure₁]
  · unfold twoRateExposure₁ twoRateExposureIntegrand₁
    rw [if_neg (not_le.mpr hgt)]

private lemma continuousOn_twoRateExposure₁ (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂) (Icc (0 : ℝ) 1) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hint : IntervalIntegrable (twoRateExposureIntegrand₁ Q₁ Q₂ c₁ c₂) volume u₀ 1 :=
    intervalIntegrable_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂
      ⟨le_rfl, hu₀.2.le⟩ ⟨hu₀.2.le, le_rfl⟩
  have hprim : ContinuousOn (fun w ↦ ∫ s in u₀..w, twoRateExposureIntegrand₁ Q₁ Q₂ c₁ c₂ s)
      (Icc u₀ 1) := by
    have hcont_u := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le hu₀.2.le] at hcont_u
  have hmax_maps : MapsTo (fun u ↦ max u u₀) (Icc (0 : ℝ) 1) (Icc u₀ 1) :=
    fun u hu ↦ ⟨le_max_right _ _, max_le hu.2 hu₀.2.le⟩
  have hcont_comp := hprim.comp (continuous_id.max continuous_const).continuousOn hmax_maps
  refine hcont_comp.congr fun u _ ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rcases le_or_gt u u₀ with hle | hgt
  · rw [twoRateExposure₁_of_le Q₁ Q₂ c₁ c₂ hle, max_eq_right hle, intervalIntegral.integral_same]
  · rw [max_eq_left hgt.le, twoRateExposure₁_eq_integral_on_Icc Q₁ Q₂ c₁ c₂ hgt.le]

private lemma strictMonoOn_twoRateExposure₁ (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂)
      (Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [twoRateExposure₁_eq_integral_on_Icc Q₁ Q₂ c₁ c₂ hu₁.1,
    twoRateExposure₁_eq_integral_on_Icc Q₁ Q₂ c₁ c₂ hu₂.1]
  have h1 := intervalIntegrable_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂ ⟨le_rfl, hu₀.2.le⟩ hu₁
  have h2 := intervalIntegrable_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂ hu₁ hu₂
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hpos : 0 < ∫ s in u₁..u₂, twoRateExposureIntegrand₁ Q₁ Q₂ c₁ c₂ s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun s hs ↦ twoRateExposureIntegrand₁_pos F₁ F₂ hc₁ hc₂
        ⟨lt_of_le_of_lt hu₁.1 hs.1, lt_of_lt_of_le hs.2 hu₂.2⟩)
      hlt
  linarith

private lemma twoRateExposure₁_nonneg (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ≤ 1) :
    0 ≤ twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ u := by
  rcases le_or_gt u (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) with hle | hgt
  · rw [twoRateExposure₁_of_le _ _ _ _ hle]
  · rw [← twoRateExposure₁_of_le F₁.quantileFn F₂.quantileFn c₁ c₂ le_rfl]
    exact (strictMonoOn_twoRateExposure₁ F₁ F₂ hc₁ hc₂).monotoneOn
      ⟨le_rfl, (twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂).2.le⟩ ⟨hgt.le, hu⟩ hgt.le

private lemma twoRateExposure₁_one_pos (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    0 < twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ 1 := by
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  rw [← twoRateExposure₁_of_le F₁.quantileFn F₂.quantileFn c₁ c₂ le_rfl]
  exact strictMonoOn_twoRateExposure₁ F₁ F₂ hc₁ hc₂ ⟨le_rfl, hu₀.2.le⟩ ⟨hu₀.2.le, le_rfl⟩ hu₀.2

private lemma hasDerivAt_twoRateExposure₁ (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Ioo (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) :
    HasDerivAt (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂)
      (c₁ * F₂.quantileFn (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ u) /
        (1 - c₁ * u)) u := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hint := intervalIntegrable_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂
    ⟨le_rfl, hu₀.2.le⟩ ⟨hu.1.le, hu.2.le⟩
  have hcont_oo : ContinuousOn (twoRateExposureIntegrand₁ Q₁ Q₂ c₁ c₂) (Ioo u₀ 1) :=
    (continuousOn_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂).mono Ioo_subset_Ico_self
  have hmeas : StronglyMeasurableAtFilter (twoRateExposureIntegrand₁ Q₁ Q₂ c₁ c₂) (𝓝 u) volume :=
    hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo u hu
  have hcontAt := hcont_oo.continuousAt (Ioo_mem_nhds hu.1 hu.2)
  refine (intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
  exact twoRateExposure₁_eq_integral_on_Icc Q₁ Q₂ c₁ c₂ hw.1.le

private lemma twoRateExposure₁_eq_comp_twoRateRankMatch (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) :
    twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ u =
      twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂
        (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ u) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
  let v₀ := twoRateLowestRank₂ Q₁ Q₂ c₁ c₂
  let v := twoRateRankMatch Q₁ Q₂ c₁ c₂
  let u_inv := twoRateRankMatch Q₂ Q₁ c₂ c₁
  let B₁ := twoRateExposure₁ Q₁ Q₂ c₁ c₂
  let B₂ := twoRateExposure₂ Q₁ Q₂ c₁ c₂
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hv₀ := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  let D : ℝ → ℝ := fun w ↦ B₁ w - B₂ (v w)
  have hB₁_cont : ContinuousOn B₁ (Icc u₀ 1) :=
    (continuousOn_twoRateExposure₁ F₁ F₂ hc₁ hc₂).mono (Icc_subset_Icc_left hu₀.1)
  have hB₂_cont : ContinuousOn B₂ (Icc v₀ 1) :=
    (continuousOn_twoRateExposure₁ F₂ F₁ hc₂ hc₁).mono (Icc_subset_Icc_left hv₀.1)
  have hD_cont : ContinuousOn D (Icc u₀ 1) :=
    hB₁_cont.sub (hB₂_cont.comp (continuousOn_twoRateRankMatch F₁ F₂ hc₁ hc₂)
      (mapsTo_twoRateRankMatch F₁ F₂ hc₁ hc₂))
  have hD_deriv : ∀ w ∈ Ioo u₀ u, HasDerivAt D 0 w := by
    intro w hw
    have hw_Ioo : w ∈ Ioo u₀ 1 := ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩
    have hvw_Ioo : v w ∈ Ioo v₀ 1 := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ hw_Ioo).1
    have hd₁ := hasDerivAt_twoRateExposure₁ F₁ F₂ hc₁ hc₂ hw_Ioo
    have hd₂ := hasDerivAt_twoRateExposure₁ F₂ F₁ hc₂ hc₁ hvw_Ioo
    have hdv := hasDerivAt_twoRateRankMatch F₁ F₂ hc₁ hc₂ hw_Ioo
    have hd_comp : HasDerivAt (fun z ↦ B₂ (v z))
        ((c₂ * Q₁ (u_inv (v w)) / (1 - c₂ * v w)) *
          ((c₁ * Q₂ (v w) * (1 - c₂ * v w)) / (c₂ * Q₁ w * (1 - c₁ * w)))) w :=
      hd₂.comp w hdv
    have hlinv : u_inv (v w) = w :=
      leftInvOn_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩
    have hQw_ne : Q₁ w ≠ 0 := (quantileFn_pos F₁ ⟨lt_of_le_of_lt hu₀.1 hw_Ioo.1, hw_Ioo.2⟩).ne'
    have h1cw_ne : 1 - c₁ * w ≠ 0 := (one_sub_mul_pos hc₁ hw_Ioo.2.le).ne'
    have h1cv_ne : 1 - c₂ * v w ≠ 0 := (one_sub_mul_pos hc₂ hvw_Ioo.2.le).ne'
    refine (hd₁.sub hd_comp).congr_deriv ?_
    rw [hlinv]
    field_simp [hc₂.1.ne', hQw_ne, h1cw_ne, h1cv_ne]
    ring
  have hD_u₀ : D u₀ = 0 := by
    dsimp [D, B₁, B₂, twoRateExposure₂, u₀, v]
    rw [twoRateRankMatch_u₀, twoRateExposure₁_of_le Q₁ Q₂ c₁ c₂ le_rfl]
    change 0 - twoRateExposure₁ Q₂ Q₁ c₂ c₁ (twoRateLowestRank₁ Q₂ Q₁ c₂ c₁) = 0
    rw [twoRateExposure₁_of_le Q₂ Q₁ c₂ c₁ le_rfl, sub_self]
  have hD_eq := eq_of_hasDerivAt_zero hu.1 (hD_cont.mono (Icc_subset_Icc_right hu.2)) hD_deriv
  rw [hD_u₀] at hD_eq
  dsimp [D] at hD_eq
  linarith

private lemma twoRatePhysicalStrategy₁_mem_halfOpenSupport (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) :
    twoRatePhysicalStrategy₁ G F₁ F₂ c₁ c₂ x ∈ G.halfOpenSupport :=
  G.invHazardClock_mem_halfOpenSupport
    (twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ (cdfFn_mem_Icc F₁ x).2)

private lemma twoRatePhysicalStrategy₁_nonneg (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) :
    0 ≤ twoRatePhysicalStrategy₁ G F₁ F₂ c₁ c₂ x :=
  (twoRatePhysicalStrategy₁_mem_halfOpenSupport G F₁ F₂ hc₁ hc₂ x).1

private lemma twoRateExtendedStrategy₁_of_ge_θMin (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (c₁ c₂ : ℝ) {x : ℝ} (hx : F₁.θMin ≤ x) :
    twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂ x =
      ENNReal.ofReal (twoRatePhysicalStrategy₁ G F₁ F₂ c₁ c₂ x) :=
  if_neg (not_lt.mpr hx)

private lemma twoRateExtendedStrategy₁_lt_tMax (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) :
    twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂ x < G.tMax := by
  unfold twoRateExtendedStrategy₁
  split_ifs
  · exact G.tMax_pos
  · exact (twoRatePhysicalStrategy₁_mem_halfOpenSupport G F₁ F₂ hc₁ hc₂ x).2

private lemma hazardClock_toReal_twoRateExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    G.hazardClock (twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂ (F₁.quantileFn u)).toReal =
      twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ u := by
  have hx := F₁.quantileFn_mem_halfOpenSupport hu
  rw [twoRateExtendedStrategy₁_of_ge_θMin G F₁ F₂ c₁ c₂ hx.1,
    ENNReal.toReal_ofReal (twoRatePhysicalStrategy₁_nonneg G F₁ F₂ hc₁ hc₂ _)]
  unfold twoRatePhysicalStrategy₁
  rw [F₁.cdfFn_quantileFn hu]
  exact G.hazardClock_invHazardClock (twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ hu.2.le)

private lemma monotone_twoRateExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    Monotone (twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂) := by
  have hB_mono : MonotoneOn (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂) (Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hle
    rcases le_or_gt u₁ (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) with h1 | h1
    · rw [twoRateExposure₁_of_le _ _ _ _ h1]
      exact twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ hu₂.2
    · exact (strictMonoOn_twoRateExposure₁ F₁ F₂ hc₁ hc₂).monotoneOn
        ⟨h1.le, hu₁.2⟩ ⟨le_trans h1.le hle, hu₂.2⟩ hle
  have hτ_mono : Monotone (twoRatePhysicalStrategy₁ G F₁ F₂ c₁ c₂) := by
    intro x y hxy
    have hcdf : F₁.cdfFn x ≤ F₁.cdfFn y := (ProbabilityTheory.cdf F₁.μ).mono hxy
    exact G.strictMonoOn_invHazardClock.monotoneOn
      (twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ (cdfFn_mem_Icc F₁ x).2)
      (twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ (cdfFn_mem_Icc F₁ y).2)
      (hB_mono (cdfFn_mem_Icc F₁ x) (cdfFn_mem_Icc F₁ y) hcdf)
  intro x y hxy
  unfold twoRateExtendedStrategy₁
  by_cases hx1 : x < F₁.θMin
  · rw [if_pos hx1]; exact bot_le
  · rw [if_neg hx1, if_neg (fun hy1 ↦ hx1 (lt_of_le_of_lt hxy hy1))]
    exact ENNReal.ofReal_le_ofReal (hτ_mono hxy)

private lemma measurable_twoRateExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    Measurable (twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂) :=
  (monotone_twoRateExtendedStrategy₁ G F₁ F₂ hc₁ hc₂).measurable

private lemma fromHazardAction_twoRateExtendedStrategy₁_expTech (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    (θ : ℝ) :
    G.fromHazardAction (twoRateExtendedStrategy₁ expTech F₁ F₂ c₁ c₂ θ) =
      twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂ θ := by
  unfold twoRateExtendedStrategy₁
  split_ifs with hθ
  · simp [EscalationTech.fromHazardAction, G.invHazardClock_zero]
  · have hb := twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ (cdfFn_mem_Icc F₁ θ).2
    simp [twoRatePhysicalStrategy₁, expTech_invHazardClock_of_nonneg hb,
      EscalationTech.fromHazardAction, ENNReal.toReal_ofReal hb]

private lemma toHazardAction_twoRateExtendedStrategy₁ (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    (θ : ℝ) :
    G.toHazardAction (twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂ θ) =
      twoRateExtendedStrategy₁ expTech F₁ F₂ c₁ c₂ θ := by
  rw [← fromHazardAction_twoRateExtendedStrategy₁_expTech G F₁ F₂ hc₁ hc₂ θ,
    G.toHazardAction_fromHazardAction]

/-! ### 3. Two-Rate Perturbed Equilibrium Existence and Uniqueness (`(OA.10)`) -/

private lemma strictAnti_expTech_extSurvivalFn : StrictAnti expTech.extSurvivalFn :=
  fun _ _ hab ↦ expTech.strictAntiOn_extSurvivalFn (mem_Iic.mpr le_top) (mem_Iic.mpr le_top) hab

private lemma expTech_extSurvivalFn_top : expTech.extSurvivalFn ⊤ = 0 :=
  if_pos rfl

private lemma expTech_extSurvivalFn_zero : expTech.extSurvivalFn 0 = 1 := by
  simp [expTech_extSurvivalFn]

private lemma expTech_extSurvivalFn_pos_of_lt_top {a : ℝ≥0∞} (ha : a < ⊤) :
    0 < expTech.extSurvivalFn a :=
  expTech.extSurvivalFn_pos_iff.mpr ha

private lemma expTech_survivalFn_pos (b : ℝ) : 0 < expTech.survivalFn b :=
  expTech.survivalFn_pos ENNReal.ofReal_lt_top

private lemma actionPayoff_top_right (G : EscalationTech) (θ : ℝ) (a : ℝ≥0∞) :
    actionPayoff G θ a ⊤ = G.extSurvivalFn a := by
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with rfl | ha
  · rw [actionPayoff_self, G.extSurvivalFn_eq_zero_iff.mpr le_top, mul_zero]
  · exact actionPayoff_of_lt G θ ha

private def baseActionPayoff (G : EscalationTech) (a b : ℝ≥0∞) : ℝ :=
  G.extSurvivalFn (min a b)

private def winActionWeight (G : EscalationTech) (a b : ℝ≥0∞) : ℝ :=
  if b < a then G.extSurvivalFn b
  else if a = b then (1 / 2) * G.extSurvivalFn a
  else 0

private lemma actionPayoff_eq_quasilinear (G : EscalationTech) (θ : ℝ) (a b : ℝ≥0∞) :
    actionPayoff G θ a b = baseActionPayoff G a b + θ * winActionWeight G a b := by
  unfold baseActionPayoff winActionWeight
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [actionPayoff_of_lt G θ hab, min_eq_left hab.le, if_neg (not_lt.mpr hab.le),
      if_neg hab.ne]
    ring
  · rw [actionPayoff_self G θ a, min_self, if_neg (lt_irrefl a), if_pos rfl]
    ring
  · rw [actionPayoff_of_gt G θ hba, min_eq_right hba.le, if_pos hba]
    ring

private lemma baseActionPayoff_mem_Icc (G : EscalationTech) (a b : ℝ≥0∞) :
    baseActionPayoff G a b ∈ Icc 0 1 :=
  ⟨G.extSurvivalFn_nonneg _, G.extSurvivalFn_le_one _⟩

private lemma winActionWeight_mem_Icc (G : EscalationTech) (a b : ℝ≥0∞) :
    winActionWeight G a b ∈ Icc 0 1 := by
  unfold winActionWeight
  split_ifs
  · exact ⟨G.extSurvivalFn_nonneg b, G.extSurvivalFn_le_one b⟩
  · constructor <;> linarith [G.extSurvivalFn_nonneg a, G.extSurvivalFn_le_one a]
  · exact ⟨le_rfl, zero_le_one⟩

private lemma monotone_winActionWeight (G : EscalationTech) (b : ℝ≥0∞) :
    Monotone (fun a ↦ winActionWeight G a b) := by
  intro a₁ a₂ ha
  rcases ha.eq_or_lt with rfl | hlt
  · exact le_rfl
  · dsimp only
    by_cases hb1 : b < a₁
    · have hb2 : b < a₂ := lt_trans hb1 hlt
      simp [winActionWeight, hb1, hb2]
    · by_cases heq1 : a₁ = b
      · subst heq1
        have h0 := G.extSurvivalFn_nonneg a₁
        rw [winActionWeight, if_neg (lt_irrefl a₁), if_pos rfl, winActionWeight, if_pos hlt]
        linarith
      · have h0 : winActionWeight G a₁ b = 0 := by
          rw [winActionWeight, if_neg hb1, if_neg heq1]
        rw [h0]
        exact (winActionWeight_mem_Icc G a₂ b).1

private lemma antitone_baseActionPayoff (G : EscalationTech) (b : ℝ≥0∞) :
    Antitone (fun a ↦ baseActionPayoff G a b) :=
  fun _ _ ha ↦ G.antitone_extSurvivalFn (min_le_min_right b ha)

private lemma measurable_baseActionPayoff_comp (G : EscalationTech) {σ : ℝ → ℝ≥0∞}
    (hσ : Measurable σ) (a : ℝ≥0∞) :
    Measurable (fun y ↦ baseActionPayoff G a (σ y)) :=
  G.continuous_extSurvivalFn.measurable.comp (measurable_const.min hσ)

private lemma measurable_winActionWeight_comp (G : EscalationTech) {σ : ℝ → ℝ≥0∞}
    (hσ : Measurable σ) (a : ℝ≥0∞) :
    Measurable (fun y ↦ winActionWeight G a (σ y)) := by
  unfold winActionWeight
  refine Measurable.piecewise (measurableSet_lt hσ measurable_const)
    (G.continuous_extSurvivalFn.measurable.comp hσ) ?_
  exact Measurable.piecewise (measurableSet_eq_fun measurable_const hσ)
    measurable_const measurable_const

private lemma integrable_baseActionPayoff (G : EscalationTech) (F : RegularValueDist)
    {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) (a : ℝ≥0∞) :
    Integrable (fun y ↦ baseActionPayoff G a (σ y)) F.μ := by
  refine Integrable.of_bound (measurable_baseActionPayoff_comp G hσ a).aestronglyMeasurable 1 ?_
  filter_upwards with y
  have hb := baseActionPayoff_mem_Icc G a (σ y)
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private lemma integrable_winActionWeight (G : EscalationTech) (F : RegularValueDist)
    {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) (a : ℝ≥0∞) :
    Integrable (fun y ↦ winActionWeight G a (σ y)) F.μ := by
  refine Integrable.of_bound (measurable_winActionWeight_comp G hσ a).aestronglyMeasurable 1 ?_
  filter_upwards with y
  have hw := winActionWeight_mem_Icc G a (σ y)
  rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
  exact hw.2

private def winPayoff (G : EscalationTech) (F : RegularValueDist) (c : ℝ)
    (σ : ℝ → ℝ≥0∞) (a : ℝ≥0∞) : ℝ :=
  c * ∫ y, winActionWeight G a (σ y) ∂F.μ

private def basePayoff (G : EscalationTech) (F : RegularValueDist) (c : ℝ)
    (σ : ℝ → ℝ≥0∞) (a : ℝ≥0∞) : ℝ :=
  c * (∫ y, baseActionPayoff G a (σ y) ∂F.μ) + (1 - c) * G.extSurvivalFn a

private lemma perturbedInterimPayoff_eq_quasilinear (G : EscalationTech) (F : RegularValueDist)
    (c θ : ℝ) (a : ℝ≥0∞) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    perturbedInterimPayoff G F c θ a σ = basePayoff G F c σ a + θ * winPayoff G F c σ a := by
  unfold perturbedInterimPayoff basePayoff winPayoff
  have hcongr : (fun y ↦ actionPayoff G θ a (σ y)) =
      fun y ↦ baseActionPayoff G a (σ y) + θ * winActionWeight G a (σ y) := by
    ext y; exact actionPayoff_eq_quasilinear G θ a (σ y)
  rw [hcongr, integral_add (integrable_baseActionPayoff G F hσ a)
    ((integrable_winActionWeight G F hσ a).const_mul θ), integral_const_mul,
    actionPayoff_top_right]
  ring

private lemma integrable_actionPayoff (G : EscalationTech) (F : RegularValueDist)
    (θ : ℝ) (a : ℝ≥0∞) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    Integrable (fun y ↦ actionPayoff G θ a (σ y)) F.μ := by
  have hcongr : (fun y ↦ actionPayoff G θ a (σ y)) =
      fun y ↦ baseActionPayoff G a (σ y) + θ * winActionWeight G a (σ y) := by
    ext y; exact actionPayoff_eq_quasilinear G θ a (σ y)
  rw [hcongr]
  exact (integrable_baseActionPayoff G F hσ a).add
    ((integrable_winActionWeight G F hσ a).const_mul θ)

private def twoRateRankAction₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c₁ c₂ u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (G.invHazardClock (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ u))

private lemma twoRateExtendedStrategy₁_quantileFn (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (c₁ c₂ : ℝ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂ (F₁.quantileFn u) =
      twoRateRankAction₁ G F₁ F₂ c₁ c₂ u := by
  rw [twoRateExtendedStrategy₁_of_ge_θMin G F₁ F₂ c₁ c₂
    (F₁.quantileFn_mem_halfOpenSupport hu).1]
  unfold twoRatePhysicalStrategy₁ twoRateRankAction₁
  rw [F₁.cdfFn_quantileFn hu]

private lemma twoRateRankAction₁_of_le (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (c₁ c₂ : ℝ) {u : ℝ} (hu : u ≤ twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) :
    twoRateRankAction₁ G F₁ F₂ c₁ c₂ u = 0 := by
  unfold twoRateRankAction₁
  rw [twoRateExposure₁_of_le _ _ _ _ hu, G.invHazardClock_zero, ENNReal.ofReal_zero]

private lemma strictMonoOn_twoRateRankAction₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (twoRateRankAction₁ G F₁ F₂ c₁ c₂)
      (Icc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  unfold twoRateRankAction₁
  have hb₁ := twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ hu₁.2
  have hb₂ := twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ hu₂.2
  have hinv_lt := G.strictMonoOn_invHazardClock hb₁ hb₂
    (strictMonoOn_twoRateExposure₁ F₁ F₂ hc₁ hc₂ hu₁ hu₂ hlt)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (G.invHazardClock_nonneg hb₁)).mpr hinv_lt

private lemma extSurvivalFn_twoRateRankAction₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ≤ 1) :
    G.extSurvivalFn (twoRateRankAction₁ G F₁ F₂ c₁ c₂ u) =
      Real.exp (-twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ u) := by
  have hb := twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ hu
  unfold twoRateRankAction₁ EscalationTech.extSurvivalFn
  rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (G.invHazardClock_nonneg hb),
    G.survivalFn_invHazardClock hb]

private lemma twoRateCanonicalPayoff_zero (F₁ F₂ : RegularValueDist)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    perturbedInterimPayoff expTech F₂ c₂ θ 0 (twoRateExtendedStrategy₂ expTech F₁ F₂ c₁ c₂) =
      1 + c₂ * twoRateLowestRank₂ F₁.quantileFn F₂.quantileFn c₁ c₂ * (θ / 2) := by
  set σ₂ := twoRateExtendedStrategy₂ expTech F₁ F₂ c₁ c₂
  set v₀ := twoRateLowestRank₂ F₁.quantileFn F₂.quantileFn c₁ c₂
  have hv₀ : v₀ ∈ Ico (0 : ℝ) 1 := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  have hmeas₂ : Measurable σ₂ := measurable_twoRateExtendedStrategy₁ expTech F₂ F₁ hc₂ hc₁
  unfold perturbedInterimPayoff
  rw [actionPayoff_top_right, expTech_extSurvivalFn_zero,
    integral_eq_integral_quantile F₂.measure_compl_Ici_θMin
      (integrable_actionPayoff expTech F₂ θ 0 hmeas₂)]
  change c₂ * (∫ w in (0 : ℝ)..1, actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w))) +
      (1 - c₂) * 1 = 1 + c₂ * v₀ * (θ / 2)
  have h_ae1 : EqOn (fun w ↦ actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)))
      (fun _ ↦ 1 + θ / 2) (Ioo 0 v₀) := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1.le, lt_trans hw.2 hv₀.2⟩
    dsimp only [σ₂, twoRateExtendedStrategy₂]
    rw [twoRateExtendedStrategy₁_quantileFn expTech F₂ F₁ c₂ c₁ hw_Ico,
      twoRateRankAction₁_of_le expTech F₂ F₁ c₂ c₁ hw.2.le, actionPayoff_self,
      expTech_extSurvivalFn_zero]
    ring
  have h_ae2 : EqOn (fun w ↦ actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)))
      (fun _ ↦ (1 : ℝ)) (Ioo v₀ 1) := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨le_trans hv₀.1 hw.1.le, hw.2⟩
    have hpos : 0 < twoRateRankAction₁ expTech F₂ F₁ c₂ c₁ w := by
      rw [← twoRateRankAction₁_of_le expTech F₂ F₁ c₂ c₁ le_rfl]
      exact strictMonoOn_twoRateRankAction₁ expTech F₂ F₁ hc₂ hc₁ ⟨le_rfl, hv₀.2.le⟩
        ⟨hw.1.le, hw.2.le⟩ hw.1
    dsimp only [σ₂, twoRateExtendedStrategy₂]
    rw [twoRateExtendedStrategy₁_quantileFn expTech F₂ F₁ c₂ c₁ hw_Ico,
      actionPayoff_of_lt expTech θ hpos, expTech_extSurvivalFn_zero]
  have hi1 : IntervalIntegrable (fun w ↦ actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)))
      volume 0 v₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀.1]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀.1).mp
      intervalIntegrable_const).congr_fun (fun w hw ↦ (h_ae1 hw).symm) measurableSet_Ioo
  have hi2 : IntervalIntegrable (fun w ↦ actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)))
      volume v₀ 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀.2.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv₀.2.le).mp
      intervalIntegrable_const).congr_fun (fun w hw ↦ (h_ae2 hw).symm) measurableSet_Ioo
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have heq1 : ∫ w in (0 : ℝ)..v₀, actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)) =
      v₀ * (1 + θ / 2) := by
    have hcongr : ∫ w in (0 : ℝ)..v₀, actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)) =
        ∫ _ in (0 : ℝ)..v₀, (1 + θ / 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hv₀.1]
      have hae : (Ioo 0 v₀ : Set ℝ) =ᵐ[volume] Ioc 0 v₀ := Ioo_ae_eq_Ioc
      filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
      exact h_ae1 (hw.mp hw_mem)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have heq2 : ∫ w in v₀..(1 : ℝ), actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)) = 1 - v₀ := by
    have hcongr : ∫ w in v₀..(1 : ℝ), actionPayoff expTech θ 0 (σ₂ (F₂.quantileFn w)) =
        ∫ _ in v₀..(1 : ℝ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hv₀.2.le]
      have hae : (Ioo v₀ 1 : Set ℝ) =ᵐ[volume] Ioc v₀ 1 := Ioo_ae_eq_Ioc
      filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
      exact h_ae2 (hw.mp hw_mem)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [heq1, heq2]
  ring

private lemma twoRateCanonicalPayoff_pos (F₁ F₂ : RegularValueDist)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) (θ : ℝ) {u : ℝ}
    (hu : u ∈ Ioc (twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let v_c := twoRateRankMatch Q₁ Q₂ c₁ c₂
    perturbedInterimPayoff expTech F₂ c₂ θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u)
        (twoRateExtendedStrategy₂ expTech F₁ F₂ c₁ c₂) =
      Real.exp (-twoRateExposure₁ Q₁ Q₂ c₁ c₂ u) * (1 - c₂ * v_c u) +
        (1 + θ) * c₂ * ∫ w in (0 : ℝ)..(v_c u),
          Real.exp (-twoRateExposure₂ Q₁ Q₂ c₁ c₂ w) := by
  intro Q₁ Q₂ v_c
  set σ₂ := twoRateExtendedStrategy₂ expTech F₁ F₂ c₁ c₂
  set B₁ := twoRateExposure₁ Q₁ Q₂ c₁ c₂
  set B₂ := twoRateExposure₂ Q₁ Q₂ c₁ c₂
  set v := v_c u
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hv₀ := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  have hv_gt : twoRateLowestRank₂ Q₁ Q₂ c₁ c₂ < v := by
    rw [← twoRateRankMatch_u₀ Q₁ Q₂ c₁ c₂]
    exact strictMonoOn_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨le_rfl, hu₀.2.le⟩ ⟨hu.1.le, hu.2⟩ hu.1
  have hv_Icc_v₀ : v ∈ Icc (twoRateLowestRank₂ Q₁ Q₂ c₁ c₂) 1 :=
    mapsTo_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hu.1.le, hu.2⟩
  have hv_Icc : v ∈ Icc (0 : ℝ) 1 := ⟨le_trans hv₀.1 hv_Icc_v₀.1, hv_Icc_v₀.2⟩
  have hB_match : B₁ u = B₂ v :=
    twoRateExposure₁_eq_comp_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hu.1.le, hu.2⟩
  have ha_match : twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u =
      twoRateRankAction₁ expTech F₂ F₁ c₂ c₁ v := by
    unfold twoRateRankAction₁
    change ENNReal.ofReal (expTech.invHazardClock (B₁ u)) =
      ENNReal.ofReal (expTech.invHazardClock (B₂ v))
    rw [hB_match]
  have hmeas₂ : Measurable σ₂ := measurable_twoRateExtendedStrategy₁ expTech F₂ F₁ hc₂ hc₁
  unfold perturbedInterimPayoff
  rw [actionPayoff_top_right, extSurvivalFn_twoRateRankAction₁ expTech F₁ F₂ hc₁ hc₂ hu.2,
    integral_eq_integral_quantile F₂.measure_compl_Ici_θMin
      (integrable_actionPayoff expTech F₂ θ _ hmeas₂)]
  change c₂ * (∫ w in (0 : ℝ)..1,
      actionPayoff expTech θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u) (σ₂ (Q₂ w))) +
      (1 - c₂) * Real.exp (-B₁ u) =
    Real.exp (-B₁ u) * (1 - c₂ * v) + (1 + θ) * c₂ * ∫ w in (0 : ℝ)..v, Real.exp (-B₂ w)
  have hexp_cont : ContinuousOn (fun w ↦ Real.exp (-B₂ w)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_twoRateExposure₁ F₂ F₁ hc₂ hc₁).neg
  have h_ae1 : EqOn
      (fun w ↦ actionPayoff expTech θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u) (σ₂ (Q₂ w)))
      (fun w ↦ (1 + θ) * Real.exp (-B₂ w)) (Ioo 0 v) := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw.1.le, lt_of_lt_of_le hw.2 hv_Icc.2⟩
    have hlt : twoRateRankAction₁ expTech F₂ F₁ c₂ c₁ w <
        twoRateRankAction₁ expTech F₂ F₁ c₂ c₁ v := by
      rcases le_or_gt w (twoRateLowestRank₂ Q₁ Q₂ c₁ c₂) with hle | hgt
      · rw [twoRateRankAction₁_of_le expTech F₂ F₁ c₂ c₁ hle,
          ← twoRateRankAction₁_of_le expTech F₂ F₁ c₂ c₁ le_rfl]
        exact strictMonoOn_twoRateRankAction₁ expTech F₂ F₁ hc₂ hc₁ ⟨le_rfl, hv₀.2.le⟩
          hv_Icc_v₀ hv_gt
      · exact strictMonoOn_twoRateRankAction₁ expTech F₂ F₁ hc₂ hc₁
          ⟨hgt.le, hw_Ico.2.le⟩ hv_Icc_v₀ hw.2
    dsimp only [σ₂, twoRateExtendedStrategy₂, Q₂]
    rw [twoRateExtendedStrategy₁_quantileFn expTech F₂ F₁ c₂ c₁ hw_Ico, ha_match,
      actionPayoff_of_gt expTech θ hlt,
      extSurvivalFn_twoRateRankAction₁ expTech F₂ F₁ hc₂ hc₁ hw_Ico.2.le]
    rfl
  have h_ae2 : EqOn
      (fun w ↦ actionPayoff expTech θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u) (σ₂ (Q₂ w)))
      (fun _ ↦ Real.exp (-B₁ u)) (Ioo v 1) := by
    intro w hw
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨le_trans hv_Icc.1 hw.1.le, hw.2⟩
    have hlt : twoRateRankAction₁ expTech F₂ F₁ c₂ c₁ v <
        twoRateRankAction₁ expTech F₂ F₁ c₂ c₁ w :=
      strictMonoOn_twoRateRankAction₁ expTech F₂ F₁ hc₂ hc₁ hv_Icc_v₀
        ⟨le_trans hv_Icc_v₀.1 hw.1.le, hw.2.le⟩ hw.1
    dsimp only [σ₂, twoRateExtendedStrategy₂, Q₂]
    rw [twoRateExtendedStrategy₁_quantileFn expTech F₂ F₁ c₂ c₁ hw_Ico, ha_match,
      actionPayoff_of_lt expTech θ hlt, ← ha_match,
      extSurvivalFn_twoRateRankAction₁ expTech F₁ F₂ hc₁ hc₂ hu.2]
  have hexp_iv : IntervalIntegrable (fun w ↦ (1 + θ) * Real.exp (-B₂ w)) volume 0 v :=
    ((hexp_cont.mono (Icc_subset_Icc_right hv_Icc.2)).intervalIntegrable_of_Icc hv_Icc.1).const_mul
      (1 + θ)
  have hi1 : IntervalIntegrable
      (fun w ↦ actionPayoff expTech θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u) (σ₂ (Q₂ w)))
      volume 0 v := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv_Icc.1]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_Icc.1).mp hexp_iv).congr_fun
      (fun w hw ↦ (h_ae1 hw).symm) measurableSet_Ioo
  have hi2 : IntervalIntegrable
      (fun w ↦ actionPayoff expTech θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u) (σ₂ (Q₂ w)))
      volume v 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv_Icc.2]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_Icc.2).mp
      intervalIntegrable_const).congr_fun (fun w hw ↦ (h_ae2 hw).symm) measurableSet_Ioo
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have heq1 :
      ∫ w in (0 : ℝ)..v,
        actionPayoff expTech θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u) (σ₂ (Q₂ w)) =
        (1 + θ) * ∫ w in (0 : ℝ)..v, Real.exp (-B₂ w) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hv_Icc.1]
    have hae : (Ioo 0 v : Set ℝ) =ᵐ[volume] Ioc 0 v := Ioo_ae_eq_Ioc
    filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
    exact h_ae1 (hw.mp hw_mem)
  have heq2 :
      ∫ w in v..(1 : ℝ),
        actionPayoff expTech θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u) (σ₂ (Q₂ w)) =
        (1 - v) * Real.exp (-B₁ u) := by
    have hcongr :
        ∫ w in v..(1 : ℝ),
          actionPayoff expTech θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u) (σ₂ (Q₂ w)) =
        ∫ _ in v..(1 : ℝ), Real.exp (-B₁ u) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hv_Icc.2]
      have hae : (Ioo v 1 : Set ℝ) =ᵐ[volume] Ioc v 1 := Ioo_ae_eq_Ioc
      filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
      exact h_ae2 (hw.mp hw_mem)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  rw [heq1, heq2]
  ring

private lemma twoRatePlayer1_bestResponse_expTech (F₁ F₂ : RegularValueDist)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {θ : ℝ}
    (hθ : θ ∈ F₁.posSupportInterval) (a : ℝ≥0∞) :
    perturbedInterimPayoff expTech F₂ c₂ θ a
        (twoRateExtendedStrategy₂ expTech F₁ F₂ c₁ c₂) ≤
      perturbedInterimPayoff expTech F₂ c₂ θ
        (twoRateExtendedStrategy₁ expTech F₁ F₂ c₁ c₂ θ)
        (twoRateExtendedStrategy₂ expTech F₁ F₂ c₁ c₂) := by
  set Q₁ := F₁.quantileFn
  set Q₂ := F₂.quantileFn
  set σ₁ := twoRateExtendedStrategy₁ expTech F₁ F₂ c₁ c₂
  set σ₂ := twoRateExtendedStrategy₂ expTech F₁ F₂ c₁ c₂
  set u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
  set v₀ := twoRateLowestRank₂ Q₁ Q₂ c₁ c₂
  set v_c := twoRateRankMatch Q₁ Q₂ c₁ c₂
  set B₁ := twoRateExposure₁ Q₁ Q₂ c₁ c₂
  set B₂ := twoRateExposure₂ Q₁ Q₂ c₁ c₂
  have hu₀ : u₀ ∈ Ico (0 : ℝ) 1 := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hv₀ : v₀ ∈ Ico (0 : ℝ) 1 := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  have hθ_pos : 0 < θ := lt_of_le_of_lt F₁.θMin_nonneg hθ.1
  have hθ_supp : θ ∈ F₁.supportInterval := ⟨hθ.1.le, hθ.2⟩
  let u_star := F₁.cdfFn θ
  have hu_star_Ioc : u_star ∈ Ioc (0 : ℝ) 1 := cdfFn_mem_Ioc F₁ hθ
  have hQ₁_star : Q₁ u_star = θ := F₁.quantileFn_cdfFn hθ_supp
  have hσ₁_θ : σ₁ θ = twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u_star := by
    dsimp [σ₁, u_star]
    rw [twoRateExtendedStrategy₁_of_ge_θMin expTech F₁ F₂ c₁ c₂ hθ_supp.1]
    rfl
  let U : ℝ → ℝ := fun u ↦
    Real.exp (-B₁ u) * (1 - c₂ * v_c u) +
      (1 + θ) * c₂ * ∫ w in (0 : ℝ)..(v_c u), Real.exp (-B₂ w)
  let U' : ℝ → ℝ := fun u ↦
    c₂ * Real.exp (-B₁ u) *
      ((c₁ * Q₂ (v_c u) * (1 - c₂ * v_c u)) / (c₂ * Q₁ u * (1 - c₁ * u))) * (θ - Q₁ u)
  have hexp_B₂_cont : ContinuousOn (fun w ↦ Real.exp (-B₂ w)) (Icc (0 : ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_twoRateExposure₁ F₂ F₁ hc₂ hc₁).neg
  have hprim_B₂ : ContinuousOn (fun z ↦ ∫ w in (0 : ℝ)..z, Real.exp (-B₂ w)) (Icc (0 : ℝ) 1) := by
    have hint : IntervalIntegrable (fun w ↦ Real.exp (-B₂ w)) volume 0 1 :=
      hexp_B₂_cont.intervalIntegrable_of_Icc zero_le_one
    have hcont_u := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at hcont_u
  have hv_c_maps_01 : MapsTo v_c (Icc u₀ 1) (Icc (0 : ℝ) 1) :=
    (mapsTo_twoRateRankMatch F₁ F₂ hc₁ hc₂).mono_right (Icc_subset_Icc_left hv₀.1)
  have hU_cont : ContinuousOn U (Icc u₀ 1) := by
    refine ((Real.continuous_exp.comp_continuousOn
      ((continuousOn_twoRateExposure₁ F₁ F₂ hc₁ hc₂).neg.mono (Icc_subset_Icc_left hu₀.1))).mul
      (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_twoRateRankMatch F₁ F₂ hc₁ hc₂)))).add ?_
    exact continuousOn_const.mul (hprim_B₂.comp (continuousOn_twoRateRankMatch F₁ F₂ hc₁ hc₂)
      hv_c_maps_01)
  have hU_u₀ : U u₀ = 1 + c₂ * v₀ * θ := by
    have hint_v₀ : ∫ w in (0 : ℝ)..v₀, Real.exp (-B₂ w) = v₀ := by
      have hcongr : ∫ w in (0 : ℝ)..v₀, Real.exp (-B₂ w) = ∫ _ in (0 : ℝ)..v₀, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le hv₀.1] at hw
        dsimp [B₂, twoRateExposure₂]
        rw [twoRateExposure₁_of_le Q₂ Q₁ c₂ c₁ hw.2, neg_zero, Real.exp_zero]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    dsimp [U, v_c, u₀, v₀, B₁]
    rw [twoRateRankMatch_u₀, twoRateExposure₁_of_le Q₁ Q₂ c₁ c₂ le_rfl, neg_zero,
      Real.exp_zero, hint_v₀]
    ring
  have hU_deriv : ∀ u ∈ Ioo u₀ 1, HasDerivAt U (U' u) u := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
    have hv_Ioo_v₀ : v_c u ∈ Ioo v₀ 1 := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ hu).1
    have hv_Ioo : v_c u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hv_Ioo_v₀.1, hv_Ioo_v₀.2⟩
    have hd_B₁ := hasDerivAt_twoRateExposure₁ F₁ F₂ hc₁ hc₂ hu
    have hd_exp : HasDerivAt (fun w ↦ Real.exp (-B₁ w))
        (Real.exp (-B₁ u) * (-(c₁ * Q₂ (v_c u) / (1 - c₁ * u)))) u := by
      simpa [mul_comm] using hd_B₁.neg.exp
    have hd_vc := hasDerivAt_twoRateRankMatch F₁ F₂ hc₁ hc₂ hu
    have hd_sub : HasDerivAt (fun w ↦ 1 - c₂ * v_c w)
        (-c₂ * ((c₁ * Q₂ (v_c u) * (1 - c₂ * v_c u)) / (c₂ * Q₁ u * (1 - c₁ * u)))) u := by
      simpa [neg_mul] using (hd_vc.const_mul c₂).const_sub 1
    have hd_int_v : HasDerivAt (fun z ↦ ∫ w in (0 : ℝ)..z, Real.exp (-B₂ w))
        (Real.exp (-B₂ (v_c u))) (v_c u) := by
      have hint : IntervalIntegrable (fun w ↦ Real.exp (-B₂ w)) volume 0 (v_c u) :=
        (hexp_B₂_cont.mono (Icc_subset_Icc_right hv_Ioo.2.le)).intervalIntegrable_of_Icc
          hv_Ioo.1.le
      have hcont_oo := hexp_B₂_cont.mono Ioo_subset_Icc_self
      exact intervalIntegral.integral_hasDerivAt_right hint
        (hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo (v_c u) hv_Ioo)
        (hcont_oo.continuousAt (Ioo_mem_nhds hv_Ioo.1 hv_Ioo.2))
    have hd_int_comp := hd_int_v.comp u hd_vc
    have hB_eq := twoRateExposure₁_eq_comp_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hu.1.le, hu.2.le⟩
    have hd_tot := (hd_exp.mul hd_sub).add (hd_int_comp.const_mul ((1 + θ) * c₂))
    refine hd_tot.congr_deriv ?_
    have hQ₁_ne : Q₁ u ≠ 0 := (quantileFn_pos F₁ hu_Ioo).ne'
    have h1cu_ne : 1 - c₁ * u ≠ 0 := (one_sub_mul_pos hc₁ hu_Ioo.2.le).ne'
    dsimp [U', B₁, B₂, v_c, Q₁, Q₂, twoRateExposure₂] at hB_eq hQ₁_ne ⊢
    rw [← hB_eq]
    field_simp [hc₂.1.ne', hQ₁_ne, h1cu_ne]
    ring
  have hpos_fac : ∀ w ∈ Ioo u₀ 1,
      0 < c₂ * Real.exp (-B₁ w) *
        ((c₁ * Q₂ (v_c w) * (1 - c₂ * v_c w)) / (c₂ * Q₁ w * (1 - c₁ * w))) := by
    intro w hw
    have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hw.1, hw.2⟩
    have hvw_Ioo : v_c w ∈ Ioo v₀ 1 := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ hw).1
    have hvw_01 : v_c w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hvw_Ioo.1, hvw_Ioo.2⟩
    refine mul_pos (mul_pos hc₂.1 (Real.exp_pos _)) (div_pos ?_ ?_)
    · exact mul_pos (mul_pos hc₁.1 (quantileFn_pos F₂ hvw_01)) (one_sub_mul_pos hc₂ hvw_01.2.le)
    · exact mul_pos (mul_pos hc₂.1 (quantileFn_pos F₁ hw_01)) (one_sub_mul_pos hc₁ hw_01.2.le)
  have hU_le_opt : ∀ u ∈ Icc u₀ 1,
      U u ≤ perturbedInterimPayoff expTech F₂ c₂ θ (σ₁ θ) σ₂ := by
    intro u hu
    rcases le_or_gt u_star u₀ with h_low | h_high
    · have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hu_star_Ioc.1 h_low
      have hv₀_zero : v₀ = 0 :=
        (mul_eq_zero.mp (twoRateLowestRank_mul_eq_zero F₁ F₂ hc₁ hc₂)).resolve_left hu₀_pos.ne'
      have hσ₁_zero : σ₁ θ = 0 := by
        rw [hσ₁_θ, twoRateRankAction₁_of_le expTech F₁ F₂ c₁ c₂ h_low]
      have hopt_val : perturbedInterimPayoff expTech F₂ c₂ θ (σ₁ θ) σ₂ = U u₀ := by
        rw [hσ₁_zero, twoRateCanonicalPayoff_zero F₁ F₂ hc₁ hc₂ θ, hU_u₀]
        dsimp [v₀] at hv₀_zero ⊢
        rw [hv₀_zero]
        ring
      rw [hopt_val]
      refine ge_of_hasDerivAt_nonpos hu.1 (hU_cont.mono (Icc_subset_Icc_right hu.2))
        (fun w hw ↦ hU_deriv w ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩) fun w hw ↦ ?_
      have hw_Ioo : w ∈ Ioo u₀ 1 := ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩
      have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hw_Ioo.1, hw_Ioo.2⟩
      have hQw_gt : θ < Q₁ w := by
        rw [← hQ₁_star]
        exact F₁.strictMonoOn_quantileFn ⟨hu_star_Ioc.1.le, lt_of_le_of_lt h_low hu₀.2⟩
          ⟨hw_01.1.le, hw_01.2⟩ (lt_of_le_of_lt h_low hw.1)
      exact mul_nonpos_of_nonneg_of_nonpos (hpos_fac w hw_Ioo).le (sub_nonpos.mpr hQw_gt.le)
    · have hopt_val : perturbedInterimPayoff expTech F₂ c₂ θ (σ₁ θ) σ₂ = U u_star := by
        rw [hσ₁_θ, twoRateCanonicalPayoff_pos F₁ F₂ hc₁ hc₂ θ ⟨h_high, hu_star_Ioc.2⟩]
      rw [hopt_val]
      rcases le_total u u_star with hle | hge
      · refine le_of_hasDerivAt_nonneg hle
          (hU_cont.mono (Icc_subset_Icc hu.1 hu_star_Ioc.2))
          (fun w hw ↦ hU_deriv w ⟨lt_of_le_of_lt hu.1 hw.1, lt_of_lt_of_le hw.2 hu_star_Ioc.2⟩)
          fun w hw ↦ ?_
        have hw_Ioo : w ∈ Ioo u₀ 1 :=
          ⟨lt_of_le_of_lt hu.1 hw.1, lt_of_lt_of_le hw.2 hu_star_Ioc.2⟩
        have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hw_Ioo.1, hw_Ioo.2⟩
        have hQw_lt : Q₁ w < θ := by
          have hQw_supp : Q₁ w ∈ F₁.supportInterval := by
            have hm := F₁.quantileFn_mem_halfOpenSupport ⟨hw_01.1.le, hw_01.2⟩
            exact ⟨hm.1, hm.2.le⟩
          by_contra! hge_q
          have hcdf_le := F₁.strictMonoOn_cdfFn.monotoneOn hθ_supp hQw_supp hge_q
          rw [F₁.cdfFn_quantileFn ⟨hw_01.1.le, hw_01.2⟩] at hcdf_le
          exact not_lt_of_ge hcdf_le hw.2
        exact mul_nonneg (hpos_fac w hw_Ioo).le (sub_nonneg.mpr hQw_lt.le)
      · refine ge_of_hasDerivAt_nonpos hge
          (hU_cont.mono (Icc_subset_Icc h_high.le hu.2))
          (fun w hw ↦ hU_deriv w ⟨lt_trans h_high hw.1, lt_of_lt_of_le hw.2 hu.2⟩)
          fun w hw ↦ ?_
        have hw_Ioo : w ∈ Ioo u₀ 1 := ⟨lt_trans h_high hw.1, lt_of_lt_of_le hw.2 hu.2⟩
        have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hw_Ioo.1, hw_Ioo.2⟩
        have hQw_gt : θ < Q₁ w := by
          rw [← hQ₁_star]
          exact F₁.strictMonoOn_quantileFn ⟨hu_star_Ioc.1.le, lt_trans hw.1 hw_01.2⟩
            ⟨hw_01.1.le, hw_01.2⟩ hw.1
        exact mul_nonpos_of_nonneg_of_nonpos (hpos_fac w hw_Ioo).le (sub_nonpos.mpr hQw_gt.le)
  rcases (zero_le : (0 : ℝ≥0∞) ≤ a).eq_or_lt with h0 | ha_pos
  · rw [← h0, twoRateCanonicalPayoff_zero F₁ F₂ hc₁ hc₂ θ]
    have h0_le_u₀ : 1 + c₂ * v₀ * (θ / 2) ≤ U u₀ := by
      rw [hU_u₀]
      have : 0 ≤ c₂ * v₀ * (θ / 2) := mul_nonneg (mul_nonneg hc₂.1.le hv₀.1) (by linarith)
      linarith
    exact le_trans h0_le_u₀ (hU_le_opt u₀ ⟨le_rfl, hu₀.2.le⟩)
  · rcases le_or_gt a (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ 1) with ha_le | ha_gt
    · have ha_ne_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha_le
      have htop_nn : 0 ≤ expTech.invHazardClock (B₁ 1) :=
        expTech.invHazardClock_nonneg (twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ le_rfl)
      have ha_toReal_le : a.toReal ≤ expTech.invHazardClock (B₁ 1) :=
        (ENNReal.le_ofReal_iff_toReal_le ha_ne_top htop_nn).mp ha_le
      have hτ_cont : ContinuousOn (fun u ↦ expTech.invHazardClock (B₁ u)) (Icc u₀ 1) :=
        expTech.continuousOn_invHazardClock.comp
          ((continuousOn_twoRateExposure₁ F₁ F₂ hc₁ hc₂).mono (Icc_subset_Icc_left hu₀.1))
          fun u hu ↦ twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ hu.2
      have ha_iv :
          a.toReal ∈ Icc (expTech.invHazardClock (B₁ u₀)) (expTech.invHazardClock (B₁ 1)) := by
        dsimp [B₁]
        rw [twoRateExposure₁_of_le Q₁ Q₂ c₁ c₂ le_rfl, expTech.invHazardClock_zero]
        exact ⟨ENNReal.toReal_nonneg, ha_toReal_le⟩
      obtain ⟨u, hu_Icc, hτu⟩ := intermediate_value_Icc hu₀.2.le hτ_cont ha_iv
      dsimp only at hτu
      have hau : twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ u = a := by
        unfold twoRateRankAction₁
        change ENNReal.ofReal (expTech.invHazardClock (B₁ u)) = a
        rw [hτu, ENNReal.ofReal_toReal ha_ne_top]
      have hu_gt : u₀ < u := by
        refine lt_of_le_of_ne hu_Icc.1 fun h_eq ↦ ?_
        rw [← h_eq, twoRateRankAction₁_of_le expTech F₁ F₂ c₁ c₂ le_rfl] at hau
        exact ha_pos.ne hau
      rw [← hau, twoRateCanonicalPayoff_pos F₁ F₂ hc₁ hc₂ θ ⟨hu_gt, hu_Icc.2⟩]
      exact hU_le_opt u hu_Icc
    · have ha₁_eq_a₂ :
          twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ 1 = twoRateRankAction₁ expTech F₂ F₁ c₂ c₁ 1 := by
        have hB1 := twoRateExposure₁_eq_comp_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hu₀.2.le, le_rfl⟩
        rw [twoRateRankMatch_one F₁ F₂ hc₁ hc₂] at hB1
        unfold twoRateRankAction₁
        dsimp [twoRateExposure₂] at hB1
        rw [hB1]
      have hdom : perturbedInterimPayoff expTech F₂ c₂ θ a σ₂ ≤
          perturbedInterimPayoff expTech F₂ c₂ θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ 1) σ₂ := by
        unfold perturbedInterimPayoff
        rw [actionPayoff_top_right, actionPayoff_top_right]
        have h_ae : (fun y ↦ actionPayoff expTech θ a (σ₂ y)) =ᵐ[F₂.μ]
            fun y ↦ actionPayoff expTech θ (twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ 1) (σ₂ y) := by
          filter_upwards [ae_iff.mpr F₂.measure_compl_interiorInterval] with y hy
          have hw_Ioo : F₂.cdfFn y ∈ Ioo (0 : ℝ) 1 := cdfFn_mem_Ioo F₂ hy
          have hσ₂y : σ₂ y = twoRateRankAction₁ expTech F₂ F₁ c₂ c₁ (F₂.cdfFn y) := by
            dsimp [σ₂, twoRateExtendedStrategy₂]
            rw [twoRateExtendedStrategy₁_of_ge_θMin expTech F₂ F₁ c₂ c₁ hy.1.le]
            rfl
          have hlt1 : σ₂ y < twoRateRankAction₁ expTech F₁ F₂ c₁ c₂ 1 := by
            rw [hσ₂y, ha₁_eq_a₂]
            rcases le_or_gt (F₂.cdfFn y) v₀ with hle | hgt
            · rw [twoRateRankAction₁_of_le expTech F₂ F₁ c₂ c₁ hle,
                ← twoRateRankAction₁_of_le expTech F₂ F₁ c₂ c₁ le_rfl]
              exact strictMonoOn_twoRateRankAction₁ expTech F₂ F₁ hc₂ hc₁ ⟨le_rfl, hv₀.2.le⟩
                ⟨hv₀.2.le, le_rfl⟩ hv₀.2
            · exact strictMonoOn_twoRateRankAction₁ expTech F₂ F₁ hc₂ hc₁ ⟨hgt.le, hw_Ioo.2.le⟩
                ⟨hv₀.2.le, le_rfl⟩ hw_Ioo.2
          have hlt2 : σ₂ y < a := lt_trans hlt1 ha_gt
          rw [actionPayoff_of_gt expTech θ hlt2, actionPayoff_of_gt expTech θ hlt1]
        rw [integral_congr_ae h_ae]
        have hsurv := strictAnti_expTech_extSurvivalFn ha_gt
        nlinarith [hc₂.2]
      rw [twoRateCanonicalPayoff_pos F₁ F₂ hc₁ hc₂ θ ⟨hu₀.2, le_rfl⟩] at hdom
      exact le_trans hdom (hU_le_opt 1 ⟨hu₀.2.le, le_rfl⟩)

private lemma isTwoRatePerturbedEquilibrium_canonical (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1)
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂
      (twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂)
      (twoRateExtendedStrategy₂ G F₁ F₂ c₁ c₂) := by
  have hcomp₁ : G.toHazardAction ∘ twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂ =
      twoRateExtendedStrategy₁ expTech F₁ F₂ c₁ c₂ := by
    ext x; exact toHazardAction_twoRateExtendedStrategy₁ G F₁ F₂ hc₁ hc₂ x
  have hcomp₂ : G.toHazardAction ∘ twoRateExtendedStrategy₂ G F₁ F₂ c₁ c₂ =
      twoRateExtendedStrategy₂ expTech F₁ F₂ c₁ c₂ := by
    ext y; exact toHazardAction_twoRateExtendedStrategy₁ G F₂ F₁ hc₂ hc₁ y
  refine ⟨measurable_twoRateExtendedStrategy₁ G F₁ F₂ hc₁ hc₂,
    measurable_twoRateExtendedStrategy₁ G F₂ F₁ hc₂ hc₁,
    fun θ hθ a ↦ ?_, fun θ hθ a ↦ ?_⟩
  · rw [perturbedInterimPayoff_eq_expTech G F₂ c₂ θ a,
      perturbedInterimPayoff_eq_expTech G F₂ c₂ θ _ _, hcomp₂,
      toHazardAction_twoRateExtendedStrategy₁ G F₁ F₂ hc₁ hc₂ θ]
    exact twoRatePlayer1_bestResponse_expTech F₁ F₂ hc₁ hc₂ hθ (G.toHazardAction a)
  · rw [perturbedInterimPayoff_eq_expTech G F₁ c₁ θ a,
      perturbedInterimPayoff_eq_expTech G F₁ c₁ θ _ _, hcomp₁]
    change perturbedInterimPayoff expTech F₁ c₁ θ (G.toHazardAction a)
        (twoRateExtendedStrategy₁ expTech F₁ F₂ c₁ c₂) ≤
      perturbedInterimPayoff expTech F₁ c₁ θ
        (G.toHazardAction (twoRateExtendedStrategy₁ G F₂ F₁ c₂ c₁ θ))
        (twoRateExtendedStrategy₁ expTech F₁ F₂ c₁ c₂)
    rw [toHazardAction_twoRateExtendedStrategy₁ G F₂ F₁ hc₂ hc₁ θ]
    exact twoRatePlayer1_bestResponse_expTech F₂ F₁ hc₂ hc₁ hθ (G.toHazardAction a)

private lemma isTwoRatePerturbedEquilibrium_symm {G : EscalationTech} {F₁ F₂ : RegularValueDist}
    {c₁ c₂ : ℝ} {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ σ₁ σ₂) :
    IsTwoRatePerturbedEquilibrium G F₂ F₁ c₂ c₁ σ₂ σ₁ :=
  ⟨heq.2.1, heq.1, heq.2.2.2, heq.2.2.1⟩

private lemma monotone_winPayoff {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    Monotone (winPayoff expTech F c σ) := by
  intro a₁ a₂ ha
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_winActionWeight expTech F hσ a₁)
      (integrable_winActionWeight expTech F hσ a₂)
      fun y ↦ monotone_winActionWeight expTech (σ y) ha)
    hc.1.le

private lemma basePayoff_sub_ge {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) {a₁ a₂ : ℝ≥0∞}
    (ha : a₁ ≤ a₂) :
    (1 - c) * (expTech.extSurvivalFn a₁ - expTech.extSurvivalFn a₂) ≤
      basePayoff expTech F c σ a₁ - basePayoff expTech F c σ a₂ := by
  unfold basePayoff
  have hint :
      ∫ y, baseActionPayoff expTech a₂ (σ y) ∂F.μ ≤ ∫ y, baseActionPayoff expTech a₁ (σ y) ∂F.μ :=
    integral_mono (integrable_baseActionPayoff expTech F hσ a₂)
      (integrable_baseActionPayoff expTech F hσ a₁)
      fun y ↦ antitone_baseActionPayoff expTech (σ y) ha
  nlinarith [hc.1]

private lemma strictAnti_basePayoff {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) :
    StrictAnti (basePayoff expTech F c σ) := by
  intro a₁ a₂ ha
  have hge := basePayoff_sub_ge (F := F) hc hσ ha.le
  have hsurv := strictAnti_expTech_extSurvivalFn ha
  nlinarith [hc.2]

private lemma basePayoff_zero (F : RegularValueDist) (c : ℝ)
    (σ : ℝ → ℝ≥0∞) : basePayoff expTech F c σ 0 = 1 := by
  unfold basePayoff
  have hcongr : (fun y ↦ baseActionPayoff expTech 0 (σ y)) = fun _ ↦ (1 : ℝ) := by
    ext y; simp [baseActionPayoff, expTech_extSurvivalFn_zero]
  rw [hcongr, integral_const, probReal_univ, smul_eq_mul, mul_one, expTech_extSurvivalFn_zero]
  ring

private lemma winPayoff_mem_Icc (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (σ : ℝ → ℝ≥0∞) (a : ℝ≥0∞) :
    winPayoff expTech F c σ a ∈ Icc 0 1 := by
  unfold winPayoff
  have hnonneg : 0 ≤ ∫ y, winActionWeight expTech a (σ y) ∂F.μ :=
    integral_nonneg fun y ↦ (winActionWeight_mem_Icc expTech a (σ y)).1
  refine ⟨mul_nonneg hc.1.le hnonneg, ?_⟩
  by_cases hint : Integrable (fun y ↦ winActionWeight expTech a (σ y)) F.μ
  · have hle : ∫ y, winActionWeight expTech a (σ y) ∂F.μ ≤ 1 := by
      calc ∫ y, winActionWeight expTech a (σ y) ∂F.μ
        _ ≤ ∫ _, (1 : ℝ) ∂F.μ :=
          integral_mono hint (integrable_const 1)
            fun y ↦ (winActionWeight_mem_Icc expTech a (σ y)).2
        _ = 1 := by simp [probReal_univ]
    nlinarith [hc.1, hc.2]
  · rw [integral_undef hint, mul_zero]
    exact zero_le_one

private lemma basePayoff_sub_ge_extSurvivalFn {F : RegularValueDist} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℝ≥0∞} (hσ : Measurable σ) {a₁ a₂ : ℝ≥0∞}
    (ha : a₁ ≤ a₂) :
    expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁ ≤
      basePayoff expTech F c σ a₂ - basePayoff expTech F c σ a₁ := by
  have hpt : ∀ d : ℝ≥0∞,
      expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁ ≤
        baseActionPayoff expTech a₂ d - baseActionPayoff expTech a₁ d := by
    intro d
    unfold baseActionPayoff
    rcases le_or_gt d a₁ with hd₁ | hd₁
    · rw [min_eq_right hd₁, min_eq_right (le_trans hd₁ ha), sub_self]
      linarith [expTech.antitone_extSurvivalFn ha]
    · rcases le_or_gt d a₂ with hd₂ | hd₂
      · rw [min_eq_right hd₂, min_eq_left hd₁.le]
        linarith [expTech.antitone_extSurvivalFn hd₂]
      · rw [min_eq_left hd₂.le, min_eq_left hd₁.le]
  have hint : expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁ ≤
      ∫ y, (baseActionPayoff expTech a₂ (σ y) - baseActionPayoff expTech a₁ (σ y)) ∂F.μ := by
    calc expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁
      _ = ∫ _, (expTech.extSurvivalFn a₂ - expTech.extSurvivalFn a₁) ∂F.μ := by
        simp [probReal_univ]
      _ ≤ ∫ y, (baseActionPayoff expTech a₂ (σ y) - baseActionPayoff expTech a₁ (σ y)) ∂F.μ :=
        integral_mono (integrable_const _)
          ((integrable_baseActionPayoff expTech F hσ a₂).sub
            (integrable_baseActionPayoff expTech F hσ a₁))
          fun y ↦ hpt (σ y)
  unfold basePayoff
  rw [integral_sub (integrable_baseActionPayoff expTech F hσ a₂)
    (integrable_baseActionPayoff expTech F hσ a₁)] at hint
  nlinarith [hc.1]

private lemma monotoneOn_twoRateEq_strategy {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    MonotoneOn σ₁ F₁.posSupportInterval := by
  intro θ₁ hθ₁ θ₂ hθ₂ hθ
  by_contra! hlt
  have hθ_lt : θ₁ < θ₂ := lt_of_le_of_ne hθ fun h_eq ↦ hlt.ne (h_eq ▸ rfl)
  have hbr₁ := heq.2.2.1 θ₁ hθ₁ (σ₁ θ₂)
  have hbr₂ := heq.2.2.1 θ₂ hθ₂ (σ₁ θ₁)
  rw [perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ₁ (σ₁ θ₂) heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ₁ (σ₁ θ₁) heq.2.1] at hbr₁
  rw [perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ₂ (σ₁ θ₁) heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ₂ (σ₁ θ₂) heq.2.1] at hbr₂
  have hW_diff_nonpos :
      (θ₂ - θ₁) *
        (winPayoff expTech F₂ c₂ σ₂ (σ₁ θ₁) - winPayoff expTech F₂ c₂ σ₂ (σ₁ θ₂)) ≤ 0 := by
    nlinarith
  have hW₁ : winPayoff expTech F₂ c₂ σ₂ (σ₁ θ₁) ≤ winPayoff expTech F₂ c₂ σ₂ (σ₁ θ₂) := by
    have hpos : 0 < θ₂ - θ₁ := sub_pos.mpr hθ_lt
    nlinarith
  have hW₂ : winPayoff expTech F₂ c₂ σ₂ (σ₁ θ₂) ≤ winPayoff expTech F₂ c₂ σ₂ (σ₁ θ₁) :=
    monotone_winPayoff hc₂ heq.2.1 hlt.le
  have hW : winPayoff expTech F₂ c₂ σ₂ (σ₁ θ₁) = winPayoff expTech F₂ c₂ σ₂ (σ₁ θ₂) :=
    le_antisymm hW₁ hW₂
  have hB : basePayoff expTech F₂ c₂ σ₂ (σ₁ θ₁) < basePayoff expTech F₂ c₂ σ₂ (σ₁ θ₂) :=
    strictAnti_basePayoff hc₂ heq.2.1 hlt
  rw [hW] at hbr₁
  linarith

private lemma twoRateEq_strategy_lt_top {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {θ : ℝ}
    (hθ : θ ∈ F₁.posSupportInterval) :
    σ₁ θ < ⊤ := by
  have hθ_nonneg : 0 ≤ θ := le_trans F₁.θMin_nonneg hθ.1.le
  by_contra! htop_ge
  have htop : σ₁ θ = ⊤ := top_le_iff.mp htop_ge
  let a : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (n : ℝ)
  let E : ℕ → Set ℝ := fun n ↦ {y : ℝ | a n ≤ σ₂ y ∧ σ₂ y < ⊤}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_le measurable_const heq.2.1).inter (measurableSet_lt heq.2.1 measurable_const)
  have hE_anti : Antitone E := by
    intro m n hmn y hy
    exact ⟨le_trans (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmn)) hy.1, hy.2⟩
  have hE_inter : ⋂ n, E n = ∅ := by
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, E, a, mem_ofPred_eq]
    by_cases hy : σ₂ y < ⊤
    · obtain ⟨k, hk⟩ := exists_nat_gt (σ₂ y).toReal
      refine ⟨k, fun h ↦ ?_⟩
      have hle := (ENNReal.ofReal_le_iff_le_toReal hy.ne).mp h.1
      linarith
    · exact ⟨0, fun h ↦ hy h.2⟩
  have htend_meas : Filter.Tendsto (fun n ↦ F₂.μ (E n)) Filter.atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top F₂.μ (E 0)⟩
    rwa [hE_inter, measure_empty] at ht
  have htend_real : Filter.Tendsto (fun n ↦ F₂.μ.real (E n)) Filter.atTop (nhds 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
  have htend_prod : Filter.Tendsto (fun n ↦ θ * c₂ * F₂.μ.real (E n)) Filter.atTop (nhds 0) := by
    simpa using htend_real.const_mul (θ * c₂)
  obtain ⟨n, hn⟩ := (htend_prod.eventually (gt_mem_nhds (sub_pos.mpr hc₂.2))).exists
  have hB : basePayoff expTech F₂ c₂ σ₂ ⊤ - basePayoff expTech F₂ c₂ σ₂ (a n) ≤
      -(1 - c₂) * expTech.extSurvivalFn (a n) := by
    have hge := basePayoff_sub_ge (F := F₂) hc₂ heq.2.1 (le_top : a n ≤ ⊤)
    rw [expTech_extSurvivalFn_top, sub_zero] at hge
    linarith
  have hW_pt : ∀ y, winActionWeight expTech ⊤ (σ₂ y) - winActionWeight expTech (a n) (σ₂ y) ≤
      (E n).indicator (fun _ ↦ expTech.extSurvivalFn (a n)) y := by
    intro y
    by_cases hy_top : σ₂ y = ⊤
    · have hn_not : y ∉ E n := fun h ↦ h.2.ne hy_top
      rw [indicator_of_notMem hn_not, hy_top]
      simp [winActionWeight, expTech_extSurvivalFn_top, a]
    · have hy_lt_top : σ₂ y < ⊤ := lt_top_iff_ne_top.mpr hy_top
      by_cases hy_ge : a n ≤ σ₂ y
      · have hy_mem : y ∈ E n := ⟨hy_ge, hy_lt_top⟩
        rw [indicator_of_mem hy_mem]
        have hw_top : winActionWeight expTech ⊤ (σ₂ y) = expTech.extSurvivalFn (σ₂ y) := by
          simp [winActionWeight, hy_lt_top]
        have hw_nonneg := (winActionWeight_mem_Icc expTech (a n) (σ₂ y)).1
        have hanti := expTech.antitone_extSurvivalFn hy_ge
        linarith
      · have hn_not : y ∉ E n := fun h ↦ hy_ge h.1
        have hy_lt : σ₂ y < a n := not_le.mp hy_ge
        rw [indicator_of_notMem hn_not]
        simp [winActionWeight, hy_lt_top, hy_lt]
  have hW_int :
      ∫ y, (winActionWeight expTech ⊤ (σ₂ y) - winActionWeight expTech (a n) (σ₂ y)) ∂F₂.μ ≤
        F₂.μ.real (E n) * expTech.extSurvivalFn (a n) := by
    calc ∫ y, (winActionWeight expTech ⊤ (σ₂ y) - winActionWeight expTech (a n) (σ₂ y)) ∂F₂.μ
      _ ≤ ∫ y, (E n).indicator (fun _ ↦ expTech.extSurvivalFn (a n)) y ∂F₂.μ :=
        integral_mono ((integrable_winActionWeight expTech F₂ heq.2.1 ⊤).sub
          (integrable_winActionWeight expTech F₂ heq.2.1 (a n)))
          ((integrable_const _).indicator (hE_meas n)) hW_pt
      _ = F₂.μ.real (E n) * expTech.extSurvivalFn (a n) := by
        rw [integral_indicator_const _ (hE_meas n), smul_eq_mul]
  have hW : winPayoff expTech F₂ c₂ σ₂ ⊤ - winPayoff expTech F₂ c₂ σ₂ (a n) ≤
      c₂ * (F₂.μ.real (E n) * expTech.extSurvivalFn (a n)) := by
    unfold winPayoff
    rw [← mul_sub, ← integral_sub (integrable_winActionWeight expTech F₂ heq.2.1 ⊤)
      (integrable_winActionWeight expTech F₂ heq.2.1 (a n))]
    exact mul_le_mul_of_nonneg_left hW_int hc₂.1.le
  have hbr := heq.2.2.1 θ hθ (a n)
  rw [htop, perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ ⊤ heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ (a n) heq.2.1] at hbr
  have hsurv_pos : 0 < expTech.extSurvivalFn (a n) :=
    expTech_extSurvivalFn_pos_of_lt_top ENNReal.ofReal_lt_top
  have hdiff_le : (basePayoff expTech F₂ c₂ σ₂ ⊤ + θ * winPayoff expTech F₂ c₂ σ₂ ⊤) -
      (basePayoff expTech F₂ c₂ σ₂ (a n) + θ * winPayoff expTech F₂ c₂ σ₂ (a n)) ≤
      expTech.extSurvivalFn (a n) * (θ * c₂ * F₂.μ.real (E n) - (1 - c₂)) := by
    have hθW := mul_le_mul_of_nonneg_left hW hθ_nonneg
    nlinarith
  have hdiff_neg : expTech.extSurvivalFn (a n) * (θ * c₂ * F₂.μ.real (E n) - (1 - c₂)) < 0 :=
    mul_neg_of_pos_of_neg hsurv_pos (by linarith)
  linarith

private def realStrat (σ : ℝ → ℝ≥0∞) (θ : ℝ) : ℝ :=
  (σ θ).toReal

private lemma ofReal_realStrat {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {θ : ℝ}
    (hθ : θ ∈ F₁.posSupportInterval) :
    ENNReal.ofReal (realStrat σ₁ θ) = σ₁ θ :=
  ENNReal.ofReal_toReal (twoRateEq_strategy_lt_top hc₂ heq hθ).ne

private lemma monotoneOn_realStrat {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    MonotoneOn (realStrat σ₁) F₁.posSupportInterval := by
  intro x hx y hy hxy
  exact ENNReal.toReal_mono (twoRateEq_strategy_lt_top hc₂ heq hy).ne
    (monotoneOn_twoRateEq_strategy hc₂ heq hx hy hxy)

private lemma no_bestResponse_of_opponent_atom {F₁ F₂ : RegularValueDist}
    {c₁ c₂ : ℝ} (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {b : ℝ} (hb : 0 ≤ b) {θ : ℝ}
    (hθ : θ ∈ F₁.posSupportInterval) (hσθ : σ₁ θ = ENNReal.ofReal b) :
    F₂.μ {y | σ₂ y = ENNReal.ofReal b} = 0 := by
  have hθ_pos : 0 < θ := lt_of_le_of_lt F₁.θMin_nonneg hθ.1
  by_contra hne
  let a := ENNReal.ofReal b
  let A := {y : ℝ | σ₂ y = a}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun heq.2.1 measurable_const
  have hp_pos : 0 < F₂.μ.real A := ENNReal.toReal_pos hne (measure_ne_top F₂.μ A)
  let δ_tol := θ * c₂ * ((1 / 2) * expTech.survivalFn b) * F₂.μ.real A
  have hδ_pos : 0 < δ_tol :=
    mul_pos (mul_pos (mul_pos hθ_pos hc₂.1) (mul_pos (by norm_num) (expTech_survivalFn_pos b)))
      hp_pos
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    (expTech.continuous_survivalFn.continuousAt (x := b)) δ_tol hδ_pos
  let ε := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  let a_ε := ENNReal.ofReal (b + ε)
  have ha_lt : a < a_ε := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).mpr (by linarith)
  have hsurv_a : expTech.extSurvivalFn a = expTech.survivalFn b := by
    simp [a, EscalationTech.extSurvivalFn, hb]
  have hsurv_aε : expTech.extSurvivalFn a_ε = expTech.survivalFn (b + ε) := by
    simp [a_ε, EscalationTech.extSurvivalFn, show 0 ≤ b + ε by linarith]
  have hW_pt : ∀ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ≤
      winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y) := by
    intro y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have hy_eq : σ₂ y = a := hy
      rw [hy_eq]
      unfold winActionWeight
      rw [if_pos ha_lt, if_neg (lt_irrefl a), if_pos rfl, hsurv_a]
      linarith
    · rw [indicator_of_notMem hy]
      linarith [monotone_winActionWeight expTech (σ₂ y) ha_lt.le]
  have hW_int : F₂.μ.real A * ((1 / 2) * expTech.survivalFn b) ≤
      ∫ y, (winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y)) ∂F₂.μ := by
    calc F₂.μ.real A * ((1 / 2) * expTech.survivalFn b)
      _ = ∫ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ∂F₂.μ := by
        rw [integral_indicator_const _ hA_meas, smul_eq_mul]
      _ ≤ ∫ y, (winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y)) ∂F₂.μ :=
        integral_mono ((integrable_const _).indicator hA_meas)
          ((integrable_winActionWeight expTech F₂ heq.2.1 a_ε).sub
            (integrable_winActionWeight expTech F₂ heq.2.1 a)) hW_pt
  have hW : δ_tol ≤ θ * (winPayoff expTech F₂ c₂ σ₂ a_ε - winPayoff expTech F₂ c₂ σ₂ a) := by
    unfold winPayoff δ_tol
    rw [← mul_sub, ← integral_sub (integrable_winActionWeight expTech F₂ heq.2.1 a_ε)
      (integrable_winActionWeight expTech F₂ heq.2.1 a)]
    have hcW := mul_le_mul_of_nonneg_left hW_int hc₂.1.le
    have hθcW := mul_le_mul_of_nonneg_left hcW hθ_pos.le
    linarith
  have hdist : dist (b + ε) b < r := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]; dsimp only [ε]; linarith
  have hsurv_close : -δ_tol < expTech.survivalFn (b + ε) - expTech.survivalFn b := by
    have habs := hr hdist; rw [Real.dist_eq] at habs; linarith [abs_lt.mp habs]
  have hB : -δ_tol < basePayoff expTech F₂ c₂ σ₂ a_ε - basePayoff expTech F₂ c₂ σ₂ a := by
    have hge := basePayoff_sub_ge_extSurvivalFn (F := F₂) hc₂ heq.2.1 ha_lt.le
    rw [hsurv_aε, hsurv_a] at hge
    linarith
  have hbr := heq.2.2.1 θ hθ a_ε
  rw [hσθ, perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ a_ε heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ a heq.2.1] at hbr
  linarith

private lemma no_bestResponse_of_measure_Ioc_eq_zero
    {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ} (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁)
    (hb : b₁ < b₂)
    (hnull : F₂.μ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b₂} = 0)
    {θ : ℝ} (hθ : θ ∈ F₁.posSupportInterval) :
    σ₁ θ ≠ ENNReal.ofReal b₂ := by
  intro h_eq
  let b' := (b₁ + b₂) / 2
  have hb'_lo : b₁ < b' := by dsimp only [b']; linarith
  have hb'_hi : b' < b₂ := by dsimp only [b']; linarith
  have hb'_nonneg : 0 ≤ b' := by linarith
  let a' := ENNReal.ofReal b'
  let a₂ := ENNReal.ofReal b₂
  have ha'_lt : a' < a₂ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb'_nonneg).mpr hb'_hi
  have ha₁_lt : ENNReal.ofReal b₁ < a' :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mpr hb'_lo
  have hsub_null : F₂.μ {y | a' ≤ σ₂ y ∧ σ₂ y ≤ a₂} = 0 :=
    measure_mono_null
      (fun y (hy : a' ≤ σ₂ y ∧ σ₂ y ≤ a₂) ↦
        (⟨lt_of_lt_of_le ha₁_lt hy.1, hy.2⟩ : ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ a₂))
      hnull
  have hW_ae : (fun y ↦ winActionWeight expTech a₂ (σ₂ y)) =ᵐ[F₂.μ]
      fun y ↦ winActionWeight expTech a' (σ₂ y) := by
    filter_upwards [compl_mem_ae_iff.mpr hsub_null] with y hy
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hy
    rcases hy with hlt | hgt
    · have hlt₂ : σ₂ y < a₂ := lt_trans hlt ha'_lt
      simp [winActionWeight, hlt, hlt₂]
    · have hgt' : a' < σ₂ y := lt_trans ha'_lt hgt
      unfold winActionWeight
      rw [if_neg (not_lt.mpr hgt.le), if_neg hgt.ne, if_neg (not_lt.mpr hgt'.le),
        if_neg hgt'.ne]
  have hW : winPayoff expTech F₂ c₂ σ₂ a₂ = winPayoff expTech F₂ c₂ σ₂ a' := by
    unfold winPayoff
    rw [integral_congr_ae hW_ae]
  have hB : basePayoff expTech F₂ c₂ σ₂ a₂ < basePayoff expTech F₂ c₂ σ₂ a' :=
    strictAnti_basePayoff hc₂ heq.2.1 ha'_lt
  have hbr := heq.2.2.1 θ hθ a'
  rw [h_eq, perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ a' heq.2.1,
    perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ a₂ heq.2.1, hW] at hbr
  linarith

private lemma exists_gt_no_bestResponse_of_measure_Ioc_eq_zero
    {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ} (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {M : ℝ} (hM : 0 < M)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂)
    (hnull : F₂.μ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b₂} = 0) :
    ∃ ε > 0, ∀ θ ∈ F₁.posSupportInterval, θ ≤ M →
      ∀ b ∈ Ioc b₁ (b₂ + ε), σ₁ θ ≠ ENNReal.ofReal b := by
  let b' := (b₁ + b₂) / 2
  have hb'_lo : b₁ < b' := by dsimp only [b']; linarith
  have hb'_hi : b' < b₂ := by dsimp only [b']; linarith
  have hb'_nonneg : 0 ≤ b' := by linarith
  let a' := ENNReal.ofReal b'
  let a₂ := ENNReal.ofReal b₂
  have ha'_lt : a' < a₂ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb'_nonneg).mpr hb'_hi
  have ha₁_lt : ENNReal.ofReal b₁ < a' :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mpr hb'_lo
  let δ₀ := (1 - c₂) * (expTech.extSurvivalFn a' - expTech.extSurvivalFn a₂)
  have hδ₀_pos : 0 < δ₀ :=
    mul_pos (sub_pos.mpr hc₂.2) (sub_pos.mpr (strictAnti_expTech_extSurvivalFn ha'_lt))
  let ε_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let E : ℕ → Set ℝ := fun n ↦ {y : ℝ | a' ≤ σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal (b₂ + ε_seq n)}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_le measurable_const heq.2.1).inter (measurableSet_le heq.2.1 measurable_const)
  have hE_anti : Antitone E := by
    intro m n hmn y hy
    refine ⟨hy.1, le_trans hy.2 (ENNReal.ofReal_le_ofReal ?_)⟩
    have hmn_real : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) hmn_real
    dsimp only [ε_seq]; linarith
  have hE_sub : ⋂ n, E n ⊆ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ a₂} := by
    intro y hy
    rw [mem_iInter] at hy
    refine ⟨lt_of_lt_of_le ha₁_lt (hy 0).1, ?_⟩
    have hy_ne_top : σ₂ y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hy 0).2
    rw [← ENNReal.ofReal_toReal hy_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have h_nonneg_rhs : 0 ≤ b₂ + ε_seq n := by
      have hε_nn : 0 ≤ ε_seq n := by dsimp only [ε_seq]; positivity
      linarith [hb₁, hb]
    have hle := (ENNReal.le_ofReal_iff_toReal_le hy_ne_top h_nonneg_rhs).mp (hy n).2
    dsimp only [ε_seq] at hle
    linarith
  have hE_null : F₂.μ (⋂ n, E n) = 0 := measure_mono_null hE_sub hnull
  have htend_meas : Filter.Tendsto (fun n ↦ F₂.μ (E n)) Filter.atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top F₂.μ (E 0)⟩
    rwa [hE_null] at ht
  have htend_real : Filter.Tendsto (fun n ↦ F₂.μ.real (E n)) Filter.atTop (nhds 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
  have htend_prod : Filter.Tendsto (fun n ↦ M * c₂ * F₂.μ.real (E n))
      Filter.atTop (nhds 0) := by
    simpa using htend_real.const_mul (M * c₂)
  obtain ⟨n, hn⟩ := (htend_prod.eventually (gt_mem_nhds hδ₀_pos)).exists
  refine ⟨ε_seq n, by dsimp only [ε_seq]; positivity, fun θ hθ hθM b hb_mem ↦ ?_⟩
  rcases le_or_gt b b₂ with hbb₂ | hb₂b
  · refine no_bestResponse_of_measure_Ioc_eq_zero hc₂ heq hb₁ hb_mem.1 ?_ hθ
    exact measure_mono_null
      (fun y (hy : ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b) ↦
        (⟨hy.1, le_trans hy.2 (ENNReal.ofReal_le_ofReal hbb₂)⟩ :
          ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ a₂))
      hnull
  · intro h_eq
    let ab := ENNReal.ofReal b
    let a_hi := ENNReal.ofReal (b₂ + ε_seq n)
    have ha₂_le : a₂ ≤ ab := ENNReal.ofReal_le_ofReal hb₂b.le
    have hab_le : ab ≤ a_hi := ENNReal.ofReal_le_ofReal hb_mem.2
    have hB₁ : basePayoff expTech F₂ c₂ σ₂ ab ≤ basePayoff expTech F₂ c₂ σ₂ a₂ :=
      (strictAnti_basePayoff hc₂ heq.2.1).antitone ha₂_le
    have hB₂ : δ₀ ≤ basePayoff expTech F₂ c₂ σ₂ a' - basePayoff expTech F₂ c₂ σ₂ a₂ :=
      basePayoff_sub_ge (F := F₂) hc₂ heq.2.1 ha'_lt.le
    have hW_pt : ∀ y, winActionWeight expTech a_hi (σ₂ y) - winActionWeight expTech a' (σ₂ y) ≤
        (E n).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ E n
      · rw [indicator_of_mem hy]
        linarith [(winActionWeight_mem_Icc expTech a_hi (σ₂ y)).2,
          (winActionWeight_mem_Icc expTech a' (σ₂ y)).1]
      · rw [indicator_of_notMem hy]
        have hy' : ¬ (a' ≤ σ₂ y ∧ σ₂ y ≤ a_hi) := hy
        rw [not_and_or, not_le, not_le] at hy'
        rcases hy' with hlt | hgt
        · have hlt_hi : σ₂ y < a_hi := lt_trans hlt (lt_of_lt_of_le ha'_lt
            (le_trans ha₂_le hab_le))
          simp [winActionWeight, hlt, hlt_hi]
        · have hgt' : a' < σ₂ y := lt_of_le_of_lt (le_trans ha'_lt.le
            (le_trans ha₂_le hab_le)) hgt
          unfold winActionWeight
          rw [if_neg (not_lt.mpr hgt.le), if_neg hgt.ne, if_neg (not_lt.mpr hgt'.le),
            if_neg hgt'.ne, sub_self]
    have hW_int :
        ∫ y, (winActionWeight expTech a_hi (σ₂ y) - winActionWeight expTech a' (σ₂ y)) ∂F₂.μ ≤
          F₂.μ.real (E n) := by
      calc ∫ y, (winActionWeight expTech a_hi (σ₂ y) - winActionWeight expTech a' (σ₂ y)) ∂F₂.μ
        _ ≤ ∫ y, (E n).indicator (fun _ ↦ (1 : ℝ)) y ∂F₂.μ :=
          integral_mono ((integrable_winActionWeight expTech F₂ heq.2.1 a_hi).sub
            (integrable_winActionWeight expTech F₂ heq.2.1 a'))
            ((integrable_const _).indicator (hE_meas n)) hW_pt
        _ = F₂.μ.real (E n) := by
          rw [integral_indicator_const _ (hE_meas n), smul_eq_mul, mul_one]
    have hW_hi :
        winPayoff expTech F₂ c₂ σ₂ a_hi - winPayoff expTech F₂ c₂ σ₂ a' ≤ c₂ * F₂.μ.real (E n) := by
      unfold winPayoff
      rw [← mul_sub, ← integral_sub (integrable_winActionWeight expTech F₂ heq.2.1 a_hi)
        (integrable_winActionWeight expTech F₂ heq.2.1 a')]
      exact mul_le_mul_of_nonneg_left hW_int hc₂.1.le
    have hW_ab : winPayoff expTech F₂ c₂ σ₂ ab ≤ winPayoff expTech F₂ c₂ σ₂ a_hi :=
      monotone_winPayoff hc₂ heq.2.1 hab_le
    have hW_nonneg : 0 ≤ winPayoff expTech F₂ c₂ σ₂ ab - winPayoff expTech F₂ c₂ σ₂ a' := by
      linarith [monotone_winPayoff (F := F₂) hc₂ heq.2.1 (le_trans ha'_lt.le ha₂_le)]
    have hθW : θ * (winPayoff expTech F₂ c₂ σ₂ ab - winPayoff expTech F₂ c₂ σ₂ a') ≤
        M * c₂ * F₂.μ.real (E n) := by
      calc θ * (winPayoff expTech F₂ c₂ σ₂ ab - winPayoff expTech F₂ c₂ σ₂ a')
        _ ≤ M * (winPayoff expTech F₂ c₂ σ₂ ab - winPayoff expTech F₂ c₂ σ₂ a') :=
          mul_le_mul_of_nonneg_right hθM hW_nonneg
        _ ≤ M * (c₂ * F₂.μ.real (E n)) :=
          mul_le_mul_of_nonneg_left (by linarith) hM.le
        _ = M * c₂ * F₂.μ.real (E n) := by ring
    have hbr := heq.2.2.1 θ hθ a'
    rw [h_eq, perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ a' heq.2.1,
      perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ ab heq.2.1] at hbr
    linarith

private lemma no_pos_atom_of_twoRateEq {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {b : ℝ} (hb : 0 < b) :
    F₂.μ {y | σ₂ y = ENNReal.ofReal b} = 0 := by
  by_contra hne
  let ab := ENNReal.ofReal b
  let A := {y : ℝ | σ₂ y = ab}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun heq.2.1 measurable_const
  have hp_pos : 0 < F₂.μ.real A := ENNReal.toReal_pos hne (measure_ne_top F₂.μ A)
  have hsurv_half_lt : expTech.survivalFn (b / 2) < 1 := by
    rw [← expTech.survivalFn_of_nonpos le_rfl]
    exact expTech.strictAntiOn_survivalFn ⟨le_rfl, le_top⟩ ⟨(half_pos hb).le, le_top⟩ (half_pos hb)
  let θ_star := (1 - c₂) * (1 - expTech.survivalFn (b / 2)) / c₂
  have hθ_star_pos : 0 < θ_star :=
    div_pos (mul_pos (sub_pos.mpr hc₂.2) (sub_pos.mpr hsurv_half_lt)) hc₂.1
  have hθ_lb : ∀ θ ∈ F₁.posSupportInterval, b / 2 ≤ realStrat σ₁ θ → θ_star ≤ θ := by
    intro θ hθ h_half
    have hθ_nonneg : 0 ≤ θ := le_trans F₁.θMin_nonneg hθ.1.le
    have ha_ge : ENNReal.ofReal (b / 2) ≤ σ₁ θ := by
      rw [← ofReal_realStrat hc₂ heq hθ]
      exact ENNReal.ofReal_le_ofReal h_half
    have hB_le :
        basePayoff expTech F₂ c₂ σ₂ (σ₁ θ) ≤ c₂ + (1 - c₂) * expTech.survivalFn (b / 2) := by
      have h1 : basePayoff expTech F₂ c₂ σ₂ (σ₁ θ) ≤
          basePayoff expTech F₂ c₂ σ₂ (ENNReal.ofReal (b / 2)) :=
        (strictAnti_basePayoff hc₂ heq.2.1).antitone ha_ge
      have h2 : basePayoff expTech F₂ c₂ σ₂ (ENNReal.ofReal (b / 2)) ≤
          c₂ + (1 - c₂) * expTech.survivalFn (b / 2) := by
        unfold basePayoff
        have hint :
            ∫ y, baseActionPayoff expTech (ENNReal.ofReal (b / 2)) (σ₂ y) ∂F₂.μ ≤ 1 := by
          calc ∫ y, baseActionPayoff expTech (ENNReal.ofReal (b / 2)) (σ₂ y) ∂F₂.μ
            _ ≤ ∫ _, (1 : ℝ) ∂F₂.μ := integral_mono
              (integrable_baseActionPayoff expTech F₂ heq.2.1 _) (integrable_const 1)
              fun y ↦ (baseActionPayoff_mem_Icc expTech _ _).2
            _ = 1 := by simp [probReal_univ]
        have hsurv_half :
            expTech.extSurvivalFn (ENNReal.ofReal (b / 2)) = expTech.survivalFn (b / 2) := by
          simp [EscalationTech.extSurvivalFn, le_of_lt (half_pos hb)]
        rw [hsurv_half]
        nlinarith [hc₂.1]
      linarith
    have hW_le : winPayoff expTech F₂ c₂ σ₂ (σ₁ θ) ≤ c₂ := by
      unfold winPayoff
      have hint : ∫ y, winActionWeight expTech (σ₁ θ) (σ₂ y) ∂F₂.μ ≤ 1 := by
        calc ∫ y, winActionWeight expTech (σ₁ θ) (σ₂ y) ∂F₂.μ
          _ ≤ ∫ _, (1 : ℝ) ∂F₂.μ := integral_mono
            (integrable_winActionWeight expTech F₂ heq.2.1 _) (integrable_const 1)
            fun y ↦ (winActionWeight_mem_Icc expTech _ _).2
          _ = 1 := by simp [probReal_univ]
      nlinarith [hc₂.1]
    have hbr0 := heq.2.2.1 θ hθ 0
    rw [perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ 0 heq.2.1,
      perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ (σ₁ θ) heq.2.1,
      basePayoff_zero] at hbr0
    have hW0_nonneg : 0 ≤ θ * winPayoff expTech F₂ c₂ σ₂ 0 :=
      mul_nonneg hθ_nonneg (winPayoff_mem_Icc F₂ hc₂ σ₂ 0).1
    have hθW_le : θ * winPayoff expTech F₂ c₂ σ₂ (σ₁ θ) ≤ θ * c₂ :=
      mul_le_mul_of_nonneg_left hW_le hθ_nonneg
    exact (div_le_iff₀ hc₂.1).mpr (by linarith)
  let δ_tol := θ_star * c₂ * ((1 / 2) * expTech.survivalFn b) * F₂.μ.real A
  have hδ_pos : 0 < δ_tol :=
    mul_pos
      (mul_pos (mul_pos hθ_star_pos hc₂.1) (mul_pos (by norm_num) (expTech_survivalFn_pos b)))
      hp_pos
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    (expTech.continuous_survivalFn.continuousAt (x := b)) (δ_tol / 2) (half_pos hδ_pos)
  let δ := min (b / 2) (r / 2)
  have hδ_gt : 0 < δ := lt_min (half_pos hb) (half_pos hr_pos)
  let ε := r / 2
  have hε_gt : 0 < ε := half_pos hr_pos
  have hno_mem : ∀ θ ∈ F₁.posSupportInterval, realStrat σ₁ θ ∉ Ioc (b - δ) b := by
    intro θ hθ hmem
    have h_half : b / 2 ≤ realStrat σ₁ θ := by
      have : δ ≤ b / 2 := min_le_left _ _
      linarith [hmem.1]
    have hθ_ge : θ_star ≤ θ := hθ_lb θ hθ h_half
    let a := σ₁ θ
    let a_ε := ENNReal.ofReal (b + ε)
    have ha_eq : a = ENNReal.ofReal (realStrat σ₁ θ) := (ofReal_realStrat hc₂ heq hθ).symm
    have ha_le_ab : a ≤ ab := by rw [ha_eq]; exact ENNReal.ofReal_le_ofReal hmem.2
    have hab_lt_aε : ab < a_ε :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.le).mpr (by linarith)
    have ha_lt_aε : a < a_ε := lt_of_le_of_lt ha_le_ab hab_lt_aε
    have hsurv_ab : expTech.extSurvivalFn ab = expTech.survivalFn b := by
      simp [ab, EscalationTech.extSurvivalFn, hb.le]
    have hW_pt : ∀ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ≤
        winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y) := by
      intro y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        have hy_eq : σ₂ y = ab := hy
        rw [hy_eq]
        have hw_hi : winActionWeight expTech a_ε ab = expTech.survivalFn b := by
          simp [winActionWeight, hab_lt_aε, hsurv_ab]
        have hw_lo : winActionWeight expTech a ab ≤ (1 / 2) * expTech.survivalFn b := by
          unfold winActionWeight
          rw [if_neg (not_lt.mpr ha_le_ab)]
          split_ifs with heq_a
          · rw [heq_a, hsurv_ab]
          · linarith [expTech_survivalFn_pos b]
        linarith
      · rw [indicator_of_notMem hy]
        linarith [monotone_winActionWeight expTech (σ₂ y) ha_lt_aε.le]
    have hW_int : F₂.μ.real A * ((1 / 2) * expTech.survivalFn b) ≤
        ∫ y, (winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y)) ∂F₂.μ := by
      calc F₂.μ.real A * ((1 / 2) * expTech.survivalFn b)
        _ = ∫ y, A.indicator (fun _ ↦ (1 / 2) * expTech.survivalFn b) y ∂F₂.μ := by
          rw [integral_indicator_const _ hA_meas, smul_eq_mul]
        _ ≤ ∫ y, (winActionWeight expTech a_ε (σ₂ y) - winActionWeight expTech a (σ₂ y)) ∂F₂.μ :=
          integral_mono ((integrable_const _).indicator hA_meas)
            ((integrable_winActionWeight expTech F₂ heq.2.1 a_ε).sub
              (integrable_winActionWeight expTech F₂ heq.2.1 a)) hW_pt
    have hW_diff_nonneg : 0 ≤ winPayoff expTech F₂ c₂ σ₂ a_ε - winPayoff expTech F₂ c₂ σ₂ a :=
      sub_nonneg.mpr (monotone_winPayoff hc₂ heq.2.1 ha_lt_aε.le)
    have hW : δ_tol ≤ θ * (winPayoff expTech F₂ c₂ σ₂ a_ε - winPayoff expTech F₂ c₂ σ₂ a) := by
      have hcW : c₂ * (F₂.μ.real A * ((1 / 2) * expTech.survivalFn b)) ≤
          winPayoff expTech F₂ c₂ σ₂ a_ε - winPayoff expTech F₂ c₂ σ₂ a := by
        unfold winPayoff
        rw [← mul_sub, ← integral_sub (integrable_winActionWeight expTech F₂ heq.2.1 a_ε)
          (integrable_winActionWeight expTech F₂ heq.2.1 a)]
        exact mul_le_mul_of_nonneg_left hW_int hc₂.1.le
      calc δ_tol
        _ ≤ θ_star * (winPayoff expTech F₂ c₂ σ₂ a_ε - winPayoff expTech F₂ c₂ σ₂ a) := by
          have := mul_le_mul_of_nonneg_left hcW hθ_star_pos.le
          unfold δ_tol; linarith
        _ ≤ θ * (winPayoff expTech F₂ c₂ σ₂ a_ε - winPayoff expTech F₂ c₂ σ₂ a) :=
          mul_le_mul_of_nonneg_right hθ_ge hW_diff_nonneg
    have hd_lo : dist (b - δ) b < r := by
      have hδ_le_r : δ ≤ r / 2 := min_le_right _ _
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_gt]; linarith
    have hd_hi : dist (b + ε) b < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_gt]; dsimp only [ε]; linarith
    have hsurv_lo := abs_lt.mp (by simpa [Real.dist_eq] using hr hd_lo)
    have hsurv_hi := abs_lt.mp (by simpa [Real.dist_eq] using hr hd_hi)
    have hsurv_a : expTech.extSurvivalFn a ≤ expTech.survivalFn (b - δ) := by
      rw [ha_eq]
      have h_nonneg : 0 ≤ realStrat σ₁ θ := ENNReal.toReal_nonneg
      have hbδ_nonneg : 0 ≤ b - δ := by have : δ ≤ b / 2 := min_le_left _ _; linarith
      simp only [EscalationTech.extSurvivalFn, ENNReal.ofReal_ne_top, ↓reduceIte,
        ENNReal.toReal_ofReal h_nonneg]
      exact expTech.strictAntiOn_survivalFn.antitoneOn ⟨hbδ_nonneg, le_top⟩
        ⟨h_nonneg, le_top⟩ hmem.1.le
    have hsurv_aε : expTech.extSurvivalFn a_ε = expTech.survivalFn (b + ε) := by
      simp [a_ε, EscalationTech.extSurvivalFn, show 0 ≤ b + ε by linarith]
    have hB : -δ_tol < basePayoff expTech F₂ c₂ σ₂ a_ε - basePayoff expTech F₂ c₂ σ₂ a := by
      have hge := basePayoff_sub_ge_extSurvivalFn (F := F₂) hc₂ heq.2.1 ha_lt_aε.le
      rw [hsurv_aε] at hge
      linarith
    have hbr := heq.2.2.1 θ hθ a_ε
    rw [perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ a_ε heq.2.1,
      perturbedInterimPayoff_eq_quasilinear expTech F₂ c₂ θ a heq.2.1] at hbr
    linarith
  have hbδ_nonneg : 0 ≤ b - δ := by have : δ ≤ b / 2 := min_le_left _ _; linarith
  have hσ₁_null : F₁.μ {x | ENNReal.ofReal (b - δ) < σ₁ x ∧ σ₁ x ≤ ab} = 0 := by
    refine measure_mono_null (fun x hx ↦ show x ∈ F₁.posSupportIntervalᶜ from ?_)
      F₁.measure_compl_posSupportInterval
    intro hx_mem
    simp only [mem_ofPred_eq] at hx
    rw [← ofReal_realStrat hc₂ heq hx_mem] at hx
    have hlt : b - δ < realStrat σ₁ x :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hbδ_nonneg).mp hx.1
    have hle : realStrat σ₁ x ≤ b := (ENNReal.ofReal_le_ofReal_iff hb.le).mp hx.2
    exact hno_mem x hx_mem ⟨hlt, hle⟩
  have hA_sub : A ⊆ F₂.posSupportIntervalᶜ := by
    intro y hy hy_mem
    exact no_bestResponse_of_measure_Ioc_eq_zero hc₁ (isTwoRatePerturbedEquilibrium_symm heq)
      hbδ_nonneg (by linarith) hσ₁_null hy_mem hy
  exact hne (measure_mono_null hA_sub F₂.measure_compl_posSupportInterval)

private lemma measure_Ioo_ne_zero (F : RegularValueDist) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ F.supportInterval) (hx₂ : x₂ ∈ F.supportInterval) (hlt : x₁ < x₂) :
    F.μ (Ioo x₁ x₂) ≠ 0 := by
  let m := (x₁ + x₂) / 2
  have hm_in : m ∈ Ioo x₁ x₂ := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hm_supp : m ∈ Measure.support F.μ := by
    rw [F.support_eq]
    exact ⟨le_trans hx₁.1 hm_in.1.le, (ENNReal.ofReal_le_ofReal hm_in.2.le).trans hx₂.2⟩
  exact ((Measure.mem_support_iff_forall m).mp hm_supp (Ioo x₁ x₂)
    (Ioo_mem_nhds hm_in.1 hm_in.2)).ne'

private lemma strictMono_of_pos_realStrat {F₁ F₂ : RegularValueDist}
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ F₁.posSupportInterval) (hx₂ : x₂ ∈ F₁.posSupportInterval)
    (hpos : 0 < realStrat σ₁ x₁) (hlt : x₁ < x₂) :
    realStrat σ₁ x₁ < realStrat σ₁ x₂ := by
  have hle := monotoneOn_realStrat hc₂ heq hx₁ hx₂ hlt.le
  rcases hle.lt_or_eq with h | heq_b
  · exact h
  · exfalso
    let b := realStrat σ₁ x₁
    have hsub : Ioo x₁ x₂ ⊆ {y | σ₁ y = ENNReal.ofReal b} := by
      intro y hy
      have hy_mem : y ∈ F₁.posSupportInterval :=
        ⟨lt_trans hx₁.1 hy.1, (ENNReal.ofReal_le_ofReal hy.2.le).trans hx₂.2⟩
      have h1 := monotoneOn_realStrat hc₂ heq hx₁ hy_mem hy.1.le
      have h2 := monotoneOn_realStrat hc₂ heq hy_mem hx₂ hy.2.le
      have hy_eq : realStrat σ₁ y = b := by dsimp only [b]; linarith
      simp only [mem_ofPred_eq]
      rw [← ofReal_realStrat hc₂ heq hy_mem, hy_eq]
    exact measure_Ioo_ne_zero F₁ ⟨hx₁.1.le, hx₁.2⟩ ⟨hx₂.1.le, hx₂.2⟩ hlt
      (measure_mono_null hsub
        (no_pos_atom_of_twoRateEq hc₂ hc₁ (isTwoRatePerturbedEquilibrium_symm heq) hpos))

private def eqSupAction (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ x ∈ F.posSupportInterval, σ x

private lemma eqSupAction_eq {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    eqSupAction F₁ σ₁ = eqSupAction F₂ σ₂ := by
  have hle : ∀ {D₁ D₂ : RegularValueDist} {d₁ d₂ : ℝ} {s₁ s₂ : ℝ → ℝ≥0∞},
      d₂ ∈ Ioo (0 : ℝ) 1 →
      IsTwoRatePerturbedEquilibrium expTech D₁ D₂ d₁ d₂ s₁ s₂ →
      eqSupAction D₁ s₁ ≤ eqSupAction D₂ s₂ := by
    intro D₁ D₂ d₁ d₂ s₁ s₂ hd₂ hs
    refine iSup₂_le fun x hx ↦ ?_
    by_contra! hgt
    let S₂ := eqSupAction D₂ s₂
    have hx_lt_top : s₁ x < ⊤ := twoRateEq_strategy_lt_top hd₂ hs hx
    have hS₂_ne_top : S₂ ≠ ⊤ := (lt_trans hgt hx_lt_top).ne
    let b₁ := S₂.toReal
    let b₂ := realStrat s₁ x
    have hb₁_nn : 0 ≤ b₁ := ENNReal.toReal_nonneg
    have hS₂_eq : ENNReal.ofReal b₁ = S₂ := ENNReal.ofReal_toReal hS₂_ne_top
    have hs₁_eq : ENNReal.ofReal b₂ = s₁ x := ofReal_realStrat hd₂ hs hx
    have hb_lt : b₁ < b₂ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁_nn).mp
      (by rwa [hS₂_eq, hs₁_eq])
    have hnull : D₂.μ {y | ENNReal.ofReal b₁ < s₂ y ∧ s₂ y ≤ ENNReal.ofReal b₂} = 0 := by
      refine measure_mono_null (fun y hy ↦ show y ∈ D₂.posSupportIntervalᶜ from ?_)
        D₂.measure_compl_posSupportInterval
      intro hy_mem
      have hle_sup : s₂ y ≤ ENNReal.ofReal b₁ :=
        hS₂_eq.symm ▸ le_iSup₂ (f := fun z _ ↦ s₂ z) y hy_mem
      exact not_le_of_gt hy.1 hle_sup
    exact no_bestResponse_of_measure_Ioc_eq_zero hd₂ hs hb₁_nn hb_lt hnull hx hs₁_eq.symm
  exact le_antisymm (hle hc₂ heq) (hle hc₁ (isTwoRatePerturbedEquilibrium_symm heq))

private lemma eqSupAction_pos {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    0 < eqSupAction F₁ σ₁ := by
  rcases (zero_le : (0 : ℝ≥0∞) ≤ eqSupAction F₁ σ₁).eq_or_lt with h0 | hpos
  · exfalso
    have h0₁ : eqSupAction F₁ σ₁ = 0 := h0.symm
    have h0₂ : eqSupAction F₂ σ₂ = 0 := by rw [← eqSupAction_eq hc₁ hc₂ heq, h0₁]
    let x₀ := F₁.quantileFn (1 / 2)
    have hx₀_int := F₁.quantileFn_mem_interiorInterval (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hx₀_pos : x₀ ∈ F₁.posSupportInterval := ⟨hx₀_int.1, hx₀_int.2.le⟩
    have hσ₁_x₀ : σ₁ x₀ = ENNReal.ofReal 0 := by
      have hle : σ₁ x₀ ≤ 0 := h0₁ ▸ le_iSup₂ (f := fun z _ ↦ σ₁ z) x₀ hx₀_pos
      simp [nonpos_iff_eq_zero.mp hle]
    have hsub : F₂.posSupportInterval ⊆ {y | σ₂ y = ENNReal.ofReal 0} := by
      intro y hy
      have hle : σ₂ y ≤ 0 := h0₂ ▸ le_iSup₂ (f := fun z _ ↦ σ₂ z) y hy
      simp [nonpos_iff_eq_zero.mp hle]
    have h_atom := no_bestResponse_of_opponent_atom hc₂ heq le_rfl hx₀_pos hσ₁_x₀
    have huniv : F₂.μ univ = 0 := by
      rw [← union_compl_self F₂.posSupportInterval]
      exact measure_union_null (measure_mono_null hsub h_atom) F₂.measure_compl_posSupportInterval
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  · exact hpos

private lemma image_realStrat_inter_Ioc_nonempty_of_le
    {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    {σ₁ σ₂ : ℝ → ℝ≥0∞} (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂)
    {θ_hi : ℝ} (hθ_hi : θ_hi ∈ F₁.posSupportInterval) {b₁ b₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂) (hb₂ : b₂ ≤ realStrat σ₁ θ_hi) :
    ((realStrat σ₁ '' Ioc F₁.θMin θ_hi) ∩ Ioc b₁ b₂).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hhi_mem : θ_hi ∈ Ioc F₁.θMin θ_hi := ⟨hθ_hi.1, le_rfl⟩
  let B := {b : ℝ | b₁ < b ∧ b ∈ realStrat σ₁ '' Ioc F₁.θMin θ_hi}
  have hB_nonempty : B.Nonempty :=
    ⟨realStrat σ₁ θ_hi, lt_of_lt_of_le hb hb₂, ⟨θ_hi, hhi_mem, rfl⟩⟩
  have hB_lb : ∀ b ∈ B, b₂ ≤ b := by
    intro b hbB
    by_contra! hlt
    have hmem : b ∈ (realStrat σ₁ '' Ioc F₁.θMin θ_hi) ∩ Ioc b₁ b₂ := ⟨hbB.2, hbB.1, hlt.le⟩
    rw [hemp] at hmem
    exact hmem
  have hB_bdd : BddBelow B := ⟨b₂, hB_lb⟩
  let b_star := sInf B
  have hb₂_le_star : b₂ ≤ b_star := le_csInf hB_nonempty hB_lb
  have hb₁_lt_star : b₁ < b_star := lt_of_lt_of_le hb hb₂_le_star
  have hb_star_pos : 0 < b_star := lt_of_le_of_lt hb₁ hb₁_lt_star
  have hstar_le_hi : b_star ≤ realStrat σ₁ θ_hi :=
    csInf_le hB_bdd ⟨lt_of_lt_of_le hb hb₂, ⟨θ_hi, hhi_mem, rfl⟩⟩
  have hσ₁_null : F₁.μ {x | ENNReal.ofReal b₁ < σ₁ x ∧ σ₁ x ≤ ENNReal.ofReal b_star} = 0 := by
    have hsub : {x | ENNReal.ofReal b₁ < σ₁ x ∧ σ₁ x ≤ ENNReal.ofReal b_star} ⊆
        F₁.posSupportIntervalᶜ ∪ {x | σ₁ x = ENNReal.ofReal b_star} := by
      intro x hx
      by_cases hx_mem : x ∈ F₁.posSupportInterval
      · right
        simp only [mem_ofPred_eq] at hx ⊢
        rw [← ofReal_realStrat hc₂ heq hx_mem] at hx ⊢
        have hlt : b₁ < realStrat σ₁ x :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mp hx.1
        have hle : realStrat σ₁ x ≤ b_star :=
          (ENNReal.ofReal_le_ofReal_iff hb_star_pos.le).mp hx.2
        have hge : b_star ≤ realStrat σ₁ x := by
          rcases le_or_gt x θ_hi with hx_le | hx_gt
          · exact csInf_le hB_bdd ⟨hlt, ⟨x, ⟨hx_mem.1, hx_le⟩, rfl⟩⟩
          · exact hstar_le_hi.trans (monotoneOn_realStrat hc₂ heq hθ_hi hx_mem hx_gt.le)
        rw [le_antisymm hle hge]
      · exact Or.inl hx_mem
    exact measure_mono_null hsub (measure_union_null F₁.measure_compl_posSupportInterval
      (no_pos_atom_of_twoRateEq hc₂ hc₁ (isTwoRatePerturbedEquilibrium_symm heq) hb_star_pos))
  have hσ₂_null : F₂.μ {y | ENNReal.ofReal b₁ < σ₂ y ∧ σ₂ y ≤ ENNReal.ofReal b_star} = 0 := by
    refine measure_mono_null (fun y hy ↦ show y ∈ F₂.posSupportIntervalᶜ from ?_)
      F₂.measure_compl_posSupportInterval
    intro hy_mem
    simp only [mem_ofPred_eq] at hy
    rw [← ofReal_realStrat hc₁ (isTwoRatePerturbedEquilibrium_symm heq) hy_mem] at hy
    have hlt : b₁ < realStrat σ₂ y :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb₁).mp hy.1
    have hle : realStrat σ₂ y ≤ b_star :=
      (ENNReal.ofReal_le_ofReal_iff hb_star_pos.le).mp hy.2
    have hnull_sub : F₁.μ {z | ENNReal.ofReal b₁ < σ₁ z ∧
        σ₁ z ≤ ENNReal.ofReal (realStrat σ₂ y)} = 0 :=
      measure_mono_null
        (fun z (hz : ENNReal.ofReal b₁ < σ₁ z ∧ σ₁ z ≤ ENNReal.ofReal (realStrat σ₂ y)) ↦
          (⟨hz.1, le_trans hz.2 (ENNReal.ofReal_le_ofReal hle)⟩ :
            ENNReal.ofReal b₁ < σ₁ z ∧ σ₁ z ≤ ENNReal.ofReal b_star))
        hσ₁_null
    exact no_bestResponse_of_measure_Ioc_eq_zero hc₁ (isTwoRatePerturbedEquilibrium_symm heq)
      hb₁ hlt hnull_sub hy_mem
      (ofReal_realStrat hc₁ (isTwoRatePerturbedEquilibrium_symm heq) hy_mem).symm
  have hθ_hi_pos : 0 < θ_hi := F₁.θMin_nonneg.trans_lt hθ_hi.1
  obtain ⟨ε, hε_pos, hno⟩ := exists_gt_no_bestResponse_of_measure_Ioc_eq_zero hc₂ heq
    hθ_hi_pos hb₁ hb₁_lt_star hσ₂_null
  obtain ⟨b, hbB, hb_lt⟩ := exists_lt_of_csInf_lt hB_nonempty
    (show b_star < b_star + ε by linarith)
  obtain ⟨θ, hθ_Ioc, rfl⟩ := hbB.2
  have hθ_pos_supp : θ ∈ F₁.posSupportInterval :=
    ⟨hθ_Ioc.1, (ENNReal.ofReal_le_ofReal hθ_Ioc.2).trans hθ_hi.2⟩
  exact hno θ hθ_pos_supp hθ_Ioc.2 (realStrat σ₁ θ) ⟨hbB.1, hb_lt.le⟩
    (ofReal_realStrat hc₂ heq hθ_pos_supp).symm

private lemma continuousOn_of_monotoneOn_of_dense_Ioc {α β : ℝ} (hαβ : α ≤ β) {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Icc α β))
    (hdense : ∀ b₁ b₂, g α ≤ b₁ → b₁ < b₂ → b₂ ≤ g β → ((g '' Icc α β) ∩ Ioc b₁ b₂).Nonempty) :
    ContinuousOn g (Icc α β) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have h_hi : ∃ δ₁ > 0, ∀ y ∈ Icc α β, y < x + δ₁ → g y < g x + ε := by
    by_cases htop : g β < g x + ε
    · exact ⟨1, one_pos, fun y hy _ ↦ lt_of_le_of_lt (hmono hy ⟨hαβ, le_rfl⟩ hy.2) htop⟩
    · push Not at htop
      have hgx_ge : g α ≤ g x := hmono ⟨le_rfl, hαβ⟩ hx hx.1
      obtain ⟨_, ⟨⟨x_hi, hx_hi, rfl⟩, hmem⟩⟩ :=
        hdense (g x) (g x + ε / 2) hgx_ge (by linarith) (by linarith)
      have hx_lt : x < x_hi := by
        by_contra! hle
        linarith [hmono hx_hi hx hle, hmem.1]
      refine ⟨x_hi - x, sub_pos.mpr hx_lt, fun y hy hy_lt ↦ ?_⟩
      linarith [hmono hy hx_hi (by linarith : y ≤ x_hi), hmem.2]
  have h_lo : ∃ δ₂ > 0, ∀ y ∈ Icc α β, x - δ₂ < y → g x - ε < g y := by
    by_cases hbot : g x - ε < g α
    · exact ⟨1, one_pos, fun y hy _ ↦ lt_of_lt_of_le hbot (hmono ⟨le_rfl, hαβ⟩ hy hy.1)⟩
    · push Not at hbot
      have hgx_le : g x ≤ g β := hmono hx ⟨hαβ, le_rfl⟩ hx.2
      obtain ⟨_, ⟨⟨x_lo, hx_lo, rfl⟩, hmem⟩⟩ :=
        hdense (g x - 2 * ε / 3) (g x - ε / 3) (by linarith) (by linarith) (by linarith)
      have hx_gt : x_lo < x := by
        by_contra! hge
        linarith [hmono hx hx_lo hge, hmem.2]
      refine ⟨x - x_lo, sub_pos.mpr hx_gt, fun y hy hy_gt ↦ ?_⟩
      linarith [hmono hx_lo hy (by linarith : x_lo ≤ y), hmem.1]
  obtain ⟨δ₁, hδ₁, h₁⟩ := h_hi
  obtain ⟨δ₂, hδ₂, h₂⟩ := h_lo
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hd := abs_lt.mp hdist
  have hd₁ : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have hd₂ : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  exact abs_lt.mpr ⟨by linarith [h₂ y hy (by linarith)], by linarith [h₁ y hy (by linarith)]⟩

private def extRealStrat (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  if x = F.θMin then 0 else realStrat σ x

private lemma extRealStrat_θMin (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) :
    extRealStrat F σ F.θMin = 0 :=
  if_pos rfl

private lemma extRealStrat_of_gt_θMin {F : RegularValueDist} {σ : ℝ → ℝ≥0∞} {x : ℝ}
    (hx : F.θMin < x) :
    extRealStrat F σ x = realStrat σ x :=
  if_neg hx.ne'

private lemma extRealStrat_nonneg (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) (x : ℝ) :
    0 ≤ extRealStrat F σ x := by
  unfold extRealStrat
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

private lemma monotoneOn_extRealStrat {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    MonotoneOn (extRealStrat F₁ σ₁) F₁.supportInterval := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with hmin | hx_gt
  · rw [← hmin, extRealStrat_θMin]
    exact extRealStrat_nonneg F₁ σ₁ y
  · have hy_gt : F₁.θMin < y := lt_of_lt_of_le hx_gt hxy
    rw [extRealStrat_of_gt_θMin hx_gt, extRealStrat_of_gt_θMin hy_gt]
    exact monotoneOn_realStrat hc₂ heq ⟨hx_gt, hx.2⟩ ⟨hy_gt, hy.2⟩ hxy

private lemma continuousOn_extRealStrat_Icc {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {β : ℝ}
    (hβ : β ∈ F₁.posSupportInterval) :
    ContinuousOn (extRealStrat F₁ σ₁) (Icc F₁.θMin β) := by
  have hsub : Icc F₁.θMin β ⊆ F₁.supportInterval :=
    fun x hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans hβ.2⟩
  refine continuousOn_of_monotoneOn_of_dense_Ioc hβ.1.le
    ((monotoneOn_extRealStrat hc₂ heq).mono hsub) fun b₁ b₂ hb₁ hb hb₂ ↦ ?_
  rw [extRealStrat_θMin] at hb₁
  rw [extRealStrat_of_gt_θMin hβ.1] at hb₂
  obtain ⟨_, ⟨⟨θ, hθ, rfl⟩, hb_mem⟩⟩ :=
    image_realStrat_inter_Ioc_nonempty_of_le hc₁ hc₂ heq hβ hb₁ hb hb₂
  exact ⟨realStrat σ₁ θ, ⟨θ, ⟨hθ.1.le, hθ.2⟩, extRealStrat_of_gt_θMin hθ.1⟩, hb_mem⟩

private lemma continuousOn_extRealStrat {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    ContinuousOn (extRealStrat F₁ σ₁) F₁.supportInterval := by
  by_cases htop : F₁.θMax = ⊤
  · have hsupp : F₁.supportInterval = Ici F₁.θMin := by
      ext z; simp [RegularValueDist.supportInterval, htop]
    rw [hsupp]
    intro x hx
    let β := x + 1
    have hβ : β ∈ F₁.posSupportInterval := ⟨by linarith [mem_Ici.mp hx], htop ▸ le_top⟩
    have hcont := continuousOn_extRealStrat_Icc hc₁ hc₂ heq hβ x ⟨hx, by dsimp [β]; linarith⟩
    refine hcont.mono_of_mem_nhdsWithin ?_
    have hsub : Ici F₁.θMin ∩ Iio β ⊆ Icc F₁.θMin β := fun z hz ↦ ⟨hz.1, hz.2.le⟩
    exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one x))) hsub
  · have hlt_max : F₁.θMin < F₁.θMax.toReal := by
      by_contra hge
      exact not_le_of_gt F₁.θMin_lt_θMax
        ((ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hge)))
    have hsupp : F₁.supportInterval = Icc F₁.θMin F₁.θMax.toReal := by
      ext z
      simp only [RegularValueDist.supportInterval, mem_ofPred_eq, mem_Icc, and_congr_right_iff]
      intro hz
      refine ⟨fun h ↦ ?_,
        fun h ↦ (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal htop)⟩
      simpa [ENNReal.toReal_ofReal (F₁.θMin_nonneg.trans hz)] using ENNReal.toReal_mono htop h
    rw [hsupp]
    exact continuousOn_extRealStrat_Icc hc₁ hc₂ heq ⟨hlt_max, (ENNReal.ofReal_toReal htop).le⟩

private def eqRankExposure (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) (u : ℝ) : ℝ :=
  extRealStrat F σ (F.quantileFn u)

private lemma eqRankExposure_zero (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) :
    eqRankExposure F σ 0 = 0 := by
  simp [eqRankExposure, F.quantileFn_zero, extRealStrat_θMin]

private lemma eqRankExposure_nonneg (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) (u : ℝ) :
    0 ≤ eqRankExposure F σ u :=
  extRealStrat_nonneg F σ _

private lemma ofReal_eqRankExposure_of_mem_Ioo {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (eqRankExposure F₁ σ₁ u) = σ₁ (F₁.quantileFn u) := by
  have hq := F₁.quantileFn_mem_interiorInterval hu
  rw [eqRankExposure, extRealStrat_of_gt_θMin hq.1]
  exact ofReal_realStrat hc₂ heq ⟨hq.1, hq.2.le⟩

private lemma continuousOn_eqRankExposure {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    ContinuousOn (eqRankExposure F₁ σ₁) (Ico (0 : ℝ) 1) :=
  (continuousOn_extRealStrat hc₁ hc₂ heq).comp F₁.continuousOn_quantileFn fun _ hu ↦
    ⟨(F₁.quantileFn_mem_halfOpenSupport hu).1, (F₁.quantileFn_mem_halfOpenSupport hu).2.le⟩

private lemma monotoneOn_eqRankExposure {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    MonotoneOn (eqRankExposure F₁ σ₁) (Ico (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  have hq₁ := F₁.quantileFn_mem_halfOpenSupport hu₁
  have hq₂ := F₁.quantileFn_mem_halfOpenSupport hu₂
  exact monotoneOn_extRealStrat hc₂ heq ⟨hq₁.1, hq₁.2.le⟩ ⟨hq₂.1, hq₂.2.le⟩
    (F₁.strictMonoOn_quantileFn.monotoneOn hu₁ hu₂ hle)

private lemma tendsto_ofReal_eqRankExposure {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    Tendsto (fun u ↦ ENNReal.ofReal (eqRankExposure F₁ σ₁ u)) (𝓝[<] 1)
      (𝓝 (eqSupAction F₁ σ₁)) := by
  by_cases htop : F₁.θMax = ⊤
  · refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨x, ha'⟩ := lt_iSup_iff.mp ha
      obtain ⟨hx, hax⟩ := lt_iSup_iff.mp ha'
      have hx_lt : ENNReal.ofReal x < F₁.θMax := htop ▸ ENNReal.ofReal_lt_top
      have hcx : F₁.cdfFn x ∈ Ico (0 : ℝ) 1 :=
        ⟨ProbabilityTheory.cdf_nonneg F₁.μ x, F₁.cdfFn_lt_one hx_lt⟩
      filter_upwards [Ioo_mem_nhdsLT hcx.2] with u hu
      have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hcx.1.trans_lt hu.1, hu.2⟩
      have hx_le : x ≤ F₁.quantileFn u := by
        rw [← F₁.quantileFn_cdfFn ⟨hx.1.le, hx.2⟩]
        exact F₁.strictMonoOn_quantileFn.monotoneOn hcx ⟨hu_Ioo.1.le, hu_Ioo.2⟩ hu.1.le
      have hq_pos : F₁.quantileFn u ∈ F₁.posSupportInterval := by
        have hm := F₁.quantileFn_mem_interiorInterval hu_Ioo
        exact ⟨hm.1, hm.2.le⟩
      rw [ofReal_eqRankExposure_of_mem_Ioo hc₂ heq hu_Ioo]
      exact hax.trans_le (monotoneOn_twoRateEq_strategy hc₂ heq hx hq_pos hx_le)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      have hq := F₁.quantileFn_mem_interiorInterval hu
      rw [ofReal_eqRankExposure_of_mem_Ioo hc₂ heq hu]
      exact (le_iSup₂ (f := fun z _ ↦ σ₁ z) (F₁.quantileFn u) ⟨hq.1, hq.2.le⟩).trans_lt ha
  · have hlt_max : F₁.θMin < F₁.θMax.toReal := by
      by_contra hge
      exact not_le_of_gt F₁.θMin_lt_θMax
        ((ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hge)))
    have hmax_pos : F₁.θMax.toReal ∈ F₁.posSupportInterval :=
      ⟨hlt_max, (ENNReal.ofReal_toReal htop).le⟩
    have hsup_eq : eqSupAction F₁ σ₁ =
        ENNReal.ofReal (extRealStrat F₁ σ₁ F₁.θMax.toReal) := by
      rw [extRealStrat_of_gt_θMin hlt_max, ofReal_realStrat hc₂ heq hmax_pos]
      refine le_antisymm (iSup₂_le fun x hx ↦ ?_)
        (le_iSup₂ (f := fun z _ ↦ σ₁ z) F₁.θMax.toReal hmax_pos)
      have hx_le : x ≤ F₁.θMax.toReal := by
        simpa [ENNReal.toReal_ofReal (F₁.θMin_nonneg.trans hx.1.le)] using
          ENNReal.toReal_mono htop hx.2
      exact monotoneOn_twoRateEq_strategy hc₂ heq hx hmax_pos hx_le
    have hcont_Icc : ContinuousOn (eqRankExposure F₁ σ₁) (Icc (0 : ℝ) 1) := by
      refine (continuousOn_extRealStrat hc₁ hc₂ heq).comp (F₁.continuousOn_quantileFn_Icc htop)
        fun u hu ↦ ?_
      rcases hu.2.eq_or_lt with rfl | hlt1
      · rw [F₁.quantileFn_one_of_ne_top htop]
        exact ⟨hlt_max.le, (ENNReal.ofReal_toReal htop).le⟩
      · have hm := F₁.quantileFn_mem_halfOpenSupport ⟨hu.1, hlt1⟩
        exact ⟨hm.1, hm.2.le⟩
    have h1_eq : eqRankExposure F₁ σ₁ 1 = extRealStrat F₁ σ₁ F₁.θMax.toReal := by
      simp [eqRankExposure, F₁.quantileFn_one_of_ne_top htop]
    have htend_real : Tendsto (eqRankExposure F₁ σ₁) (𝓝[<] 1)
        (𝓝 (extRealStrat F₁ σ₁ F₁.θMax.toReal)) := by
      rw [← h1_eq]
      exact (hcont_Icc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    rw [hsup_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real

private lemma ofReal_eqRankExposure_lt_sup {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) :
    ENNReal.ofReal (eqRankExposure F₁ σ₁ u) < eqSupAction F₁ σ₁ := by
  rcases (eqRankExposure_nonneg F₁ σ₁ u).eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero]
    exact eqSupAction_pos hc₁ hc₂ heq
  · have hu_pos : 0 < u := by
      by_contra hle
      have hu0 : u = 0 := le_antisymm (not_lt.mp hle) hu.1
      rw [hu0, eqRankExposure_zero] at hpos
      exact lt_irrefl 0 hpos
    let u_mid := (u + 1) / 2
    have hmid_Ioo : u_mid ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [u_mid]; linarith, by dsimp [u_mid]; linarith [hu.2]⟩
    have hu_lt_mid : u < u_mid := by dsimp [u_mid]; linarith [hu.2]
    have hqu := F₁.quantileFn_mem_interiorInterval ⟨hu_pos, hu.2⟩
    have hqm := F₁.quantileFn_mem_interiorInterval hmid_Ioo
    have hq_lt := F₁.strictMonoOn_quantileFn hu ⟨hmid_Ioo.1.le, hmid_Ioo.2⟩ hu_lt_mid
    have hpos_r : 0 < realStrat σ₁ (F₁.quantileFn u) := by
      rwa [eqRankExposure, extRealStrat_of_gt_θMin hqu.1] at hpos
    have hlt_b : eqRankExposure F₁ σ₁ u < eqRankExposure F₁ σ₁ u_mid := by
      rw [eqRankExposure, eqRankExposure, extRealStrat_of_gt_θMin hqu.1,
        extRealStrat_of_gt_θMin hqm.1]
      exact strictMono_of_pos_realStrat hc₁ hc₂ heq ⟨hqu.1, hqu.2.le⟩ ⟨hqm.1, hqm.2.le⟩ hpos_r hq_lt
    calc ENNReal.ofReal (eqRankExposure F₁ σ₁ u)
      _ < ENNReal.ofReal (eqRankExposure F₁ σ₁ u_mid) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (eqRankExposure_nonneg F₁ σ₁ u)).mpr hlt_b
      _ = σ₁ (F₁.quantileFn u_mid) := ofReal_eqRankExposure_of_mem_Ioo hc₂ heq hmid_Ioo
      _ ≤ eqSupAction F₁ σ₁ := le_iSup₂ (f := fun z _ ↦ σ₁ z) _ ⟨hqm.1, hqm.2.le⟩

private lemma surjOn_eqRankExposure {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    SurjOn (eqRankExposure F₁ σ₁) (Ico (0 : ℝ) 1)
      {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < eqSupAction F₁ σ₁} := by
  intro b hb
  have htend := tendsto_ofReal_eqRankExposure hc₁ hc₂ heq
  obtain ⟨u_hi, hlt, hu_hi_Ioo⟩ :=
    ((htend.eventually (Ioi_mem_nhds hb.2)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hb_lt : b < eqRankExposure F₁ σ₁ u_hi :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb.1).mp hlt
  have hcont : ContinuousOn (eqRankExposure F₁ σ₁) (Icc 0 u_hi) :=
    (continuousOn_eqRankExposure hc₁ hc₂ heq).mono
      (fun w hw ↦ ⟨hw.1, lt_of_le_of_lt hw.2 hu_hi_Ioo.2⟩)
  have hmem : b ∈ Icc (eqRankExposure F₁ σ₁ 0) (eqRankExposure F₁ σ₁ u_hi) := by
    rw [eqRankExposure_zero]
    exact ⟨hb.1, hb_lt.le⟩
  obtain ⟨u, hu_Icc, hbu⟩ := intermediate_value_Icc hu_hi_Ioo.1.le hcont hmem
  exact ⟨u, ⟨hu_Icc.1, lt_of_le_of_lt hu_Icc.2 hu_hi_Ioo.2⟩, hbu⟩

private def eqRankZeroTop (F : RegularValueDist) (σ : ℝ → ℝ≥0∞) : ℝ :=
  sSup {u ∈ Ico (0 : ℝ) 1 | eqRankExposure F σ u = 0}

private lemma eqRankZeroTop_mem_and_eq_zero {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    eqRankZeroTop F₁ σ₁ ∈ Ico (0 : ℝ) 1 ∧
      eqRankExposure F₁ σ₁ (eqRankZeroTop F₁ σ₁) = 0 := by
  let S := {u ∈ Ico (0 : ℝ) 1 | eqRankExposure F₁ σ₁ u = 0}
  have h0_S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_lt_one⟩, eqRankExposure_zero F₁ σ₁⟩
  have hS_ne : S.Nonempty := ⟨0, h0_S⟩
  have hS_bdd : BddAbove S := ⟨1, fun u hu ↦ hu.1.2.le⟩
  let u₀' := eqRankZeroTop F₁ σ₁
  have hu₀'_le1 : u₀' ≤ 1 := csSup_le hS_ne fun u hu ↦ hu.1.2.le
  have hu₀'_nn : 0 ≤ u₀' := le_csSup hS_bdd h0_S
  have hu₀'_lt1 : u₀' < 1 := by
    refine lt_of_le_of_ne hu₀'_le1 fun heq1 ↦ ?_
    have hall0 : ∀ u ∈ Ico (0 : ℝ) 1, eqRankExposure F₁ σ₁ u = 0 := by
      intro u hu
      have hu_lt : u < u₀' := heq1 ▸ hu.2
      obtain ⟨w, hwS, huw⟩ := exists_lt_of_lt_csSup hS_ne hu_lt
      have hle := monotoneOn_eqRankExposure hc₂ heq hu hwS.1 huw.le
      exact le_antisymm (hwS.2 ▸ hle) (eqRankExposure_nonneg F₁ σ₁ u)
    have htend := tendsto_ofReal_eqRankExposure hc₁ hc₂ heq
    have htend0 : Tendsto (fun u ↦ ENNReal.ofReal (eqRankExposure F₁ σ₁ u)) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      simp [hall0 u ⟨hu.1.le, hu.2⟩]
    have hsup0 : eqSupAction F₁ σ₁ = 0 := tendsto_nhds_unique htend htend0
    exact (eqSupAction_pos hc₁ hc₂ heq).ne' hsup0
  let r := (u₀' + 1) / 2
  have hr_Ioo : r ∈ Ioo u₀' 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hS_eq : S = {u ∈ Icc 0 r | eqRankExposure F₁ σ₁ u = 0} := by
    ext u
    refine ⟨fun huS ↦ ⟨⟨huS.1.1, (le_csSup hS_bdd huS).trans hr_Ioo.1.le⟩, huS.2⟩,
      fun huR ↦ ⟨⟨huR.1.1, lt_of_le_of_lt huR.1.2 hr_Ioo.2⟩, huR.2⟩⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact ((continuousOn_eqRankExposure hc₁ hc₂ heq).mono
      (fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 hr_Ioo.2⟩)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hmem : u₀' ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  exact ⟨⟨hu₀'_nn, hu₀'_lt1⟩, hmem.2⟩

private lemma eqRankExposure_eq_zero_of_le {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {u : ℝ}
    (hu : u ∈ Icc 0 (eqRankZeroTop F₁ σ₁)) :
    eqRankExposure F₁ σ₁ u = 0 := by
  have hz := eqRankZeroTop_mem_and_eq_zero hc₁ hc₂ heq
  have hle := monotoneOn_eqRankExposure hc₂ heq ⟨hu.1, lt_of_le_of_lt hu.2 hz.1.2⟩ hz.1 hu.2
  exact le_antisymm (hz.2 ▸ hle) (eqRankExposure_nonneg F₁ σ₁ u)

private lemma eqRankExposure_pos_of_gt {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {u : ℝ}
    (hu : u ∈ Ioo (eqRankZeroTop F₁ σ₁) 1) :
    0 < eqRankExposure F₁ σ₁ u := by
  have hz := eqRankZeroTop_mem_and_eq_zero hc₁ hc₂ heq
  rcases (eqRankExposure_nonneg F₁ σ₁ u).eq_or_lt with h0 | hpos
  · exfalso
    have hS_bdd : BddAbove {w ∈ Ico (0 : ℝ) 1 | eqRankExposure F₁ σ₁ w = 0} :=
      ⟨1, fun _ hw ↦ hw.1.2.le⟩
    have hle : u ≤ eqRankZeroTop F₁ σ₁ :=
      le_csSup hS_bdd ⟨⟨hz.1.1.trans hu.1.le, hu.2⟩, h0.symm⟩
    exact not_lt_of_ge hle hu.1
  · exact hpos

private lemma strictMonoOn_eqRankExposure_Ico {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    StrictMonoOn (eqRankExposure F₁ σ₁) (Ico (eqRankZeroTop F₁ σ₁) 1) := by
  have hz := eqRankZeroTop_mem_and_eq_zero hc₁ hc₂ heq
  intro u₁ hu₁ u₂ hu₂ hlt
  rcases hu₁.1.eq_or_lt with rfl | hgt
  · rw [hz.2]; exact eqRankExposure_pos_of_gt hc₁ hc₂ heq ⟨hlt, hu₂.2⟩
  · have hu₁_01 : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hz.1.1.trans_lt hgt, hu₁.2⟩
    have hu₂_01 : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁_01.1.trans hlt, hu₂.2⟩
    have hq₁ := F₁.quantileFn_mem_interiorInterval hu₁_01
    have hq₂ := F₁.quantileFn_mem_interiorInterval hu₂_01
    have hpos_b : 0 < eqRankExposure F₁ σ₁ u₁ := eqRankExposure_pos_of_gt hc₁ hc₂ heq ⟨hgt, hu₁.2⟩
    have hpos_r : 0 < realStrat σ₁ (F₁.quantileFn u₁) := by
      rwa [eqRankExposure, extRealStrat_of_gt_θMin hq₁.1] at hpos_b
    rw [eqRankExposure, eqRankExposure, extRealStrat_of_gt_θMin hq₁.1,
      extRealStrat_of_gt_θMin hq₂.1]
    exact strictMono_of_pos_realStrat hc₁ hc₂ heq ⟨hq₁.1, hq₁.2.le⟩ ⟨hq₂.1, hq₂.2.le⟩ hpos_r
      (F₁.strictMonoOn_quantileFn ⟨hu₁_01.1.le, hu₁_01.2⟩ ⟨hu₂_01.1.le, hu₂_01.2⟩ hlt)

private lemma eqRankZeroTop_eq_zero_or {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    eqRankZeroTop F₁ σ₁ = 0 ∨ eqRankZeroTop F₂ σ₂ = 0 := by
  have heq_symm := isTwoRatePerturbedEquilibrium_symm heq
  have hz₁ := eqRankZeroTop_mem_and_eq_zero hc₁ hc₂ heq
  have hz₂ := eqRankZeroTop_mem_and_eq_zero hc₂ hc₁ heq_symm
  rcases hz₁.1.1.eq_or_lt with h1 | h1
  · exact Or.inl h1.symm
  · rcases hz₂.1.1.eq_or_lt with h2 | h2
    · exact Or.inr h2.symm
    · exfalso
      let u := eqRankZeroTop F₁ σ₁ / 2
      have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 :=
        ⟨half_pos h1, lt_trans (half_lt_self h1) hz₁.1.2⟩
      have hqu := F₁.quantileFn_mem_interiorInterval hu_Ioo
      have hbu0 : eqRankExposure F₁ σ₁ u = 0 :=
        eqRankExposure_eq_zero_of_le hc₁ hc₂ heq ⟨hu_Ioo.1.le, (half_lt_self h1).le⟩
      have hσ₁u : σ₁ (F₁.quantileFn u) = ENNReal.ofReal 0 := by
        rw [← ofReal_eqRankExposure_of_mem_Ioo hc₂ heq hu_Ioo, hbu0]
      let y_hi := F₂.quantileFn (eqRankZeroTop F₂ σ₂)
      have hy_hi_int := F₂.quantileFn_mem_interiorInterval ⟨h2, hz₂.1.2⟩
      have hsub : Ioo F₂.θMin y_hi ⊆ {y | σ₂ y = ENNReal.ofReal 0} := by
        intro y hy
        have hy_supp : y ∈ F₂.supportInterval := ⟨hy.1.le,
          (ENNReal.ofReal_le_ofReal hy.2.le).trans hy_hi_int.2.le⟩
        have hcy_lt : F₂.cdfFn y < eqRankZeroTop F₂ σ₂ := by
          rw [← F₂.cdfFn_quantileFn ⟨h2.le, hz₂.1.2⟩]
          exact F₂.strictMonoOn_cdfFn hy_supp ⟨hy_hi_int.1.le, hy_hi_int.2.le⟩ hy.2
        have hcy_Ioo : F₂.cdfFn y ∈ Ioo (0 : ℝ) 1 :=
          ⟨(cdfFn_mem_Ioc F₂ ⟨hy.1, hy_supp.2⟩).1, lt_trans hcy_lt hz₂.1.2⟩
        have hb0 : eqRankExposure F₂ σ₂ (F₂.cdfFn y) = 0 :=
          eqRankExposure_eq_zero_of_le hc₂ hc₁ heq_symm ⟨hcy_Ioo.1.le, hcy_lt.le⟩
        have hqy : F₂.quantileFn (F₂.cdfFn y) = y := F₂.quantileFn_cdfFn hy_supp
        have hσ₂y := ofReal_eqRankExposure_of_mem_Ioo hc₁ heq_symm hcy_Ioo
        rw [hqy, hb0] at hσ₂y
        exact hσ₂y.symm
      exact measure_Ioo_ne_zero F₂ ⟨le_rfl, F₂.θMin_lt_θMax.le⟩ ⟨hy_hi_int.1.le, hy_hi_int.2.le⟩
        hy_hi_int.1 (measure_mono_null hsub
          (no_bestResponse_of_opponent_atom hc₂ heq le_rfl ⟨hqu.1, hqu.2.le⟩ hσ₁u))

private def eqRankMatch (F₁ F₂ : RegularValueDist) (σ₁ σ₂ : ℝ → ℝ≥0∞) (u : ℝ) : ℝ :=
  if u ≤ eqRankZeroTop F₁ σ₁ then eqRankZeroTop F₂ σ₂
  else if 1 ≤ u then 1
  else Function.invFunOn (eqRankExposure F₂ σ₂) (Ioo (eqRankZeroTop F₂ σ₂) 1)
    (eqRankExposure F₁ σ₁ u)

private lemma eqRankMatch_props {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) :
    let u₀' := eqRankZeroTop F₁ σ₁
    let v₀' := eqRankZeroTop F₂ σ₂
    let b₁' := eqRankExposure F₁ σ₁
    let b₂' := eqRankExposure F₂ σ₂
    let v' := eqRankMatch F₁ F₂ σ₁ σ₂
    let u' := eqRankMatch F₂ F₁ σ₂ σ₁
    (∀ u ∈ Ioo u₀' 1, v' u ∈ Ioo v₀' 1 ∧ b₂' (v' u) = b₁' u) ∧
      v' u₀' = v₀' ∧ v' 1 = 1 ∧
      MapsTo v' (Icc u₀' 1) (Icc v₀' 1) ∧
      LeftInvOn u' v' (Icc u₀' 1) ∧
      StrictMonoOn v' (Icc u₀' 1) ∧
      ContinuousOn v' (Icc u₀' 1) := by
  intro u₀' v₀' b₁' b₂' v' u'
  have heq_symm := isTwoRatePerturbedEquilibrium_symm heq
  have hz₁ := eqRankZeroTop_mem_and_eq_zero hc₁ hc₂ heq
  have hz₂ := eqRankZeroTop_mem_and_eq_zero hc₂ hc₁ heq_symm
  have h_open : ∀ {D₁ D₂ : RegularValueDist} {d₁ d₂ : ℝ} {s₁ s₂ : ℝ → ℝ≥0∞},
      d₁ ∈ Ioo (0 : ℝ) 1 → d₂ ∈ Ioo (0 : ℝ) 1 →
      IsTwoRatePerturbedEquilibrium expTech D₁ D₂ d₁ d₂ s₁ s₂ →
      ∀ {u : ℝ}, u ∈ Ioo (eqRankZeroTop D₁ s₁) 1 →
      eqRankMatch D₁ D₂ s₁ s₂ u ∈ Ioo (eqRankZeroTop D₂ s₂) 1 ∧
        eqRankExposure D₂ s₂ (eqRankMatch D₁ D₂ s₁ s₂ u) = eqRankExposure D₁ s₁ u := by
    intro D₁ D₂ d₁ d₂ s₁ s₂ hd₁ hd₂ hs u hu
    have hs_symm := isTwoRatePerturbedEquilibrium_symm hs
    have hbu_pos := eqRankExposure_pos_of_gt hd₁ hd₂ hs hu
    have hbu_sup : ENNReal.ofReal (eqRankExposure D₁ s₁ u) < eqSupAction D₂ s₂ := by
      rw [← eqSupAction_eq hd₁ hd₂ hs]
      exact ofReal_eqRankExposure_lt_sup hd₁ hd₂ hs
        ⟨(eqRankZeroTop_mem_and_eq_zero hd₁ hd₂ hs).1.1.trans hu.1.le, hu.2⟩
    obtain ⟨v_w, hv_w_Ico, hv_w_eq⟩ := surjOn_eqRankExposure hd₂ hd₁ hs_symm ⟨hbu_pos.le, hbu_sup⟩
    have hv_w_gt : eqRankZeroTop D₂ s₂ < v_w := by
      by_contra! hle
      have h0 := eqRankExposure_eq_zero_of_le hd₂ hd₁ hs_symm ⟨hv_w_Ico.1, hle⟩
      linarith
    have hex : eqRankExposure D₁ s₁ u ∈ eqRankExposure D₂ s₂ '' Ioo (eqRankZeroTop D₂ s₂) 1 :=
      ⟨v_w, ⟨hv_w_gt, hv_w_Ico.2⟩, hv_w_eq⟩
    have hm_def : eqRankMatch D₁ D₂ s₁ s₂ u =
        Function.invFunOn (eqRankExposure D₂ s₂) (Ioo (eqRankZeroTop D₂ s₂) 1)
          (eqRankExposure D₁ s₁ u) := by
      unfold eqRankMatch
      rw [if_neg (not_le.mpr hu.1), if_neg (not_le.mpr hu.2)]
    rw [hm_def]
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have h1 : ∀ u ∈ Ioo u₀' 1, v' u ∈ Ioo v₀' 1 ∧ b₂' (v' u) = b₁' u :=
    fun u hu ↦ h_open hc₁ hc₂ heq hu
  have hv_u₀' : v' u₀' = v₀' := by simp [v', u₀', v₀', eqRankMatch]
  have hv_one : v' 1 = 1 := by
    dsimp [v', eqRankMatch]; rw [if_neg (not_le.mpr hz₁.1.2), if_pos le_rfl]
  have hu_v₀' : u' v₀' = u₀' := by simp [u', u₀', v₀', eqRankMatch]
  have hu_one : u' 1 = 1 := by
    dsimp [u', eqRankMatch]; rw [if_neg (not_le.mpr hz₂.1.2), if_pos le_rfl]
  have hmaps_v : MapsTo v' (Icc u₀' 1) (Icc v₀' 1) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hgt
    · rw [hv_u₀']; exact ⟨le_rfl, hz₂.1.2.le⟩
    · rcases hu.2.eq_or_lt with rfl | hlt
      · rw [hv_one]; exact ⟨hz₂.1.2.le, le_rfl⟩
      · have hm := (h1 u ⟨hgt, hlt⟩).1; exact ⟨hm.1.le, hm.2.le⟩
  have hmaps_u : MapsTo u' (Icc v₀' 1) (Icc u₀' 1) := by
    intro v hv
    rcases hv.1.eq_or_lt with rfl | hgt
    · rw [hu_v₀']; exact ⟨le_rfl, hz₁.1.2.le⟩
    · rcases hv.2.eq_or_lt with rfl | hlt
      · rw [hu_one]; exact ⟨hz₁.1.2.le, le_rfl⟩
      · have hm := (h_open hc₂ hc₁ heq_symm ⟨hgt, hlt⟩).1; exact ⟨hm.1.le, hm.2.le⟩
  have hlinv : LeftInvOn u' v' (Icc u₀' 1) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hgt
    · rw [hv_u₀', hu_v₀']
    · rcases hu.2.eq_or_lt with rfl | hlt
      · rw [hv_one, hu_one]
      · obtain ⟨hvu_mem, hvu_eq⟩ := h1 u ⟨hgt, hlt⟩
        obtain ⟨huv_mem, huv_eq⟩ := h_open hc₂ hc₁ heq_symm hvu_mem
        exact (strictMonoOn_eqRankExposure_Ico hc₁ hc₂ heq).injOn
          ⟨huv_mem.1.le, huv_mem.2⟩ ⟨hgt.le, hlt⟩ (huv_eq.trans hvu_eq)
  have hrinv : RightInvOn u' v' (Icc v₀' 1) := by
    intro v hv
    rcases hv.1.eq_or_lt with rfl | hgt
    · rw [hu_v₀', hv_u₀']
    · rcases hv.2.eq_or_lt with rfl | hlt
      · rw [hu_one, hv_one]
      · obtain ⟨huv_mem, huv_eq⟩ := h_open hc₂ hc₁ heq_symm ⟨hgt, hlt⟩
        obtain ⟨hvu_mem, hvu_eq⟩ := h1 (u' v) huv_mem
        exact (strictMonoOn_eqRankExposure_Ico hc₂ hc₁ heq_symm).injOn
          ⟨hvu_mem.1.le, hvu_mem.2⟩ ⟨hgt.le, hlt⟩ (hvu_eq.trans huv_eq)
  have hstrict : StrictMonoOn v' (Icc u₀' 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    rcases hu₁.1.eq_or_lt with rfl | hgt₁
    · rw [hv_u₀']
      rcases hu₂.2.eq_or_lt with rfl | hlt₂
      · rw [hv_one]; exact hz₂.1.2
      · exact (h1 u₂ ⟨hlt, hlt₂⟩).1.1
    · rcases hu₂.2.eq_or_lt with rfl | hlt₂
      · rw [hv_one]; exact (h1 u₁ ⟨hgt₁, hlt⟩).1.2
      · obtain ⟨hm₁, heq₁⟩ := h1 u₁ ⟨hgt₁, lt_trans hlt hlt₂⟩
        obtain ⟨hm₂, heq₂⟩ := h1 u₂ ⟨lt_trans hgt₁ hlt, hlt₂⟩
        have hb_lt := strictMonoOn_eqRankExposure_Ico hc₁ hc₂ heq ⟨hgt₁.le, lt_trans hlt hlt₂⟩
          ⟨(lt_trans hgt₁ hlt).le, hlt₂⟩ hlt
        dsimp only [b₁', b₂'] at heq₁ heq₂
        rw [← heq₁, ← heq₂] at hb_lt
        by_contra! hge
        have hle := (strictMonoOn_eqRankExposure_Ico hc₂ hc₁ heq_symm).monotoneOn
          ⟨hm₂.1.le, hm₂.2⟩ ⟨hm₁.1.le, hm₁.2⟩ hge
        linarith
  have hcont : ContinuousOn v' (Icc u₀' 1) := by
    let e : Icc u₀' 1 ≃o Icc v₀' 1 :=
      { toFun := fun u ↦ ⟨v' u.1, hmaps_v u.2⟩
        invFun := fun v ↦ ⟨u' v.1, hmaps_u v.2⟩
        left_inv := fun u ↦ Subtype.ext (hlinv u.2)
        right_inv := fun v ↦ Subtype.ext (hrinv v.2)
        map_rel_iff' := fun {x y} ↦ hstrict.le_iff_le x.2 y.2 }
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp e.continuous
  exact ⟨h1, hv_u₀', hv_one, hmaps_v, hlinv, hstrict, hcont⟩

private lemma eqRank_interimPayoff {F₁ F₂ : RegularValueDist}
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) (θ : ℝ) {v : ℝ}
    (hv : v ∈ Ioo (eqRankZeroTop F₂ σ₂) 1) :
    let b₂' := eqRankExposure F₂ σ₂
    perturbedInterimPayoff expTech F₂ c₂ θ (ENNReal.ofReal (b₂' v)) σ₂ =
      Real.exp (-b₂' v) * (1 - c₂ * v) +
        (1 + θ) * c₂ * ∫ w in (0 : ℝ)..v, Real.exp (-b₂' w) := by
  intro b₂'
  have heq_symm := isTwoRatePerturbedEquilibrium_symm heq
  have hz₂ := eqRankZeroTop_mem_and_eq_zero hc₂ hc₁ heq_symm
  have hv_01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hz₂.1.1.trans_lt hv.1, hv.2⟩
  have hbv_nn : 0 ≤ b₂' v := eqRankExposure_nonneg F₂ σ₂ v
  have hbv_pos : 0 < b₂' v := eqRankExposure_pos_of_gt hc₂ hc₁ heq_symm hv
  have hsurv_v : expTech.extSurvivalFn (ENNReal.ofReal (b₂' v)) = Real.exp (-b₂' v) := by
    rw [expTech_extSurvivalFn, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hbv_nn]
  unfold perturbedInterimPayoff
  rw [actionPayoff_top_right, hsurv_v,
    integral_eq_integral_quantile F₂.measure_compl_Ici_θMin
      (integrable_actionPayoff expTech F₂ θ _ heq.2.1)]
  change c₂ * (∫ w in (0 : ℝ)..1,
      actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w))) +
      (1 - c₂) * Real.exp (-b₂' v) =
    Real.exp (-b₂' v) * (1 - c₂ * v) + (1 + θ) * c₂ * ∫ w in (0 : ℝ)..v, Real.exp (-b₂' w)
  have hexp_cont : ContinuousOn (fun w ↦ Real.exp (-b₂' w)) (Icc 0 v) :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_eqRankExposure hc₂ hc₁ heq_symm).neg.mono
        (fun w hw ↦ ⟨hw.1, lt_of_le_of_lt hw.2 hv_01.2⟩))
  have h_ae1 : EqOn
      (fun w ↦ actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)))
      (fun w ↦ (1 + θ) * Real.exp (-b₂' w)) (Ioo 0 v) := by
    intro w hw
    have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, lt_trans hw.2 hv_01.2⟩
    have hbw_lt : b₂' w < b₂' v := by
      rcases le_or_gt w (eqRankZeroTop F₂ σ₂) with hle | hgt
      · dsimp only [b₂']
        rw [eqRankExposure_eq_zero_of_le hc₂ hc₁ heq_symm ⟨hw.1.le, hle⟩]
        exact hbv_pos
      · exact strictMonoOn_eqRankExposure_Ico hc₂ hc₁ heq_symm ⟨hgt.le, hw_01.2⟩
          ⟨hv.1.le, hv.2⟩ hw.2
    have hlt_act : σ₂ (F₂.quantileFn w) < ENNReal.ofReal (b₂' v) := by
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc₁ heq_symm hw_01]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (eqRankExposure_nonneg F₂ σ₂ w)).mpr hbw_lt
    have hsurv_w : expTech.extSurvivalFn (σ₂ (F₂.quantileFn w)) = Real.exp (-b₂' w) := by
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc₁ heq_symm hw_01, expTech_extSurvivalFn,
        if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (eqRankExposure_nonneg F₂ σ₂ w)]
    dsimp only
    rw [actionPayoff_of_gt expTech θ hlt_act, hsurv_w]
  have h_ae2 : EqOn
      (fun w ↦ actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)))
      (fun _ ↦ Real.exp (-b₂' v)) (Ioo v 1) := by
    intro w hw
    have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hv_01.1 hw.1, hw.2⟩
    have hbw_gt : b₂' v < b₂' w :=
      strictMonoOn_eqRankExposure_Ico hc₂ hc₁ heq_symm ⟨hv.1.le, hv.2⟩
        ⟨le_trans hv.1.le hw.1.le, hw.2⟩ hw.1
    have hlt_act : ENNReal.ofReal (b₂' v) < σ₂ (F₂.quantileFn w) := by
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc₁ heq_symm hw_01]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hbv_nn).mpr hbw_gt
    dsimp only
    rw [actionPayoff_of_lt expTech θ hlt_act, hsurv_v]
  have hexp_iv : IntervalIntegrable (fun w ↦ (1 + θ) * Real.exp (-b₂' w)) volume 0 v :=
    (hexp_cont.intervalIntegrable_of_Icc hv_01.1.le).const_mul (1 + θ)
  have hi1 : IntervalIntegrable
      (fun w ↦ actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)))
      volume 0 v := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv_01.1.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_01.1.le).mp hexp_iv).congr_fun
      (fun w hw ↦ (h_ae1 hw).symm) measurableSet_Ioo
  have hi2 : IntervalIntegrable
      (fun w ↦ actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)))
      volume v 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hv_01.2.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_01.2.le).mp
      intervalIntegrable_const).congr_fun (fun w hw ↦ (h_ae2 hw).symm) measurableSet_Ioo
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have heq1 :
      ∫ w in (0 : ℝ)..v, actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)) =
        (1 + θ) * ∫ w in (0 : ℝ)..v, Real.exp (-b₂' w) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hv_01.1.le]
    have hae : (Ioo 0 v : Set ℝ) =ᵐ[volume] Ioc 0 v := Ioo_ae_eq_Ioc
    filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
    exact h_ae1 (hw.mp hw_mem)
  have heq2 :
      ∫ w in v..(1 : ℝ), actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)) =
        (1 - v) * Real.exp (-b₂' v) := by
    have hcongr :
        ∫ w in v..(1 : ℝ), actionPayoff expTech θ (ENNReal.ofReal (b₂' v)) (σ₂ (F₂.quantileFn w)) =
          ∫ _ in v..(1 : ℝ), Real.exp (-b₂' v) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hv_01.2.le]
      have hae : (Ioo v 1 : Set ℝ) =ᵐ[volume] Ioc v 1 := Ioo_ae_eq_Ioc
      filter_upwards [ae_iff.mp (Filter.eventuallyEq_set.mp hae.symm)] with w hw hw_mem
      exact h_ae2 (hw.mp hw_mem)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  rw [heq1, heq2]
  ring

private lemma hasDerivAt_eqRankExposure {F₁ F₂ : RegularValueDist} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁ σ₂) {v : ℝ}
    (hv : v ∈ Ioo (eqRankZeroTop F₂ σ₂) 1) :
    HasDerivAt (eqRankExposure F₂ σ₂)
      (c₂ * F₁.quantileFn (eqRankMatch F₂ F₁ σ₂ σ₁ v) / (1 - c₂ * v)) v := by
  have heq_symm := isTwoRatePerturbedEquilibrium_symm heq
  have hz₁ := eqRankZeroTop_mem_and_eq_zero hc₁ hc₂ heq
  have hz₂ := eqRankZeroTop_mem_and_eq_zero hc₂ hc₁ heq_symm
  obtain ⟨hu_open, _, _, _, _, _, hu'_cont⟩ := eqRankMatch_props hc₂ hc₁ heq_symm
  have hv_01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hz₂.1.1.trans_lt hv.1, hv.2⟩
  let b₂' := eqRankExposure F₂ σ₂
  let u' := eqRankMatch F₂ F₁ σ₂ σ₁
  let s₂ : ℝ → ℝ := fun w ↦ Real.exp (-b₂' w)
  let ψ₂ : ℝ → ℝ := fun w ↦ s₂ w * (1 - c₂ * w)
  let H₂ : ℝ → ℝ := fun w ↦ c₂ * ∫ r in (0 : ℝ)..w, s₂ r
  let θ := F₁.quantileFn (u' v)
  have hs₂_cont : ContinuousOn s₂ (Ico (0 : ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_eqRankExposure hc₂ hc₁ heq_symm).neg
  have hd_H₂ : HasDerivAt H₂ (c₂ * s₂ v) v := by
    have hint : IntervalIntegrable s₂ volume 0 v :=
      (hs₂_cont.mono (fun w hw ↦ ⟨hw.1, lt_of_le_of_lt hw.2 hv.2⟩)).intervalIntegrable_of_Icc
        hv_01.1.le
    have hcont_oo := hs₂_cont.mono Ioo_subset_Ico_self
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo v hv_01)
      (hcont_oo.continuousAt (Ioo_mem_nhds hv_01.1 hv_01.2))).const_mul c₂
  let g : ℝ → ℝ := fun w ↦ ψ₂ w + (1 + θ) * H₂ w
  have hd_g : HasDerivAt g 0 v := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let L := c₂ * s₂ v
    have hmaps : Filter.Tendsto (fun h : ℝ ↦ v + h) (nhds 0) (nhds v) := by
      have hc_add : Continuous (fun h : ℝ ↦ v + h) := continuous_const.add continuous_id
      simpa using hc_add.continuousAt (x := 0) |>.tendsto
    have h_in_Ioo : ∀ᶠ h in nhds 0, v + h ∈ Ioo (eqRankZeroTop F₂ σ₂) 1 :=
      hmaps (Ioo_mem_nhds hv.1 hv.2)
    have hH₂_lip : ∀ᶠ h in nhds 0, |H₂ (v + h) - H₂ v| ≤ (|L| + 1) * |h| := by
      have ho := Asymptotics.isLittleO_iff.mp
        (hasDerivAt_iff_isLittleO_nhds_zero.mp hd_H₂) one_pos
      filter_upwards [ho] with h hh
      simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hh
      have htri : |H₂ (v + h) - H₂ v| - |h * L| ≤ |H₂ (v + h) - H₂ v - h * L| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, mul_comm |h| |L|] at htri
      linarith
    have huv_Ioo : u' v ∈ Ioo (0 : ℝ) 1 :=
      ⟨hz₁.1.1.trans_lt (hu_open v hv).1.1, (hu_open v hv).1.2⟩
    have hQ₁_contAt : ContinuousAt F₁.quantileFn (u' v) :=
      F₁.continuousOn_quantileFn.continuousAt (Ico_mem_nhds huv_Ioo.1 huv_Ioo.2)
    have hu'_contAt : ContinuousAt u' v := hu'_cont.continuousAt (Icc_mem_nhds hv.1 hv.2)
    have hθ_tend :
        Filter.Tendsto (fun h ↦ F₁.quantileFn (u' (v + h)) - θ) (nhds 0) (nhds 0) := by
      simpa [θ] using ((hQ₁_contAt.comp hu'_contAt).tendsto.comp hmaps).sub_const θ
    have hθ_small : ∀ᶠ h in nhds 0, |F₁.quantileFn (u' (v + h)) - θ| < ε / (|L| + 1) := by
      have htol : 0 < ε / (|L| + 1) := div_pos hε (by positivity)
      filter_upwards [hθ_tend (Metric.ball_mem_nhds 0 htol)] with h hh
      simpa [Real.dist_eq] using hh
    filter_upwards [h_in_Ioo, hH₂_lip, hθ_small] with h hvh hlip hms
    let w := v + h
    obtain ⟨huw_mem, huw_eq⟩ := hu_open w hvh
    obtain ⟨huv_mem, huv_eq⟩ := hu_open v hv
    have huw_01 : u' w ∈ Ioo (0 : ℝ) 1 := ⟨hz₁.1.1.trans_lt huw_mem.1, huw_mem.2⟩
    have hθ_pos : θ ∈ F₁.posSupportInterval := by
      have hm := F₁.quantileFn_mem_interiorInterval huv_Ioo
      exact ⟨hm.1, hm.2.le⟩
    have hθw_pos : F₁.quantileFn (u' w) ∈ F₁.posSupportInterval := by
      have hm := F₁.quantileFn_mem_interiorInterval huw_01
      exact ⟨hm.1, hm.2.le⟩
    have hσ₁_θ : σ₁ θ = ENNReal.ofReal (b₂' v) := by
      dsimp [θ, b₂']
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc₂ heq huv_Ioo, huv_eq]
    have hσ₁_θw : σ₁ (F₁.quantileFn (u' w)) = ENNReal.ofReal (b₂' w) := by
      dsimp [b₂']
      rw [← ofReal_eqRankExposure_of_mem_Ioo hc₂ heq huw_01, huw_eq]
    have hbr_v := heq.2.2.1 θ hθ_pos (ENNReal.ofReal (b₂' w))
    rw [hσ₁_θ, eqRank_interimPayoff hc₁ hc₂ heq θ hvh,
      eqRank_interimPayoff hc₁ hc₂ heq θ hv] at hbr_v
    have hbr_w := heq.2.2.1 (F₁.quantileFn (u' w)) hθw_pos (ENNReal.ofReal (b₂' v))
    rw [hσ₁_θw, eqRank_interimPayoff hc₁ hc₂ heq (F₁.quantileFn (u' w)) hv,
      eqRank_interimPayoff hc₁ hc₂ heq (F₁.quantileFn (u' w)) hvh] at hbr_w
    have hg_upper : g w - g v ≤ 0 := by dsimp only [g, ψ₂, H₂, s₂, b₂', θ]; linarith
    have hg_lower : (θ - F₁.quantileFn (u' w)) * (H₂ w - H₂ v) ≤ g w - g v := by
      dsimp only [g, ψ₂, H₂, s₂, b₂', θ]; linarith
    have hg_abs : |g w - g v| ≤ |F₁.quantileFn (u' w) - θ| * |H₂ w - H₂ v| := by
      have hneg : 0 ≤ -(g w - g v) := by linarith
      rw [← abs_neg (g w - g v), abs_of_nonneg hneg]
      calc -(g w - g v)
        _ ≤ (F₁.quantileFn (u' w) - θ) * (H₂ w - H₂ v) := by linarith
        _ ≤ |(F₁.quantileFn (u' w) - θ) * (H₂ w - H₂ v)| := le_abs_self _
        _ = |F₁.quantileFn (u' w) - θ| * |H₂ w - H₂ v| := abs_mul _ _
    simp only [Real.norm_eq_abs, smul_eq_mul, mul_zero, sub_zero]
    calc |g (v + h) - g v|
      _ ≤ |F₁.quantileFn (u' (v + h)) - θ| * |H₂ (v + h) - H₂ v| := hg_abs
      _ ≤ (ε / (|L| + 1)) * ((|L| + 1) * |h|) :=
        mul_le_mul hms.le hlip (abs_nonneg _) (by positivity)
      _ = ε * |h| := by field_simp [show |L| + 1 ≠ 0 by positivity]
  have hd_ψ₂ : HasDerivAt ψ₂ (-(1 + θ) * (c₂ * s₂ v)) v := by
    have h_eq : ψ₂ = fun w ↦ g w - (1 + θ) * H₂ w := by ext w; simp [g]
    rw [h_eq]
    exact (hd_g.sub (hd_H₂.const_mul (1 + θ))).congr_deriv (by ring)
  have hd_lin : HasDerivAt (fun w ↦ 1 - c₂ * w) (-c₂) v := by
    simpa using ((hasDerivAt_id v).const_mul c₂).const_sub 1
  have hden_ne : 1 - c₂ * v ≠ 0 := (one_sub_mul_pos hc₂ hv_01.2.le).ne'
  have hd_s₂ : HasDerivAt s₂ (-(c₂ * θ / (1 - c₂ * v)) * s₂ v) v := by
    have hs₂_eq : s₂ =ᶠ[𝓝 v] fun w ↦ ψ₂ w / (1 - c₂ * w) := by
      filter_upwards [Ioo_mem_nhds hv_01.1 hv_01.2] with w hw
      dsimp only [ψ₂]
      exact (mul_div_cancel_right₀ _ (one_sub_mul_pos hc₂ hw.2.le).ne').symm
    refine ((hd_ψ₂.div hd_lin hden_ne).congr_of_eventuallyEq hs₂_eq).congr_deriv ?_
    dsimp only [ψ₂]
    field_simp [hden_ne]
    ring
  have hs₂_ne : s₂ v ≠ 0 := (Real.exp_pos _).ne'
  have hb₂'_eq : eqRankExposure F₂ σ₂ = fun w ↦ -Real.log (s₂ w) := by
    ext w; simp [s₂, b₂']
  rw [hb₂'_eq]
  refine ((hd_s₂.log hs₂_ne).neg).congr_deriv ?_
  dsimp only [θ, u']
  field_simp [hs₂_ne, hden_ne]

private lemma eqOn_twoRateExtendedStrategy_expTech
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    {σ₁' σ₂' : ℝ → ℝ≥0∞} (heq : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂ σ₁' σ₂') :
    EqOn σ₁' (twoRateExtendedStrategy₁ expTech F₁ F₂ c₁ c₂) F₁.posSupportInterval ∧
      EqOn σ₂' (twoRateExtendedStrategy₂ expTech F₁ F₂ c₁ c₂) F₂.posSupportInterval := by
  have h_one : ∀ {D₁ D₂ : RegularValueDist} {d₁ d₂ : ℝ} {s₁ s₂ : ℝ → ℝ≥0∞},
      d₁ ∈ Ioo (0 : ℝ) 1 → d₂ ∈ Ioo (0 : ℝ) 1 →
      IsTwoRatePerturbedEquilibrium expTech D₁ D₂ d₁ d₂ s₁ s₂ →
      EqOn s₁ (twoRateExtendedStrategy₁ expTech D₁ D₂ d₁ d₂) D₁.posSupportInterval := by
    intro D₁ D₂ d₁ d₂ s₁ s₂ hd₁ hd₂ hs
    have hs_symm := isTwoRatePerturbedEquilibrium_symm hs
    have hu₀'_Ico := (eqRankZeroTop_mem_and_eq_zero hd₁ hd₂ hs).1
    have hv₀'_Ico := (eqRankZeroTop_mem_and_eq_zero hd₂ hd₁ hs_symm).1
    have hb₁'_cont := continuousOn_eqRankExposure hd₁ hd₂ hs
    have hb₁'_zero : ∀ u ∈ Icc 0 (eqRankZeroTop D₁ s₁), eqRankExposure D₁ s₁ u = 0 :=
      fun u hu ↦ eqRankExposure_eq_zero_of_le hd₁ hd₂ hs hu
    obtain ⟨hv'_open, hv'_u₀', hv'_one, hv'_maps, hleft_inv, hv'_strict, hv'_cont⟩ :=
      eqRankMatch_props hd₁ hd₂ hs
    set Q₁ := D₁.quantileFn
    set Q₂ := D₂.quantileFn
    set u₀ := twoRateLowestRank₁ Q₁ Q₂ d₁ d₂
    set v_c := twoRateRankMatch Q₁ Q₂ d₁ d₂
    set B₁ := twoRateExposure₁ Q₁ Q₂ d₁ d₂
    set u₀' := eqRankZeroTop D₁ s₁
    set v₀' := eqRankZeroTop D₂ s₂
    set b₁' := eqRankExposure D₁ s₁
    set b₂' := eqRankExposure D₂ s₂
    set v' := eqRankMatch D₁ D₂ s₁ s₂
    set u' := eqRankMatch D₂ D₁ s₂ s₁
    have hu₀_Ico : u₀ ∈ Ico (0 : ℝ) 1 := twoRateLowestRank₁_mem_Ico D₁ D₂ hd₁ hd₂
    have hfoc₁ : ∀ u ∈ Ioo u₀' 1,
        HasDerivAt b₁' (d₁ * Q₂ (v' u) / (1 - d₁ * u)) u :=
      fun u hu ↦ hasDerivAt_eqRankExposure hd₂ hd₁ hs_symm hu
    have hfoc₂ : ∀ v ∈ Ioo v₀' 1,
        HasDerivAt b₂' (d₂ * Q₁ (u' v) / (1 - d₂ * v)) v :=
      fun v hv ↦ hasDerivAt_eqRankExposure hd₁ hd₂ hs hv
    have hv'_deriv : ∀ u ∈ Ioo u₀' 1,
        HasDerivAt v' ((d₁ * Q₂ (v' u) * (1 - d₂ * v' u)) / (d₂ * Q₁ u * (1 - d₁ * u))) u := by
      intro u hu
      obtain ⟨hv'u_Ioo, _⟩ := hv'_open u hu
      have hd₁' := hfoc₁ u hu
      have hd₂' := hfoc₂ (v' u) hv'u_Ioo
      have hcontAt : ContinuousAt v' u := hv'_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
      have hlinv : u' (v' u) = u := hleft_inv ⟨hu.1.le, hu.2.le⟩
      have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀'_Ico.1 hu.1, hu.2⟩
      have hv_01 : v' u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀'_Ico.1 hv'u_Ioo.1, hv'u_Ioo.2⟩
      have hQ₁_ne : Q₁ u ≠ 0 := (quantileFn_pos D₁ hu_01).ne'
      have hQ₂_ne : Q₂ (v' u) ≠ 0 := (quantileFn_pos D₂ hv_01).ne'
      have h1du_ne : 1 - d₁ * u ≠ 0 := (one_sub_mul_pos hd₁ hu_01.2.le).ne'
      have h1dv_ne : 1 - d₂ * v' u ≠ 0 := (one_sub_mul_pos hd₂ hv_01.2.le).ne'
      have hd₂_ne : d₂ * Q₁ (u' (v' u)) / (1 - d₂ * v' u) ≠ 0 := by
        rw [hlinv]
        exact div_ne_zero (mul_ne_zero hd₂.1.ne' hQ₁_ne) h1dv_ne
      have hcomp : b₂' ∘ v' =ᶠ[𝓝 u] b₁' := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
        exact (hv'_open w hw).2
      refine (HasDerivAt.of_comp_left hcontAt hd₂' hd₁' hd₂_ne hcomp).congr_deriv ?_
      rw [hlinv]
      field_simp [hd₂.1.ne', hQ₁_ne, hQ₂_ne, h1du_ne, h1dv_ne]
    have hidx_v' : ∀ u ∈ Ioc u₀' 1,
        twoRateMatchingIndex Q₂ d₂ (v' u) =
          twoRateMatchingIndex Q₁ d₁ u + twoRateMatchingShift Q₁ Q₂ d₁ d₂ := by
      intro u hu
      let Φ : ℝ → ℝ := fun w ↦ twoRateMatchingIndex Q₂ d₂ (v' w) - twoRateMatchingIndex Q₁ d₁ w
      have hΦ_cont : ContinuousOn Φ (Icc u 1) := by
        have hv'_Ioc : MapsTo v' (Icc u 1) (Ioc (0 : ℝ) 1) := by
          intro w hw
          have hgt : v₀' < v' w := by
            rw [← hv'_u₀']
            exact hv'_strict ⟨le_rfl, hu₀'_Ico.2.le⟩ ⟨le_trans hu.1.le hw.1, hw.2⟩
              (lt_of_lt_of_le hu.1 hw.1)
          exact ⟨lt_of_le_of_lt hv₀'_Ico.1 hgt, (hv'_maps ⟨le_trans hu.1.le hw.1, hw.2⟩).2⟩
        have hw_Ioc : Icc u 1 ⊆ Ioc (0 : ℝ) 1 :=
          fun w hw ↦ ⟨lt_of_le_of_lt hu₀'_Ico.1 (lt_of_lt_of_le hu.1 hw.1), hw.2⟩
        exact ((continuousOn_twoRateMatchingIndex D₂ hd₂).comp
          (hv'_cont.mono (Icc_subset_Icc_left hu.1.le)) hv'_Ioc).sub
          ((continuousOn_twoRateMatchingIndex D₁ hd₁).mono hw_Ioc)
      have hΦ_deriv : ∀ w ∈ Ioo u 1, HasDerivAt Φ 0 w := by
        intro w hw
        have hw_u₀' : w ∈ Ioo u₀' 1 := ⟨lt_trans hu.1 hw.1, hw.2⟩
        have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀'_Ico.1 hw_u₀'.1, hw.2⟩
        have hvw_u₀' := (hv'_open w hw_u₀').1
        have hvw_01 : v' w ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀'_Ico.1 hvw_u₀'.1, hvw_u₀'.2⟩
        have hd_idx₂ := hasDerivAt_twoRateMatchingIndex D₂ hd₂ hvw_01
        have hd_idx₁ := hasDerivAt_twoRateMatchingIndex D₁ hd₁ hw_01
        have hd_comp := hd_idx₂.comp w (hv'_deriv w hw_u₀')
        have hQ₂_ne : D₂.quantileFn (v' w) ≠ 0 := (quantileFn_pos D₂ hvw_01).ne'
        have h1dv_ne : 1 - d₂ * v' w ≠ 0 := (one_sub_mul_pos hd₂ hvw_01.2.le).ne'
        have hQ₁_ne : D₁.quantileFn w ≠ 0 := (quantileFn_pos D₁ hw_01).ne'
        have h1dw_ne : 1 - d₁ * w ≠ 0 := (one_sub_mul_pos hd₁ hw_01.2.le).ne'
        refine (hd_comp.sub hd_idx₁).congr_deriv ?_
        dsimp [Q₁, Q₂]
        field_simp [hd₂.1.ne', hQ₁_ne, hQ₂_ne, h1dw_ne, h1dv_ne]
        ring
      have hΦ_eq := eq_of_hasDerivAt_zero hu.2 hΦ_cont hΦ_deriv
      dsimp [Φ] at hΦ_eq
      rw [hv'_one] at hΦ_eq
      unfold twoRateMatchingShift
      linarith
    have hu₀_le_u₀' : u₀ ≤ u₀' := by
      by_contra! hlt
      have hu₀_in : u₀ ∈ Ioo u₀' 1 := ⟨hlt, hu₀_Ico.2⟩
      have hu₀_01 : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀'_Ico.1 hlt, hu₀_Ico.2⟩
      have hv'u₀_01 : v' u₀ ∈ Ioc (0 : ℝ) 1 := by
        have hm := (hv'_open u₀ hu₀_in).1
        exact ⟨lt_of_le_of_lt hv₀'_Ico.1 hm.1, hm.2.le⟩
      have hidx := hidx_v' u₀ ⟨hlt, hu₀_Ico.2.le⟩
      have hgt_lim : twoRateLowerMatchingLimit Q₂ d₂ <
          ((twoRateMatchingIndex Q₁ d₁ u₀ + twoRateMatchingShift Q₁ Q₂ d₁ d₂ : ℝ) : EReal) := by
        rw [← hidx]
        exact twoRateLowerMatchingLimit_lt_coe D₂ hd₂ hv'u₀_01
      have hin := (twoRateLowerMatchingLimit_lt_iff_mem_Ioo D₁ D₂ hd₁ hu₀_01).mp hgt_lim
      exact lt_irrefl u₀ hin.1
    have hu₀'_eq_u₀ : u₀' = u₀ := by
      refine le_antisymm ?_ hu₀_le_u₀'
      by_contra! hlt
      have hu₀'_pos : 0 < u₀' := lt_of_le_of_lt hu₀_Ico.1 hlt
      have hv₀'_zero : v₀' = 0 :=
        (eqRankZeroTop_eq_zero_or hd₁ hd₂ hs).resolve_left hu₀'_pos.ne'
      have hu₀'_in_u₀ : u₀' ∈ Ioo u₀ 1 := ⟨hlt, hu₀'_Ico.2⟩
      obtain ⟨hvc_mem, _⟩ := twoRateRankMatch_mem_and_index_eq D₁ D₂ hd₁ hd₂ hu₀'_in_u₀
      have hv₀_Ico := twoRateLowestRank₁_mem_Ico D₂ D₁ hd₂ hd₁
      have hvc_pos : 0 < v_c u₀' := lt_of_le_of_lt hv₀_Ico.1 hvc_mem.1
      have hv'_cont_u₀' := hv'_cont u₀' ⟨le_rfl, hu₀'_Ico.2.le⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hv'_cont_u₀' (v_c u₀') hvc_pos
      let w := min ((u₀' + 1) / 2) (u₀' + δ / 2)
      have hw_Ioo : w ∈ Ioo u₀' 1 :=
        ⟨lt_min (by linarith [hu₀'_Ico.2]) (by linarith),
          lt_of_le_of_lt (min_le_left _ _) (by linarith [hu₀'_Ico.2])⟩
      have hw_dist : dist w u₀' < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_Ioo.1)]
        have : w ≤ u₀' + δ / 2 := min_le_right _ _
        linarith
      have hvw_lt : v' w < v_c u₀' := by
        have hclose := hδ ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩ hw_dist
        rw [Real.dist_eq, hv'_u₀', hv₀'_zero] at hclose
        linarith [abs_lt.mp hclose]
      have hvw_Ioc : v' w ∈ Ioc (0 : ℝ) 1 := by
        have hm := (hv'_open w hw_Ioo).1
        exact ⟨lt_of_le_of_lt hv₀'_Ico.1 hm.1, hm.2.le⟩
      have hidx_lt : twoRateMatchingIndex Q₂ d₂ (v' w) < twoRateMatchingIndex Q₂ d₂ (v_c u₀') :=
        strictMonoOn_twoRateMatchingIndex D₂ hd₂ hvw_Ioc ⟨hvc_pos, hvc_mem.2.le⟩ hvw_lt
      have hidx_gt : twoRateMatchingIndex Q₁ d₁ u₀' < twoRateMatchingIndex Q₁ d₁ w :=
        strictMonoOn_twoRateMatchingIndex D₁ hd₁ ⟨hu₀'_pos, hu₀'_Ico.2.le⟩
          ⟨lt_trans hu₀'_pos hw_Ioo.1, hw_Ioo.2.le⟩ hw_Ioo.1
      have hvc_idx := (twoRateRankMatch_mem_and_index_eq D₁ D₂ hd₁ hd₂ hu₀'_in_u₀).2
      have hidx_w := hidx_v' w ⟨hw_Ioo.1, hw_Ioo.2.le⟩
      linarith
    have hv'_eq_vc : ∀ u ∈ Ioo u₀ 1, v' u = v_c u := by
      intro u hu
      have hu' : u ∈ Ioo u₀' 1 := by rwa [hu₀'_eq_u₀]
      have hidx₁ := hidx_v' u ⟨hu'.1, hu'.2.le⟩
      have hidx₂ := (twoRateRankMatch_mem_and_index_eq D₁ D₂ hd₁ hd₂ hu).2
      have hvw_Ioc : v' u ∈ Ioc (0 : ℝ) 1 := by
        have hm := (hv'_open u hu').1
        exact ⟨lt_of_le_of_lt hv₀'_Ico.1 hm.1, hm.2.le⟩
      have hvcu_Ioc : v_c u ∈ Ioc (0 : ℝ) 1 := by
        have hm := (twoRateRankMatch_mem_and_index_eq D₁ D₂ hd₁ hd₂ hu).1
        exact ⟨lt_of_le_of_lt (twoRateLowestRank₁_mem_Ico D₂ D₁ hd₂ hd₁).1 hm.1, hm.2.le⟩
      exact (strictMonoOn_twoRateMatchingIndex D₂ hd₂).injOn hvw_Ioc hvcu_Ioc
        (hidx₁.trans hidx₂.symm)
    have hb₁'_eq_B₁ : ∀ u ∈ Ico (0 : ℝ) 1, b₁' u = B₁ u := by
      intro u hu
      rcases le_or_gt u u₀ with hle | hgt
      · dsimp only [B₁]
        rw [hb₁'_zero u ⟨hu.1, by rwa [hu₀'_eq_u₀]⟩, twoRateExposure₁_of_le _ _ _ _ hle]
      · let Δ : ℝ → ℝ := fun w ↦ b₁' w - B₁ w
        have hΔ_cont : ContinuousOn Δ (Icc u₀ u) :=
          (hb₁'_cont.mono (fun w hw ↦ ⟨hu₀_Ico.1.trans hw.1, lt_of_le_of_lt hw.2 hu.2⟩)).sub
            ((continuousOn_twoRateExposure₁ D₁ D₂ hd₁ hd₂).mono (Icc_subset_Icc hu₀_Ico.1 hu.2.le))
        have hΔ_deriv : ∀ w ∈ Ioo u₀ u, HasDerivAt Δ 0 w := by
          intro w hw
          have hw_u₀ : w ∈ Ioo u₀ 1 := ⟨hw.1, lt_trans hw.2 hu.2⟩
          have hw_u₀' : w ∈ Ioo u₀' 1 := by rwa [hu₀'_eq_u₀]
          have hd₁' := hfoc₁ w hw_u₀'
          rw [hv'_eq_vc w hw_u₀] at hd₁'
          have hd₂' := hasDerivAt_twoRateExposure₁ D₁ D₂ hd₁ hd₂ hw_u₀
          refine (hd₁'.sub hd₂').congr_deriv ?_
          dsimp [Q₂, v_c, Q₁]
          ring
        have hΔ_u₀ : Δ u₀ = 0 := by
          dsimp [Δ, B₁, u₀]
          rw [hb₁'_zero (twoRateLowestRank₁ Q₁ Q₂ d₁ d₂) ⟨hu₀_Ico.1, hu₀'_eq_u₀.symm.le⟩,
            twoRateExposure₁_of_le _ _ _ _ le_rfl, sub_self]
        have hΔ_eq := eq_of_hasDerivAt_zero hgt.le hΔ_cont hΔ_deriv
        rw [hΔ_u₀] at hΔ_eq
        dsimp [Δ] at hΔ_eq
        linarith
    intro x hx
    rcases hx.2.lt_or_eq with hlt_max | heq_max
    · have hu_Ioo : D₁.cdfFn x ∈ Ioo (0 : ℝ) 1 := cdfFn_mem_Ioo D₁ ⟨hx.1, hlt_max⟩
      have hqx : D₁.quantileFn (D₁.cdfFn x) = x := D₁.quantileFn_cdfFn ⟨hx.1.le, hx.2⟩
      have hs₁x := ofReal_eqRankExposure_of_mem_Ioo hd₂ hs hu_Ioo
      rw [hqx] at hs₁x
      have hb_nn := twoRateExposure₁_nonneg D₁ D₂ hd₁ hd₂ hu_Ioo.2.le
      have hb_eq_x : eqRankExposure D₁ s₁ (D₁.cdfFn x) = B₁ (D₁.cdfFn x) :=
        hb₁'_eq_B₁ _ ⟨hu_Ioo.1.le, hu_Ioo.2⟩
      rw [← hs₁x, hb_eq_x,
        twoRateExtendedStrategy₁_of_ge_θMin expTech D₁ D₂ d₁ d₂ hx.1.le,
        twoRatePhysicalStrategy₁, expTech_invHazardClock_of_nonneg hb_nn]
    · have hx_pos : 0 < x := D₁.θMin_nonneg.trans_lt hx.1
      have hsup_eq_x : eqSupAction D₁ s₁ = s₁ x := by
        refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (le_iSup₂ (f := fun z _ ↦ s₁ z) x hx)
        have hzx : z ≤ x := (ENNReal.ofReal_le_ofReal_iff hx_pos.le).mp (hz.2.trans_eq heq_max.symm)
        exact monotoneOn_twoRateEq_strategy hd₂ hs hz hx hzx
      have htend₁ := tendsto_ofReal_eqRankExposure hd₁ hd₂ hs
      have hB₁_tend : Tendsto B₁ (𝓝[<] 1) (𝓝 (B₁ 1)) := by
        have h1 := continuousOn_twoRateExposure₁ D₁ D₂ hd₁ hd₂ 1 ⟨zero_le_one, le_rfl⟩
        exact h1.mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
      have htend₂ : Tendsto (fun u ↦ ENNReal.ofReal (b₁' u)) (𝓝[<] 1)
          (𝓝 (ENNReal.ofReal (B₁ 1))) := by
        refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB₁_tend).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
        dsimp only [Function.comp_apply]
        rw [hb₁'_eq_B₁ u ⟨hu.1.le, hu.2⟩]
      have hs₁_val : s₁ x = ENNReal.ofReal (B₁ 1) :=
        hsup_eq_x ▸ tendsto_nhds_unique htend₁ htend₂
      have hcdf_x : D₁.cdfFn x = 1 := D₁.cdfFn_of_θMax_le heq_max.ge
      have hb1_nn := twoRateExposure₁_nonneg D₁ D₂ hd₁ hd₂ le_rfl
      rw [hs₁_val, twoRateExtendedStrategy₁_of_ge_θMin expTech D₁ D₂ d₁ d₂ hx.1.le,
        twoRatePhysicalStrategy₁, hcdf_x, expTech_invHazardClock_of_nonneg hb1_nn]
  exact ⟨h_one hc₁ hc₂ heq, h_one hc₂ hc₁ (isTwoRatePerturbedEquilibrium_symm heq)⟩

private lemma eqOn_twoRateExtendedStrategy_of_isTwoRatePerturbedEquilibrium
    (G : EscalationTech) (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1)
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {σ₁' σ₂' : ℝ → ℝ≥0∞}
    (heq : IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ σ₁' σ₂') :
    EqOn σ₁' (twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂) F₁.posSupportInterval ∧
      EqOn σ₂' (twoRateExtendedStrategy₂ G F₁ F₂ c₁ c₂) F₂.posSupportInterval := by
  have heq_exp : IsTwoRatePerturbedEquilibrium expTech F₁ F₂ c₁ c₂
      (G.toHazardAction ∘ σ₁') (G.toHazardAction ∘ σ₂') := by
    refine ⟨G.measurable_toHazardAction.comp heq.1, G.measurable_toHazardAction.comp heq.2.1,
      fun θ hθ b ↦ ?_, fun θ hθ b ↦ ?_⟩
    · have hbr := heq.2.2.1 θ hθ (G.fromHazardAction b)
      rwa [perturbedInterimPayoff_eq_expTech G F₂ c₂ θ (G.fromHazardAction b),
        G.toHazardAction_fromHazardAction, perturbedInterimPayoff_eq_expTech G F₂ c₂ θ (σ₁' θ)]
        at hbr
    · have hbr := heq.2.2.2 θ hθ (G.fromHazardAction b)
      rwa [perturbedInterimPayoff_eq_expTech G F₁ c₁ θ (G.fromHazardAction b),
        G.toHazardAction_fromHazardAction, perturbedInterimPayoff_eq_expTech G F₁ c₁ θ (σ₂' θ)]
        at hbr
  obtain ⟨h₁, h₂⟩ := eqOn_twoRateExtendedStrategy_expTech F₁ F₂ hc₁ hc₂ heq_exp
  have recover : ∀ {D₁ D₂ : RegularValueDist} {d₁ d₂ : ℝ} {s : ℝ → ℝ≥0∞},
      d₁ ∈ Ioo (0 : ℝ) 1 → d₂ ∈ Ioo (0 : ℝ) 1 →
      EqOn (G.toHazardAction ∘ s) (twoRateExtendedStrategy₁ expTech D₁ D₂ d₁ d₂)
        D₁.posSupportInterval →
      EqOn s (twoRateExtendedStrategy₁ G D₁ D₂ d₁ d₂) D₁.posSupportInterval := by
    intro D₁ D₂ d₁ d₂ s hd₁ hd₂ hs x hx
    have htx : G.toHazardAction (s x) = twoRateExtendedStrategy₁ expTech D₁ D₂ d₁ d₂ x := hs hx
    have hne_top : G.toHazardAction (s x) ≠ ⊤ := by
      rw [htx, twoRateExtendedStrategy₁_of_ge_θMin expTech D₁ D₂ d₁ d₂ hx.1.le]
      exact ENNReal.ofReal_ne_top
    have hlt_tMax : s x < G.tMax := by
      by_contra hge
      simp [EscalationTech.toHazardAction, hge] at hne_top
    rw [← G.fromHazardAction_toHazardAction hlt_tMax.le, htx,
      fromHazardAction_twoRateExtendedStrategy₁_expTech G D₁ D₂ hd₁ hd₂ x]
  exact ⟨recover hc₁ hc₂ h₁, recover hc₂ hc₁ h₂⟩

/-- Explicit canonical characterization of the $(c_1, c_2)$-perturbed equilibrium and rank matching
(`online.tex`, Online Appendix OA, eq. `\eqref{two-rate-matching}`). -/
theorem twoRatePerturbedEquilibrium_canonical_props
    (F₁ F₂ : RegularValueDist) (G : EscalationTech) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let σ₁ := twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂
    let σ₂ := twoRateExtendedStrategy₂ G F₁ F₂ c₁ c₂
    let u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
    let v₀ := twoRateLowestRank₂ Q₁ Q₂ c₁ c₂
    let bTop := twoRateExposure₁ Q₁ Q₂ c₁ c₂ 1
    let v_c := twoRateRankMatch Q₁ Q₂ c₁ c₂
    let u_c := twoRateRankMatch Q₂ Q₁ c₂ c₁
    let b₁ := fun u ↦ G.hazardClock (σ₁ (Q₁ u)).toReal
    let b₂ := fun v ↦ G.hazardClock (σ₂ (Q₂ v)).toReal
    IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ σ₁ σ₂ ∧
      (∀ σ₁' σ₂' : ℝ → ℝ≥0∞, IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ σ₁' σ₂' →
        EqOn σ₁' σ₁ F₁.posSupportInterval ∧ EqOn σ₂' σ₂ F₂.posSupportInterval) ∧
      (∀ x ∈ F₁.supportInterval, σ₁ x < G.tMax) ∧
      (∀ y ∈ F₂.supportInterval, σ₂ y < G.tMax) ∧
      (∀ u ∈ Ico (0 : ℝ) 1, b₁ u = twoRateExposure₁ Q₁ Q₂ c₁ c₂ u) ∧
      (∀ v ∈ Ico (0 : ℝ) 1, b₂ v = twoRateExposure₂ Q₁ Q₂ c₁ c₂ v) ∧
      u₀ ∈ Ico (0 : ℝ) 1 ∧ v₀ ∈ Ico (0 : ℝ) 1 ∧ u₀ * v₀ = 0 ∧
      (∀ u ∈ Ioo (0 : ℝ) 1,
        (twoRateLowerMatchingLimit Q₂ c₂ <
          ((twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂ : ℝ) : EReal) ↔
            u ∈ Ioo u₀ 1)) ∧
      ContinuousOn b₁ (Ico 0 1) ∧ ContinuousOn b₂ (Ico 0 1) ∧
      0 < bTop ∧ bTop = twoRateExposure₂ Q₁ Q₂ c₁ c₂ 1 ∧
      Tendsto b₁ (𝓝[<] 1) (𝓝 bTop) ∧ Tendsto b₂ (𝓝[<] 1) (𝓝 bTop) ∧
      (∀ u ∈ Icc 0 u₀, b₁ u = 0) ∧ (∀ v ∈ Icc 0 v₀, b₂ v = 0) ∧
      StrictMonoOn b₁ (Ico u₀ 1) ∧ StrictMonoOn b₂ (Ico v₀ 1) ∧
      ContinuousOn v_c (Icc u₀ 1) ∧ StrictMonoOn v_c (Icc u₀ 1) ∧
      MapsTo v_c (Icc u₀ 1) (Icc v₀ 1) ∧ MapsTo u_c (Icc v₀ 1) (Icc u₀ 1) ∧
      LeftInvOn u_c v_c (Icc u₀ 1) ∧ RightInvOn u_c v_c (Icc v₀ 1) ∧
      v_c u₀ = v₀ ∧ v_c 1 = 1 ∧
      (∀ u ∈ Ioo u₀ 1, ∀ v ∈ Ioo v₀ 1,
        b₁ u = b₂ v ↔
          twoRateMatchingIndex Q₂ c₂ v =
            twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂) ∧
      (∀ u ∈ Ioo u₀ 1,
        b₁ u = b₂ (v_c u) ∧ DifferentiableAt ℝ b₁ u ∧
          deriv b₁ u = c₁ * Q₂ (v_c u) / (1 - c₁ * u)) ∧
      (∀ v ∈ Ioo v₀ 1,
        b₂ v = b₁ (u_c v) ∧ DifferentiableAt ℝ b₂ v ∧
          deriv b₂ v = c₂ * Q₁ (u_c v) / (1 - c₂ * v)) := by
  intro Q₁ Q₂ σ₁ σ₂ u₀ v₀ bTop v_c u_c b₁ b₂
  have hu₀ : u₀ ∈ Ico (0 : ℝ) 1 := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  have hv₀ : v₀ ∈ Ico (0 : ℝ) 1 := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
  have hb₁_eq : ∀ u ∈ Ico (0 : ℝ) 1, b₁ u = twoRateExposure₁ Q₁ Q₂ c₁ c₂ u :=
    fun u hu ↦ hazardClock_toReal_twoRateExtendedStrategy₁ G F₁ F₂ hc₁ hc₂ hu
  have hb₂_eq : ∀ v ∈ Ico (0 : ℝ) 1, b₂ v = twoRateExposure₂ Q₁ Q₂ c₁ c₂ v :=
    fun v hv ↦ hazardClock_toReal_twoRateExtendedStrategy₁ G F₂ F₁ hc₂ hc₁ hv
  have hB₁_cont := continuousOn_twoRateExposure₁ F₁ F₂ hc₁ hc₂
  have hB₂_cont := continuousOn_twoRateExposure₁ F₂ F₁ hc₂ hc₁
  have hb₁_cont : ContinuousOn b₁ (Ico 0 1) :=
    (hB₁_cont.mono Ico_subset_Icc_self).congr fun u hu ↦ hb₁_eq u hu
  have hb₂_cont : ContinuousOn b₂ (Ico 0 1) :=
    (hB₂_cont.mono Ico_subset_Icc_self).congr fun v hv ↦ hb₂_eq v hv
  have hbTop_pos : 0 < bTop := twoRateExposure₁_one_pos F₁ F₂ hc₁ hc₂
  have hbTop_eq : bTop = twoRateExposure₂ Q₁ Q₂ c₁ c₂ 1 := by
    dsimp [bTop]
    rw [twoRateExposure₁_eq_comp_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hu₀.2.le, le_rfl⟩]
    dsimp only [Q₁, Q₂]
    rw [twoRateRankMatch_one F₁ F₂ hc₁ hc₂]
  have hb₁_tend : Tendsto b₁ (𝓝[<] 1) (𝓝 bTop) := by
    have hB_tend : Tendsto (twoRateExposure₁ Q₁ Q₂ c₁ c₂) (𝓝[<] 1) (𝓝 bTop) :=
      (hB₁_cont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    refine hB_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact (hb₁_eq u ⟨hu.1.le, hu.2⟩).symm
  have hb₂_tend : Tendsto b₂ (𝓝[<] 1) (𝓝 bTop) := by
    rw [hbTop_eq]
    have hB_tend : Tendsto (twoRateExposure₂ Q₁ Q₂ c₁ c₂) (𝓝[<] 1)
        (𝓝 (twoRateExposure₂ Q₁ Q₂ c₁ c₂ 1)) :=
      (hB₂_cont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    refine hB_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
    exact (hb₂_eq v ⟨hv.1.le, hv.2⟩).symm
  have hb₁_zero : ∀ u ∈ Icc 0 u₀, b₁ u = 0 := fun u hu ↦ by
    rw [hb₁_eq u ⟨hu.1, lt_of_le_of_lt hu.2 hu₀.2⟩, twoRateExposure₁_of_le _ _ _ _ hu.2]
  have hb₂_zero : ∀ v ∈ Icc 0 v₀, b₂ v = 0 := fun v hv ↦ by
    rw [hb₂_eq v ⟨hv.1, lt_of_le_of_lt hv.2 hv₀.2⟩]
    exact twoRateExposure₁_of_le Q₂ Q₁ c₂ c₁ hv.2
  have hb₁_strict : StrictMonoOn b₁ (Ico u₀ 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    rw [hb₁_eq u₁ ⟨hu₀.1.trans hu₁.1, hu₁.2⟩, hb₁_eq u₂ ⟨hu₀.1.trans hu₂.1, hu₂.2⟩]
    exact strictMonoOn_twoRateExposure₁ F₁ F₂ hc₁ hc₂ ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₂.1, hu₂.2.le⟩ hlt
  have hb₂_strict : StrictMonoOn b₂ (Ico v₀ 1) := by
    intro v₁ hv₁ v₂ hv₂ hlt
    rw [hb₂_eq v₁ ⟨hv₀.1.trans hv₁.1, hv₁.2⟩, hb₂_eq v₂ ⟨hv₀.1.trans hv₂.1, hv₂.2⟩]
    exact strictMonoOn_twoRateExposure₁ F₂ F₁ hc₂ hc₁ ⟨hv₁.1, hv₁.2.le⟩ ⟨hv₂.1, hv₂.2.le⟩ hlt
  have hmatch_iff : ∀ u ∈ Ioo u₀ 1, ∀ v ∈ Ioo v₀ 1,
      b₁ u = b₂ v ↔
        twoRateMatchingIndex Q₂ c₂ v =
          twoRateMatchingIndex Q₁ c₁ u + twoRateMatchingShift Q₁ Q₂ c₁ c₂ := by
    intro u hu v hv
    obtain ⟨hvcu_Ioo, hidx_vc⟩ := twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ hu
    have hb_match : b₁ u = b₂ (v_c u) := by
      rw [hb₁_eq u ⟨hu₀.1.trans hu.1.le, hu.2⟩,
        hb₂_eq (v_c u) ⟨hv₀.1.trans hvcu_Ioo.1.le, hvcu_Ioo.2⟩]
      exact twoRateExposure₁_eq_comp_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hu.1.le, hu.2.le⟩
    rw [hb_match, ← hidx_vc]
    have hvcu_01 : v_c u ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hvcu_Ioo.1, hvcu_Ioo.2.le⟩
    have hv_01 : v ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hv.1, hv.2.le⟩
    exact ⟨fun heq_b ↦ congrArg (twoRateMatchingIndex Q₂ c₂)
        (hb₂_strict.injOn ⟨hvcu_Ioo.1.le, hvcu_Ioo.2⟩ ⟨hv.1.le, hv.2⟩ heq_b).symm,
      fun heq_idx ↦ congrArg b₂
        ((strictMonoOn_twoRateMatchingIndex F₂ hc₂).injOn hv_01 hvcu_01 heq_idx).symm⟩
  have hfoc_b₁ : ∀ u ∈ Ioo u₀ 1,
      b₁ u = b₂ (v_c u) ∧ DifferentiableAt ℝ b₁ u ∧
        deriv b₁ u = c₁ * Q₂ (v_c u) / (1 - c₁ * u) := by
    intro u hu
    have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hu₀.1 hu.1, hu.2⟩
    have hvcu_Ioo := (twoRateRankMatch_mem_and_index_eq F₁ F₂ hc₁ hc₂ hu).1
    have hb_eq_vc : b₁ u = b₂ (v_c u) := by
      rw [hb₁_eq u ⟨hu_01.1.le, hu_01.2⟩,
        hb₂_eq (v_c u) ⟨hv₀.1.trans hvcu_Ioo.1.le, hvcu_Ioo.2⟩]
      exact twoRateExposure₁_eq_comp_twoRateRankMatch F₁ F₂ hc₁ hc₂ ⟨hu.1.le, hu.2.le⟩
    have hd_B₁ := hasDerivAt_twoRateExposure₁ F₁ F₂ hc₁ hc₂ hu
    have hd_b₁ : HasDerivAt b₁ (c₁ * Q₂ (v_c u) / (1 - c₁ * u)) u := by
      refine hd_B₁.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu_01.1 hu_01.2] with w hw
      exact hb₁_eq w ⟨hw.1.le, hw.2⟩
    exact ⟨hb_eq_vc, hd_b₁.differentiableAt, hd_b₁.deriv⟩
  have hfoc_b₂ : ∀ v ∈ Ioo v₀ 1,
      b₂ v = b₁ (u_c v) ∧ DifferentiableAt ℝ b₂ v ∧
        deriv b₂ v = c₂ * Q₁ (u_c v) / (1 - c₂ * v) := by
    intro v hv
    have hv_01 : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv₀.1 hv.1, hv.2⟩
    have hucv_Ioo := (twoRateRankMatch_mem_and_index_eq F₂ F₁ hc₂ hc₁ hv).1
    have hb_eq_uc : b₂ v = b₁ (u_c v) := by
      rw [hb₂_eq v ⟨hv_01.1.le, hv_01.2⟩,
        hb₁_eq (u_c v) ⟨hu₀.1.trans hucv_Ioo.1.le, hucv_Ioo.2⟩]
      exact twoRateExposure₁_eq_comp_twoRateRankMatch F₂ F₁ hc₂ hc₁ ⟨hv.1.le, hv.2.le⟩
    have hd_B₂ := hasDerivAt_twoRateExposure₁ F₂ F₁ hc₂ hc₁ hv
    have hd_b₂ : HasDerivAt b₂ (c₂ * Q₁ (u_c v) / (1 - c₂ * v)) v := by
      refine hd_B₂.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hv_01.1 hv_01.2] with w hw
      exact hb₂_eq w ⟨hw.1.le, hw.2⟩
    exact ⟨hb_eq_uc, hd_b₂.differentiableAt, hd_b₂.deriv⟩
  exact ⟨isTwoRatePerturbedEquilibrium_canonical G F₁ F₂ hc₁ hc₂,
    fun σ₁' σ₂' h ↦ eqOn_twoRateExtendedStrategy_of_isTwoRatePerturbedEquilibrium G F₁ F₂ hc₁ hc₂ h,
    fun x _ ↦ twoRateExtendedStrategy₁_lt_tMax G F₁ F₂ hc₁ hc₂ x,
    fun y _ ↦ twoRateExtendedStrategy₁_lt_tMax G F₂ F₁ hc₂ hc₁ y,
    hb₁_eq, hb₂_eq, hu₀, hv₀, twoRateLowestRank_mul_eq_zero F₁ F₂ hc₁ hc₂,
    fun u hu ↦ twoRateLowerMatchingLimit_lt_iff_mem_Ioo F₁ F₂ hc₁ hu,
    hb₁_cont, hb₂_cont, hbTop_pos, hbTop_eq, hb₁_tend, hb₂_tend, hb₁_zero, hb₂_zero,
    hb₁_strict, hb₂_strict,
    continuousOn_twoRateRankMatch F₁ F₂ hc₁ hc₂, strictMonoOn_twoRateRankMatch F₁ F₂ hc₁ hc₂,
    mapsTo_twoRateRankMatch F₁ F₂ hc₁ hc₂, mapsTo_twoRateRankMatch F₂ F₁ hc₂ hc₁,
    leftInvOn_twoRateRankMatch F₁ F₂ hc₁ hc₂, leftInvOn_twoRateRankMatch F₂ F₁ hc₂ hc₁,
    twoRateRankMatch_u₀ Q₁ Q₂ c₁ c₂, twoRateRankMatch_one F₁ F₂ hc₁ hc₂,
    hmatch_iff, hfoc_b₁, hfoc_b₂⟩

/-! ### 4. Two-Rate Sequential Limits as $(c_{1,n}, c_{2,n}) \to (1, 1)$ -/

private lemma continuousOn_limitMatchingIntegrand (F : RegularValueDist) :
    ContinuousOn (fun s ↦ 1 / (F.quantileFn s * (1 - s))) (Ioo (0 : ℝ) 1) :=
  continuousOn_const.div
    ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
      (continuousOn_const.sub continuousOn_id))
    fun _ hs ↦ (mul_pos (quantileFn_pos F hs) (sub_pos.mpr hs.2)).ne'

private lemma intervalIntegrable_limitMatchingIntegrand (F : RegularValueDist) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ 1 / (F.quantileFn s * (1 - s))) volume a b :=
  ((continuousOn_limitMatchingIntegrand F).mono
    (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable

private lemma strictMonoOn_matchingIndex_Ioo (F : RegularValueDist) :
    StrictMonoOn (matchingIndex F.quantileFn) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := intervalIntegrable_limitMatchingIntegrand F h12 hu
  have h2 := intervalIntegrable_limitMatchingIntegrand F hu hv
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hpos : 0 < ∫ s in u..v, 1 / (F.quantileFn s * (1 - s)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on h2
      (fun s hs ↦ one_div_pos.mpr
        (mul_pos (quantileFn_pos F ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩)
          (sub_pos.mpr (hs.2.trans hv.2))))
      huv
  change matchingIndex F.quantileFn u < matchingIndex F.quantileFn v
  unfold matchingIndex
  linarith

private lemma tendsto_matchingIndex_nhdsLT_one (F : RegularValueDist) :
    Tendsto (fun w ↦ (matchingIndex F.quantileFn w : EReal)) (𝓝[<] (1 : ℝ))
      (𝓝 (upperMatchingLimit F.quantileFn)) := by
  let f : ℝ → ℝ := fun s ↦ 1 / (F.quantileFn s * (1 - s))
  have ha : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2)) := tendsto_const_nhds
  have hb : Tendsto (id : ℝ → ℝ) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcov : AECover (volume.restrict (Ioo (1 / 2 : ℝ) 1)) (𝓝[<] (1 : ℝ))
      (fun w ↦ Ioo (1 / 2) w) :=
    aecover_Ioo_of_Ioo ha hb
  have hfm : AEMeasurable (fun s ↦ ENNReal.ofReal (f s))
      (volume.restrict (Ioo (1 / 2 : ℝ) 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((continuousOn_limitMatchingIntegrand F).mono
        (Ioo_subset_Ioo_left (by norm_num))).aemeasurable measurableSet_Ioo)
  have hlin := hcov.lintegral_tendsto_of_countably_generated hfm
  have hlim : Tendsto
      (fun w ↦ ((∫⁻ s in Ioo (1 / 2) w, ENNReal.ofReal (f s)
        ∂volume.restrict (Ioo (1 / 2 : ℝ) 1)) : EReal))
      (𝓝[<] (1 : ℝ)) (𝓝 (upperMatchingLimit F.quantileFn)) :=
    continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hlin
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with w hw
  have hsub : Ioo (1 / 2) w ⊆ Ioo (1 / 2 : ℝ) 1 := Ioo_subset_Ioo_right hw.2.le
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
  have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw.1], hw.2⟩
  have hint : IntegrableOn f (Ioo (1 / 2) w) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1.le).mp
      (intervalIntegrable_limitMatchingIntegrand F ⟨by norm_num, by norm_num⟩ hw_Ioo)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2) w)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (one_div_pos.mpr
      (mul_pos (quantileFn_pos F ⟨by linarith [hs.1], hs.2.trans hw.2⟩)
        (sub_pos.mpr (hs.2.trans hw.2)))).le
  have hint_nonneg : 0 ≤ ∫ s in Ioo (1 / 2) w, f s := setIntegral_nonneg_of_ae_restrict hnn
  have heq_int : ∫ s in Ioo (1 / 2) w, f s = matchingIndex F.quantileFn w := by
    rw [matchingIndex, intervalIntegral.integral_of_le hw.1.le, integral_Ioc_eq_integral_Ioo]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, EReal.coe_ennreal_ofReal,
    max_eq_left hint_nonneg, heq_int]

private lemma tendsto_twoRateMatchingIndex (F : RegularValueDist) {w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun c ↦ twoRateMatchingIndex F.quantileFn c w) (𝓝[<] (1 : ℝ))
      (𝓝 (matchingIndex F.quantileFn w)) := by
  let Q := F.quantileFn
  let a := min (1 / 2 : ℝ) w
  let b := max (1 / 2 : ℝ) w
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) hw.1, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _), max_lt (by norm_num) hw.2⟩
  have hqa_pos : 0 < Q a := quantileFn_pos F ha
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  let B := 1 / (Q a * (1 - b))
  have heq : (fun c ↦ twoRateMatchingIndex Q c w) =
      fun c ↦ ∫ s in (1 / 2 : ℝ)..w, twoRateMatchingIntegrand Q c s :=
    funext fun c ↦ twoRateMatchingIndex_eq_integral Q c w
  rw [heq, matchingIndex]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
    have hcont : ContinuousOn (twoRateMatchingIntegrand Q c) (uIcc (1 / 2 : ℝ) w) :=
      (continuousOn_twoRateMatchingIntegrand F hc).mono
        (ordConnected_Ioo.uIcc_subset ⟨by norm_num, by norm_num⟩ hw)
    exact (hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
    filter_upwards with s hs
    have hs_ab : s ∈ Icc a b := uIoc_subset_uIcc hs
    have hqs_ge : Q a ≤ Q s :=
      F.strictMonoOn_quantileFn.monotoneOn ⟨ha.1.le, ha.2⟩
        ⟨ha.1.le.trans hs_ab.1, hs_ab.2.trans_lt hb.2⟩ hs_ab.1
    have h1cs_ge : 1 - b ≤ 1 - c * s := by
      have hs_pos : 0 < s := ha.1.trans_le hs_ab.1
      nlinarith [hc.2, hs_pos, hs_ab.2]
    have hden_ge : Q a * (1 - b) ≤ Q s * (1 - c * s) :=
      mul_le_mul hqs_ge h1cs_ge h1b_pos.le (hqa_pos.le.trans hqs_ge)
    have hden_pos : 0 < Q s * (1 - c * s) := (mul_pos hqa_pos h1b_pos).trans_le hden_ge
    dsimp only [twoRateMatchingIntegrand]
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hc.1 hden_pos)]
    exact (div_le_div_of_nonneg_right hc.2.le hden_pos.le).trans
      (one_div_le_one_div_of_le (mul_pos hqa_pos h1b_pos) hden_ge)
  · exact intervalIntegrable_const
  · filter_upwards with s hs
    have hs_ab : s ∈ Icc a b := uIoc_subset_uIcc hs
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_le hs_ab.1, hs_ab.2.trans_lt hb.2⟩
    have hden_ne : Q s * (1 - 1 * s) ≠ 0 := by
      rw [one_mul]
      exact (mul_pos (quantileFn_pos F hs_Ioo) (sub_pos.mpr hs_Ioo.2)).ne'
    have hcont_c : ContinuousAt (fun c : ℝ ↦ c / (Q s * (1 - c * s))) 1 :=
      ContinuousAt.div continuousAt_id (by fun_prop) hden_ne
    simpa [twoRateMatchingIntegrand] using hcont_c.tendsto.mono_left nhdsWithin_le_nhds

private lemma twoRateMatchingIndex_one_le_upperMatchingLimit (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    (twoRateMatchingIndex F.quantileFn c 1 : EReal) ≤ upperMatchingLimit F.quantileFn := by
  let Q := F.quantileFn
  let fc := twoRateMatchingIntegrand Q c
  have hint : IntegrableOn fc (Ioo (1 / 2 : ℝ) 1) volume :=
    integrableOn_twoRateMatchingIntegrand_Ioo F hc ⟨by norm_num, by norm_num⟩
      ⟨zero_lt_one, le_rfl⟩ (by norm_num)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fc := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (twoRateMatchingIntegrand_pos F hc ⟨by linarith [hs.1], hs.2⟩).le
  have heq : twoRateMatchingIndex Q c 1 = ∫ s in Ioo (1 / 2 : ℝ) 1, fc s := by
    rw [twoRateMatchingIndex_eq_integral,
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  have hint_nn : 0 ≤ twoRateMatchingIndex Q c 1 := by
    rw [heq]; exact setIntegral_nonneg_of_ae_restrict hnn
  have hle_lin : ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (fc s) ≤
      ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (1 / (Q s * (1 - s))) := by
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
    have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hqs_pos : 0 < Q s := quantileFn_pos F hs_Ioo
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    have h1cs_ge : 1 - s ≤ 1 - c * s := by nlinarith [hc.2, hs.1]
    have hden_ge : Q s * (1 - s) ≤ Q s * (1 - c * s) :=
      mul_le_mul_of_nonneg_left h1cs_ge hqs_pos.le
    exact (div_le_div_of_nonneg_right hc.2.le ((mul_pos hqs_pos h1s_pos).trans_le hden_ge).le).trans
      (one_div_le_one_div_of_le (mul_pos hqs_pos h1s_pos) hden_ge)
  have hcoe : (twoRateMatchingIndex Q c 1 : EReal) =
      ((∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (fc s)) : EReal) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← heq, EReal.coe_ennreal_ofReal,
      max_eq_left hint_nn]
  rw [hcoe, upperMatchingLimit]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_lin

private lemma tendsto_twoRateMatchingIndex_one_nhdsLT (F : RegularValueDist) :
    Tendsto (fun c ↦ (twoRateMatchingIndex F.quantileFn c 1 : EReal)) (𝓝[<] (1 : ℝ))
      (𝓝 (upperMatchingLimit F.quantileFn)) := by
  let Q := F.quantileFn
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hev_w : ∀ᶠ w in 𝓝[<] (1 : ℝ), a < (matchingIndex Q w : EReal) :=
      (tendsto_matchingIndex_nhdsLT_one F) (Ioi_mem_nhds ha)
    obtain ⟨w, hw_gt, hw_Ioo⟩ :=
      (hev_w.and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
    obtain ⟨a', ha'_gt, ha'_lt_coe⟩ := EReal.lt_iff_exists_real_btwn.mp hw_gt
    have ha'_lt : a' < matchingIndex Q w := EReal.coe_lt_coe_iff.mp ha'_lt_coe
    have hw_01 : w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw_Ioo.1], hw_Ioo.2⟩
    have hev_c := (tendsto_twoRateMatchingIndex F hw_01) (Ioi_mem_nhds ha'_lt)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hev_c] with c hc hcw
    have hle_w1 : twoRateMatchingIndex Q c w ≤ twoRateMatchingIndex Q c 1 :=
      (strictMonoOn_twoRateMatchingIndex F hc).monotoneOn
        ⟨hw_01.1, hw_01.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hw_01.2.le
    exact ha'_gt.trans (EReal.coe_lt_coe_iff.mpr (hcw.trans_le hle_w1))
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
    exact (twoRateMatchingIndex_one_le_upperMatchingLimit F hc).trans_lt hb

private lemma lowerMatchingLimit_le_twoRateLowerMatchingLimit (F : RegularValueDist) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    lowerMatchingLimit F.quantileFn ≤ twoRateLowerMatchingLimit F.quantileFn c := by
  unfold lowerMatchingLimit twoRateLowerMatchingLimit
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hqs_pos : 0 < F.quantileFn s := quantileFn_pos F hs_Ioo
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_Ioo.2
  have h1cs_ge : 1 - s ≤ 1 - c * s := by nlinarith [hc.2, hs.1]
  have hden_ge : F.quantileFn s * (1 - s) ≤ F.quantileFn s * (1 - c * s) :=
    mul_le_mul_of_nonneg_left h1cs_ge hqs_pos.le
  exact (div_le_div_of_nonneg_right hc.2.le ((mul_pos hqs_pos h1s_pos).trans_le hden_ge).le).trans
    (one_div_le_one_div_of_le (mul_pos hqs_pos h1s_pos) hden_ge)

private lemma isAdmissibleShift_of_tendsto_twoRateMatchingShift (F₁ F₂ : RegularValueDist)
    {c₁_seq c₂_seq : ℕ → ℝ} {k : ℝ}
    (hc_mem : ∀ n, c₁_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₂_seq n ∈ Ioo (0 : ℝ) 1)
    (hc₁_lim : Tendsto c₁_seq atTop (𝓝 1)) (hc₂_lim : Tendsto c₂_seq atTop (𝓝 1))
    (hC_lim : Tendsto
      (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n))
      atTop (𝓝 k)) :
    IsAdmissibleShift F₁.quantileFn F₂.quantileFn k := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  have hc₁_lt : Tendsto c₁_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₁_lim, Eventually.of_forall fun n ↦ (hc_mem n).1.2⟩
  have hc₂_lt : Tendsto c₂_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₂_lim, Eventually.of_forall fun n ↦ (hc_mem n).2.2⟩
  have hlim₁ : Tendsto (fun n ↦ (twoRateMatchingIndex Q₁ (c₁_seq n) 1 : EReal)) atTop
      (𝓝 (upperMatchingLimit Q₁)) :=
    (tendsto_twoRateMatchingIndex_one_nhdsLT F₁).comp hc₁_lt
  have hlim₂ : Tendsto (fun n ↦ (twoRateMatchingIndex Q₂ (c₂_seq n) 1 : EReal)) atTop
      (𝓝 (upperMatchingLimit Q₂)) :=
    (tendsto_twoRateMatchingIndex_one_nhdsLT F₂).comp hc₂_lt
  by_cases htop₁ : upperMatchingLimit Q₁ = ⊤
  · by_cases htop₂ : upperMatchingLimit Q₂ = ⊤
    · exact Or.inl ⟨htop₁, htop₂⟩
    · exfalso
      have hbot₂ : upperMatchingLimit Q₂ ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe 0) (EReal.coe_ennreal_nonneg _)).ne'
      lift upperMatchingLimit Q₂ to ℝ using ⟨htop₂, hbot₂⟩ with L₂ hL₂
      have hreal₂ : Tendsto (fun n ↦ twoRateMatchingIndex Q₂ (c₂_seq n) 1) atTop (𝓝 L₂) :=
        EReal.tendsto_coe.mp hlim₂
      have hreal₁ : Tendsto (fun n ↦ twoRateMatchingIndex Q₁ (c₁_seq n) 1) atTop (𝓝 (L₂ - k)) := by
        have heq : (fun n ↦ twoRateMatchingIndex Q₁ (c₁_seq n) 1) =
            fun n ↦ twoRateMatchingIndex Q₂ (c₂_seq n) 1 -
              twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) := by
          ext n; unfold twoRateMatchingShift; ring
        rw [heq]
        exact hreal₂.sub hC_lim
      have hereal₁ : Tendsto (fun n ↦ (twoRateMatchingIndex Q₁ (c₁_seq n) 1 : EReal)) atTop
          (𝓝 ((L₂ - k : ℝ) : EReal)) :=
        EReal.tendsto_coe.mpr hreal₁
      have heq_top := tendsto_nhds_unique hlim₁ hereal₁
      rw [htop₁] at heq_top
      exact (EReal.coe_ne_top _) heq_top.symm
  · have hbot₁ : upperMatchingLimit Q₁ ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) (EReal.coe_ennreal_nonneg _)).ne'
    lift upperMatchingLimit Q₁ to ℝ using ⟨htop₁, hbot₁⟩ with L₁ hL₁
    have hreal₁ : Tendsto (fun n ↦ twoRateMatchingIndex Q₁ (c₁_seq n) 1) atTop (𝓝 L₁) :=
      EReal.tendsto_coe.mp hlim₁
    have hreal₂ : Tendsto (fun n ↦ twoRateMatchingIndex Q₂ (c₂_seq n) 1) atTop (𝓝 (L₁ + k)) := by
      have heq : (fun n ↦ twoRateMatchingIndex Q₂ (c₂_seq n) 1) =
          fun n ↦ twoRateMatchingIndex Q₁ (c₁_seq n) 1 +
            twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) := by
        ext n; unfold twoRateMatchingShift; ring
      rw [heq]
      exact hreal₁.add hC_lim
    have hereal₂ : Tendsto (fun n ↦ (twoRateMatchingIndex Q₂ (c₂_seq n) 1 : EReal)) atTop
        (𝓝 ((L₁ + k : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr hreal₂
    have heq₂ : upperMatchingLimit Q₂ = ((L₁ + k : ℝ) : EReal) :=
      tendsto_nhds_unique hlim₂ hereal₂
    refine Or.inr ⟨hL₁ ▸ EReal.coe_lt_top L₁, heq₂ ▸ EReal.coe_lt_top _, ?_⟩
    rw [heq₂, ← hL₁, EReal.coe_add]

private lemma eventually_twoRateRankMatch_seq_and_tendsto (F₁ F₂ : RegularValueDist)
    {c₁_seq c₂_seq : ℕ → ℝ} {k : ℝ}
    (hc_mem : ∀ n, c₁_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₂_seq n ∈ Ioo (0 : ℝ) 1)
    (hc₁_lim : Tendsto c₁_seq atTop (𝓝 1)) (hc₂_lim : Tendsto c₂_seq atTop (𝓝 1))
    (hC_lim : Tendsto
      (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n))
      atTop (𝓝 k))
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {u : ℝ} (hu : u ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    (∀ᶠ n in atTop, u ∈ Ioo (twoRateLowestRank₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n)) 1) ∧
      Tendsto (fun n ↦ twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) u) atTop
        (𝓝 (shiftedRankMatch Q₁ Q₂ k u)) := by
  intro Q₁ Q₂
  let v := shiftedRankMatch Q₁ Q₂ k
  obtain ⟨hu₀_Ico, hv₀_Ico, _, _, hspec, _⟩ := admissibleShift_props F₁ F₂ hk
  obtain ⟨hvu_v₀, hvu_eq, _⟩ := hspec u hu
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu.1, hu.2⟩
  have hvu_Ioo : v u ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hvu_v₀.1, hvu_v₀.2⟩
  have hc₁_lt : Tendsto c₁_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₁_lim, Eventually.of_forall fun n ↦ (hc_mem n).1.2⟩
  have hc₂_lt : Tendsto c₂_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₂_lim, Eventually.of_forall fun n ↦ (hc_mem n).2.2⟩
  have hrhs_lim : Tendsto
      (fun n ↦ twoRateMatchingIndex Q₁ (c₁_seq n) u +
        twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n))
      atTop (𝓝 (matchingIndex Q₁ u + k)) :=
    ((tendsto_twoRateMatchingIndex F₁ hu_Ioo).comp hc₁_lt).add hC_lim
  have hev_u : ∀ᶠ n in atTop, u ∈ Ioo (twoRateLowestRank₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n)) 1 := by
    let w₀ := v u / 2
    have hw₀_Ioo : w₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₀]; linarith [hvu_Ioo.1], by dsimp [w₀]; linarith [hvu_Ioo.2]⟩
    have hw₀_lt : w₀ < v u := by dsimp [w₀]; linarith [hvu_Ioo.1]
    have hlt_lim : matchingIndex Q₂ w₀ < matchingIndex Q₁ u + k := by
      rw [← hvu_eq]; exact strictMonoOn_matchingIndex_Ioo F₂ hw₀_Ioo hvu_Ioo hw₀_lt
    have hev_pos : ∀ᶠ n in atTop,
        0 < (twoRateMatchingIndex Q₁ (c₁_seq n) u +
            twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n)) -
          twoRateMatchingIndex Q₂ (c₂_seq n) w₀ :=
      (hrhs_lim.sub ((tendsto_twoRateMatchingIndex F₂ hw₀_Ioo).comp hc₂_lt))
        (Ioi_mem_nhds (sub_pos.mpr hlt_lim))
    filter_upwards [hev_pos] with n hpos
    refine (twoRateLowerMatchingLimit_lt_iff_mem_Ioo F₁ F₂ (hc_mem n).1 hu_Ioo).mp ?_
    exact (twoRateLowerMatchingLimit_lt_coe F₂ (hc_mem n).2 ⟨hw₀_Ioo.1, hw₀_Ioo.2.le⟩).trans
      (EReal.coe_lt_coe_iff.mpr (sub_pos.mp hpos))
  refine ⟨hev_u, ?_⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let w₁ := (max 0 a + v u) / 2
    have hw₁_Ioo : w₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₁]; linarith [hvu_Ioo.1, le_max_left 0 a],
       by dsimp [w₁]; linarith [hvu_Ioo.2, ha, max_lt hvu_Ioo.1 ha]⟩
    have hw₁_lt : w₁ < v u := by dsimp [w₁]; linarith [ha, max_lt hvu_Ioo.1 ha]
    have haw₁ : a < w₁ := by dsimp [w₁]; linarith [ha, le_max_right 0 a]
    have hlt₁ : matchingIndex Q₂ w₁ < matchingIndex Q₁ u + k := by
      rw [← hvu_eq]; exact strictMonoOn_matchingIndex_Ioo F₂ hw₁_Ioo hvu_Ioo hw₁_lt
    have hev₁ : ∀ᶠ n in atTop,
        0 < (twoRateMatchingIndex Q₁ (c₁_seq n) u +
            twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n)) -
          twoRateMatchingIndex Q₂ (c₂_seq n) w₁ :=
      (hrhs_lim.sub ((tendsto_twoRateMatchingIndex F₂ hw₁_Ioo).comp hc₂_lt))
        (Ioi_mem_nhds (sub_pos.mpr hlt₁))
    let w₂ := (v u + 1) / 2
    have hw₂_Ioo : w₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₂]; linarith [hvu_Ioo.1], by dsimp [w₂]; linarith [hvu_Ioo.2]⟩
    have hw₂_gt : v u < w₂ := by dsimp [w₂]; linarith [hvu_Ioo.2]
    have hlt₂ : matchingIndex Q₁ u + k < matchingIndex Q₂ w₂ := by
      rw [← hvu_eq]; exact strictMonoOn_matchingIndex_Ioo F₂ hvu_Ioo hw₂_Ioo hw₂_gt
    have hev₂ : ∀ᶠ n in atTop,
        0 < twoRateMatchingIndex Q₂ (c₂_seq n) w₂ -
          (twoRateMatchingIndex Q₁ (c₁_seq n) u +
            twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n)) :=
      (((tendsto_twoRateMatchingIndex F₂ hw₂_Ioo).comp hc₂_lt).sub hrhs_lim)
        (Ioi_mem_nhds (sub_pos.mpr hlt₂))
    filter_upwards [hev_u, hev₁, hev₂] with n huc h1 h2
    have hvc_eq : twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) u =
        sInf {w ∈ Ioo (0 : ℝ) 1 |
          twoRateMatchingIndex Q₁ (c₁_seq n) u +
              twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) ≤
            twoRateMatchingIndex Q₂ (c₂_seq n) w} := by
      unfold twoRateRankMatch
      rw [if_neg (not_le.mpr huc.1), if_neg (not_le.mpr huc.2)]
    rw [hvc_eq]
    have hne : {w ∈ Ioo (0 : ℝ) 1 |
        twoRateMatchingIndex Q₁ (c₁_seq n) u +
            twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) ≤
          twoRateMatchingIndex Q₂ (c₂_seq n) w}.Nonempty :=
      ⟨w₂, hw₂_Ioo, (sub_pos.mp h2).le⟩
    have hw₁_le : w₁ ≤ sInf {w ∈ Ioo (0 : ℝ) 1 |
        twoRateMatchingIndex Q₁ (c₁_seq n) u +
            twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) ≤
          twoRateMatchingIndex Q₂ (c₂_seq n) w} := by
      refine le_csInf hne fun w ⟨hw, hle⟩ ↦ ?_
      have hlt_w : twoRateMatchingIndex Q₂ (c₂_seq n) w₁ <
          twoRateMatchingIndex Q₂ (c₂_seq n) w :=
        (sub_pos.mp h1).trans_le hle
      exact ((strictMonoOn_twoRateMatchingIndex F₂ (hc_mem n).2).lt_iff_lt
        ⟨hw₁_Ioo.1, hw₁_Ioo.2.le⟩ ⟨hw.1, hw.2.le⟩ |>.mp hlt_w).le
    exact haw₁.trans_le hw₁_le
  · let w₂ := (v u + min 1 b) / 2
    have hw₂_Ioo : w₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w₂]; linarith [hvu_Ioo.1, hb, lt_min hvu_Ioo.2 hb],
       by dsimp [w₂]; linarith [hvu_Ioo.2, min_le_left 1 b]⟩
    have hw₂_gt : v u < w₂ := by dsimp [w₂]; linarith [hb, lt_min hvu_Ioo.2 hb]
    have hw₂b : w₂ < b := by dsimp [w₂]; linarith [hb, min_le_right 1 b]
    have hlt₂ : matchingIndex Q₁ u + k < matchingIndex Q₂ w₂ := by
      rw [← hvu_eq]; exact strictMonoOn_matchingIndex_Ioo F₂ hvu_Ioo hw₂_Ioo hw₂_gt
    have hev₂ : ∀ᶠ n in atTop,
        0 < twoRateMatchingIndex Q₂ (c₂_seq n) w₂ -
          (twoRateMatchingIndex Q₁ (c₁_seq n) u +
            twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n)) :=
      (((tendsto_twoRateMatchingIndex F₂ hw₂_Ioo).comp hc₂_lt).sub hrhs_lim)
        (Ioi_mem_nhds (sub_pos.mpr hlt₂))
    filter_upwards [hev_u, hev₂] with n huc h2
    have hvc_eq : twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) u =
        sInf {w ∈ Ioo (0 : ℝ) 1 |
          twoRateMatchingIndex Q₁ (c₁_seq n) u +
              twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) ≤
            twoRateMatchingIndex Q₂ (c₂_seq n) w} := by
      unfold twoRateRankMatch
      rw [if_neg (not_le.mpr huc.1), if_neg (not_le.mpr huc.2)]
    rw [hvc_eq]
    have hbdd : BddBelow {w ∈ Ioo (0 : ℝ) 1 |
        twoRateMatchingIndex Q₁ (c₁_seq n) u +
            twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) ≤
          twoRateMatchingIndex Q₂ (c₂_seq n) w} := ⟨0, fun w hw ↦ hw.1.1.le⟩
    exact (csInf_le hbdd ⟨hw₂_Ioo, (sub_pos.mp h2).le⟩).trans_lt hw₂b

private lemma eventually_le_twoRateLowestRank₁_seq_of_lt (F₁ F₂ : RegularValueDist)
    {c₁_seq c₂_seq : ℕ → ℝ} {k : ℝ}
    (hc_mem : ∀ n, c₁_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₂_seq n ∈ Ioo (0 : ℝ) 1)
    (hc₁_lim : Tendsto c₁_seq atTop (𝓝 1))
    (hC_lim : Tendsto
      (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n))
      atTop (𝓝 k))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hlt : ((matchingIndex F₁.quantileFn u + k : ℝ) : EReal) < lowerMatchingLimit F₂.quantileFn) :
    ∀ᶠ n in atTop, u ≤ twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  have hc₁_lt : Tendsto c₁_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₁_lim, Eventually.of_forall fun n ↦ (hc_mem n).1.2⟩
  have hrhs_lim : Tendsto
      (fun n ↦ ((twoRateMatchingIndex Q₁ (c₁_seq n) u +
        twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) : ℝ) : EReal))
      atTop (𝓝 ((matchingIndex Q₁ u + k : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (((tendsto_twoRateMatchingIndex F₁ hu).comp hc₁_lt).add hC_lim)
  have hev_lt : ∀ᶠ n in atTop,
      ((twoRateMatchingIndex Q₁ (c₁_seq n) u +
        twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) : ℝ) : EReal) < lowerMatchingLimit Q₂ :=
    hrhs_lim (Iio_mem_nhds hlt)
  filter_upwards [hev_lt] with n hlt_n
  have hle_lim := lowerMatchingLimit_le_twoRateLowerMatchingLimit F₂ (hc_mem n).2
  have hnlt : ¬ twoRateLowerMatchingLimit Q₂ (c₂_seq n) <
      ((twoRateMatchingIndex Q₁ (c₁_seq n) u +
        twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) : ℝ) : EReal) :=
    not_lt.mpr (lt_of_lt_of_le hlt_n hle_lim).le
  have hnmem : u ∉ Ioo (twoRateLowestRank₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n)) 1 :=
    mt (twoRateLowerMatchingLimit_lt_iff_mem_Ioo F₁ F₂ (hc_mem n).1 hu).mpr hnlt
  by_contra hgt
  push Not at hgt
  exact hnmem ⟨hgt, hu.2⟩

private lemma twoRateExposure₁_eq_integral_zero (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ u =
      ∫ s in (0 : ℝ)..u,
        if s ≤ twoRateLowestRank₁ F₁.quantileFn F₂.quantileFn c₁ c₂ then 0
        else c₁ * F₂.quantileFn (twoRateRankMatch F₁.quantileFn F₂.quantileFn c₁ c₂ s) /
          (1 - c₁ * s) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
  let h_c : ℝ → ℝ := fun s ↦
    if s ≤ u₀ then 0 else c₁ * Q₂ (twoRateRankMatch Q₁ Q₂ c₁ c₂ s) / (1 - c₁ * s)
  have hu₀ := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
  by_cases hle : u ≤ u₀
  · have hzero_on : ∀ s ∈ uIcc (0 : ℝ) u, h_c s = 0 := by
      intro s hs; rw [uIcc_of_le hu.1.le] at hs; exact if_pos (hs.2.trans hle)
    rw [twoRateExposure₁, if_pos hle, intervalIntegral.integral_congr hzero_on,
      intervalIntegral.integral_zero]
  · push Not at hle
    have hint_1 : IntervalIntegrable h_c volume 0 u₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀.1]
      exact integrableOn_zero.congr_fun (fun s hs ↦ (if_pos hs.2.le).symm) measurableSet_Ioo
    have hint_2 : IntervalIntegrable h_c volume u₀ u := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle.le]
      have hsub : Ioo u₀ u ⊆ Ioo u₀ 1 := Ioo_subset_Ioo_right hu.2.le
      exact ((integrableOn_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂).mono_set hsub).congr_fun
        (fun s hs ↦ (if_neg (not_le.mpr hs.1)).symm) measurableSet_Ioo
    change twoRateExposure₁ Q₁ Q₂ c₁ c₂ u = ∫ s in (0 : ℝ)..u, h_c s
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
    have hpart1 : ∫ s in (0 : ℝ)..u₀, h_c s = 0 := by
      have hz : ∀ s ∈ uIcc (0 : ℝ) u₀, h_c s = 0 := by
        intro s hs; rw [uIcc_of_le hu₀.1] at hs; exact if_pos hs.2
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    have hpart2 : ∫ s in u₀..u, h_c s =
        ∫ s in u₀..u, c₁ * Q₂ (twoRateRankMatch Q₁ Q₂ c₁ c₂ s) / (1 - c₁ * s) := by
      rw [intervalIntegral.integral_of_le hle.le, intervalIntegral.integral_of_le hle.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ if_neg (not_le.mpr hs.1)
    rw [hpart1, zero_add, hpart2, twoRateExposure₁, if_neg (not_le.mpr hle)]

private lemma measurable_twoRateExposureIntegrand (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := twoRateLowestRank₁ Q₁ Q₂ c₁ c₂
    AEStronglyMeasurable
      (fun s ↦ if s ≤ u₀ then 0
        else c₁ * Q₂ (twoRateRankMatch Q₁ Q₂ c₁ c₂ s) / (1 - c₁ * s))
      (volume.restrict (uIoc (0 : ℝ) u)) := by
  intro Q₁ Q₂ u₀
  rw [uIoc_of_le hu.1.le]
  let f_pos : ℝ → ℝ :=
    (Icc u₀ u).piecewise (twoRateExposureIntegrand₁ Q₁ Q₂ c₁ c₂) (fun _ ↦ 0)
  have hf_meas : Measurable f_pos := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_Icc
    exact (continuousOn_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂).mono
      (fun s hs ↦ ⟨hs.1, hs.2.trans_lt hu.2⟩)
  have hhc_meas : Measurable (fun s ↦ if s ≤ u₀ then (0 : ℝ) else f_pos s) :=
    Measurable.ite measurableSet_Iic measurable_const hf_meas
  refine hhc_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  by_cases hsc : s ≤ u₀
  · simp [hsc]
  · have hs_mem : s ∈ Icc u₀ u := ⟨(lt_of_not_ge hsc).le, hs.2⟩
    simp [hsc, f_pos, twoRateExposureIntegrand₁, piecewise_eq_of_mem _ _ _ hs_mem]

private lemma tendsto_twoRateExposure₁_seq (F₁ F₂ : RegularValueDist)
    {c₁_seq c₂_seq : ℕ → ℝ} {k : ℝ}
    (hc_mem : ∀ n, c₁_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₂_seq n ∈ Ioo (0 : ℝ) 1)
    (hc₁_lim : Tendsto c₁_seq atTop (𝓝 1)) (hc₂_lim : Tendsto c₂_seq atTop (𝓝 1))
    (hC_lim : Tendsto
      (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n))
      atTop (𝓝 k))
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n ↦ twoRateExposure₁ F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n) u)
      atTop (𝓝 (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u)) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  let v := shiftedRankMatch Q₁ Q₂ k
  obtain ⟨hu₀_Ico, hv₀_Ico, _, hiff₁, hspec, hv_cont, hv_mono, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩ := admissibleShift_props F₁ F₂ hk
  rcases hu.1.eq_or_lt with rfl | hu_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards with n
    have hu₀c_nn := (twoRateLowestRank₁_mem_Ico F₁ F₂ (hc_mem n).1 (hc_mem n).2).1
    simp [twoRateExposure₁, shiftedExposure₁, hu₀c_nn, hu₀_Ico.1]
  · have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, hu.2⟩
    let h_n : ℕ → ℝ → ℝ := fun n s ↦
      if s ≤ twoRateLowestRank₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) then 0
      else c₁_seq n * Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) / (1 - c₁_seq n * s)
    let h_lim : ℝ → ℝ := fun s ↦ if s ≤ u₀ then 0 else Q₂ (v s) / (1 - s)
    have h_int_lim : shiftedExposure₁ Q₁ Q₂ k u = ∫ s in (0 : ℝ)..u, h_lim s := by
      by_cases hle : u ≤ u₀
      · have hz : ∀ s ∈ uIcc (0 : ℝ) u, h_lim s = 0 := by
          intro s hs; rw [uIcc_of_le hu_pos.le] at hs; exact if_pos (hs.2.trans hle)
        rw [shiftedExposure₁, if_pos hle, intervalIntegral.integral_congr hz,
          intervalIntegral.integral_zero]
      · push Not at hle
        have hint_1 : IntervalIntegrable h_lim volume 0 u₀ := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀_Ico.1]
          exact integrableOn_zero.congr_fun (fun s hs ↦ (if_pos hs.2.le).symm) measurableSet_Ioo
        have hint_2 : IntervalIntegrable h_lim volume u₀ u := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle.le]
          have hsub : Ioo u₀ u ⊆ Ioo u₀ 1 := Ioo_subset_Ioo_right hu.2.le
          have hcont_seg : ContinuousOn (fun s ↦ Q₂ (v s) / (1 - s)) (Ioo u₀ u) := by
            refine (F₂.continuousOn_quantileFn.comp (hv_cont.mono hsub) fun s hs ↦ ?_).div
              (continuousOn_const.sub continuousOn_id) fun s hs ↦ (sub_pos.mpr (hsub hs).2).ne'
            have hm := (hspec s (hsub hs)).1
            exact ⟨hv₀_Ico.1.trans hm.1.le, hm.2⟩
          have hconst : IntegrableOn (fun _ : ℝ ↦ Q₂ (v u) / (1 - u)) (Ioo u₀ u) volume :=
            integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          have hint_pos : IntegrableOn (fun s ↦ Q₂ (v s) / (1 - s)) (Ioo u₀ u) volume := by
            refine hconst.mono' (hcont_seg.aestronglyMeasurable measurableSet_Ioo) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hvu_mem := (hspec u ⟨hle, hu.2⟩).1
            have hvs_mem := (hspec s (hsub hs)).1
            have hvs_Ico : v s ∈ Ico (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans hvs_mem.1.le, hvs_mem.2⟩
            have hvu_Ico : v u ∈ Ico (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans hvu_mem.1.le, hvu_mem.2⟩
            have hq_le : Q₂ (v s) ≤ Q₂ (v u) :=
              F₂.strictMonoOn_quantileFn.monotoneOn hvs_Ico hvu_Ico
                (hv_mono.monotoneOn (hsub hs) ⟨hle, hu.2⟩ hs.2.le)
            have hq_nn : 0 ≤ Q₂ (v s) := quantileFn_nonneg_Ico F₂ hvs_Ico
            have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
            have h1s_ge : 1 - u ≤ 1 - s := by linarith [hs.2]
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hq_nn (h1u_pos.le.trans h1s_ge))]
            exact (div_le_div_of_nonneg_left hq_nn h1u_pos h1s_ge).trans
              (div_le_div_of_nonneg_right hq_le h1u_pos.le)
          exact hint_pos.congr_fun (fun s hs ↦ (if_neg (not_le.mpr hs.1)).symm) measurableSet_Ioo
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
        have hpart1 : ∫ s in (0 : ℝ)..u₀, h_lim s = 0 := by
          have hz : ∀ s ∈ uIcc (0 : ℝ) u₀, h_lim s = 0 := by
            intro s hs; rw [uIcc_of_le hu₀_Ico.1] at hs; exact if_pos hs.2
          rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
        have hpart2 : ∫ s in u₀..u, h_lim s = ∫ s in u₀..u, Q₂ (v s) / (1 - s) := by
          rw [intervalIntegral.integral_of_le hle.le, intervalIntegral.integral_of_le hle.le]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ if_neg (not_le.mpr hs.1)
        rw [hpart1, zero_add, hpart2, shiftedExposure₁, if_neg (not_le.mpr hle)]
    let u_hi := (max u₀ u + 1) / 2
    have hu_hi_esc : u_hi ∈ Ioo u₀ 1 :=
      ⟨by dsimp [u_hi]; linarith [hu₀_Ico.2, hu.2, le_max_left u₀ u],
       by dsimp [u_hi]; linarith [hu₀_Ico.2, hu.2, max_lt hu₀_Ico.2 hu.2]⟩
    have hu_lt_hi : u < u_hi := by dsimp [u_hi]; linarith [hu₀_Ico.2, hu.2, le_max_right u₀ u]
    have hv_uhi := (hspec u_hi hu_hi_esc).1
    have hv_uhi_pos : 0 < v u_hi := hv₀_Ico.1.trans_lt hv_uhi.1
    let w_top := (v u_hi + 1) / 2
    have hw_top_Ioo : w_top ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [w_top]; linarith [hv_uhi_pos], by dsimp [w_top]; linarith [hv_uhi.2]⟩
    have hv_lt_wtop : v u_hi < w_top := by dsimp [w_top]; linarith [hv_uhi.2]
    obtain ⟨hev_uhi, htend_uhi⟩ :=
      eventually_twoRateRankMatch_seq_and_tendsto F₁ F₂ hc_mem hc₁_lim hc₂_lim hC_lim hk hu_hi_esc
    have hev_wtop : ∀ᶠ n in atTop, twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) u_hi < w_top :=
      htend_uhi (Iio_mem_nhds hv_lt_wtop)
    let B := Q₂ w_top / (1 - u)
    have hB_nn : 0 ≤ B := div_nonneg (quantileFn_pos F₂ hw_top_Ioo).le (sub_pos.mpr hu.2).le
    rw [h_int_lim]
    have hdct : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..u, h_n n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..u, h_lim s)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      · exact Eventually.of_forall fun n ↦
          measurable_twoRateExposureIntegrand F₁ F₂ (hc_mem n).1 (hc_mem n).2 hu_Ioo
      · filter_upwards [hev_uhi, hev_wtop] with n huhi_n hwtop_n
        have hc₁ := (hc_mem n).1
        have hc₂ := (hc_mem n).2
        have hv₀c_Ico := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
        have hvc_mono := strictMonoOn_twoRateRankMatch F₁ F₂ hc₁ hc₂
        have hvc_maps := mapsTo_twoRateRankMatch F₁ F₂ hc₁ hc₂
        filter_upwards with s hs
        rw [uIoc_of_le hu_pos.le] at hs
        have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
        by_cases hsc : s ≤ twoRateLowestRank₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n)
        · simp only [h_n, if_pos hsc, norm_zero]
          exact hB_nn
        · simp only [h_n, if_neg hsc]
          have hs_mem : s ∈ Icc (twoRateLowestRank₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n)) 1 :=
            ⟨(lt_of_not_ge hsc).le, hs.2.trans hu.2.le⟩
          have huhi_mem : u_hi ∈ Icc (twoRateLowestRank₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n)) 1 :=
            ⟨huhi_n.1.le, huhi_n.2.le⟩
          have hm := hvc_maps hs_mem
          have hvc_le_wtop : twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s < w_top :=
            (hvc_mono.monotoneOn hs_mem huhi_mem (hs.2.trans hu_lt_hi.le)).trans_lt hwtop_n
          have hvc_Ico : twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s ∈ Ico (0 : ℝ) 1 :=
            ⟨hv₀c_Ico.1.trans hm.1, hvc_le_wtop.trans hw_top_Ioo.2⟩
          have hq_nn : 0 ≤ Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) :=
            quantileFn_nonneg_Ico F₂ hvc_Ico
          have hq_le : Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) ≤ Q₂ w_top :=
            F₂.strictMonoOn_quantileFn.monotoneOn hvc_Ico ⟨hw_top_Ioo.1.le, hw_top_Ioo.2⟩
              hvc_le_wtop.le
          have h1cs_ge : 1 - u ≤ 1 - c₁_seq n * s := by nlinarith [hc₁.1, hc₁.2, hs.1, hs.2]
          have hnum_nn : 0 ≤ c₁_seq n * Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) :=
            mul_nonneg hc₁.1.le hq_nn
          have hnum_le : c₁_seq n * Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) ≤
              Q₂ w_top := by nlinarith [hc₁.1, hc₁.2, hq_nn, hq_le]
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn (h1u_pos.le.trans h1cs_ge))]
          exact (div_le_div_of_nonneg_left hnum_nn h1u_pos h1cs_ge).trans
            (div_le_div_of_nonneg_right hnum_le h1u_pos.le)
      · exact intervalIntegrable_const
      · have hae_u : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ u := ae_iff.mpr (by simp)
        have hae_u₀ : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ u₀ := ae_iff.mpr (by simp)
        filter_upwards [hae_u, hae_u₀] with s hsu hsu₀ hs
        rw [uIoc_of_le hu_pos.le] at hs
        have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, (lt_of_le_of_ne hs.2 hsu).trans hu.2⟩
        rcases lt_or_gt_of_ne hsu₀ with hslt | hsgt
        · let s' := (s + u₀) / 2
          have hs'_Ioo : s' ∈ Ioo (0 : ℝ) 1 :=
            ⟨by dsimp [s']; linarith [hs.1, hslt], by dsimp [s']; linarith [hslt, hu₀_Ico.2]⟩
          have hs_lt_s' : s < s' := by dsimp [s']; linarith [hslt]
          have hs'_lt_u₀ : s' < u₀ := by dsimp [s']; linarith [hslt]
          have hs'_le_lim : ((matchingIndex Q₁ s' + k : ℝ) : EReal) ≤ lowerMatchingLimit Q₂ :=
            not_lt.mp fun hgt ↦ not_lt_of_ge hs'_lt_u₀.le ((hiff₁ s' hs'_Ioo).mp hgt).1
          have hlt_idx := strictMonoOn_matchingIndex_Ioo F₁ hs_Ioo hs'_Ioo hs_lt_s'
          have hlt_ereal : ((matchingIndex Q₁ s + k : ℝ) : EReal) < lowerMatchingLimit Q₂ :=
            lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hs'_le_lim
          have hev_le :=
            eventually_le_twoRateLowestRank₁_seq_of_lt F₁ F₂ hc_mem hc₁_lim hC_lim hs_Ioo hlt_ereal
          rw [show h_lim s = 0 from if_pos hslt.le]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev_le] with n hn_le
          exact (if_pos hn_le).symm
        · have hs_esc : s ∈ Ioo u₀ 1 := ⟨hsgt, hs_Ioo.2⟩
          obtain ⟨hev_gt, htend_vc⟩ :=
            eventually_twoRateRankMatch_seq_and_tendsto F₁ F₂ hc_mem hc₁_lim hc₂_lim hC_lim hk
              hs_esc
          have hvs := (hspec s hs_esc).1
          have hvs_Ioo : v s ∈ Ioo (0 : ℝ) 1 := ⟨hv₀_Ico.1.trans_lt hvs.1, hvs.2⟩
          have hq_cont : ContinuousAt Q₂ (v s) :=
            F₂.continuousOn_quantileFn.continuousAt (Ico_mem_nhds hvs_Ioo.1 hvs_Ioo.2)
          have hlim_pos : Tendsto
              (fun n ↦ c₁_seq n * Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) /
                (1 - c₁_seq n * s))
              atTop (𝓝 (Q₂ (v s) / (1 - s))) := by
            have hnum := hc₁_lim.mul (hq_cont.tendsto.comp htend_vc)
            have hden : Tendsto (fun n ↦ 1 - c₁_seq n * s) atTop (𝓝 (1 - 1 * s)) :=
              tendsto_const_nhds.sub (hc₁_lim.mul tendsto_const_nhds)
            dsimp only [Q₁, Q₂] at hnum ⊢
            have hdiv := hnum.div hden (by rw [one_mul]; exact (sub_pos.mpr hs_Ioo.2).ne')
            rw [one_mul, one_mul] at hdiv
            exact hdiv
          rw [show h_lim s = Q₂ (v s) / (1 - s) from if_neg (not_le.mpr hsgt)]
          refine hlim_pos.congr' ?_
          filter_upwards [hev_gt] with n hn_gt
          exact (if_neg (not_le.mpr hn_gt.1)).symm
    refine hdct.congr' ?_
    filter_upwards with n
    exact (twoRateExposure₁_eq_integral_zero F₁ F₂ (hc_mem n).1 (hc_mem n).2 hu_Ioo).symm

private def unitOpenMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitOpenMeasure :=
  ⟨by rw [unitOpenMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private def clampedQuantile (F : RegularValueDist) : ℝ → ℝ :=
  (Ico (0 : ℝ) 1).piecewise F.quantileFn (fun _ ↦ 0)

private lemma measurable_clampedQuantile (F : RegularValueDist) :
    Measurable (clampedQuantile F) :=
  F.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico

private lemma map_clampedQuantile_eq (F : RegularValueDist) :
    unitOpenMeasure.map (clampedQuantile F) = F.μ := by
  have hae : clampedQuantile F =ᵐ[unitOpenMeasure] F.quantileFn := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact piecewise_eq_of_mem _ _ _ ⟨hu.1.le, hu.2⟩
  rw [Measure.map_congr hae]
  exact map_quantile_eq F.measure_compl_Ici_θMin

private lemma prod_map_clampedQuantile_eq₂ (F₁ F₂ : RegularValueDist) :
    (unitOpenMeasure.prod unitOpenMeasure).map
      (Prod.map (clampedQuantile F₁) (clampedQuantile F₂)) = F₁.μ.prod F₂.μ := by
  rw [← Measure.map_prod_map unitOpenMeasure unitOpenMeasure
    (measurable_clampedQuantile F₁) (measurable_clampedQuantile F₂),
    map_clampedQuantile_eq, map_clampedQuantile_eq]

private lemma ae_mem_prod_unitOpen :
    ∀ᵐ p ∂(unitOpenMeasure.prod unitOpenMeasure),
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : unitOpenMeasure (Ioo (0 : ℝ) 1) = 1 := by
    rw [unitOpenMeasure, Measure.restrict_apply_self, Real.volume_Ioo]; norm_num
  have hprod : (unitOpenMeasure.prod unitOpenMeasure) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.prod_prod, h1, mul_one]
  refine ae_iff.mpr ?_
  have hcompl : {p : ℝ × ℝ | ¬(p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1)} =
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ := rfl
  rw [hcompl, measure_compl (measurableSet_Ioo.prod measurableSet_Ioo) (measure_ne_top _ _),
    measure_univ, hprod, tsub_self]

private lemma twoRateExtendedStrategy₁_quantileFn_Ioo (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂ (F₁.quantileFn w) =
      ENNReal.ofReal (G.invHazardClock
        (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ w)) := by
  have hq := F₁.quantileFn_mem_interiorInterval hw
  have _ := hc₁
  have _ := hc₂
  rw [twoRateExtendedStrategy₁, if_neg (not_lt.mpr hq.1.le),
    twoRatePhysicalStrategy₁, F₁.cdfFn_quantileFn ⟨hw.1.le, hw.2⟩]

private lemma strategyPeaceProb_twoRate_eq_unitOpen (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    {r₁ r₂ : ℝ → ℝ≥0∞} (heq : IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ r₁ r₂) :
    strategyPeaceProb G F₁.μ F₂.μ r₁ r₂ =
      ∫ p : ℝ × ℝ,
        Real.exp (-min (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ p.1)
          (twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂ p.2))
        ∂(unitOpenMeasure.prod unitOpenMeasure) := by
  have hcan := twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G hc₁ hc₂
  have huniq := hcan.2.1 r₁ r₂ heq
  rw [strategyPeaceProb_eq_integral_extSurvivalFn G F₁.μ F₂.μ heq.1 heq.2.1]
  let φ := Prod.map (clampedQuantile F₁) (clampedQuantile F₂)
  have hφ_meas : Measurable φ :=
    (measurable_clampedQuantile F₁).prodMap (measurable_clampedQuantile F₂)
  have hH_meas : Measurable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (r₁ θ.1) (r₂ θ.2))) :=
    G.continuous_extSurvivalFn.measurable.comp
      ((heq.1.comp measurable_fst).min (heq.2.1.comp measurable_snd))
  rw [← prod_map_clampedQuantile_eq₂ F₁ F₂,
    integral_map hφ_meas.aemeasurable
      (by rw [prod_map_clampedQuantile_eq₂ F₁ F₂]; exact hH_meas.aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_prod_unitOpen] with p hp
  have hq1_eq : (φ p).1 = F₁.quantileFn p.1 := by
    change clampedQuantile F₁ p.1 = F₁.quantileFn p.1
    exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.1.1.le, hp.1.2⟩
  have hq2_eq : (φ p).2 = F₂.quantileFn p.2 := by
    change clampedQuantile F₂ p.2 = F₂.quantileFn p.2
    exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.2.1.le, hp.2.2⟩
  have hq1_int := F₁.quantileFn_mem_interiorInterval hp.1
  have hq2_int := F₂.quantileFn_mem_interiorInterval hp.2
  have hr1 : r₁ (F₁.quantileFn p.1) =
      ENNReal.ofReal (G.invHazardClock
        (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ p.1)) :=
    (huniq.1 ⟨hq1_int.1, hq1_int.2.le⟩).trans
      (twoRateExtendedStrategy₁_quantileFn_Ioo G F₁ F₂ hc₁ hc₂ hp.1)
  have hr2 : r₂ (F₂.quantileFn p.2) =
      ENNReal.ofReal (G.invHazardClock
        (twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂ p.2)) :=
    (huniq.2 ⟨hq2_int.1, hq2_int.2.le⟩).trans
      (twoRateExtendedStrategy₁_quantileFn_Ioo G F₂ F₁ hc₂ hc₁ hp.2)
  have hb1_nn : 0 ≤ twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ p.1 :=
    twoRateExposure₁_nonneg F₁ F₂ hc₁ hc₂ hp.1.2.le
  have hb2_nn : 0 ≤ twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂ p.2 :=
    twoRateExposure₁_nonneg F₂ F₁ hc₂ hc₁ hp.2.2.le
  change G.extSurvivalFn (min (r₁ (φ p).1) (r₂ (φ p).2)) = _
  rw [hq1_eq, hq2_eq, hr1, hr2]
  have hmin_eq : min (ENNReal.ofReal (G.invHazardClock
        (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ p.1)))
      (ENNReal.ofReal (G.invHazardClock
        (twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂ p.2))) =
      ENNReal.ofReal (G.invHazardClock
        (min (twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ p.1)
          (twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂ p.2))) := by
    by_cases hle : twoRateExposure₁ F₁.quantileFn F₂.quantileFn c₁ c₂ p.1 ≤
        twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂ p.2
    · have hτ := G.strictMonoOn_invHazardClock.monotoneOn hb1_nn hb2_nn hle
      rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hτ)]
    · have hle' := le_of_not_ge hle
      have hτ := G.strictMonoOn_invHazardClock.monotoneOn hb2_nn hb1_nn hle'
      rw [min_eq_right hle', min_eq_right (ENNReal.ofReal_le_ofReal hτ)]
  have hmin_nn := le_min hb1_nn hb2_nn
  rw [hmin_eq, EscalationTech.extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (G.invHazardClock_nonneg hmin_nn),
    G.survivalFn_invHazardClock hmin_nn]

private lemma tendsto_twoRatePerturbedStrategyPeaceProb_of_strategyPeaceProb (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁_seq c₂_seq : ℕ → ℝ}
    (hc_mem : ∀ n, c₁_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₂_seq n ∈ Ioo (0 : ℝ) 1)
    (hc₁_lim : Tendsto c₁_seq atTop (𝓝 1)) (hc₂_lim : Tendsto c₂_seq atTop (𝓝 1))
    {s₁ s₂ : ℝ → ℝ → ℝ → ℝ≥0∞} {q_lim : ℝ}
    (hq : Tendsto (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ
        (s₁ (c₁_seq n) (c₂_seq n)) (s₂ (c₁_seq n) (c₂_seq n)))
      atTop (𝓝 q_lim)) :
    Tendsto (fun n ↦ twoRatePerturbedStrategyPeaceProb G F₁.μ F₂.μ (c₁_seq n) (c₂_seq n)
      (s₁ (c₁_seq n) (c₂_seq n)) (s₂ (c₁_seq n) (c₂_seq n))) atTop (𝓝 q_lim) := by
  have hprob_bdd : ∀ a b : ℝ → ℝ≥0∞, 0 ≤ strategyPeaceProb G F₁.μ F₂.μ a b ∧
      strategyPeaceProb G F₁.μ F₂.μ a b ≤ 1 := fun a b ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have h_wild : ∀ (a_seq b_seq : ℕ → ℝ) (f : ℕ → ℝ),
      (∀ n, a_seq n ∈ Ioo (0 : ℝ) 1) → (∀ n, b_seq n ∈ Ioo (0 : ℝ) 1) →
      Tendsto a_seq atTop (𝓝 1) → Tendsto b_seq atTop (𝓝 1) →
      (∀ n, 0 ≤ f n ∧ f n ≤ 1) →
      Tendsto (fun n ↦ a_seq n * (1 - b_seq n) * f n) atTop (𝓝 0) := by
    intro a_seq b_seq f ha hb ha_lim hb_lim hf
    have h0 : Tendsto (fun n ↦ a_seq n * (1 - b_seq n)) atTop (𝓝 0) := by
      simpa using ha_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hb_lim)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_) h0
    · exact mul_nonneg (mul_nonneg (ha n).1.le (sub_pos.mpr (hb n).2).le) (hf n).1
    · calc a_seq n * (1 - b_seq n) * f n ≤ a_seq n * (1 - b_seq n) * 1 :=
          mul_le_mul_of_nonneg_left (hf n).2 (mul_nonneg (ha n).1.le (sub_pos.mpr (hb n).2).le)
        _ = a_seq n * (1 - b_seq n) := mul_one _
  have ht1 : Tendsto (fun n ↦ c₁_seq n * c₂_seq n *
      strategyPeaceProb G F₁.μ F₂.μ (s₁ (c₁_seq n) (c₂_seq n)) (s₂ (c₁_seq n) (c₂_seq n)))
      atTop (𝓝 q_lim) := by
    simpa using (hc₁_lim.mul hc₂_lim).mul hq
  have ht2 := h_wild c₁_seq c₂_seq
    (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (s₁ (c₁_seq n) (c₂_seq n)) (fun _ ↦ ⊤))
    (fun n ↦ (hc_mem n).1) (fun n ↦ (hc_mem n).2) hc₁_lim hc₂_lim (fun n ↦ hprob_bdd _ _)
  have ht3 : Tendsto (fun n ↦ (1 - c₁_seq n) * c₂_seq n *
      strategyPeaceProb G F₁.μ F₂.μ (fun _ ↦ ⊤) (s₂ (c₁_seq n) (c₂_seq n))) atTop (𝓝 0) := by
    have h := h_wild c₂_seq c₁_seq
      (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (fun _ ↦ ⊤) (s₂ (c₁_seq n) (c₂_seq n)))
      (fun n ↦ (hc_mem n).2) (fun n ↦ (hc_mem n).1) hc₂_lim hc₁_lim (fun n ↦ hprob_bdd _ _)
    exact h.congr fun n ↦ by ring
  simpa [twoRatePerturbedStrategyPeaceProb] using (ht1.add ht2).add ht3

private lemma twoRate_sequential_convergence_to_shifted (F₁ F₂ : RegularValueDist)
    (G : EscalationTech) {c₁_seq c₂_seq : ℕ → ℝ} {k : ℝ}
    (hc_mem : ∀ n, c₁_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₂_seq n ∈ Ioo (0 : ℝ) 1)
    (hc₁_lim : Tendsto c₁_seq atTop (𝓝 1)) (hc₂_lim : Tendsto c₂_seq atTop (𝓝 1))
    (hC_lim : Tendsto
      (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n))
      atTop (𝓝 k))
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {σ₁ σ₂ : ℝ → ℝ → ℝ → ℝ≥0∞}
    (heq : ∀ c₁ ∈ Ioo (0 : ℝ) 1, ∀ c₂ ∈ Ioo (0 : ℝ) 1,
      IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ (σ₁ c₁ c₂) (σ₂ c₁ c₂)) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    let b₁ := shiftedExposure₁ Q₁ Q₂ k
    let b₂ := shiftedExposure₂ Q₁ Q₂ k
    let σ₁_k := shiftedExtendedStrategy₁ G F₁ F₂ k
    let σ₂_k := shiftedExtendedStrategy₂ G F₁ F₂ k
    (∀ u ∈ Ioo u₀ 1,
      Tendsto
        (fun n ↦ sInf {w ∈ Ioo (0 : ℝ) 1 |
          σ₁ (c₁_seq n) (c₂_seq n) (Q₁ u) ≤ σ₂ (c₁_seq n) (c₂_seq n) (Q₂ w)})
        atTop (𝓝 (v u))) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ G.hazardClock (σ₁ (c₁_seq n) (c₂_seq n) (Q₁ u)).toReal)
          atTop (𝓝 (b₁ u))) ∧
      (∀ w ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ G.hazardClock (σ₂ (c₁_seq n) (c₂_seq n) (Q₂ w)).toReal)
          atTop (𝓝 (b₂ w))) ∧
      (∀ x ∈ F₁.interiorInterval,
        Tendsto (fun n ↦ σ₁ (c₁_seq n) (c₂_seq n) x) atTop (𝓝 (σ₁_k x))) ∧
      (∀ y ∈ F₂.interiorInterval,
        Tendsto (fun n ↦ σ₂ (c₁_seq n) (c₂_seq n) y) atTop (𝓝 (σ₂_k y))) ∧
      Tendsto
        (fun n ↦ twoRatePerturbedStrategyPeaceProb G F₁.μ F₂.μ (c₁_seq n) (c₂_seq n)
          (σ₁ (c₁_seq n) (c₂_seq n)) (σ₂ (c₁_seq n) (c₂_seq n)))
        atTop (𝓝 (shiftedPeaceProb G F₁ F₂ k)) := by
  intro Q₁ Q₂ u₀ v b₁ b₂ σ₁_k σ₂_k
  obtain ⟨hu₀_Ico, hv₀_Ico, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hb₁_zero_k, hb₂_zero_k, hb₁_mono_k, hb₂_mono_k, _⟩ := admissibleShift_props F₁ F₂ hk
  have hc_mem_sw : ∀ n, c₂_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₁_seq n ∈ Ioo (0 : ℝ) 1 :=
    fun n ↦ ⟨(hc_mem n).2, (hc_mem n).1⟩
  have hC_symm : Tendsto
      (fun n ↦ twoRateMatchingShift Q₂ Q₁ (c₂_seq n) (c₁_seq n)) atTop (𝓝 (-k)) := by
    have heq_s : (fun n ↦ twoRateMatchingShift Q₂ Q₁ (c₂_seq n) (c₁_seq n)) =
        fun n ↦ -twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) := by
      ext n; exact twoRateMatchingShift_symm Q₁ Q₂ (c₁_seq n) (c₂_seq n)
    rw [heq_s]
    exact hC_lim.neg
  have hb₁_seq : ∀ u ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ G.hazardClock (σ₁ (c₁_seq n) (c₂_seq n) (Q₁ u)).toReal)
        atTop (𝓝 (b₁ u)) := by
    intro u hu
    refine (tendsto_twoRateExposure₁_seq F₁ F₂ hc_mem hc₁_lim hc₂_lim hC_lim hk
      ⟨hu.1.le, hu.2⟩).congr' ?_
    filter_upwards with n
    have hcan := twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G (hc_mem n).1 (hc_mem n).2
    have hq_int := F₁.quantileFn_mem_interiorInterval hu
    have huniq := (hcan.2.1 _ _ (heq _ (hc_mem n).1 _ (hc_mem n).2)).1 ⟨hq_int.1, hq_int.2.le⟩
    rw [huniq]
    exact (hcan.2.2.2.2.1 u ⟨hu.1.le, hu.2⟩).symm
  have hb₂_seq : ∀ w ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ G.hazardClock (σ₂ (c₁_seq n) (c₂_seq n) (Q₂ w)).toReal)
        atTop (𝓝 (b₂ w)) := by
    intro w hw
    refine (tendsto_twoRateExposure₁_seq F₂ F₁ hc_mem_sw hc₂_lim hc₁_lim hC_symm hk.symm
      ⟨hw.1.le, hw.2⟩).congr' ?_
    filter_upwards with n
    have hcan := twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G (hc_mem n).1 (hc_mem n).2
    have hq_int := F₂.quantileFn_mem_interiorInterval hw
    have huniq := (hcan.2.1 _ _ (heq _ (hc_mem n).1 _ (hc_mem n).2)).2 ⟨hq_int.1, hq_int.2.le⟩
    rw [huniq]
    exact (hcan.2.2.2.2.2.1 w ⟨hw.1.le, hw.2⟩).symm
  have hσ₁_seq : ∀ x ∈ F₁.interiorInterval,
      Tendsto (fun n ↦ σ₁ (c₁_seq n) (c₂_seq n) x) atTop (𝓝 (σ₁_k x)) := by
    intro x hx
    obtain ⟨hu_Ioo, hqu⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₁ hx
    have hb_k_nn : 0 ≤ b₁ (F₁.cdfFn x) := by
      dsimp only [b₁, Q₁, Q₂]
      rcases le_or_gt (F₁.cdfFn x) u₀ with hle | hgt
      · rw [hb₁_zero_k _ hle]
      · rw [← hb₁_zero_k u₀ le_rfl]
        exact (hb₁_mono_k ⟨le_rfl, hu₀_Ico.2⟩ ⟨hgt.le, hu_Ioo.2⟩ hgt).le
    have hval_k : σ₁_k x = ENNReal.ofReal (G.invHazardClock (b₁ (F₁.cdfFn x))) := by
      simp [σ₁_k, shiftedExtendedStrategy₁, toExtendedStrategy, not_lt_of_gt hx.1, hx.2,
        shiftedPhysicalStrategy₁, b₁, Q₁, Q₂]
    have htend_Ici : Tendsto
        (fun n ↦ twoRateExposure₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) (F₁.cdfFn x))
        atTop (𝓝[Ici 0] (b₁ (F₁.cdfFn x))) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_twoRateExposure₁_seq F₁ F₂ hc_mem hc₁_lim hc₂_lim hC_lim hk
            ⟨hu_Ioo.1.le, hu_Ioo.2⟩,
          Eventually.of_forall fun n ↦
            twoRateExposure₁_nonneg F₁ F₂ (hc_mem n).1 (hc_mem n).2 hu_Ioo.2.le⟩
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((G.continuousOn_invHazardClock _ hb_k_nn).tendsto.comp htend_Ici)
    rw [hval_k]
    refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
    have hcan := twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G (hc_mem n).1 (hc_mem n).2
    have huniq := (hcan.2.1 _ _ (heq _ (hc_mem n).1 _ (hc_mem n).2)).1 ⟨hx.1, hx.2.le⟩
    dsimp only [Function.comp_apply]
    rw [huniq, twoRateExtendedStrategy₁_of_ge_θMin G F₁ F₂ _ _ hx.1.le, twoRatePhysicalStrategy₁]
  have hσ₂_seq : ∀ y ∈ F₂.interiorInterval,
      Tendsto (fun n ↦ σ₂ (c₁_seq n) (c₂_seq n) y) atTop (𝓝 (σ₂_k y)) := by
    intro y hy
    obtain ⟨hw_Ioo, hqw⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₂ hy
    have hb_k_nn : 0 ≤ b₂ (F₂.cdfFn y) := by
      dsimp only [b₂, Q₁, Q₂]
      rcases le_or_gt (F₂.cdfFn y) (shiftedLowestRank₂ Q₁ Q₂ k) with hle | hgt
      · rw [hb₂_zero_k _ hle]
      · rw [← hb₂_zero_k (shiftedLowestRank₂ Q₁ Q₂ k) le_rfl]
        exact (hb₂_mono_k ⟨le_rfl, hv₀_Ico.2⟩ ⟨hgt.le, hw_Ioo.2⟩ hgt).le
    have hval_k : σ₂_k y = ENNReal.ofReal (G.invHazardClock (b₂ (F₂.cdfFn y))) := by
      simp [σ₂_k, shiftedExtendedStrategy₂, toExtendedStrategy, not_lt_of_gt hy.1, hy.2,
        shiftedPhysicalStrategy₂, shiftedPhysicalStrategy₁, b₂, shiftedExposure₂, Q₁, Q₂]
    have htend_Ici : Tendsto
        (fun n ↦ twoRateExposure₁ Q₂ Q₁ (c₂_seq n) (c₁_seq n) (F₂.cdfFn y))
        atTop (𝓝[Ici 0] (b₂ (F₂.cdfFn y))) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_twoRateExposure₁_seq F₂ F₁ hc_mem_sw hc₂_lim hc₁_lim hC_symm hk.symm
            ⟨hw_Ioo.1.le, hw_Ioo.2⟩,
          Eventually.of_forall fun n ↦
            twoRateExposure₁_nonneg F₂ F₁ (hc_mem n).2 (hc_mem n).1 hw_Ioo.2.le⟩
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((G.continuousOn_invHazardClock _ hb_k_nn).tendsto.comp htend_Ici)
    rw [hval_k]
    refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
    have hcan := twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G (hc_mem n).1 (hc_mem n).2
    have huniq := (hcan.2.1 _ _ (heq _ (hc_mem n).1 _ (hc_mem n).2)).2 ⟨hy.1, hy.2.le⟩
    dsimp only [Function.comp_apply]
    rw [huniq, twoRateExtendedStrategy₂,
      twoRateExtendedStrategy₁_of_ge_θMin G F₂ F₁ _ _ hy.1.le, twoRatePhysicalStrategy₁]
  have hv_seq : ∀ u ∈ Ioo u₀ 1,
      Tendsto
        (fun n ↦ sInf {w ∈ Ioo (0 : ℝ) 1 |
          σ₁ (c₁_seq n) (c₂_seq n) (Q₁ u) ≤ σ₂ (c₁_seq n) (c₂_seq n) (Q₂ w)})
        atTop (𝓝 (v u)) := by
    intro u hu
    have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Ico.1.trans_lt hu.1, hu.2⟩
    obtain ⟨hev_u, htend_vc⟩ :=
      eventually_twoRateRankMatch_seq_and_tendsto F₁ F₂ hc_mem hc₁_lim hc₂_lim hC_lim hk hu
    refine htend_vc.congr' ?_
    filter_upwards [hev_u] with n huc
    have hc₁ := (hc_mem n).1
    have hc₂ := (hc_mem n).2
    obtain ⟨_, huniq, _, _, hb₁_eq, hb₂_eq, hu₀c_Ico, hv₀c_Ico, _, _,
      _, _, _, _, _, _, hb₁_zero, hb₂_zero, hb₁_mono, hb₂_mono, _, hvc_mono,
      _, _, _, _, hvc_u₀, hvc_1, _, hb_match, _⟩ :=
      twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G hc₁ hc₂
    let v_c := twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n)
    have hvc_Ioo : v_c u ∈ Ioo (twoRateLowestRank₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n)) 1 := by
      refine ⟨?_, ?_⟩
      · rw [← hvc_u₀]
        exact hvc_mono ⟨le_rfl, hu₀c_Ico.2.le⟩ ⟨huc.1.le, huc.2.le⟩ huc.1
      · rw [← hvc_1]
        exact hvc_mono ⟨huc.1.le, huc.2.le⟩ ⟨hu₀c_Ico.2.le, le_rfl⟩ huc.2
    have hb₁_pos : 0 < twoRateExposure₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) u := by
      rw [← hb₁_eq u ⟨hu_Ioo.1.le, hu_Ioo.2⟩,
        ← hb₁_zero (twoRateLowestRank₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n)) ⟨hu₀c_Ico.1, le_rfl⟩]
      exact hb₁_mono ⟨le_rfl, hu₀c_Ico.2⟩ ⟨huc.1.le, huc.2⟩ huc.1
    have hb_eq_vc : twoRateExposure₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) u =
        twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n) (v_c u) := by
      rw [← hb₁_eq u ⟨hu_Ioo.1.le, hu_Ioo.2⟩,
        ← hb₂_eq (v_c u) ⟨hv₀c_Ico.1.trans hvc_Ioo.1.le, hvc_Ioo.2⟩]
      exact (hb_match u huc).1
    have hset : {w ∈ Ioo (0 : ℝ) 1 |
        σ₁ (c₁_seq n) (c₂_seq n) (Q₁ u) ≤ σ₂ (c₁_seq n) (c₂_seq n) (Q₂ w)} =
        Ico (v_c u) 1 := by
      ext w
      simp only [mem_Ioo, mem_Ico]
      refine ⟨fun ⟨hw, hle⟩ ↦ ⟨?_, hw.2⟩, fun ⟨hle, hw2⟩ ↦ ?_⟩
      · have hq1 := F₁.quantileFn_mem_interiorInterval hu_Ioo
        have hq2 := F₂.quantileFn_mem_interiorInterval hw
        have hs1 := (huniq _ _ (heq _ hc₁ _ hc₂)).1 ⟨hq1.1, hq1.2.le⟩
        have hs2 := (huniq _ _ (heq _ hc₁ _ hc₂)).2 ⟨hq2.1, hq2.2.le⟩
        rw [hs1, hs2, twoRateExtendedStrategy₁_quantileFn_Ioo G F₁ F₂ hc₁ hc₂ hu_Ioo,
          show twoRateExtendedStrategy₂ G F₁ F₂ (c₁_seq n) (c₂_seq n) =
            twoRateExtendedStrategy₁ G F₂ F₁ (c₂_seq n) (c₁_seq n) from rfl,
          twoRateExtendedStrategy₁_quantileFn_Ioo G F₂ F₁ hc₂ hc₁ hw] at hle
        have hb₂_nn := twoRateExposure₁_nonneg F₂ F₁ hc₂ hc₁ hw.2.le
        have hinv_le : G.invHazardClock (twoRateExposure₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) u) ≤
            G.invHazardClock (twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n) w) :=
          (ENNReal.ofReal_le_ofReal_iff (G.invHazardClock_nonneg hb₂_nn)).mp hle
        have hb_le : twoRateExposure₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) u ≤
            twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n) w :=
          (G.strictMonoOn_invHazardClock.le_iff_le hb₁_pos.le hb₂_nn).mp hinv_le
        by_cases hw_v₀ : w ≤ twoRateLowestRank₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n)
        · have hb₂0 : twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n) w = 0 := by
            rw [← hb₂_eq w ⟨hw.1.le, hw.2⟩, hb₂_zero w ⟨hw.1.le, hw_v₀⟩]
          linarith
        · push Not at hw_v₀
          rw [hb_eq_vc, ← hb₂_eq (v_c u) ⟨hv₀c_Ico.1.trans hvc_Ioo.1.le, hvc_Ioo.2⟩,
            ← hb₂_eq w ⟨hw.1.le, hw.2⟩] at hb_le
          exact (hb₂_mono.le_iff_le ⟨hvc_Ioo.1.le, hvc_Ioo.2⟩ ⟨hw_v₀.le, hw.2⟩).mp hb_le
      · have hw_Ioo : w ∈ Ioo (0 : ℝ) 1 := ⟨(hv₀c_Ico.1.trans_lt hvc_Ioo.1).trans_le hle, hw2⟩
        refine ⟨hw_Ioo, ?_⟩
        have hq1 := F₁.quantileFn_mem_interiorInterval hu_Ioo
        have hq2 := F₂.quantileFn_mem_interiorInterval hw_Ioo
        have hs1 := (huniq _ _ (heq _ hc₁ _ hc₂)).1 ⟨hq1.1, hq1.2.le⟩
        have hs2 := (huniq _ _ (heq _ hc₁ _ hc₂)).2 ⟨hq2.1, hq2.2.le⟩
        rw [hs1, hs2, twoRateExtendedStrategy₁_quantileFn_Ioo G F₁ F₂ hc₁ hc₂ hu_Ioo,
          show twoRateExtendedStrategy₂ G F₁ F₂ (c₁_seq n) (c₂_seq n) =
            twoRateExtendedStrategy₁ G F₂ F₁ (c₂_seq n) (c₁_seq n) from rfl,
          twoRateExtendedStrategy₁_quantileFn_Ioo G F₂ F₁ hc₂ hc₁ hw_Ioo]
        have hb_le : twoRateExposure₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) u ≤
            twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n) w := by
          rw [hb_eq_vc, ← hb₂_eq (v_c u) ⟨hv₀c_Ico.1.trans hvc_Ioo.1.le, hvc_Ioo.2⟩,
            ← hb₂_eq w ⟨hw_Ioo.1.le, hw_Ioo.2⟩]
          exact hb₂_mono.monotoneOn ⟨hvc_Ioo.1.le, hvc_Ioo.2⟩
            ⟨hvc_Ioo.1.le.trans hle, hw_Ioo.2⟩ hle
        exact ENNReal.ofReal_le_ofReal
          (G.strictMonoOn_invHazardClock.monotoneOn hb₁_pos.le (hb₁_pos.le.trans hb_le) hb_le)
    rw [hset, csInf_Ico hvc_Ioo.2]
  have hpeace_seq : Tendsto
      (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ
        (σ₁ (c₁_seq n) (c₂_seq n)) (σ₂ (c₁_seq n) (c₂_seq n)))
      atTop (𝓝 (shiftedPeaceProb G F₁ F₂ k)) := by
    rw [shiftedPeaceProb_eq_unitSq_integral G F₁ F₂ hk]
    have hcongr_n : (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ
        (σ₁ (c₁_seq n) (c₂_seq n)) (σ₂ (c₁_seq n) (c₂_seq n))) =
        fun n ↦ ∫ p : ℝ × ℝ,
          Real.exp (-min (twoRateExposure₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) p.1)
            (twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n) p.2))
          ∂(unitOpenMeasure.prod unitOpenMeasure) := by
      ext n
      exact strategyPeaceProb_twoRate_eq_unitOpen G F₁ F₂ (hc_mem n).1 (hc_mem n).2
        (heq _ (hc_mem n).1 _ (hc_mem n).2)
    rw [hcongr_n]
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · refine Eventually.of_forall fun n ↦ ?_
      have hb1_c := (continuousOn_twoRateExposure₁ F₁ F₂ (hc_mem n).1 (hc_mem n).2).mono
        Ico_subset_Icc_self
      have hb2_c := (continuousOn_twoRateExposure₁ F₂ F₁ (hc_mem n).2 (hc_mem n).1).mono
        Ico_subset_Icc_self
      let cb1 :=
        (Ico (0 : ℝ) 1).piecewise (twoRateExposure₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n)) (fun _ ↦ 0)
      let cb2 :=
        (Ico (0 : ℝ) 1).piecewise (twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n)) (fun _ ↦ 0)
      have hm1 : Measurable cb1 := hb1_c.measurable_piecewise continuousOn_const measurableSet_Ico
      have hm2 : Measurable cb2 := hb2_c.measurable_piecewise continuousOn_const measurableSet_Ico
      have hm : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-min (cb1 p.1) (cb2 p.2))) :=
        Real.continuous_exp.measurable.comp
          (((hm1.comp measurable_fst).min (hm2.comp measurable_snd)).neg)
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_mem_prod_unitOpen] with p hp
      simp [cb1, cb2, piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.1.1.le, hp.1.2⟩,
        piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.2.1.le, hp.2.2⟩]
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards [ae_mem_prod_unitOpen] with p hp
      have hb1_nn := twoRateExposure₁_nonneg F₁ F₂ (hc_mem n).1 (hc_mem n).2 hp.1.2.le
      have hb2_nn := twoRateExposure₁_nonneg F₂ F₁ (hc_mem n).2 (hc_mem n).1 hp.2.2.le
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min hb1_nn hb2_nn))
    · exact integrable_const (1 : ℝ)
    · filter_upwards [ae_mem_prod_unitOpen] with p hp
      have ht1 := tendsto_twoRateExposure₁_seq F₁ F₂ hc_mem hc₁_lim hc₂_lim hC_lim hk
        ⟨hp.1.1.le, hp.1.2⟩
      have ht2 := tendsto_twoRateExposure₁_seq F₂ F₁ hc_mem_sw hc₂_lim hc₁_lim hC_symm hk.symm
        ⟨hp.2.1.le, hp.2.2⟩
      exact Real.continuous_exp.continuousAt.tendsto.comp ((ht1.min ht2).neg)
  exact ⟨hv_seq, hb₁_seq, hb₂_seq, hσ₁_seq, hσ₂_seq,
    tendsto_twoRatePerturbedStrategyPeaceProb_of_strategyPeaceProb G F₁ F₂ hc_mem hc₁_lim hc₂_lim
      hpeace_seq⟩

/-! ### 5. Divergent Two-Rate Shifts ($C(c_{1,n}, c_{2,n}) \to \pm\infty$) -/

private lemma strategyPeaceProb_symm (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    strategyPeaceProb G μ₂ μ₁ σ₂ σ₁ = strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ := by
  rw [strategyPeaceProb_eq_integral_extSurvivalFn G μ₂ μ₁ hσ₂ hσ₁,
    strategyPeaceProb_eq_integral_extSurvivalFn G μ₁ μ₂ hσ₁ hσ₂]
  have hint₁ : Integrable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₁ θ.1) (σ₂ θ.2)))
      (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono'
      (G.continuous_extSurvivalFn.measurable.comp
        ((hσ₁.comp measurable_fst).min (hσ₂.comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (G.extSurvivalFn_nonneg _)]; exact G.extSurvivalFn_le_one _)
  have hint₂ : Integrable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (σ₂ θ.1) (σ₁ θ.2)))
      (μ₂.prod μ₁) :=
    (integrable_const (1 : ℝ)).mono'
      (G.continuous_extSurvivalFn.measurable.comp
        ((hσ₂.comp measurable_fst).min (hσ₁.comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (G.extSurvivalFn_nonneg _)]; exact G.extSurvivalFn_le_one _)
  rw [integral_prod _ hint₂, integral_prod_symm _ hint₁]
  simp_rw [min_comm]

private lemma twoRatePerturbedStrategyPeaceProb_symm (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (c₁ c₂ : ℝ) {σ₁ σ₂ : ℝ → ℝ≥0∞}
    (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂) :
    twoRatePerturbedStrategyPeaceProb G μ₂ μ₁ c₂ c₁ σ₂ σ₁ =
      twoRatePerturbedStrategyPeaceProb G μ₁ μ₂ c₁ c₂ σ₁ σ₂ := by
  unfold twoRatePerturbedStrategyPeaceProb
  rw [strategyPeaceProb_symm G μ₁ μ₂ hσ₁ hσ₂,
    strategyPeaceProb_symm G μ₁ μ₂ measurable_const hσ₂,
    strategyPeaceProb_symm G μ₁ μ₂ hσ₁ measurable_const]
  ring

private lemma twoRatePerturbedStrategyPeaceProb_mem_Icc (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ : ℝ → ℝ≥0∞) :
    twoRatePerturbedStrategyPeaceProb G μ₁ μ₂ c₁ c₂ σ₁ σ₂ ∈ Icc (0 : ℝ) 1 := by
  have hp₀_nn : 0 ≤ strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ := measureReal_nonneg
  have hp₀_le : strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ ≤ 1 := measureReal_le_one
  have hp₁_nn : 0 ≤ strategyPeaceProb G μ₁ μ₂ σ₁ (fun _ ↦ ⊤) := measureReal_nonneg
  have hp₁_le : strategyPeaceProb G μ₁ μ₂ σ₁ (fun _ ↦ ⊤) ≤ 1 := measureReal_le_one
  have hp₂_nn : 0 ≤ strategyPeaceProb G μ₁ μ₂ (fun _ ↦ ⊤) σ₂ := measureReal_nonneg
  have hp₂_le : strategyPeaceProb G μ₁ μ₂ (fun _ ↦ ⊤) σ₂ ≤ 1 := measureReal_le_one
  have h1c₁ : 0 < 1 - c₁ := sub_pos.mpr hc₁.2
  have h1c₂ : 0 < 1 - c₂ := sub_pos.mpr hc₂.2
  have hc₁c₂ : 0 ≤ c₁ * c₂ := mul_nonneg hc₁.1.le hc₂.1.le
  have hc₁1c₂ : 0 ≤ c₁ * (1 - c₂) := mul_nonneg hc₁.1.le h1c₂.le
  have h1c₁c₂ : 0 ≤ (1 - c₁) * c₂ := mul_nonneg h1c₁.le hc₂.1.le
  unfold twoRatePerturbedStrategyPeaceProb
  refine ⟨by nlinarith, ?_⟩
  calc c₁ * c₂ * strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ +
        c₁ * (1 - c₂) * strategyPeaceProb G μ₁ μ₂ σ₁ (fun _ ↦ ⊤) +
        (1 - c₁) * c₂ * strategyPeaceProb G μ₁ μ₂ (fun _ ↦ ⊤) σ₂
      ≤ c₁ * c₂ * 1 + c₁ * (1 - c₂) * 1 + (1 - c₁) * c₂ * 1 := by nlinarith
    _ = 1 - (1 - c₁) * (1 - c₂) := by ring
    _ ≤ 1 := by nlinarith

private lemma strategyPeaceProb_top_left_le (G : EscalationTech) (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (σ₁ σ₂ : ℝ → ℝ≥0∞) :
    strategyPeaceProb G μ₁ μ₂ (fun _ ↦ ⊤) σ₂ ≤ strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ := by
  rw [strategyPeaceProb, strategyPeaceProb, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun q hq ↦ ?_)
  change min (σ₁ q.1.1) (σ₂ q.1.2) ≤ ENNReal.ofReal q.2
  have hq' : σ₂ q.1.2 ≤ ENNReal.ofReal q.2 := by simpa using hq
  exact (min_le_right _ _).trans hq'

private lemma strategyPeaceProb_top_left_eq_unitOpen (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1)
    {r₁ r₂ : ℝ → ℝ≥0∞} (heq : IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ r₁ r₂) :
    strategyPeaceProb G F₁.μ F₂.μ (fun _ ↦ ⊤) r₂ =
      ∫ v, Real.exp (-twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂ v) ∂unitOpenMeasure := by
  have hcan := twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G hc₁ hc₂
  have huniq := hcan.2.1 r₁ r₂ heq
  rw [strategyPeaceProb_eq_integral_extSurvivalFn G F₁.μ F₂.μ measurable_const heq.2.1]
  have hsimp : (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (min (⊤ : ℝ≥0∞) (r₂ θ.2))) =
      fun θ : ℝ × ℝ ↦ G.extSurvivalFn (r₂ θ.2) := by
    ext θ; simp
  rw [hsimp]
  have hint : Integrable (fun θ : ℝ × ℝ ↦ G.extSurvivalFn (r₂ θ.2)) (F₁.μ.prod F₂.μ) :=
    (integrable_const (1 : ℝ)).mono'
      (G.continuous_extSurvivalFn.measurable.comp
        (heq.2.1.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (G.extSurvivalFn_nonneg _)]; exact G.extSurvivalFn_le_one _)
  rw [integral_prod _ hint]
  simp only [integral_const, probReal_univ, one_smul]
  rw [← map_clampedQuantile_eq F₂,
    integral_map (measurable_clampedQuantile F₂).aemeasurable
      (by rw [map_clampedQuantile_eq F₂]
          exact (G.continuous_extSurvivalFn.measurable.comp heq.2.1).aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have hqv_eq : clampedQuantile F₂ v = F₂.quantileFn v :=
    piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hv.1.le, hv.2⟩
  have hqv_int := F₂.quantileFn_mem_interiorInterval hv
  have hr2 : r₂ (F₂.quantileFn v) =
      ENNReal.ofReal (G.invHazardClock
        (twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂ v)) :=
    (huniq.2 ⟨hqv_int.1, hqv_int.2.le⟩).trans
      (twoRateExtendedStrategy₁_quantileFn_Ioo G F₂ F₁ hc₂ hc₁ hv)
  have hb2_nn : 0 ≤ twoRateExposure₂ F₁.quantileFn F₂.quantileFn c₁ c₂ v :=
    twoRateExposure₁_nonneg F₂ F₁ hc₂ hc₁ hv.2.le
  rw [hqv_eq, hr2, EscalationTech.extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (G.invHazardClock_nonneg hb2_nn),
    G.survivalFn_invHazardClock hb2_nn]

private lemma tendsto_twoRateExposure₂_zero_of_atTop (F₁ F₂ : RegularValueDist)
    {c₁_seq c₂_seq : ℕ → ℝ}
    (hc_mem : ∀ n, c₁_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₂_seq n ∈ Ioo (0 : ℝ) 1)
    (hc₁_lim : Tendsto c₁_seq atTop (𝓝 1)) (hc₂_lim : Tendsto c₂_seq atTop (𝓝 1))
    (hC_top : Tendsto
      (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n))
      atTop atTop)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ twoRateExposure₂ F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n) v)
      atTop (𝓝 0) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  have hQ₂v_pos : 0 < Q₂ v := quantileFn_pos F₂ hv
  have hc₁_lt : Tendsto c₁_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₁_lim, Eventually.of_forall fun n ↦ (hc_mem n).1.2⟩
  have hc₂_lt : Tendsto c₂_seq atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₂_lim, Eventually.of_forall fun n ↦ (hc_mem n).2.2⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let u_ε := min (1 / 4 : ℝ) (ε / (4 * Q₂ v))
  have hu_ε_pos : 0 < u_ε := lt_min (by norm_num) (div_pos hε (by positivity))
  have hu_ε_le_quarter : u_ε ≤ 1 / 4 := min_le_left _ _
  have hu_ε_Ioo : u_ε ∈ Ioo (0 : ℝ) 1 := ⟨hu_ε_pos, lt_of_le_of_lt hu_ε_le_quarter (by norm_num)⟩
  have hdiff_lim : Tendsto
      (fun n ↦ twoRateMatchingIndex Q₂ (c₂_seq n) v - twoRateMatchingIndex Q₁ (c₁_seq n) u_ε)
      atTop (𝓝 (matchingIndex Q₂ v - matchingIndex Q₁ u_ε)) :=
    ((tendsto_twoRateMatchingIndex F₂ hv).comp hc₂_lt).sub
      ((tendsto_twoRateMatchingIndex F₁ hu_ε_Ioo).comp hc₁_lt)
  let M := matchingIndex Q₂ v - matchingIndex Q₁ u_ε + 1
  have hev_diff : ∀ᶠ n in atTop,
      twoRateMatchingIndex Q₂ (c₂_seq n) v - twoRateMatchingIndex Q₁ (c₁_seq n) u_ε < M :=
    hdiff_lim (Iio_mem_nhds (by dsimp [M]; linarith))
  have hev_C : ∀ᶠ n in atTop, M ≤ twoRateMatchingShift Q₁ Q₂ (c₁_seq n) (c₂_seq n) :=
    Filter.tendsto_atTop.mp hC_top M
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_diff.and hev_C)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hdiff_n, hC_n⟩ := hN n hn
  have hc₁ := (hc_mem n).1
  have hc₂ := (hc_mem n).2
  have hb₂_nn : 0 ≤ twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n) v :=
    twoRateExposure₁_nonneg F₂ F₁ hc₂ hc₁ hv.2.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb₂_nn]
  by_cases hv_le : v ≤ twoRateLowestRank₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n)
  · have h0 : twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n) v = 0 :=
      twoRateExposure₁_of_le Q₂ Q₁ (c₂_seq n) (c₁_seq n) hv_le
    rw [h0]
    exact hε
  · push Not at hv_le
    let u₀n := twoRateLowestRank₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n)
    let v₀n := twoRateLowestRank₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n)
    have hu₀n_Ico := twoRateLowestRank₁_mem_Ico F₁ F₂ hc₁ hc₂
    have hv₀n_Ico := twoRateLowestRank₁_mem_Ico F₂ F₁ hc₂ hc₁
    let u_n := twoRateRankMatch Q₂ Q₁ (c₂_seq n) (c₁_seq n) v
    obtain ⟨hun_mem, hun_idx⟩ :=
      twoRateRankMatch_mem_and_index_eq F₂ F₁ hc₂ hc₁ ⟨hv_le, hv.2⟩
    have hun_Ioo_u₀ : u_n ∈ Ioo u₀n 1 := hun_mem
    have hun_Ioc : u_n ∈ Ioc (0 : ℝ) 1 := ⟨hu₀n_Ico.1.trans_lt hun_Ioo_u₀.1, hun_Ioo_u₀.2.le⟩
    have hidx_lt : twoRateMatchingIndex Q₁ (c₁_seq n) u_n <
        twoRateMatchingIndex Q₁ (c₁_seq n) u_ε := by
      rw [hun_idx, twoRateMatchingShift_symm]
      linarith
    have hun_lt_uε : u_n < u_ε :=
      ((strictMonoOn_twoRateMatchingIndex F₁ hc₁).lt_iff_lt hun_Ioc
        ⟨hu_ε_pos, hu_ε_Ioo.2.le⟩).mp hidx_lt
    have hv_match_u : twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) u_n = v :=
      leftInvOn_twoRateRankMatch F₂ F₁ hc₂ hc₁ ⟨hv_le.le, hv.2.le⟩
    have hb_eq : twoRateExposure₂ Q₁ Q₂ (c₁_seq n) (c₂_seq n) v =
        twoRateExposure₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) u_n := by
      have h := twoRateExposure₁_eq_comp_twoRateRankMatch F₁ F₂ hc₁ hc₂
        ⟨hun_Ioo_u₀.1.le, hun_Ioo_u₀.2.le⟩
      rw [hv_match_u] at h
      exact h.symm
    rw [hb_eq, twoRateExposure₁_eq_integral_on_Icc Q₁ Q₂ (c₁_seq n) (c₂_seq n) hun_Ioo_u₀.1.le]
    have hint_seg := intervalIntegrable_twoRateExposureIntegrand₁ F₁ F₂ hc₁ hc₂
      ⟨le_rfl, hu₀n_Ico.2.le⟩ ⟨hun_Ioo_u₀.1.le, hun_Ioo_u₀.2.le⟩
    have hbound : ∫ s in u₀n..u_n, twoRateExposureIntegrand₁ Q₁ Q₂ (c₁_seq n) (c₂_seq n) s ≤
        ∫ _ in u₀n..u_n, (2 * Q₂ v) := by
      refine intervalIntegral.integral_mono_on hun_Ioo_u₀.1.le hint_seg intervalIntegrable_const
        fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc u₀n 1 := ⟨hs.1, hs.2.trans hun_Ioo_u₀.2.le⟩
      have hvs_le_v : twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s ≤ v := by
        rw [← hv_match_u]
        exact (strictMonoOn_twoRateRankMatch F₁ F₂ hc₁ hc₂).monotoneOn hs_Icc
          ⟨hun_Ioo_u₀.1.le, hun_Ioo_u₀.2.le⟩ hs.2
      have hvs_Ico : twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s ∈ Ico (0 : ℝ) 1 :=
        ⟨hv₀n_Ico.1.trans (mapsTo_twoRateRankMatch F₁ F₂ hc₁ hc₂ hs_Icc).1,
          hvs_le_v.trans_lt hv.2⟩
      have hq_le : Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) ≤ Q₂ v :=
        F₂.strictMonoOn_quantileFn.monotoneOn hvs_Ico ⟨hv.1.le, hv.2⟩ hvs_le_v
      have hq_nn : 0 ≤ Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) :=
        quantileFn_nonneg_Ico F₂ hvs_Ico
      have hs_lt_half : s < 1 / 2 :=
        (hs.2.trans_lt hun_lt_uε).trans_le (hu_ε_le_quarter.trans (by norm_num))
      have h1cs_ge : (1 / 2 : ℝ) ≤ 1 - c₁_seq n * s := by
        nlinarith [hc₁.1, hc₁.2, hu₀n_Ico.1.trans hs.1, hs_lt_half]
      have hnum_le : c₁_seq n * Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) ≤ Q₂ v := by
        nlinarith [hc₁.1, hc₁.2, hq_nn, hq_le]
      dsimp only [twoRateExposureIntegrand₁]
      calc c₁_seq n * Q₂ (twoRateRankMatch Q₁ Q₂ (c₁_seq n) (c₂_seq n) s) / (1 - c₁_seq n * s)
          ≤ Q₂ v / (1 / 2) :=
            (div_le_div_of_nonneg_left (mul_nonneg hc₁.1.le hq_nn) (by norm_num) h1cs_ge).trans
              (div_le_div_of_nonneg_right hnum_le (by norm_num))
        _ = 2 * Q₂ v := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
    have hdiff_le : u_n - u₀n ≤ u_ε := by linarith [hu₀n_Ico.1, hun_lt_uε]
    have huε_mul : u_ε * (2 * Q₂ v) ≤ ε / 2 := by
      have h1 : u_ε ≤ ε / (4 * Q₂ v) := min_le_right _ _
      calc u_ε * (2 * Q₂ v) ≤ (ε / (4 * Q₂ v)) * (2 * Q₂ v) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε / 2 := by field_simp [hQ₂v_pos.ne']; ring
    have hle_half : (u_n - u₀n) * (2 * Q₂ v) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right hdiff_le (by positivity)).trans huε_mul
    linarith

private lemma twoRate_sequential_convergence_atTop (F₁ F₂ : RegularValueDist)
    (G : EscalationTech) {c₁_seq c₂_seq : ℕ → ℝ}
    (hc_mem : ∀ n, c₁_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₂_seq n ∈ Ioo (0 : ℝ) 1)
    (hc₁_lim : Tendsto c₁_seq atTop (𝓝 1)) (hc₂_lim : Tendsto c₂_seq atTop (𝓝 1))
    (hC_top : Tendsto
      (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n))
      atTop atTop)
    {σ₁ σ₂ : ℝ → ℝ → ℝ → ℝ≥0∞}
    (heq : ∀ c₁ ∈ Ioo (0 : ℝ) 1, ∀ c₂ ∈ Ioo (0 : ℝ) 1,
      IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ (σ₁ c₁ c₂) (σ₂ c₁ c₂)) :
    Tendsto
      (fun n ↦ twoRatePerturbedStrategyPeaceProb G F₁.μ F₂.μ (c₁_seq n) (c₂_seq n)
        (σ₁ (c₁_seq n) (c₂_seq n)) (σ₂ (c₁_seq n) (c₂_seq n)))
      atTop (𝓝 1) := by
  have htop_left_lim : Tendsto
      (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (fun _ ↦ ⊤) (σ₂ (c₁_seq n) (c₂_seq n)))
      atTop (𝓝 1) := by
    have hcongr : (fun n ↦ strategyPeaceProb G F₁.μ F₂.μ (fun _ ↦ ⊤)
        (σ₂ (c₁_seq n) (c₂_seq n))) =
        fun n ↦ ∫ v, Real.exp (-twoRateExposure₂ F₁.quantileFn F₂.quantileFn
          (c₁_seq n) (c₂_seq n) v) ∂unitOpenMeasure := by
      ext n
      exact strategyPeaceProb_top_left_eq_unitOpen G F₁ F₂ (hc_mem n).1 (hc_mem n).2
        (heq _ (hc_mem n).1 _ (hc_mem n).2)
    rw [hcongr, show (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂unitOpenMeasure by simp [probReal_univ]]
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · refine Eventually.of_forall fun n ↦ ?_
      have hb2_c := (continuousOn_twoRateExposure₁ F₂ F₁ (hc_mem n).2 (hc_mem n).1).mono
        Ico_subset_Icc_self
      let cb2 := (Ico (0 : ℝ) 1).piecewise
        (twoRateExposure₂ F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n)) (fun _ ↦ 0)
      have hm2 : Measurable cb2 := hb2_c.measurable_piecewise continuousOn_const measurableSet_Ico
      refine (Real.continuous_exp.measurable.comp hm2.neg).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      simp [cb2, piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hv.1.le, hv.2⟩]
    · refine Eventually.of_forall fun n ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hb2_nn := twoRateExposure₁_nonneg F₂ F₁ (hc_mem n).2 (hc_mem n).1 hv.2.le
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb2_nn)
    · exact integrable_const (1 : ℝ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have h0 := tendsto_twoRateExposure₂_zero_of_atTop F₁ F₂ hc_mem hc₁_lim hc₂_lim hC_top hv
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0.neg
  have hlower_lim : Tendsto
      (fun n ↦ c₂_seq n * strategyPeaceProb G F₁.μ F₂.μ (fun _ ↦ ⊤)
        (σ₂ (c₁_seq n) (c₂_seq n)))
      atTop (𝓝 1) := by
    simpa using hc₂_lim.mul htop_left_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · have hc₁ := (hc_mem n).1
    have hc₂ := (hc_mem n).2
    have hle := strategyPeaceProb_top_left_le G F₁.μ F₂.μ
      (σ₁ (c₁_seq n) (c₂_seq n)) (σ₂ (c₁_seq n) (c₂_seq n))
    have h1w_nn : 0 ≤ strategyPeaceProb G F₁.μ F₂.μ (σ₁ (c₁_seq n) (c₂_seq n)) (fun _ ↦ ⊤) :=
      measureReal_nonneg
    have h1c₂ : 0 < 1 - c₂_seq n := sub_pos.mpr hc₂.2
    have hc₁c₂ : 0 ≤ c₁_seq n * c₂_seq n := mul_nonneg hc₁.1.le hc₂.1.le
    have hwild_nn : 0 ≤ c₁_seq n * (1 - c₂_seq n) *
        strategyPeaceProb G F₁.μ F₂.μ (σ₁ (c₁_seq n) (c₂_seq n)) (fun _ ↦ ⊤) :=
      mul_nonneg (mul_nonneg hc₁.1.le h1c₂.le) h1w_nn
    unfold twoRatePerturbedStrategyPeaceProb
    nlinarith
  · exact (twoRatePerturbedStrategyPeaceProb_mem_Icc G F₁.μ F₂.μ (hc_mem n).1 (hc_mem n).2 _ _).2

private lemma twoRate_sequential_convergence_divergent (F₁ F₂ : RegularValueDist)
    (G : EscalationTech) {c₁_seq c₂_seq : ℕ → ℝ}
    (hc_mem : ∀ n, c₁_seq n ∈ Ioo (0 : ℝ) 1 ∧ c₂_seq n ∈ Ioo (0 : ℝ) 1)
    (hc₁_lim : Tendsto c₁_seq atTop (𝓝 1)) (hc₂_lim : Tendsto c₂_seq atTop (𝓝 1))
    (hC_div : Tendsto
        (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n))
        atTop atTop ∨
      Tendsto
        (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (c₁_seq n) (c₂_seq n))
        atTop atBot)
    {σ₁ σ₂ : ℝ → ℝ → ℝ → ℝ≥0∞}
    (heq : ∀ c₁ ∈ Ioo (0 : ℝ) 1, ∀ c₂ ∈ Ioo (0 : ℝ) 1,
      IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ (σ₁ c₁ c₂) (σ₂ c₁ c₂)) :
    Tendsto
      (fun n ↦ twoRatePerturbedStrategyPeaceProb G F₁.μ F₂.μ (c₁_seq n) (c₂_seq n)
        (σ₁ (c₁_seq n) (c₂_seq n)) (σ₂ (c₁_seq n) (c₂_seq n)))
      atTop (𝓝 1) := by
  rcases hC_div with htop | hbot
  · exact twoRate_sequential_convergence_atTop F₁ F₂ G hc_mem hc₁_lim hc₂_lim htop heq
  · have htop_sw : Tendsto
        (fun n ↦ twoRateMatchingShift F₂.quantileFn F₁.quantileFn (c₂_seq n) (c₁_seq n))
        atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun b ↦ ?_
      filter_upwards [Filter.tendsto_atBot.mp hbot (-b)] with n hn
      rw [twoRateMatchingShift_symm]
      linarith
    have heq_sw : ∀ c₂ ∈ Ioo (0 : ℝ) 1, ∀ c₁ ∈ Ioo (0 : ℝ) 1,
        IsTwoRatePerturbedEquilibrium G F₂ F₁ c₂ c₁ (σ₂ c₁ c₂) (σ₁ c₁ c₂) :=
      fun c₂ hc₂ c₁ hc₁ ↦ isTwoRatePerturbedEquilibrium_symm (heq c₁ hc₁ c₂ hc₂)
    have hlim_sw := twoRate_sequential_convergence_atTop F₂ F₁ G
      (fun n ↦ ⟨(hc_mem n).2, (hc_mem n).1⟩) hc₂_lim hc₁_lim htop_sw
      (σ₁ := fun c₂ c₁ ↦ σ₂ c₁ c₂) (σ₂ := fun c₂ c₁ ↦ σ₁ c₁ c₂) heq_sw
    refine hlim_sw.congr fun n ↦ ?_
    exact twoRatePerturbedStrategyPeaceProb_symm G F₁.μ F₂.μ (c₁_seq n) (c₂_seq n)
      (heq _ (hc_mem n).1 _ (hc_mem n).2).1 (heq _ (hc_mem n).1 _ (hc_mem n).2).2.1

/-! ### 6. Wild-Type Filters, Ratio Shift (`(OA.11)`), and Exported Two-Rate Limit Theorems -/

private lemma canonical_ratio_seq {r : ℝ} (hr : 0 < r) :
    ∃ p : ℕ → ℝ × ℝ,
      (∀ n, (p n).1 ∈ Ioo (0 : ℝ) 1 ∧ (p n).2 ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto (fun n ↦ (p n).1) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (p n).2) atTop (𝓝 1) ∧
      Tendsto p atTop (ratioWildTypeFilter r) := by
  let d : ℕ → ℝ := fun n ↦ (n : ℝ) + r + 2
  let p : ℕ → ℝ × ℝ := fun n ↦ (1 - r / d n, 1 - 1 / d n)
  have hd_gt : ∀ n : ℕ, max r 1 < d n := fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact max_lt (by dsimp [d]; linarith) (by dsimp [d]; linarith)
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ (lt_of_lt_of_le zero_lt_one (le_max_right r 1)).trans
    (hd_gt n)
  have hp_mem : ∀ n : ℕ, (p n).1 ∈ Ioo (0 : ℝ) 1 ∧ (p n).2 ∈ Ioo (0 : ℝ) 1 := by
    intro n
    have hlt_r : r / d n < 1 := (div_lt_one (hd_pos n)).mpr ((le_max_left r 1).trans_lt (hd_gt n))
    have hlt_1 : 1 / d n < 1 := (div_lt_one (hd_pos n)).mpr ((le_max_right r 1).trans_lt (hd_gt n))
    have hpos_r : 0 < r / d n := div_pos hr (hd_pos n)
    have hpos_1 : 0 < 1 / d n := div_pos zero_lt_one (hd_pos n)
    exact ⟨⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩,
      ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩⟩
  have hd_atTop : Tendsto d atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).atTop_add
      tendsto_const_nhds
  have h1_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 1) := by
    simpa [p] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hd_atTop :
      Tendsto (fun n ↦ r / d n) atTop (𝓝 0))
  have h2_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 1) := by
    simpa [p] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hd_atTop :
      Tendsto (fun n ↦ 1 / d n) atTop (𝓝 0))
  have h1_lt : Tendsto (fun n ↦ (p n).1) atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h1_lim, Eventually.of_forall fun n ↦ (hp_mem n).1.2⟩
  have h2_lt : Tendsto (fun n ↦ (p n).2) atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h2_lim, Eventually.of_forall fun n ↦ (hp_mem n).2.2⟩
  have hratio_lim : Tendsto (fun n ↦ (1 - (p n).1) / (1 - (p n).2)) atTop (𝓝 r) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hdn : d n ≠ 0 := (hd_pos n).ne'
    dsimp [p]
    field_simp [hdn]
    ring
  have hp_ratio : Tendsto p atTop (ratioWildTypeFilter r) :=
    tendsto_inf.mpr ⟨h1_lt.prodMk h2_lt, tendsto_comap_iff.mpr hratio_lim⟩
  exact ⟨p, hp_mem, h1_lim, h2_lim, hp_ratio⟩

/-- The two-rate filter $(c_1, c_2) \to (1^-, 1^-)$ is nontrivial (`NeBot`). -/
theorem twoRateWildTypeFilter_neBot : twoRateWildTypeFilter.NeBot := by
  obtain ⟨p, _, _, _, hp⟩ := canonical_ratio_seq zero_lt_one
  exact (hp.mono_right inf_le_left).neBot

/-- The ratio wild-type filter $(c_1, c_2) \to (1^-, 1^-)$ with $(1 - c_1)/(1 - c_2) \to r$ is
nontrivial (`NeBot`) whenever $r > 0$. -/
theorem ratioWildTypeFilter_neBot {r : ℝ} (hr : 0 < r) : (ratioWildTypeFilter r).NeBot := by
  obtain ⟨p, _, _, _, hp⟩ := canonical_ratio_seq hr
  exact hp.neBot

private lemma twoRateWildTypeFilter_isCountablyGenerated :
    twoRateWildTypeFilter.IsCountablyGenerated := by
  unfold twoRateWildTypeFilter
  infer_instance

private lemma ratioWildTypeFilter_isCountablyGenerated (r : ℝ) :
    (ratioWildTypeFilter r).IsCountablyGenerated := by
  unfold ratioWildTypeFilter twoRateWildTypeFilter
  infer_instance

private lemma tendsto_one_div_quantileFn_nhdsLT (F : RegularValueDist) :
    Tendsto (fun s ↦ 1 / F.quantileFn s) (𝓝[<] (1 : ℝ))
      (𝓝 (if F.θMax = ⊤ then 0 else 1 / F.θMax.toReal)) := by
  by_cases htop : F.θMax = ⊤
  · rw [if_pos htop]
    have hq_top : Tendsto F.quantileFn (𝓝[<] (1 : ℝ)) atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      have hlt : ENNReal.ofReal (max M 1) < F.θMax := htop ▸ ENNReal.ofReal_lt_top
      have hev := (F.tendsto_ofReal_quantileFn_left_one) (Ioi_mem_nhds hlt)
      filter_upwards [hev] with s hs
      have hpos : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
      have hlt_r : max M 1 < F.quantileFn s :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpos).mp hs
      exact (le_max_left M 1).trans hlt_r.le
    exact tendsto_const_nhds.div_atTop hq_top
  · rw [if_neg htop]
    have hcont : ContinuousOn F.quantileFn (Icc (0 : ℝ) 1) := F.continuousOn_quantileFn_Icc htop
    have hq_lim : Tendsto F.quantileFn (𝓝[<] (1 : ℝ)) (𝓝 F.θMax.toReal) := by
      rw [← F.quantileFn_one_of_ne_top htop]
      exact (hcont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    have hmax_pos : 0 < F.θMax.toReal := ENNReal.toReal_pos F.θMax_pos.ne' htop
    exact tendsto_const_nhds.div hq_lim hmax_pos.ne'

private def ratioKernel (c₁ c₂ s : ℝ) : ℝ :=
  c₂ / (1 - c₂ * s) - c₁ / (1 - c₁ * s)

private lemma ratioKernel_eq_div {c₁ c₂ s : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1)
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) (hs : s ≤ 1) :
    ratioKernel c₁ c₂ s = (c₂ - c₁) / ((1 - c₂ * s) * (1 - c₁ * s)) := by
  have h1 : 1 - c₁ * s ≠ 0 := (one_sub_mul_pos hc₁ hs).ne'
  have h2 : 1 - c₂ * s ≠ 0 := (one_sub_mul_pos hc₂ hs).ne'
  unfold ratioKernel
  rw [div_sub_div _ _ h2 h1]
  ring

private lemma continuousOn_ratioKernel {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1)
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (ratioKernel c₁ c₂) (Icc (0 : ℝ) 1) := by
  unfold ratioKernel
  exact (continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun _ hs ↦ (one_sub_mul_pos hc₂ hs.2).ne').sub
    (continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun _ hs ↦ (one_sub_mul_pos hc₁ hs.2).ne')

private lemma integral_ratioKernel_eq {c₁ c₂ s₀ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1)
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∫ s in s₀..(1 : ℝ), ratioKernel c₁ c₂ s =
      Real.log ((1 - c₁) / (1 - c₂)) + Real.log ((1 - c₂ * s₀) / (1 - c₁ * s₀)) := by
  have h_one : ∀ {c : ℝ}, c ∈ Ioo (0 : ℝ) 1 →
      ∫ s in s₀..(1 : ℝ), c / (1 - c * s) = Real.log (1 - c * s₀) - Real.log (1 - c) := by
    intro c hc
    let F : ℝ → ℝ := fun s ↦ -Real.log (1 - c * s)
    have hd : ∀ s ∈ uIcc s₀ 1, HasDerivAt F (c / (1 - c * s)) s := by
      intro s hs
      rw [uIcc_of_le hs₀.2.le] at hs
      have hden_ne : 1 - c * s ≠ 0 := (one_sub_mul_pos hc hs.2).ne'
      have hlin : HasDerivAt (fun z ↦ 1 - c * z) (-c) s := by
        simpa using ((hasDerivAt_id s).const_mul c).const_sub 1
      refine (hlin.log hden_ne).neg.congr_deriv ?_
      field_simp [hden_ne]
    have hint : IntervalIntegrable (fun s ↦ c / (1 - c * s)) volume s₀ 1 :=
      (continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun _ hs ↦ (one_sub_mul_pos hc hs.2).ne').intervalIntegrable_of_Icc hs₀.2.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    dsimp [F]
    rw [mul_one]
    ring
  have hint₂ : IntervalIntegrable (fun s ↦ c₂ / (1 - c₂ * s)) volume s₀ 1 :=
    (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun _ hs ↦ (one_sub_mul_pos hc₂ hs.2).ne').intervalIntegrable_of_Icc hs₀.2.le
  have hint₁ : IntervalIntegrable (fun s ↦ c₁ / (1 - c₁ * s)) volume s₀ 1 :=
    (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun _ hs ↦ (one_sub_mul_pos hc₁ hs.2).ne').intervalIntegrable_of_Icc hs₀.2.le
  change ∫ s in s₀..(1 : ℝ), (c₂ / (1 - c₂ * s) - c₁ / (1 - c₁ * s)) = _
  rw [intervalIntegral.integral_sub hint₂ hint₁, h_one hc₂, h_one hc₁,
    Real.log_div (sub_pos.mpr hc₁.2).ne' (sub_pos.mpr hc₂.2).ne',
    Real.log_div (one_sub_mul_pos hc₂ hs₀.2.le).ne' (one_sub_mul_pos hc₁ hs₀.2.le).ne']
  ring

private lemma integral_abs_ratioKernel_eq {c₁ c₂ s₀ : ℝ} (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1)
    (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∫ s in s₀..(1 : ℝ), |ratioKernel c₁ c₂ s| = |∫ s in s₀..(1 : ℝ), ratioKernel c₁ c₂ s| := by
  have hcont : ContinuousOn (ratioKernel c₁ c₂) (Icc s₀ 1) :=
    (continuousOn_ratioKernel hc₁ hc₂).mono (Icc_subset_Icc_left hs₀.1.le)
  have hint : IntervalIntegrable (ratioKernel c₁ c₂) volume s₀ 1 :=
    hcont.intervalIntegrable_of_Icc hs₀.2.le
  rcases le_total c₁ c₂ with hle | hge
  · have hnn : ∀ s ∈ Icc s₀ 1, 0 ≤ ratioKernel c₁ c₂ s := fun s hs ↦ by
      rw [ratioKernel_eq_div hc₁ hc₂ hs.2]
      exact div_nonneg (sub_nonneg.mpr hle)
        (mul_pos (one_sub_mul_pos hc₂ hs.2) (one_sub_mul_pos hc₁ hs.2)).le
    have hcongr : ∫ s in s₀..(1 : ℝ), |ratioKernel c₁ c₂ s| =
        ∫ s in s₀..(1 : ℝ), ratioKernel c₁ c₂ s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hs₀.2.le] at hs
      exact abs_of_nonneg (hnn s hs)
    have hint_nn : 0 ≤ ∫ s in s₀..(1 : ℝ), ratioKernel c₁ c₂ s :=
      intervalIntegral.integral_nonneg hs₀.2.le hnn
    rw [hcongr, abs_of_nonneg hint_nn]
  · have hnp : ∀ s ∈ Icc s₀ 1, ratioKernel c₁ c₂ s ≤ 0 := fun s hs ↦ by
      rw [ratioKernel_eq_div hc₁ hc₂ hs.2]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge)
        (mul_pos (one_sub_mul_pos hc₂ hs.2) (one_sub_mul_pos hc₁ hs.2)).le
    have hcongr : ∫ s in s₀..(1 : ℝ), |ratioKernel c₁ c₂ s| =
        ∫ s in s₀..(1 : ℝ), -ratioKernel c₁ c₂ s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hs₀.2.le] at hs
      exact abs_of_nonpos (hnp s hs)
    have hint_np : ∫ s in s₀..(1 : ℝ), ratioKernel c₁ c₂ s ≤ 0 := by
      have h : 0 ≤ ∫ s in s₀..(1 : ℝ), -ratioKernel c₁ c₂ s :=
        intervalIntegral.integral_nonneg hs₀.2.le fun s hs ↦ neg_nonneg.mpr (hnp s hs)
      rw [intervalIntegral.integral_neg] at h
      linarith
    rw [hcongr, intervalIntegral.integral_neg, abs_of_nonpos hint_np]

private lemma twoRateMatchingShift_split (F₁ F₂ : RegularValueDist) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Ioo (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioo (0 : ℝ) 1) :
    twoRateMatchingShift F₁.quantileFn F₂.quantileFn c₁ c₂ =
      c₁ * perturbedMatchingShift F₁.quantileFn F₂.quantileFn c₁ +
        ∫ s in (1 / 2 : ℝ)..1, ratioKernel c₁ c₂ s * (1 / F₂.quantileFn s) := by
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  have h12 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hint₂ := intervalIntegrable_twoRateMatchingIntegrand F₂ hc₂ h12 h1
  have hint₁ := intervalIntegrable_twoRateMatchingIntegrand F₂ hc₁ h12 h1
  have hdiff : twoRateMatchingIndex Q₂ c₂ 1 - twoRateMatchingIndex Q₂ c₁ 1 =
      ∫ s in (1 / 2 : ℝ)..1, ratioKernel c₁ c₂ s * (1 / Q₂ s) := by
    rw [twoRateMatchingIndex_eq_integral, twoRateMatchingIndex_eq_integral,
      ← intervalIntegral.integral_sub hint₂ hint₁]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    unfold twoRateMatchingIntegrand ratioKernel
    dsimp only [Q₂]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hsplit : twoRateMatchingShift Q₁ Q₂ c₁ c₂ =
      c₁ * perturbedMatchingShift Q₁ Q₂ c₁ +
        (twoRateMatchingIndex Q₂ c₂ 1 - twoRateMatchingIndex Q₂ c₁ 1) := by
    unfold twoRateMatchingShift twoRateMatchingIndex perturbedMatchingShift
    ring
  rw [hsplit, hdiff]

private lemma tendsto_twoRateMatchingShift_ratio (F₁ F₂ : RegularValueDist) {κ r : ℝ}
    (hθ : F₁.θMax = F₂.θMax)
    (hκ : Tendsto (perturbedMatchingShift F₁.quantileFn F₂.quantileFn) (𝓝[<] (1 : ℝ)) (𝓝 κ))
    (hr : 0 < r) :
    let a := if F₁.θMax = ⊤ then 0 else Real.log r / F₁.θMax.toReal
    Tendsto (fun p : ℝ × ℝ ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn p.1 p.2)
      (ratioWildTypeFilter r) (𝓝 (κ + a)) := by
  intro a
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let l := ratioWildTypeFilter r
  have hl_le : l ≤ twoRateWildTypeFilter := inf_le_left
  have hf1_lt : Tendsto (fun p : ℝ × ℝ ↦ p.1) l (𝓝[<] (1 : ℝ)) :=
    tendsto_fst.mono_left hl_le
  have hf2_lt : Tendsto (fun p : ℝ × ℝ ↦ p.2) l (𝓝[<] (1 : ℝ)) :=
    tendsto_snd.mono_left hl_le
  have hf1_1 : Tendsto (fun p : ℝ × ℝ ↦ p.1) l (𝓝 1) :=
    hf1_lt.mono_right nhdsWithin_le_nhds
  have hf2_1 : Tendsto (fun p : ℝ × ℝ ↦ p.2) l (𝓝 1) :=
    hf2_lt.mono_right nhdsWithin_le_nhds
  have hratio : Tendsto (fun p : ℝ × ℝ ↦ (1 - p.1) / (1 - p.2)) l (𝓝 r) :=
    tendsto_comap.mono_left inf_le_right
  have hev_mem : ∀ᶠ p in l, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
    Filter.Eventually.and (hf1_lt (Ioo_mem_nhdsLT zero_lt_one))
      (hf2_lt (Ioo_mem_nhdsLT zero_lt_one))
  let a_inv := if F₂.θMax = ⊤ then 0 else 1 / F₂.θMax.toReal
  have ha_eq : a = a_inv * Real.log r := by
    dsimp [a, a_inv]
    rw [hθ]
    split_ifs
    · ring
    · ring
  have hterm1 : Tendsto (fun p : ℝ × ℝ ↦ p.1 * perturbedMatchingShift Q₁ Q₂ p.1) l (𝓝 κ) := by
    simpa using hf1_1.mul (hκ.comp hf1_lt)
  have hterm2 : Tendsto
      (fun p : ℝ × ℝ ↦ ∫ s in (1 / 2 : ℝ)..1, ratioKernel p.1 p.2 s * (1 / Q₂ s))
      l (𝓝 (a_inv * Real.log r)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / (3 * (|Real.log r| + 1))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    have hq_inv := tendsto_one_div_quantileFn_nhdsLT F₂
    have hev_s : ∀ᶠ s in 𝓝[<] (1 : ℝ), |1 / Q₂ s - a_inv| < η := by
      filter_upwards [hq_inv (Metric.ball_mem_nhds a_inv hη_pos)] with s hs
      simpa [Real.dist_eq] using hs
    have hev_Ioo : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (1 / 2 : ℝ) 1 ∧ |1 / Q₂ s - a_inv| < η :=
      Filter.Eventually.and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)) hev_s
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev_Ioo
    let s₁ := max (3 / 4 : ℝ) (1 - δ / 2)
    have hs₁_gt_half : (1 / 2 : ℝ) < s₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hs₁_lt1 : s₁ < 1 := max_lt (by norm_num) (by linarith)
    have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hs₁_gt_half, hs₁_lt1⟩
    have htail_small : ∀ s ∈ Ioo s₁ 1, |1 / Q₂ s - a_inv| < η := by
      intro s hs
      have hdist : dist s 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
        have : 1 - δ / 2 ≤ s₁ := le_max_right _ _
        linarith [hs.1]
      exact (hδ ⟨Metric.mem_ball.mpr hdist, hs.2⟩).2
    have hlog_lim : Tendsto (fun p : ℝ × ℝ ↦
        Real.log ((1 - p.1) / (1 - p.2)) + Real.log ((1 - p.2 * s₁) / (1 - p.1 * s₁)))
        l (𝓝 (Real.log r)) := by
      have hL1 : Tendsto (fun p : ℝ × ℝ ↦ Real.log ((1 - p.1) / (1 - p.2))) l (𝓝 (Real.log r)) :=
        (Real.continuousAt_log hr.ne').tendsto.comp hratio
      have h1s₁_ne : 1 - 1 * s₁ ≠ 0 := by rw [one_mul]; exact (sub_pos.mpr hs₁_lt1).ne'
      have hquot : Tendsto (fun p : ℝ × ℝ ↦ (1 - p.2 * s₁) / (1 - p.1 * s₁)) l (𝓝 1) := by
        have hnum : Tendsto (fun p : ℝ × ℝ ↦ 1 - p.2 * s₁) l (𝓝 (1 - 1 * s₁)) :=
          tendsto_const_nhds.sub (hf2_1.mul tendsto_const_nhds)
        have hden : Tendsto (fun p : ℝ × ℝ ↦ 1 - p.1 * s₁) l (𝓝 (1 - 1 * s₁)) :=
          tendsto_const_nhds.sub (hf1_1.mul tendsto_const_nhds)
        have h1s₁_ne' : 1 - s₁ ≠ 0 := (sub_pos.mpr hs₁_lt1).ne'
        simpa [Pi.div_def, div_self h1s₁_ne'] using hnum.div hden h1s₁_ne
      have hL2 : Tendsto (fun p : ℝ × ℝ ↦ Real.log ((1 - p.2 * s₁) / (1 - p.1 * s₁))) l (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
      simpa using hL1.add hL2
    have hK_int_lim : Tendsto (fun p : ℝ × ℝ ↦ ∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s)
        l (𝓝 (Real.log r)) := by
      refine hlog_lim.congr' ?_
      filter_upwards [hev_mem] with p hp
      exact (integral_ratioKernel_eq hp.1 hp.2 hs₁_Ioo).symm
    have hpiece3_ev : ∀ᶠ p in l,
        |a_inv * ((∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s) - Real.log r)| < ε / 3 := by
      have hlim3 : Tendsto (fun p : ℝ × ℝ ↦
          a_inv * ((∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s) - Real.log r)) l (𝓝 0) := by
        simpa using (hK_int_lim.sub_const (Real.log r)).const_mul a_inv
      filter_upwards [hlim3 (Metric.ball_mem_nhds 0 (show 0 < ε / 3 by linarith))] with p hp
      simpa [Real.dist_eq] using hp
    have hK_abs_ev : ∀ᶠ p in l,
        |∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s| < |Real.log r| + 1 := by
      have hlim_abs := continuous_abs.continuousAt.tendsto.comp hK_int_lim
      filter_upwards [hlim_abs (Iio_mem_nhds (lt_add_one |Real.log r|))] with p hp
      exact hp
    have hq12_pos : 0 < Q₂ (1 / 2) := quantileFn_pos F₂ ⟨by norm_num, by norm_num⟩
    have hC1_lim : Tendsto (fun p : ℝ × ℝ ↦
        (s₁ - 1 / 2) * (|p.2 - p.1| / ((1 - s₁) ^ 2 * Q₂ (1 / 2)))) l (𝓝 0) := by
      have hdiff0 : Tendsto (fun p : ℝ × ℝ ↦ |p.2 - p.1|) l (𝓝 0) := by
        simpa [Function.comp_def] using
          continuous_abs.continuousAt.tendsto.comp (hf2_1.sub hf1_1)
      simpa using (hdiff0.div_const ((1 - s₁) ^ 2 * Q₂ (1 / 2))).const_mul (s₁ - 1 / 2)
    have hpiece1_ev : ∀ᶠ p in l,
        (s₁ - 1 / 2) * (|p.2 - p.1| / ((1 - s₁) ^ 2 * Q₂ (1 / 2))) < ε / 3 := by
      filter_upwards [hC1_lim (Iio_mem_nhds (show 0 < ε / 3 by linarith))] with p hp
      exact hp
    filter_upwards [hev_mem, hpiece1_ev, hK_abs_ev, hpiece3_ev] with p hp hp1 hKabs hp3
    have h12_Ioc : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hs₁_Ioc : s₁ ∈ Ioc (0 : ℝ) 1 := ⟨hs₁_Ioo.1, hs₁_Ioo.2.le⟩
    have h1_Ioc : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hker_int : ∀ a' b', a' ∈ Ioc (0 : ℝ) 1 → b' ∈ Ioc (0 : ℝ) 1 →
        IntervalIntegrable (fun s ↦ ratioKernel p.1 p.2 s * (1 / Q₂ s)) volume a' b' := by
      intro a' b' ha' hb'
      have hi₂ := intervalIntegrable_twoRateMatchingIntegrand F₂ hp.2 ha' hb'
      have hi₁ := intervalIntegrable_twoRateMatchingIntegrand F₂ hp.1 ha' hb'
      exact (hi₂.sub hi₁).congr fun s _ ↦ by
        unfold twoRateMatchingIntegrand ratioKernel
        dsimp only [Q₂]
        simp only [div_eq_mul_inv, mul_inv]
        ring
    have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
      (hker_int (1 / 2) s₁ h12_Ioc hs₁_Ioc) (hker_int s₁ 1 hs₁_Ioc h1_Ioc)
    have hK_iv : IntervalIntegrable (ratioKernel p.1 p.2) volume s₁ 1 :=
      ((continuousOn_ratioKernel hp.1 hp.2).mono
        (Icc_subset_Icc_left hs₁_Ioo.1.le)).intervalIntegrable_of_Icc hs₁_lt1.le
    have hsub_int : ∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv) =
        (∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s * (1 / Q₂ s)) -
          a_inv * ∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s := by
      have hcongr : (fun s ↦ ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv)) =
          fun s ↦ ratioKernel p.1 p.2 s * (1 / Q₂ s) - a_inv * ratioKernel p.1 p.2 s := by
        ext s; ring
      rw [hcongr, intervalIntegral.integral_sub (hker_int s₁ 1 hs₁_Ioc h1_Ioc)
        (hK_iv.const_mul a_inv), intervalIntegral.integral_const_mul]
    have hdecomp :
        (∫ s in (1 / 2 : ℝ)..1, ratioKernel p.1 p.2 s * (1 / Q₂ s)) - a_inv * Real.log r =
          (∫ s in (1 / 2 : ℝ)..s₁, ratioKernel p.1 p.2 s * (1 / Q₂ s)) +
            (∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv)) +
            a_inv * ((∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s) - Real.log r) := by
      rw [← hsplit_int, hsub_int]; ring
    have hbound1 : |∫ s in (1 / 2 : ℝ)..s₁, ratioKernel p.1 p.2 s * (1 / Q₂ s)| ≤
        (s₁ - 1 / 2) * (|p.2 - p.1| / ((1 - s₁) ^ 2 * Q₂ (1 / 2))) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (1 / 2 : ℝ)) (b := s₁)
        (f := fun s ↦ ratioKernel p.1 p.2 s * (1 / Q₂ s))
        (C := |p.2 - p.1| / ((1 - s₁) ^ 2 * Q₂ (1 / 2))) fun s hs ↦ by
          rw [uIoc_of_le hs₁_gt_half.le] at hs
          have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hs.1, hs.2.trans_lt hs₁_lt1⟩
          have hq_ge : Q₂ (1 / 2) ≤ Q₂ s :=
            F₂.strictMonoOn_quantileFn.monotoneOn ⟨by norm_num, by norm_num⟩
              ⟨hs_Ioo.1.le, hs_Ioo.2⟩ hs.1.le
          have h1s₁_pos : 0 < 1 - s₁ := sub_pos.mpr hs₁_lt1
          have h1p1_ge : 1 - s₁ ≤ 1 - p.1 * s := by nlinarith [hp.1.1, hp.1.2, hs.1, hs.2]
          have h1p2_ge : 1 - s₁ ≤ 1 - p.2 * s := by nlinarith [hp.2.1, hp.2.2, hs.1, hs.2]
          have hden_ge : (1 - s₁) ^ 2 * Q₂ (1 / 2) ≤ (1 - p.2 * s) * (1 - p.1 * s) * Q₂ s := by
            rw [sq]
            exact mul_le_mul (mul_le_mul h1p2_ge h1p1_ge h1s₁_pos.le (h1s₁_pos.le.trans h1p2_ge))
              hq_ge hq12_pos.le (mul_nonneg (h1s₁_pos.le.trans h1p2_ge) (h1s₁_pos.le.trans h1p1_ge))
          have hden_pos : 0 < (1 - p.2 * s) * (1 - p.1 * s) * Q₂ s :=
            mul_pos (mul_pos (one_sub_mul_pos hp.2 hs_Ioo.2.le) (one_sub_mul_pos hp.1 hs_Ioo.2.le))
              (quantileFn_pos F₂ hs_Ioo)
          rw [ratioKernel_eq_div hp.1 hp.2 hs_Ioo.2.le, Real.norm_eq_abs, abs_mul,
            abs_div, abs_of_pos (mul_pos (one_sub_mul_pos hp.2 hs_Ioo.2.le)
              (one_sub_mul_pos hp.1 hs_Ioo.2.le)),
            abs_of_pos (one_div_pos.mpr (quantileFn_pos F₂ hs_Ioo))]
          rw [div_mul_div_comm, mul_one]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (sq_pos_of_pos h1s₁_pos) hq12_pos)
            hden_ge
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs₁_gt_half)] at hnorm
      linarith
    have hbound2 : |∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv)| ≤
        η * |∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s| := by
      have hint_sub : IntegrableOn (fun s ↦ ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv))
          (Ioo s₁ 1) volume := by
        have h1' := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs₁_lt1.le).mp
          ((hker_int s₁ 1 hs₁_Ioc h1_Ioc).sub (hK_iv.const_mul a_inv))
        exact h1'.congr_fun (fun s _ ↦ by ring) measurableSet_Ioo
      have hint_absK : IntegrableOn (fun s ↦ η * |ratioKernel p.1 p.2 s|) (Ioo s₁ 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hs₁_lt1.le).mp
          (hK_iv.norm.const_mul η)
      rw [intervalIntegral.integral_of_le hs₁_lt1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_abs_ratioKernel_eq hp.1 hp.2 hs₁_Ioo,
        intervalIntegral.integral_of_le hs₁_lt1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      calc |∫ s in Ioo s₁ 1, ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv)|
          ≤ ∫ s in Ioo s₁ 1, |ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (f := fun s ↦ ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv))
        _ ≤ ∫ s in Ioo s₁ 1, η * |ratioKernel p.1 p.2 s| := by
            refine setIntegral_mono_on hint_sub.abs hint_absK measurableSet_Ioo fun s hs ↦ ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (htail_small s hs).le (abs_nonneg _)
    have hpiece2_lt : |∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv)| < ε / 3 := by
      have h1' : η * |∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s| < η * (|Real.log r| + 1) :=
        mul_lt_mul_of_pos_left hKabs hη_pos
      have h2' : η * (|Real.log r| + 1) = ε / 3 := by
        dsimp [η]
        have hpos : |Real.log r| + 1 ≠ 0 := by positivity
        field_simp [hpos]
      linarith
    rw [Real.dist_eq, hdecomp]
    have htri := abs_add_le
      ((∫ s in (1 / 2 : ℝ)..s₁, ratioKernel p.1 p.2 s * (1 / Q₂ s)) +
        ∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv))
      (a_inv * ((∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s) - Real.log r))
    have htri2 := abs_add_le
      (∫ s in (1 / 2 : ℝ)..s₁, ratioKernel p.1 p.2 s * (1 / Q₂ s))
      (∫ s in s₁..(1 : ℝ), ratioKernel p.1 p.2 s * (1 / Q₂ s - a_inv))
    linarith
  have hsum : Tendsto (fun p : ℝ × ℝ ↦
      p.1 * perturbedMatchingShift Q₁ Q₂ p.1 +
        ∫ s in (1 / 2 : ℝ)..1, ratioKernel p.1 p.2 s * (1 / Q₂ s)) l (𝓝 (κ + a)) := by
    rw [ha_eq]
    exact hterm1.add hterm2
  refine hsum.congr' ?_
  filter_upwards [hev_mem] with p hp
  exact (twoRateMatchingShift_split F₁ F₂ hp.1 hp.2).symm

/-- **Unequal wild-type probabilities** (`online.tex`, Online Appendix OA,
eqs. `\eqref{two-rate-matching}` & `\eqref{rate-shift}`): existence, uniqueness, sequential
convergence (finite and divergent shifts), and ratio-shift peace limit. -/
theorem lemmaTwoRateWildTypeLimits : lemmaTwoRateWildTypeLimitsSpec := by
  intro F₁ F₂ G Q₁ Q₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ hc₁ c₂ hc₂
    obtain ⟨h1, h2, h3, h4, _, _, h7, h8, h9, _, h11, h12, h13, _, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ :=
      twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G hc₁ hc₂
    exact ⟨twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂, twoRateExtendedStrategy₂ G F₁ F₂ c₁ c₂,
      twoRateLowestRank₁ Q₁ Q₂ c₁ c₂, twoRateLowestRank₂ Q₁ Q₂ c₁ c₂,
      twoRateExposure₁ Q₁ Q₂ c₁ c₂ 1, twoRateRankMatch Q₁ Q₂ c₁ c₂,
      twoRateRankMatch Q₂ Q₁ c₂ c₁,
      h1, h2, h3, h4, h7, h8, h9, h13,
      ⟨h11, h12, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
        h29, h30, h31⟩⟩
  · intro c₁_seq c₂_seq k hc_mem hc₁_lim hc₂_lim hC_lim
    have hk := isAdmissibleShift_of_tendsto_twoRateMatchingShift F₁ F₂ hc_mem hc₁_lim hc₂_lim hC_lim
    obtain ⟨hu₀_Ico, hv₀_Ico, hmul, _⟩ := admissibleShift_props F₁ F₂ hk
    have hbr₁ : ∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
        unperturbedInterimPayoff G F₂ θ₁ a (shiftedExtendedStrategy₂ G F₁ F₂ k) ≤
          unperturbedInterimPayoff G F₂ θ₁ (shiftedExtendedStrategy₁ G F₁ F₂ k θ₁)
            (shiftedExtendedStrategy₂ G F₁ F₂ k) :=
      fun _ hθ₁ a ↦ unperturbedInterimPayoff_shifted_bestResponse₁ G F₁ F₂ hk hθ₁ a
    have hbr₂ : ∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
        unperturbedInterimPayoff G F₁ θ₂ a (shiftedExtendedStrategy₁ G F₁ F₂ k) ≤
          unperturbedInterimPayoff G F₁ θ₂ (shiftedExtendedStrategy₂ G F₁ F₂ k θ₂)
            (shiftedExtendedStrategy₁ G F₁ F₂ k) := by
      intro θ₂ hθ₂ a
      have h := unperturbedInterimPayoff_shifted_bestResponse₁ G F₂ F₁ hk.symm hθ₂ a
      dsimp only at h
      have h_opG : shiftedExtendedStrategy₂ G F₂ F₁ (-k) =
          shiftedExtendedStrategy₁ G F₁ F₂ k := by
        unfold shiftedExtendedStrategy₂ shiftedExtendedStrategy₁
        congr 1; ext x
        simp [shiftedPhysicalStrategy₂, shiftedPhysicalStrategy₁]
      have h_selfG : shiftedExtendedStrategy₁ G F₂ F₁ (-k) =
          shiftedExtendedStrategy₂ G F₁ F₂ k := rfl
      rw [h_opG, h_selfG] at h
      exact h
    exact ⟨hk, hu₀_Ico, hv₀_Ico, hmul, hbr₁, hbr₂, fun σ₁ σ₂ heq ↦
      twoRate_sequential_convergence_to_shifted F₁ F₂ G hc_mem hc₁_lim hc₂_lim hC_lim hk heq⟩
  · intro c₁_seq c₂_seq hc_mem hc₁_lim hc₂_lim hC_div σ₁ σ₂ heq
    exact twoRate_sequential_convergence_divergent F₁ F₂ G hc_mem hc₁_lim hc₂_lim hC_div heq
  · intro κ hθ hκ r hr a
    have hshift_lim : Tendsto (fun p : ℝ × ℝ ↦ twoRateMatchingShift Q₁ Q₂ p.1 p.2)
        (ratioWildTypeFilter r) (𝓝 (κ + a)) :=
      tendsto_twoRateMatchingShift_ratio F₁ F₂ hθ hκ hr
    obtain ⟨p₀, hp₀_mem, hp₀_1, hp₀_2, hp₀_ratio⟩ := canonical_ratio_seq hr
    have hadm : IsAdmissibleShift Q₁ Q₂ (κ + a) :=
      isAdmissibleShift_of_tendsto_twoRateMatchingShift F₁ F₂ hp₀_mem hp₀_1 hp₀_2
        (hshift_lim.comp hp₀_ratio)
    have hlim_peace : HasTwoRatePeaceLimit G F₁ F₂ r (shiftedPeaceProb G F₁ F₂ (κ + a)) := by
      refine ⟨hr, fun c₁ hc₁ c₂ hc₂ ↦
        ⟨_, _, (twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G hc₁ hc₂).1⟩, fun σ₁ σ₂ hσ ↦ ?_⟩
      have : (ratioWildTypeFilter r).IsCountablyGenerated :=
        ratioWildTypeFilter_isCountablyGenerated r
      rw [Filter.tendsto_iff_seq_tendsto]
      intro u hu
      have hev_mem : ∀ᶠ n in atTop, (u n).1 ∈ Ioo (0 : ℝ) 1 ∧ (u n).2 ∈ Ioo (0 : ℝ) 1 := by
        have hmem_filt : ∀ᶠ p : ℝ × ℝ in ratioWildTypeFilter r,
            p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
          Filter.Eventually.and
            ((tendsto_fst.mono_left inf_le_left) (Ioo_mem_nhdsLT zero_lt_one))
            ((tendsto_snd.mono_left inf_le_left) (Ioo_mem_nhdsLT zero_lt_one))
        exact hu hmem_filt
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_mem
      let u' : ℕ → ℝ × ℝ := fun n ↦ u (n + N)
      have hu'_tend : Tendsto u' atTop (ratioWildTypeFilter r) :=
        hu.comp (tendsto_add_atTop_nat N)
      have hu'_mem : ∀ n, (u' n).1 ∈ Ioo (0 : ℝ) 1 ∧ (u' n).2 ∈ Ioo (0 : ℝ) 1 :=
        fun n ↦ hN (n + N) (Nat.le_add_left N n)
      have hu'_1 : Tendsto (fun n ↦ (u' n).1) atTop (𝓝 1) :=
        ((tendsto_fst.mono_left inf_le_left).mono_right nhdsWithin_le_nhds).comp hu'_tend
      have hu'_2 : Tendsto (fun n ↦ (u' n).2) atTop (𝓝 1) :=
        ((tendsto_snd.mono_left inf_le_left).mono_right nhdsWithin_le_nhds).comp hu'_tend
      have hconv := (twoRate_sequential_convergence_to_shifted F₁ F₂ G hu'_mem hu'_1 hu'_2
        (hshift_lim.comp hu'_tend) hadm hσ).2.2.2.2.2
      exact (tendsto_add_atTop_iff_nat N).mp hconv
    exact ⟨hshift_lim, hadm, hlim_peace⟩

/-- Uniqueness of the limiting peace probability $q^{(r)}_G[F_1, F_2]$ at wild-type ratio
$r > 0$. -/
theorem hasTwoRatePeaceLimit_unique {G : EscalationTech} {F₁ F₂ : RegularValueDist} {r q₁ q₂ : ℝ}
    (h₁ : HasTwoRatePeaceLimit G F₁ F₂ r q₁) (h₂ : HasTwoRatePeaceLimit G F₁ F₂ r q₂) :
    q₁ = q₂ := by
  have : (ratioWildTypeFilter r).NeBot := ratioWildTypeFilter_neBot h₁.1
  have hcan : ∀ c₁ ∈ Ioo (0 : ℝ) 1, ∀ c₂ ∈ Ioo (0 : ℝ) 1,
      IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂
        (twoRateExtendedStrategy₁ G F₁ F₂ c₁ c₂) (twoRateExtendedStrategy₂ G F₁ F₂ c₁ c₂) :=
    fun _ hc₁ _ hc₂ ↦ (twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G hc₁ hc₂).1
  exact tendsto_nhds_unique (h₁.2.2 _ _ hcan) (h₂.2.2 _ _ hcan)

/-- Under comparable upper tails (`HasComparableUpperTails F₁ F₂`), for every wild-type ratio
$r > 0$, $\kappa + a$ is admissible, `HasTwoRatePeaceLimit G F₁ F₂ r (shiftedPeaceProb G F₁ F₂
(κ + a))`, and at $r = 1$ this limit coincides with `asymPeaceProb G F₁ F₂`. -/
theorem hasTwoRatePeaceLimit_of_comparableUpperTails (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (htail : HasComparableUpperTails F₁ F₂) {r : ℝ} (hr : 0 < r) :
    let κ := matchingShift F₁.quantileFn F₂.quantileFn
    let a := if F₁.θMax = ⊤ then 0 else Real.log r / F₁.θMax.toReal
    IsAdmissibleShift F₁.quantileFn F₂.quantileFn (κ + a) ∧
      HasTwoRatePeaceLimit G F₁ F₂ r (shiftedPeaceProb G F₁ F₂ (κ + a)) ∧
      (r = 1 → shiftedPeaceProb G F₁ F₂ (κ + a) = asymPeaceProb G F₁ F₂) := by
  intro κ a
  have hconv : HasConvergentMatchingShift F₁.quantileFn F₂.quantileFn :=
    ((lemmaLimitMatching F₁ F₂).2.2.2.1 htail.1).mpr htail
  have hκ : Tendsto (perturbedMatchingShift F₁.quantileFn F₂.quantileFn) (𝓝[<] (1 : ℝ)) (𝓝 κ) :=
    ((lemmaLimitMatching F₁ F₂).2.2.2.2.1 hconv).1
  obtain ⟨_, hadm, hlim⟩ := (lemmaTwoRateWildTypeLimits F₁ F₂ G).2.2.2 κ htail.1 hκ r hr
  refine ⟨hadm, hlim, fun hr1 ↦ ?_⟩
  have ha0 : a = 0 := by
    dsimp [a]
    rw [hr1, Real.log_one, zero_div, ite_self]
  rw [ha0, add_zero]
  have hadm0 : IsAdmissibleShift F₁.quantileFn F₂.quantileFn κ := by
    change IsAdmissibleShift F₁.quantileFn F₂.quantileFn (κ + a) at hadm
    rwa [ha0, add_zero] at hadm
  exact (lemmaDisasterFormula F₁ F₂ κ hadm0 G G).2.2.2.1 hconv rfl

/-! ### 7. Upgraded Theorem 2 (`thmGlobalPeace_twoRate : thmGlobalPeaceSpec`) -/

private lemma isNontrivialComparison_of_ne_regular (F₀ F₁ : RegularValueDist)
    (hne : F₀.μ ≠ F₁.μ) : IsNontrivialComparison F₀.μ F₁.μ := by
  by_contra hnot
  unfold IsNontrivialComparison at hnot
  have hzero : volume {u ∈ Ioo (0 : ℝ) 1 | quantile F₀.μ u ≠ quantile F₁.μ u} = 0 :=
    le_antisymm (not_lt.mp hnot) zero_le
  have hae : quantile F₀.μ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] quantile F₁.μ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine ae_iff.mpr ?_
    convert hzero using 2
    ext u
    simp only [mem_ofPred_eq, Classical.not_imp, and_comm]
  have hμ_eq : F₀.μ = F₁.μ := by
    rw [← map_quantile_eq F₀.measure_compl_Ici_θMin,
      ← map_quantile_eq F₁.measure_compl_Ici_θMin]
    exact Measure.map_congr hae
  exact hne hμ_eq

private lemma exists_seq_of_mapClusterPt_twoRate {q₂ : ℝ × ℝ → ℝ} {q_star : ℝ}
    (hq : MapClusterPt q_star twoRateWildTypeFilter q₂) :
    ∃ p : ℕ → ℝ × ℝ,
      (∀ n, (p n).1 ∈ Ioo (0 : ℝ) 1 ∧ (p n).2 ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto (fun n ↦ (p n).1) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (p n).2) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ q₂ (p n)) atTop (𝓝 q_star) := by
  have hex : ∀ n : ℕ, ∃ p : ℝ × ℝ,
      q₂ p ∈ Metric.ball q_star (1 / ((n : ℝ) + 2)) ∧
      p.1 ∈ Ioo (1 - 1 / ((n : ℝ) + 2)) 1 ∧ p.2 ∈ Ioo (1 - 1 / ((n : ℝ) + 2)) 1 := by
    intro n
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (zero_lt_one.trans hden)
    have hfreq := mapClusterPt_iff_frequently.mp hq (Metric.ball q_star (1 / ((n : ℝ) + 2)))
      (Metric.ball_mem_nhds q_star hr_pos)
    have hev : ∀ᶠ p : ℝ × ℝ in twoRateWildTypeFilter,
        p.1 ∈ Ioo (1 - 1 / ((n : ℝ) + 2)) 1 ∧ p.2 ∈ Ioo (1 - 1 / ((n : ℝ) + 2)) 1 :=
      Filter.prod_mem_prod (Ioo_mem_nhdsLT (by linarith)) (Ioo_mem_nhdsLT (by linarith))
    obtain ⟨p, hp1, hp2⟩ := (hfreq.and_eventually hev).exists
    exact ⟨p, hp1, hp2.1, hp2.2⟩
  choose p hp using hex
  have hp_mem : ∀ n : ℕ, (p n).1 ∈ Ioo (0 : ℝ) 1 ∧ (p n).2 ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
    exact ⟨⟨by linarith [(hp n).2.1.1], (hp n).2.1.2⟩,
      ⟨by linarith [(hp n).2.2.1], (hp n).2.2.2⟩⟩
  have hr_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hp1_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_tend) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_lt_ε : 1 / ((n : ℝ) + 2) < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one hden)] at h
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hp n).2.1.2)]
    linarith [(hp n).2.1.1]
  have hp2_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_tend) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_lt_ε : 1 / ((n : ℝ) + 2) < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one hden)] at h
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hp n).2.2.2)]
    linarith [(hp n).2.2.1]
  have hq_lim : Tendsto (fun n ↦ q₂ (p n)) atTop (𝓝 q_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr_tend) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hden : 0 < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr_lt_ε : 1 / ((n : ℝ) + 2) < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one hden)] at h
    exact lt_trans (Metric.mem_ball.mp (hp n).1) hr_lt_ε
  exact ⟨p, hp_mem, hp1_lim, hp2_lim, hq_lim⟩

private lemma liminf_twoRate_cluster_and_ereal {q₂ : ℝ × ℝ → ℝ}
    (hq_bdd : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∈ Ioo (0 : ℝ) 1 → q₂ p ∈ Icc (0 : ℝ) 1) :
    MapClusterPt (Filter.liminf q₂ twoRateWildTypeFilter) twoRateWildTypeFilter q₂ ∧
      ((Filter.liminf q₂ twoRateWildTypeFilter : ℝ) : EReal) =
        Filter.liminf (fun p ↦ (q₂ p : EReal)) twoRateWildTypeFilter := by
  have : twoRateWildTypeFilter.NeBot := twoRateWildTypeFilter_neBot
  have hev_mem : ∀ᶠ p : ℝ × ℝ in twoRateWildTypeFilter,
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
    Filter.prod_mem_prod (Ioo_mem_nhdsLT zero_lt_one) (Ioo_mem_nhdsLT zero_lt_one)
  have h0 : ∀ᶠ p in twoRateWildTypeFilter, 0 ≤ q₂ p := by
    filter_upwards [hev_mem] with p hp using (hq_bdd p hp.1 hp.2).1
  have h1 : ∀ᶠ p in twoRateWildTypeFilter, q₂ p ≤ 1 := by
    filter_upwards [hev_mem] with p hp using (hq_bdd p hp.1 hp.2).2
  have hb_ge : IsBoundedUnder (· ≥ ·) twoRateWildTypeFilter q₂ := ⟨0, h0⟩
  have hb_le : IsBoundedUnder (· ≤ ·) twoRateWildTypeFilter q₂ := ⟨1, h1⟩
  have hc_ge : IsCoboundedUnder (· ≥ ·) twoRateWildTypeFilter q₂ := hb_le.isCobounded_flip
  exact ⟨MapClusterPt.liminf hc_ge hb_ge,
    EReal.coe_strictMono.monotone.map_liminf_of_continuousAt q₂
      continuous_coe_real_ereal.continuousAt hc_ge hb_ge⟩

private lemma mapClusterPt_twoRatePeaceProb_dichotomy
    (F₁ F₂ : RegularValueDist) (G : EscalationTech) {σ₁ σ₂ : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hσ : ∀ c₁ ∈ Ioo (0 : ℝ) 1, ∀ c₂ ∈ Ioo (0 : ℝ) 1,
      IsTwoRatePerturbedEquilibrium G F₁ F₂ c₁ c₂ (σ₁ c₁ c₂) (σ₂ c₁ c₂))
    {q_star : ℝ}
    (hq : MapClusterPt q_star twoRateWildTypeFilter
      (fun p : ℝ × ℝ ↦ twoRatePerturbedStrategyPeaceProb G F₁.μ F₂.μ p.1 p.2
        (σ₁ p.1 p.2) (σ₂ p.1 p.2))) :
    q_star = 1 ∨
      ∃ k : ℝ, IsAdmissibleShift F₁.quantileFn F₂.quantileFn k ∧
        q_star = shiftedPeaceProb G F₁ F₂ k := by
  obtain ⟨p, hp_mem, hp1_lim, hp2_lim, hq_lim⟩ := exists_seq_of_mapClusterPt_twoRate hq
  obtain ⟨L, φ, hφ_mono, hL_lim⟩ :=
    CompactSpace.tendsto_subseq
      (fun n ↦ (twoRateMatchingShift F₁.quantileFn F₂.quantileFn (p n).1 (p n).2 : EReal))
  let p' : ℕ → ℝ × ℝ := p ∘ φ
  have hp'_mem : ∀ n, (p' n).1 ∈ Ioo (0 : ℝ) 1 ∧ (p' n).2 ∈ Ioo (0 : ℝ) 1 :=
    fun n ↦ hp_mem (φ n)
  have hp'1_lim : Tendsto (fun n ↦ (p' n).1) atTop (𝓝 1) :=
    hp1_lim.comp hφ_mono.tendsto_atTop
  have hp'2_lim : Tendsto (fun n ↦ (p' n).2) atTop (𝓝 1) :=
    hp2_lim.comp hφ_mono.tendsto_atTop
  have hq'_lim : Tendsto
      (fun n ↦ twoRatePerturbedStrategyPeaceProb G F₁.μ F₂.μ (p' n).1 (p' n).2
        (σ₁ (p' n).1 (p' n).2) (σ₂ (p' n).1 (p' n).2))
      atTop (𝓝 q_star) :=
    hq_lim.comp hφ_mono.tendsto_atTop
  induction L using EReal.rec with
  | bot =>
    have hbot : Tendsto (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (p' n).1 (p' n).2)
        atTop atBot := EReal.tendsto_coe_nhds_bot_iff.mp hL_lim
    have h1 := twoRate_sequential_convergence_divergent F₁ F₂ G hp'_mem hp'1_lim hp'2_lim
      (Or.inr hbot) hσ
    exact Or.inl (tendsto_nhds_unique hq'_lim h1)
  | coe k =>
    have hfin : Tendsto (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (p' n).1 (p' n).2)
        atTop (𝓝 k) := EReal.tendsto_coe.mp hL_lim
    have hk :=
      isAdmissibleShift_of_tendsto_twoRateMatchingShift F₁ F₂ hp'_mem hp'1_lim hp'2_lim hfin
    have hqk := (twoRate_sequential_convergence_to_shifted F₁ F₂ G hp'_mem hp'1_lim hp'2_lim hfin
      hk hσ).2.2.2.2.2
    exact Or.inr ⟨k, hk, tendsto_nhds_unique hq'_lim hqk⟩
  | top =>
    have htop : Tendsto (fun n ↦ twoRateMatchingShift F₁.quantileFn F₂.quantileFn (p' n).1 (p' n).2)
        atTop atTop := EReal.tendsto_coe_nhds_top_iff.mp hL_lim
    have h1 := twoRate_sequential_convergence_divergent F₁ F₂ G hp'_mem hp'1_lim hp'2_lim
      (Or.inl htop) hσ
    exact Or.inl (tendsto_nhds_unique hq'_lim h1)

/-- **Theorem 2 (`thmGlobalPeaceSpec`)** (`\ref{thm:global-peace}`, Unequal improvements from a
common baseline; `main.tex`, Section 2.3): proves both the full unequal wild-type probability
(`twoRateWildTypeFilter`) and common wild-type probability (`𝓝[<] 1`) parts. -/
theorem thmGlobalPeace_twoRate : thmGlobalPeaceSpec := by
  intro F₀ F₁ F₂ G hshape hmps₁ hmps₂
  have hnt_imp : (F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) →
      IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ :=
    Or.imp (isNontrivialComparison_of_ne_regular F₀ F₁)
      (isNontrivialComparison_of_ne_regular F₀ F₂)
  refine ⟨⟨fun c₁ hc₁ c₂ hc₂ ↦
    ⟨_, _, (twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G hc₁ hc₂).1⟩,
    fun σ₁ σ₂ hσ ↦ ?_⟩, ?_⟩
  · let q₂ := fun p : ℝ × ℝ ↦
      twoRatePerturbedStrategyPeaceProb G F₁.μ F₂.μ p.1 p.2 (σ₁ p.1 p.2) (σ₂ p.1 p.2)
    obtain ⟨hcl, hereal⟩ := liminf_twoRate_cluster_and_ereal (q₂ := q₂) fun p h1 h2 ↦
      twoRatePerturbedStrategyPeaceProb_mem_Icc G F₁.μ F₂.μ h1 h2 _ _
    have hdich := mapClusterPt_twoRatePeaceProb_dichotomy F₁ F₂ G hσ hcl
    have hliminf_le : peaceProb G F₀ ≤ Filter.liminf q₂ twoRateWildTypeFilter := by
      rcases hdich with h1 | ⟨k, hadm, hqk⟩
      · rw [h1]; exact (peaceProb_lt_one G F₀).le
      · rw [hqk]
        exact (peaceProb_le_and_lt_shiftedPeaceProb G F₀ F₁ F₂ hshape hmps₁ hmps₂ hadm).1
    have hliminf_lt : (F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) →
        peaceProb G F₀ < Filter.liminf q₂ twoRateWildTypeFilter ∧
          (peaceProb G F₀ : EReal) <
            Filter.liminf (fun p ↦ (q₂ p : EReal)) twoRateWildTypeFilter := by
      intro hne
      have hnt := hnt_imp hne
      have hlt_r : peaceProb G F₀ < Filter.liminf q₂ twoRateWildTypeFilter := by
        rcases hdich with h1 | ⟨k, hadm, hqk⟩
        · rw [h1]; exact peaceProb_lt_one G F₀
        · rw [hqk]
          exact (peaceProb_le_and_lt_shiftedPeaceProb G F₀ F₁ F₂ hshape hmps₁ hmps₂ hadm).2 hnt
      exact ⟨hlt_r, hereal ▸ EReal.coe_lt_coe_iff.mpr hlt_r⟩
    exact ⟨hliminf_le, hereal ▸ EReal.coe_le_coe_iff.mpr hliminf_le, hliminf_lt⟩
  · obtain ⟨hex_c, hall_c⟩ :=
      thmGlobalPeace_core_of_limitMatching lemmaLimitMatching F₀ F₁ F₂ G hshape hmps₁ hmps₂
    refine ⟨hex_c, fun σ₁ σ₂ hσ ↦ ?_⟩
    obtain ⟨hle_r, hle_e, hlt_c, hsel⟩ := hall_c σ₁ σ₂ hσ
    exact ⟨hle_r, hle_e, fun hne ↦ hlt_c (hnt_imp hne), fun p₁ p₂ hp ↦
      let ⟨htend, hle_s, hlt_s⟩ := hsel p₁ p₂ hp
      ⟨htend, hle_s, fun hne ↦ hlt_s (hnt_imp hne)⟩⟩

/-- Proposition OE.2. The joint lower limit is either one or the probability of peace
at an admissible finite shift. Both cases give a strict bound. -/
theorem corAnyInfoBeatsNone_twoRate : corAnyInfoBeatsNoneSpec := by
  intro F₁ F₂ G
  refine ⟨fun c₁ hc₁ c₂ hc₂ ↦
    ⟨_, _, (twoRatePerturbedEquilibrium_canonical_props F₁ F₂ G hc₁ hc₂).1⟩,
    fun σ₁ σ₂ hσ ↦ ?_⟩
  let q₂ := fun p : ℝ × ℝ ↦
    twoRatePerturbedStrategyPeaceProb G F₁.μ F₂.μ p.1 p.2 (σ₁ p.1 p.2) (σ₂ p.1 p.2)
  obtain ⟨hcl, hereal⟩ := liminf_twoRate_cluster_and_ereal (q₂ := q₂) fun p h1 h2 ↦
    twoRatePerturbedStrategyPeaceProb_mem_Icc G F₁.μ F₂.μ h1 h2 _ _
  have hlt : 2 / (2 + 2 * F₁.mean * F₂.mean / (F₁.mean + F₂.mean)) <
      Filter.liminf q₂ twoRateWildTypeFilter := by
    rcases mapClusterPt_twoRatePeaceProb_dichotomy F₁ F₂ G hσ hcl with h1 | ⟨k, hadm, hqk⟩
    · rw [h1]
      have hpos : 0 < 2 * F₁.mean * F₂.mean / (F₁.mean + F₂.mean) :=
        div_pos (mul_pos (mul_pos zero_lt_two F₁.mean_pos) F₂.mean_pos)
          (add_pos F₁.mean_pos F₂.mean_pos)
      exact (div_lt_one (by linarith)).mpr (by linarith)
    · rw [hqk]
      exact MixedBenchmark.shifted_bound G F₁ F₂ hadm
  exact ⟨hlt, hereal ▸ EReal.coe_lt_coe_iff.mpr hlt⟩

end

end Escalation
