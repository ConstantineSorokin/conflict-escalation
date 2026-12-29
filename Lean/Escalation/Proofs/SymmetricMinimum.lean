/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.PaperInterface
import Escalation.Proofs.AsymLimitMatching
import Escalation.Proofs.AsymPeaceFormula
import Escalation.Proofs.GlobalPeace
import Escalation.Proofs.HarmonicBound
import Escalation.Proofs.SymmetricPeace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Symmetry and the Probability of Peace (Proposition 1)

Proves **Proposition 1 (`\ref{prop:symmetric-minimum}`, `propSymmetricMinimumSpec`)**
(`main.tex`, Section 2.3; `online.tex`, Online Appendix OB):
if both parties share the same regular posterior-value distribution $F$ with finite upper support
endpoint $\bar\theta < \infty$, then:
1. every finite shift $k \in \mathbb R$ is admissible (`isAdmissibleShift_self_of_θMax_lt_top`)
   and defines an unperturbed equilibrium $E_k$ on `F.interiorInterval`;
2. $q_G(E_0) = q_G[F]$ and $q_G(E_{-k}) = q_G(E_k)$ (`shiftedPeaceProb_symm_even`);
3. $q_G(E_k) > q_G[F]$ for all sufficiently small $k \ne 0$ (uniformly across escalation
   technologies $G$), and for every $k \ne 0$ when $F$ satisfies Assumption 2
   (`HasConvexBaselineExposure F`).
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ## 1. Admissibility, Evenness, Equilibrium Optimality, and `k = 0` -/

private theorem toReal_θMax_pos (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    0 < F.θMax.toReal :=
  ENNReal.toReal_pos F.θMax_pos.ne' hMax.ne

private theorem quantileFn_lt_toReal_θMax (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    F.quantileFn u < F.θMax.toReal := by
  have hmem := F.quantileFn_mem_halfOpenSupport hu
  have hnn : 0 ≤ F.quantileFn u := F.θMin_nonneg.trans hmem.1
  have hlt : ENNReal.ofReal (F.quantileFn u) < ENNReal.ofReal F.θMax.toReal := by
    rw [ENNReal.ofReal_toReal hMax.ne]
    exact hmem.2
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn).mp hlt

/-- When `F.θMax < ⊤`, the upper matching limit $\Lambda_Q(1^-)$ diverges to `⊤`. -/
theorem upperMatchingLimit_eq_top_of_θMax_lt_top (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    upperMatchingLimit F.quantileFn = ⊤ := by
  unfold upperMatchingLimit
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  suffices htop : ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (1 / (F.quantileFn s * (1 - s))) = ⊤ by
    rw [htop]; rfl
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  let r : ℝ := 1 - (1 / 2) * Real.exp (-B * ((M : ℝ) + 1))
  have hexp_pos : 0 < Real.exp (-B * ((M : ℝ) + 1)) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-B * ((M : ℝ) + 1)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [M.coe_nonneg])
  have hr_gt : (1 / 2 : ℝ) < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have h1r : 1 - r = (1 / 2) * Real.exp (-B * ((M : ℝ) + 1)) := by dsimp [r]; ring
  let f : ℝ → ℝ := fun s ↦ 1 / (B * (1 - s))
  have hf_cont : ContinuousOn f (Icc (1 / 2) r) := by
    refine continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun s hs ↦ (mul_pos hB (sub_pos.mpr (hs.2.trans_lt hr_lt))).ne'
  have hf_iv : IntervalIntegrable f volume (1 / 2) r := by
    rw [← uIcc_of_le hr_gt.le] at hf_cont
    exact hf_cont.intervalIntegrable
  have hderiv : ∀ s ∈ uIcc (1 / 2 : ℝ) r,
      HasDerivAt (fun t ↦ -(1 / B) * Real.log (1 - t)) (f s) s := by
    intro s hs
    rw [uIcc_of_le hr_gt.le] at hs
    have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans_lt hr_lt)
    have h1 : HasDerivAt (fun t ↦ 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
    have h2 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - s)) s := h1.log h1s.ne'
    refine (h2.const_mul (-(1 / B))).congr_deriv ?_
    dsimp [f]
    field_simp [hB.ne', h1s.ne']
  have hftc : ∫ s in (1 / 2 : ℝ)..r, f s = (M : ℝ) + 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_iv, h1r]
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_mul hhalf_pos.ne' hexp_pos.ne',
      Real.log_exp]
    field_simp [hB.ne']
    ring
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioo (1 / 2) r)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (one_div_pos.mpr (mul_pos hB (sub_pos.mpr (hs.2.trans hr_lt)))).le
  have hlint_f : ∫⁻ s in Ioo (1 / 2) r, ENNReal.ofReal (f s) = ENNReal.ofReal ((M : ℝ) + 1) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr_gt.le).mp hf_iv) hf_nn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_gt.le, hftc]
  have hle_M : (M : ℝ≥0∞) ≤ ENNReal.ofReal ((M : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine hle_M.trans (hlint_f.symm.trans_le ?_)
  calc ∫⁻ s in Ioo (1 / 2) r, ENNReal.ofReal (f s)
      ≤ ∫⁻ s in Ioo (1 / 2) r, ENNReal.ofReal (1 / (F.quantileFn s * (1 - s))) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
        have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans hr_lt⟩
        have hqs_pos : 0 < F.quantileFn s :=
          F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs_Ioo).1
        have hqs_le : F.quantileFn s ≤ B :=
          (quantileFn_lt_toReal_θMax F hMax ⟨hs_Ioo.1.le, hs_Ioo.2⟩).le
        have h1s : 0 < 1 - s := sub_pos.mpr hs_Ioo.2
        exact one_div_le_one_div_of_le (mul_pos hqs_pos h1s)
          (mul_le_mul_of_nonneg_right hqs_le h1s.le)
    _ ≤ ∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (1 / (F.quantileFn s * (1 - s))) :=
        lintegral_mono_set (Ioo_subset_Ioo_right hr_lt.le)

/-- When `F.θMax < ⊤`, every real shift `k` is admissible for the symmetric pair `(F, F)`. -/
theorem isAdmissibleShift_self_of_θMax_lt_top (F : RegularValueDist) (hMax : F.θMax < ⊤)
    (k : ℝ) :
    IsAdmissibleShift F.quantileFn F.quantileFn k :=
  Or.inl ⟨upperMatchingLimit_eq_top_of_θMax_lt_top F hMax,
    upperMatchingLimit_eq_top_of_θMax_lt_top F hMax⟩

/-- Symmetry of peace probability under sign reversal of the shift: `q_G(E_{-k}) = q_G(E_k)`. -/
theorem shiftedPeaceProb_symm_even (G : EscalationTech) (F : RegularValueDist) (k : ℝ) :
    shiftedPeaceProb G F F (-k) = shiftedPeaceProb G F F k := by
  unfold shiftedPeaceProb strategyPeaceProb
  have hσ₁ : shiftedExtendedStrategy₁ G F F (-k) = shiftedExtendedStrategy₂ G F F k := rfl
  have hσ₂ : shiftedExtendedStrategy₂ G F F (-k) = shiftedExtendedStrategy₁ G F F k := by
    unfold shiftedExtendedStrategy₂ shiftedExtendedStrategy₁
    congr 1; ext x
    simp [shiftedPhysicalStrategy₂]
  rw [hσ₁, hσ₂]
  let e : (ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
    MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e ((F.μ.prod F.μ).prod G.μ) ((F.μ.prod F.μ).prod G.μ) :=
    (Measure.measurePreserving_swap (μ := F.μ) (ν := F.μ)).prod (MeasurePreserving.id G.μ)
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {p | min (shiftedExtendedStrategy₁ G F F k p.1.1) (shiftedExtendedStrategy₂ G F F k p.1.2) ≤
      ENNReal.ofReal p.2}
  have hpre : e ⁻¹' S =
      {p | min (shiftedExtendedStrategy₂ G F F k p.1.1) (shiftedExtendedStrategy₁ G F F k p.1.2) ≤
        ENNReal.ofReal p.2} := by
    ext ⟨⟨x, y⟩, t⟩
    change min (shiftedExtendedStrategy₁ G F F k y) (shiftedExtendedStrategy₂ G F F k x) ≤
        ENNReal.ofReal t ↔
      min (shiftedExtendedStrategy₂ G F F k x) (shiftedExtendedStrategy₁ G F F k y) ≤
        ENNReal.ofReal t
    rw [min_comm]
  rw [measureReal_def, measureReal_def, ← hpre, hmp.measure_preimage_equiv S]

private theorem shiftedEquilibrium_self_optimality (F : RegularValueDist) (hMax : F.θMax < ⊤)
    (k : ℝ) (G : EscalationTech) :
    let σ₁ := shiftedExtendedStrategy₁ G F F k
    let σ₂ := shiftedExtendedStrategy₂ G F F k
    (∀ θ₁ ∈ F.interiorInterval, ∀ a : ℝ≥0∞,
      unperturbedInterimPayoff G F θ₁ a σ₂ ≤
        unperturbedInterimPayoff G F θ₁ (σ₁ θ₁) σ₂) ∧
    (∀ θ₂ ∈ F.interiorInterval, ∀ a : ℝ≥0∞,
      unperturbedInterimPayoff G F θ₂ a σ₁ ≤
        unperturbedInterimPayoff G F θ₂ (σ₂ θ₂) σ₁) := by
  intro σ₁ σ₂
  have hk := isAdmissibleShift_self_of_θMax_lt_top F hMax k
  refine ⟨fun θ₁ hθ₁ a ↦ unperturbedInterimPayoff_shifted_bestResponse₁ G F F hk hθ₁ a,
    fun θ₂ hθ₂ a ↦ ?_⟩
  have h := unperturbedInterimPayoff_shifted_bestResponse₁ G F F hk.symm hθ₂ a
  have hσ₁ : shiftedExtendedStrategy₁ G F F (-k) = σ₂ := rfl
  have hσ₂ : shiftedExtendedStrategy₂ G F F (-k) = σ₁ := by
    dsimp only [σ₁]
    unfold shiftedExtendedStrategy₂ shiftedExtendedStrategy₁
    congr 1; ext x
    simp [shiftedPhysicalStrategy₂]
  simpa only [hσ₁, hσ₂] using h

/-! ## 2. Global Strict Inequality under Assumption 2 (`HasConvexBaselineExposure`) -/

private theorem peaceProb_lt_shiftedPeaceProb_of_convexBaseline (F : RegularValueDist)
    (hMax : F.θMax < ⊤) (hshape : HasConvexBaselineExposure F) {k : ℝ} (hk : k ≠ 0)
    (G : EscalationTech) :
    peaceProb G F < shiftedPeaceProb G F F k := by
  let Q := F.quantileFn
  let hadm := isAdmissibleShift_self_of_θMax_lt_top F hMax k
  let u₀ := shiftedLowestRank₁ Q Q k
  let v₀ := shiftedLowestRank₂ Q Q k
  let v := shiftedRankMatch Q Q k
  let vc := clampedRankMatch u₀ v₀ v
  let b₁ := shiftedExposure₁ Q Q k
  let b₂ := shiftedExposure₂ Q Q k
  have hm : IsRankMatchedPair F F u₀ v₀ vc b₁ b₂ := admissibleShift_isRankMatchedPair F F hadm
  obtain ⟨ν, hν_meas, hν_nn, hν_int, hν_zero, hν_cum_le, hν_surj, hν_law, hν_tail_eq,
    hν_tail_int⟩ := exists_harmonicQuantile_of_rankMatched hm
  let Q₀ : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise Q (fun _ ↦ 0)
  have hQ₀_meas : Measurable Q₀ :=
    F.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico
  have hQ₀_eq : ∀ s ∈ Ico (0 : ℝ) 1, Q₀ s = Q s :=
    fun _ hs ↦ piecewise_eq_of_mem _ _ _ hs
  have hQ₀_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ Q₀ s := fun s hs ↦ by
    rw [hQ₀_eq s ⟨hs.1.le, hs.2⟩]
    exact F.θMin_nonneg.trans (F.quantileFn_mem_halfOpenSupport ⟨hs.1.le, hs.2⟩).1
  have hQ₀_int : IntegrableOn Q₀ (Ioo (0 : ℝ) 1) volume :=
    F.integrableOn_quantileFn.congr_fun (fun s hs ↦ (hQ₀_eq s ⟨hs.1.le, hs.2⟩).symm)
      measurableSet_Ioo
  have hdiff_iv : ∀ w ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s ↦ ν s - Q₀ s) volume 0 w := fun w hw ↦
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1).mpr
      ((hν_int.sub hQ₀_int).mono_set (Ioo_subset_Ioo_right hw.2)))
  have hcum_eq : ∀ w ∈ Icc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..w, (ν s - Q₀ s) = (∫ s in (0 : ℝ)..w, ν s) - truncatedMean F w := by
    intro w hw
    have hν_w : IntervalIntegrable ν volume 0 w :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1).mpr
        (hν_int.mono_set (Ioo_subset_Ioo_right hw.2))
    have hQ₀_w : IntervalIntegrable Q₀ volume 0 w :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1).mpr
        (hQ₀_int.mono_set (Ioo_subset_Ioo_right hw.2))
    rw [intervalIntegral.integral_sub hν_w hQ₀_w]
    congr 1
    rw [truncatedMean, intervalIntegral.integral_of_le hw.1, intervalIntegral.integral_of_le hw.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      hQ₀_eq s ⟨hs.1.le, hs.2.trans_le hw.2⟩
  let w₀ := geomRank u₀ v₀
  have hw₀_mem : w₀ ∈ Ico (0 : ℝ) 1 := by
    refine ⟨(geomRank_mem_Icc ⟨hm.u₀_mem.1, hm.u₀_mem.2.le⟩ ⟨hm.v₀_mem.1, hm.v₀_mem.2.le⟩).1, ?_⟩
    have hpos : 0 < Real.sqrt ((1 - u₀) * (1 - v₀)) :=
      Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hm.u₀_mem.2) (sub_pos.mpr hm.v₀_mem.2))
    dsimp [w₀, geomRank]; linarith
  have hcum_lt1 : ∀ w ∈ Ico (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, (ν s - Q₀ s) ≤ 0 := by
    intro w hw
    rw [hcum_eq w ⟨hw.1, hw.2.le⟩]
    rcases le_or_gt w w₀ with hle | hgt
    · rw [hν_zero w ⟨hw.1, hle⟩]
      linarith [truncatedMean_nonneg F ⟨hw.1, hw.2.le⟩]
    · obtain ⟨u, hu, hwu⟩ := hν_surj w ⟨hgt, hw.2⟩
      have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨hm.u₀_mem.1.trans hu.1.le, hu.2.le⟩
      have hvu_Ioo : vc u ∈ Ioo v₀ 1 := by
        rw [← hm.match_lowest, ← hm.match_one]
        exact ⟨hm.strictMonoOn_match ⟨le_rfl, hm.u₀_mem.2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1,
          hm.strictMonoOn_match ⟨hu.1.le, hu.2.le⟩ ⟨hm.u₀_mem.2.le, le_rfl⟩ hu.2⟩
      have hvu_Icc : vc u ∈ Icc (0 : ℝ) 1 := ⟨hm.v₀_mem.1.trans hvu_Ioo.1.le, hvu_Ioo.2.le⟩
      have h1 := hν_cum_le u ⟨hu.1.le, hu.2⟩
      have h2 := sqrt_truncatedMean_mul_le F hshape hu_Icc hvu_Icc
      rw [hwu] at h1 h2
      linarith
  have hcum : ∀ w ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, (ν s - Q₀ s) ≤ 0 := by
    intro w hw
    rcases hw.2.eq_or_lt with rfl | hlt
    · have hcont : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..y, (ν s - Q₀ s)) (Icc (0 : ℝ) 1) := by
        have h := intervalIntegral.continuousOn_primitive_interval'
          (hdiff_iv 1 ⟨zero_le_one, le_rfl⟩) left_mem_uIcc
        rwa [uIcc_of_le zero_le_one] at h
      have hsub : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self
      have htend' : Tendsto (fun y ↦ ∫ s in (0 : ℝ)..y, (ν s - Q₀ s)) (𝓝[Ioo (0 : ℝ) 1] 1)
          (𝓝 (∫ s in (0 : ℝ)..1, (ν s - Q₀ s))) :=
        (hcont 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 hsub)
      have hne : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
        infer_instance
      refine le_of_tendsto htend' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hcum_lt1 y ⟨hy.1.le, hy.2⟩
    · exact hcum_lt1 w ⟨hw.1, hlt⟩
  -- Strict cumulative separation at some w ∈ (0, 1)
  have hstrict : ∃ w ∈ Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, (ν s - Q₀ s) < 0 := by
    rcases hw₀_mem.1.eq_or_lt with hw₀_zero | hw₀_pos
    · -- Case w₀ = 0: u₀ = 0 and v₀ = 0
      have hsqrt1 : Real.sqrt ((1 - u₀) * (1 - v₀)) = 1 := by
        dsimp [w₀, geomRank] at hw₀_zero; linarith
      have hprod1 : (1 - u₀) * (1 - v₀) = 1 := by
        have h := congrArg (· ^ 2) hsqrt1
        rw [Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hm.u₀_mem.2.le)
          (sub_nonneg.mpr hm.v₀_mem.2.le))] at h
        linarith
      have hu₀_eq : u₀ = 0 := by nlinarith [hm.u₀_mem.1, hm.u₀_mem.2, hm.v₀_mem.1, hm.v₀_mem.2]
      have hv₀_eq : v₀ = 0 := by nlinarith [hm.u₀_mem.1, hm.u₀_mem.2, hm.v₀_mem.1, hm.v₀_mem.2]
      let f : ℝ → ℝ := fun s ↦ (1 - s) * Q s
      have hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1) :=
        (continuousOn_const.sub continuousOn_id).mul
          (F.continuousOn_quantileFn.mono Ioo_subset_Ico_self)
      have hf_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < f s := fun s hs ↦
        mul_pos (sub_pos.mpr hs.2)
          (F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs).1)
      have hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) volume := by
        refine (F.integrableOn_quantileFn).mono' (hf_cont.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_of_nonneg (hf_pos s hs).le]
        exact mul_le_of_le_one_left
          (F.θMin_nonneg.trans (F.quantileFn_mem_interiorInterval hs).1.le) (by linarith [hs.1])
      have hvc_Ioo : ∀ u ∈ Ioo (0 : ℝ) 1, vc u ∈ Ioo (0 : ℝ) 1 := fun u hu ↦ by
        rw [← hv₀_eq, ← hm.match_lowest, ← hm.match_one]
        have hu' : u ∈ Icc u₀ 1 := ⟨hu₀_eq.symm ▸ hu.1.le, hu.2.le⟩
        exact ⟨hm.strictMonoOn_match ⟨le_rfl, hm.u₀_mem.2.le⟩ hu' (hu₀_eq.symm ▸ hu.1),
          hm.strictMonoOn_match hu' ⟨hm.u₀_mem.2.le, le_rfl⟩ hu.2⟩
      have hvc_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt vc (f (vc u) / f u) u := fun u hu ↦ by
        have h := hm.hasDerivAt_match u (hu₀_eq.symm ▸ hu)
        exact h.congr_deriv (by dsimp [f, Q]; ring)
      have hvc_img : vc '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
        ext w
        refine ⟨?_, fun hw ↦ ?_⟩
        · rintro ⟨u, hu, rfl⟩; exact hvc_Ioo u hu
        · have hivt := intermediate_value_Ioo zero_le_one
            (hu₀_eq ▸ hm.continuousOn_match)
            (by rw [← hu₀_eq, hm.match_lowest, hv₀_eq, hm.match_one]; exact hw)
          exact hivt
      have hchg_int :
          IntegrableOn (fun u ↦ (f (vc u) / f u) * f (vc u)) (Ioo (0 : ℝ) 1) volume := by
        have hiff := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
          (fun u hu ↦ (hvc_deriv u hu).hasDerivWithinAt)
          ((hu₀_eq ▸ hm.strictMonoOn_match.monotoneOn).mono Ioo_subset_Icc_self) f
        rw [hvc_img] at hiff
        simpa [smul_eq_mul] using hiff.mp hf_int
      have hchg_eq : ∫ u in Ioo (0 : ℝ) 1, (f (vc u) / f u) * f (vc u) =
          ∫ w in Ioo (0 : ℝ) 1, f w := by
        have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
          (fun u hu ↦ (hvc_deriv u hu).hasDerivWithinAt)
          ((hu₀_eq ▸ hm.strictMonoOn_match.monotoneOn).mono Ioo_subset_Icc_self) f
        rw [hvc_img] at h
        simpa [smul_eq_mul] using h.symm
      -- Show ∃ u* ∈ (0, 1) with f (vc u*) ≠ f u*
      have hex_ne : ∃ u ∈ Ioo (0 : ℝ) 1, f (vc u) ≠ f u := by
        by_contra hall
        push Not at hall
        have hderiv0 : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ vc t - t) 0 u := fun u hu ↦ by
          have hd := (hvc_deriv u hu).sub (hasDerivAt_id u)
          have h1 : f (vc u) / f u = 1 := by rw [hall u hu, div_self (hf_pos u hu).ne']
          rw [h1, sub_self] at hd
          exact hd
        have hcont0 : ContinuousOn (fun t ↦ vc t - t) (Icc (0 : ℝ) 1) :=
          (hu₀_eq ▸ hm.continuousOn_match).sub continuousOn_id
        have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        have h0_eq : vc (1 / 2) - 1 / 2 = vc 0 - 0 := by
          have hm1 : MonotoneOn (fun t ↦ vc t - t) (Icc (0 : ℝ) 1) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont0
              (fun u hu ↦ (hderiv0 u (by rwa [interior_Icc] at hu)).differentiableAt
                |>.differentiableWithinAt)
              (fun u hu ↦ by rw [(hderiv0 u (by rwa [interior_Icc] at hu)).deriv])
          have hm2 : AntitoneOn (fun t ↦ vc t - t) (Icc (0 : ℝ) 1) :=
            antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont0
              (fun u hu ↦ (hderiv0 u (by rwa [interior_Icc] at hu)).differentiableAt
                |>.differentiableWithinAt)
              (fun u hu ↦ by rw [(hderiv0 u (by rwa [interior_Icc] at hu)).deriv])
          exact le_antisymm
            (hm2 ⟨le_rfl, zero_le_one⟩ ⟨hhalf.1.le, hhalf.2.le⟩ hhalf.1.le)
            (hm1 ⟨le_rfl, zero_le_one⟩ ⟨hhalf.1.le, hhalf.2.le⟩ hhalf.1.le)
        have hvc0 : vc 0 = 0 :=
          calc vc 0 = vc u₀ := by rw [hu₀_eq]
            _ = v₀ := hm.match_lowest
            _ = 0 := hv₀_eq
        have hv_half : v (1 / 2) = 1 / 2 := by
          have hvc_half : vc (1 / 2) = 1 / 2 := by linarith
          have hcl : vc (1 / 2) = v (1 / 2) := by
            dsimp only [vc, clampedRankMatch]
            rw [hu₀_eq, if_neg (by norm_num), if_neg (by norm_num)]
          linarith
        have hhalf_u₀ : (1 / 2 : ℝ) ∈ Ioo u₀ 1 := by rw [hu₀_eq]; exact hhalf
        have hspec := (admissibleShift_props F F hadm).2.2.2.2.1 (1 / 2) hhalf_u₀
        have hidx := hspec.2.1
        change matchingIndex Q (v (1 / 2)) = matchingIndex Q (1 / 2) + k at hidx
        rw [hv_half] at hidx
        exact hk (by linarith)
      obtain ⟨uStar, huStar, hne_star⟩ := hex_ne
      let h : ℝ → ℝ := fun u ↦ (f u + (f (vc u) / f u) * f (vc u)) / 2 - f (vc u)
      have hh_eq : ∀ u ∈ Ioo (0 : ℝ) 1, h u = (f (vc u) - f u) ^ 2 / (2 * f u) := fun u hu ↦ by
        dsimp [h]; field_simp [(hf_pos u hu).ne']; ring
      have hh_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ h u := fun u hu ↦ by
        rw [hh_eq u hu]
        exact div_nonneg (sq_nonneg _) (by linarith [hf_pos u hu])
      have hh_pos_star : 0 < h uStar := by
        rw [hh_eq uStar huStar]
        exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_star))
          (by linarith [hf_pos uStar huStar])
      have hh_cont : ContinuousOn h (Ioo (0 : ℝ) 1) := by
        have hfv_cont : ContinuousOn (fun u ↦ f (vc u)) (Ioo (0 : ℝ) 1) :=
          hf_cont.comp ((hu₀_eq ▸ hm.continuousOn_match).mono Ioo_subset_Icc_self) hvc_Ioo
        exact ((hf_cont.add
          ((hfv_cont.div hf_cont fun u hu ↦ (hf_pos u hu).ne').mul hfv_cont)).div_const 2).sub
          hfv_cont
      have hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume :=
        ((hf_int.add hchg_int).div_const 2).sub (hu₀_eq ▸ hν_tail_int)
      have hh_int_pos : 0 < ∫ u in Ioo (0 : ℝ) 1, h u := by
        have hnhds : {u : ℝ | 0 < h u} ∈ 𝓝 uStar :=
          (hh_cont.continuousAt (isOpen_Ioo.mem_nhds huStar)).preimage_mem_nhds
            (isOpen_Ioi.mem_nhds hh_pos_star)
        obtain ⟨l, r, hlr, hsub⟩ :=
          mem_nhds_iff_exists_Ioo_subset.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds huStar) hnhds)
        have hsub_01 : Ioo l r ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦ (hsub hu).1
        have hlt_lr : l < r := hlr.1.trans hlr.2
        have hpos_sub : 0 < ∫ u in Ioo l r, h u := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt_lr.le]
          exact intervalIntegral.intervalIntegral_pos_of_pos_on
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt_lr.le).mpr
              (hh_int.mono_set hsub_01))
            (fun u hu ↦ (hsub hu).2) hlt_lr
        refine lt_of_lt_of_le hpos_sub (setIntegral_mono_set hh_int ?_ hsub_01.eventuallyLE)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hh_nn u hu
      have htail_lt : ∫ s in (0 : ℝ)..1, (1 - s) * ν s < ∫ s in (0 : ℝ)..1, (1 - s) * Q₀ s := by
        have h1 : ∫ u in Ioo (0 : ℝ) 1, h u =
            (∫ u in Ioo (0 : ℝ) 1, f u) - ∫ u in Ioo (0 : ℝ) 1, f (vc u) := by
          have hadd_int : IntegrableOn (fun u ↦ f u + f (vc u) / f u * f (vc u))
              (Ioo (0 : ℝ) 1) volume := hf_int.add hchg_int
          have hdiv_int : IntegrableOn (fun u ↦ (f u + f (vc u) / f u * f (vc u)) / 2)
              (Ioo (0 : ℝ) 1) volume := hadd_int.div_const 2
          have htail_int' : IntegrableOn (fun u ↦ f (vc u)) (Ioo (0 : ℝ) 1) volume :=
            hu₀_eq ▸ hν_tail_int
          dsimp only [h]
          rw [integral_sub hdiv_int htail_int', integral_div, integral_add hf_int hchg_int,
            hchg_eq]
          ring
        have h2 : ∫ s in (0 : ℝ)..1, (1 - s) * Q₀ s = ∫ u in Ioo (0 : ℝ) 1, f u := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            dsimp [f]; rw [hQ₀_eq u ⟨hu.1.le, hu.2⟩]
        have h3 : ∫ s in (0 : ℝ)..1, (1 - s) * ν s = ∫ u in Ioo (0 : ℝ) 1, f (vc u) := by
          rw [hν_tail_eq, hu₀_eq]
        linarith
      -- Relate ∫₀¹ (1 - s)(ν s - Q₀ s) ds = ∫₀¹ (∫₀^w (ν s - Q₀ s) ds) dw via Fubini
      let μ₁ := volume.restrict (Ioo (0 : ℝ) 1)
      let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ ν p.2 - Q₀ p.2)
      have hK_meas : Measurable K :=
        ((hν_meas.sub hQ₀_meas).comp measurable_snd).indicator
          (measurableSet_lt measurable_snd measurable_fst)
      have hK_int : Integrable K (μ₁.prod μ₁) := by
        refine (((hν_int.sub hQ₀_int).norm).comp_snd μ₁).mono' hK_meas.aestronglyMeasurable ?_
        filter_upwards with p
        by_cases hlt : p.2 < p.1
        · simp [K, hlt]
        · simp [K, hlt]
      have hfub1 : ∫ p, K p ∂(μ₁.prod μ₁) =
          ∫ w in Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, (ν s - Q₀ s) := by
        rw [integral_prod _ hK_int]
        refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
        have hind : (fun s ↦ K (w, s)) = (Iio w).indicator (fun s ↦ ν s - Q₀ s) := by
          ext s; by_cases h : s < w <;> simp [K, h]
        have hinter : Iio w ∩ Ioo (0 : ℝ) 1 = Ioo 0 w := by
          ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
          exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hw.2⟩⟩
        rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw.1.le]
      have hfub2 : ∫ p, K p ∂(μ₁.prod μ₁) = ∫ s in (0 : ℝ)..1, (1 - s) * (ν s - Q₀ s) := by
        rw [integral_prod_symm _ hK_int, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hind : (fun w ↦ K (w, s)) = (Ioi s).indicator (fun _ ↦ ν s - Q₀ s) := by
          ext w; by_cases h : s < w <;> simp [K, h]
        have hinter : Ioi s ∩ Ioo (0 : ℝ) 1 = Ioo s 1 := by
          ext w; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
          exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans h.1, h.2⟩⟩
        rw [hind, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, measureReal_def,
          Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_pos.mpr hs.2).le]
      have hneg_outer : ∫ w in Ioo (0 : ℝ) 1, (∫ s in (0 : ℝ)..w, (ν s - Q₀ s)) < 0 := by
        rw [← hfub1, hfub2]
        have hν_w1 : IntervalIntegrable (fun s ↦ (1 - s) * ν s) volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
          refine hν_int.mono'
            ((continuousOn_const.sub continuousOn_id).aestronglyMeasurable measurableSet_Ioo |>.mul
              hν_meas.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr hs.2).le (hν_nn s hs))]
          exact mul_le_of_le_one_left (hν_nn s hs) (by linarith [hs.1])
        have hQ₀_w1 : IntervalIntegrable (fun s ↦ (1 - s) * Q₀ s) volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
          exact hf_int.congr_fun (fun s hs ↦ by dsimp [f]; rw [hQ₀_eq s ⟨hs.1.le, hs.2⟩])
            measurableSet_Ioo
        have heq : ∫ s in (0 : ℝ)..1, (1 - s) * (ν s - Q₀ s) =
            (∫ s in (0 : ℝ)..1, (1 - s) * ν s) - ∫ s in (0 : ℝ)..1, (1 - s) * Q₀ s := by
          rw [← intervalIntegral.integral_sub hν_w1 hQ₀_w1]
          exact intervalIntegral.integral_congr fun s _ ↦ by ring
        linarith
      by_contra hnone
      push Not at hnone
      have hge0 : 0 ≤ ∫ w in Ioo (0 : ℝ) 1, ∫ s in (0 : ℝ)..w, (ν s - Q₀ s) :=
        setIntegral_nonneg measurableSet_Ioo fun w hw ↦ hnone w hw
      linarith
    · -- Case w₀ > 0: strict inequality holds directly at w₀ ∈ (0, 1)
      refine ⟨w₀, ⟨hw₀_pos, hw₀_mem.2⟩, ?_⟩
      rw [hcum_eq w₀ ⟨hw₀_mem.1, hw₀_mem.2.le⟩, hν_zero w₀ ⟨hw₀_mem.1, le_rfl⟩, zero_sub]
      linarith [truncatedMean_pos_of_pos F hw₀_pos hw₀_mem.2.le]
  -- Apply quantilePath_le_and_lt with Φ(z) = exp(-z)
  let Φ : ℝ → ℝ := fun z ↦ Real.exp (-z)
  have hΦc : ContDiff ℝ 1 Φ := Real.contDiff_exp.comp contDiff_neg
  have hΦdec : Antitone Φ := fun x y hxy ↦ Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hΦcx : ConvexOn ℝ univ Φ := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
    simp only [smul_eq_mul, Φ]
    rw [show -(p * x + q * y) = p * (-x) + q * (-y) by ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) hp hq hpq
  have hΦ'_neg : ∀ z : ℝ, deriv Φ z < 0 := fun z ↦ by
    have hd : HasDerivAt Φ (-Real.exp (-z)) z := ((hasDerivAt_neg z).exp).congr_deriv (by ring)
    rw [hd.deriv]; linarith [Real.exp_pos (-z)]
  obtain ⟨_, hint_Φν, _, hlt_path⟩ := quantilePath_le_and_lt hQ₀_meas hν_meas hQ₀_nn hν_nn
    hQ₀_int hν_int hcum hΦc hΦdec hΦcx
  have hlt := hlt_path hstrict hΦ'_neg
  have hlhs : peaceProb G F = 2 * ∫ w in (0 : ℝ)..1, (1 - w) * Φ (quantileExposure Q₀ w) := by
    rw [peaceProb_eq_quantilePeaceProb G F, quantilePeaceProb, quantilePeaceFunctional]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    congr 1
    dsimp only [Φ, quantileSurvival]
    congr 2
    rw [quantileExposure, quantileExposure, intervalIntegral.integral_of_le hw.1.le,
      intervalIntegral.integral_of_le hw.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [hQ₀_eq s ⟨hs.1.le, hs.2.trans hw.2⟩]; rfl
  have hrhs : shiftedPeaceProb G F F k =
      2 * ∫ w in (0 : ℝ)..1, (1 - w) * Φ (quantileExposure ν w) := by
    rw [shiftedPeaceProb_eq_unitSq_integral G F F hadm]
    exact (hν_law Φ (Real.continuous_exp.comp continuous_neg).measurable hint_Φν).2
  linarith

/-! ## 3. Generic Calculus/Fubini Helpers and Time-Index Reparameterization -/

private lemma integral_eq_sub_of_hasDerivAt_off_list {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hint : IntervalIntegrable f' volume a b)
    (S : List ℝ) (hderiv : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt f (f' x) x) :
    ∫ x in a..b, f' x = f b - f a := by
  induction S generalizing a b with
  | nil =>
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
        (fun x hx ↦ hderiv x hx (by simp)) hint
  | cons c cs ih =>
      by_cases hc : c ∈ Ioo a b
      · have h1 : IntervalIntegrable f' volume a c :=
          hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ⟨hc.1.le, hc.2.le⟩))
        have h2 : IntervalIntegrable f' volume c b :=
          hint.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hab]; exact ⟨hc.1.le, hc.2.le⟩))
        have hi1 := ih hc.1.le (hcont.mono (Icc_subset_Icc_right hc.2.le)) h1
          (fun x hx hxs ↦ hderiv x ⟨hx.1, hx.2.trans hc.2⟩
            (by simp [List.mem_cons, hx.2.ne, hxs]))
        have hi2 := ih hc.2.le (hcont.mono (Icc_subset_Icc_left hc.1.le)) h2
          (fun x hx hxs ↦ hderiv x ⟨hc.1.trans hx.1, hx.2⟩
            (by simp [List.mem_cons, hx.1.ne', hxs]))
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hi1, hi2]
        ring
      · exact ih hab hcont hint fun x hx hxs ↦
          hderiv x hx (by
            simp only [List.mem_cons, not_or]
            exact ⟨fun hxe ↦ hc (hxe ▸ hx), hxs⟩)

private lemma tendsto_avg_add_right {φ : ℝ → ℝ} {y M : ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ t, |φ t| ≤ M) (hcont : ContinuousAt φ y) :
    Tendsto (fun h : ℝ ↦ (1 / h) * ∫ u in Ioo (0 : ℝ) h, φ (y + u)) (𝓝[>] (0 : ℝ)) (𝓝 (φ y)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h hh hdist ↦ ?_⟩
  have hh_pos : 0 < h := hh
  have hh_lt : h < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hdist
    exact hdist
  have hint_φ : IntegrableOn (fun u ↦ φ (y + u)) (Ioo (0 : ℝ) h) volume := by
    refine (integrableOn_const (C := M)
      (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      (hφ_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]; exact hφ_bdd (y + u)
  have hint_c : IntegrableOn (fun _ : ℝ ↦ φ y) (Ioo (0 : ℝ) h) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hconst_int : ∫ _ in Ioo (0 : ℝ) h, φ y = h * φ y := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hh_pos.le]
  have hdiff : (1 / h) * (∫ u in Ioo (0 : ℝ) h, φ (y + u)) - φ y =
      (1 / h) * ∫ u in Ioo (0 : ℝ) h, (φ (y + u) - φ y) := by
    rw [integral_sub hint_φ hint_c, hconst_int]
    field_simp [hh_pos.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hh_pos)]
  have hnorm : |∫ u in Ioo (0 : ℝ) h, (φ (y + u) - φ y)| ≤ (ε / 2) * h := by
    rw [← Real.norm_eq_abs]
    have hle := norm_setIntegral_le_of_norm_le_const (s := Ioo (0 : ℝ) h) (hs := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (C := ε / 2) (f := fun u ↦ φ (y + u) - φ y) (fun u hu ↦ by
        rw [Real.norm_eq_abs]
        have hd : dist (y + u) y < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu.1]
          exact hu.2.trans hh_lt
        exact (hball hd).le)
    rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hh_pos.le] at hle
    exact hle
  calc (1 / h) * |∫ u in Ioo (0 : ℝ) h, (φ (y + u) - φ y)|
      ≤ (1 / h) * ((ε / 2) * h) := mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hh_pos).le
    _ = ε / 2 := by field_simp [hh_pos.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_avg_sub_right {φ : ℝ → ℝ} {y M : ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ t, |φ t| ≤ M) (hcont : ContinuousAt φ y) :
    Tendsto (fun h : ℝ ↦ (1 / h) * ∫ u in Ioo (0 : ℝ) h, φ (y - u)) (𝓝[>] (0 : ℝ)) (𝓝 (φ y)) := by
  have hcont' : ContinuousAt φ (- -y) := by simpa using hcont
  have h := tendsto_avg_add_right (φ := fun t ↦ φ (-t)) (y := -y)
    (hφ_meas.comp measurable_neg) (fun t ↦ hφ_bdd (-t))
    (hcont'.comp continuousAt_neg)
  simp only [neg_neg] at h
  refine h.congr fun r ↦ ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  congr 1; ring

private lemma fubini_interval_integral_sub {f φ : ℝ → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f volume)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ t, |φ t| ≤ M) (c : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ t : ℝ, (∫ s in (t - c - h)..(t - c), f s) * φ t =
      ∫ s : ℝ, f s * (∫ u in Ioo (0 : ℝ) h, φ (s + c + u)) := by
  let ν := volume.restrict (Ioo (0 : ℝ) h)
  let K₁ : ℝ × ℝ → ℝ := fun p ↦ f (p.1 - c - p.2) * φ p.1
  have hK₁_meas : Measurable K₁ :=
    (hf_meas.comp ((measurable_fst.sub measurable_const).sub measurable_snd)).mul
      (hφ_meas.comp measurable_fst)
  have hK₁_int : Integrable K₁ (volume.prod ν) := by
    refine ⟨hK₁_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hK₁_meas.enorm.aemeasurable]
    have hslice : ∀ u, ∫⁻ t, ‖K₁ (t, u)‖ₑ ≤ ENNReal.ofReal M * ∫⁻ t, ‖f t‖ₑ := fun u ↦ by
      calc ∫⁻ t, ‖f (t - c - u) * φ t‖ₑ
          ≤ ∫⁻ t, ENNReal.ofReal M * ‖f (t - (c + u))‖ₑ := by
            refine lintegral_mono fun t ↦ ?_
            rw [show t - c - u = t - (c + u) by ring, enorm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hφ_bdd t))
              zero_le
        _ = ENNReal.ofReal M * ∫⁻ t, ‖f (t - (c + u))‖ₑ := lintegral_const_mul _ (by measurability)
        _ = ENNReal.ofReal M * ∫⁻ t, ‖f t‖ₑ := by
            rw [lintegral_sub_right_eq_self (fun t ↦ ‖f t‖ₑ)]
    calc ∫⁻ u, (∫⁻ t, ‖K₁ (t, u)‖ₑ) ∂ν
        ≤ ∫⁻ _, (ENNReal.ofReal M * ∫⁻ t, ‖f t‖ₑ) ∂ν := lintegral_mono hslice
      _ = (ENNReal.ofReal M * ∫⁻ t, ‖f t‖ₑ) * ν univ := by simp
      _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int.2) ?_
        rw [Measure.restrict_apply_univ, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
  let K₂ : ℝ × ℝ → ℝ := fun p ↦ f p.1 * φ (p.1 + c + p.2)
  have hK₂_meas : Measurable K₂ :=
    (hf_meas.comp measurable_fst).mul
      (hφ_meas.comp ((measurable_fst.add measurable_const).add measurable_snd))
  have hK₂_int : Integrable K₂ (volume.prod ν) := by
    refine ⟨hK₂_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hK₂_meas.enorm.aemeasurable]
    have hslice : ∀ u, ∫⁻ s, ‖K₂ (s, u)‖ₑ ≤ ENNReal.ofReal M * ∫⁻ s, ‖f s‖ₑ := fun u ↦ by
      calc ∫⁻ s, ‖f s * φ (s + c + u)‖ₑ
          ≤ ∫⁻ s, ENNReal.ofReal M * ‖f s‖ₑ := by
            refine lintegral_mono fun s ↦ ?_
            rw [enorm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (by rw [Real.enorm_eq_ofReal_abs]
                  exact ENNReal.ofReal_le_ofReal (hφ_bdd (s + c + u)))
              zero_le
        _ = ENNReal.ofReal M * ∫⁻ s, ‖f s‖ₑ := lintegral_const_mul _ (by measurability)
    calc ∫⁻ u, (∫⁻ s, ‖K₂ (s, u)‖ₑ) ∂ν
        ≤ ∫⁻ _, (ENNReal.ofReal M * ∫⁻ s, ‖f s‖ₑ) ∂ν := lintegral_mono hslice
      _ = (ENNReal.ofReal M * ∫⁻ s, ‖f s‖ₑ) * ν univ := by simp
      _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int.2) ?_
        rw [Measure.restrict_apply_univ, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
  have hinner₁ : ∀ t : ℝ, (∫ s in (t - c - h)..(t - c), f s) * φ t = ∫ u, K₁ (t, u) ∂ν := by
    intro t
    have hsub := intervalIntegral.integral_comp_sub_left (fun s ↦ f s) (t - c)
      (a := (0 : ℝ)) (b := h)
    rw [sub_zero] at hsub
    rw [← hsub, intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo,
      ← integral_mul_const]
  have hinner₂ : ∀ s : ℝ, f s * (∫ u in Ioo (0 : ℝ) h, φ (s + c + u)) = ∫ u, K₂ (s, u) ∂ν := by
    intro s
    rw [← integral_const_mul]
  simp_rw [hinner₁, hinner₂]
  rw [← integral_prod K₁ hK₁_int, integral_prod_symm K₁ hK₁_int,
    ← integral_prod K₂ hK₂_int, integral_prod_symm K₂ hK₂_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  dsimp only [K₁, K₂]
  rw [← integral_add_right_eq_self (fun t ↦ f (t - c - u) * φ t) (c + u)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [show s + (c + u) - c - u = s by ring, show s + (c + u) = s + c + u by ring]

private lemma fubini_interval_integral_add {f φ : ℝ → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f volume)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ t, |φ t| ≤ M) (c : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ t : ℝ, (∫ s in (t - c)..(t - c + h), f s) * φ t =
      ∫ s : ℝ, f s * (∫ u in Ioo (0 : ℝ) h, φ (s + c - u)) := by
  let ν := volume.restrict (Ioo (0 : ℝ) h)
  let K₁ : ℝ × ℝ → ℝ := fun p ↦ f (p.1 - c + p.2) * φ p.1
  have hK₁_meas : Measurable K₁ :=
    (hf_meas.comp ((measurable_fst.sub measurable_const).add measurable_snd)).mul
      (hφ_meas.comp measurable_fst)
  have hK₁_int : Integrable K₁ (volume.prod ν) := by
    refine ⟨hK₁_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hK₁_meas.enorm.aemeasurable]
    have hslice : ∀ u, ∫⁻ t, ‖K₁ (t, u)‖ₑ ≤ ENNReal.ofReal M * ∫⁻ t, ‖f t‖ₑ := fun u ↦ by
      calc ∫⁻ t, ‖f (t - c + u) * φ t‖ₑ
          ≤ ∫⁻ t, ENNReal.ofReal M * ‖f (t + (u - c))‖ₑ := by
            refine lintegral_mono fun t ↦ ?_
            rw [show t - c + u = t + (u - c) by ring, enorm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hφ_bdd t))
              zero_le
        _ = ENNReal.ofReal M * ∫⁻ t, ‖f (t + (u - c))‖ₑ := lintegral_const_mul _ (by measurability)
        _ = ENNReal.ofReal M * ∫⁻ t, ‖f t‖ₑ := by
            rw [lintegral_add_right_eq_self (fun t ↦ ‖f t‖ₑ)]
    calc ∫⁻ u, (∫⁻ t, ‖K₁ (t, u)‖ₑ) ∂ν
        ≤ ∫⁻ _, (ENNReal.ofReal M * ∫⁻ t, ‖f t‖ₑ) ∂ν := lintegral_mono hslice
      _ = (ENNReal.ofReal M * ∫⁻ t, ‖f t‖ₑ) * ν univ := by simp
      _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int.2) ?_
        rw [Measure.restrict_apply_univ, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
  let K₂ : ℝ × ℝ → ℝ := fun p ↦ f p.1 * φ (p.1 + c - p.2)
  have hK₂_meas : Measurable K₂ :=
    (hf_meas.comp measurable_fst).mul
      (hφ_meas.comp ((measurable_fst.add measurable_const).sub measurable_snd))
  have hK₂_int : Integrable K₂ (volume.prod ν) := by
    refine ⟨hK₂_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hK₂_meas.enorm.aemeasurable]
    have hslice : ∀ u, ∫⁻ s, ‖K₂ (s, u)‖ₑ ≤ ENNReal.ofReal M * ∫⁻ s, ‖f s‖ₑ := fun u ↦ by
      calc ∫⁻ s, ‖f s * φ (s + c - u)‖ₑ
          ≤ ∫⁻ s, ENNReal.ofReal M * ‖f s‖ₑ := by
            refine lintegral_mono fun s ↦ ?_
            rw [enorm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (by rw [Real.enorm_eq_ofReal_abs]
                  exact ENNReal.ofReal_le_ofReal (hφ_bdd (s + c - u)))
              zero_le
        _ = ENNReal.ofReal M * ∫⁻ s, ‖f s‖ₑ := lintegral_const_mul _ (by measurability)
    calc ∫⁻ u, (∫⁻ s, ‖K₂ (s, u)‖ₑ) ∂ν
        ≤ ∫⁻ _, (ENNReal.ofReal M * ∫⁻ s, ‖f s‖ₑ) ∂ν := lintegral_mono hslice
      _ = (ENNReal.ofReal M * ∫⁻ s, ‖f s‖ₑ) * ν univ := by simp
      _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int.2) ?_
        rw [Measure.restrict_apply_univ, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
  have hinner₁ : ∀ t : ℝ, (∫ s in (t - c)..(t - c + h), f s) * φ t = ∫ u, K₁ (t, u) ∂ν := by
    intro t
    have hadd := intervalIntegral.integral_comp_add_left (fun s ↦ f s) (t - c)
      (a := (0 : ℝ)) (b := h)
    rw [add_zero] at hadd
    rw [← hadd, intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo,
      ← integral_mul_const]
  have hinner₂ : ∀ s : ℝ, f s * (∫ u in Ioo (0 : ℝ) h, φ (s + c - u)) = ∫ u, K₂ (s, u) ∂ν := by
    intro s
    rw [← integral_const_mul]
  simp_rw [hinner₁, hinner₂]
  rw [← integral_prod K₁ hK₁_int, integral_prod_symm K₁ hK₁_int,
    ← integral_prod K₂ hK₂_int, integral_prod_symm K₂ hK₂_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  dsimp only [K₁, K₂]
  rw [← integral_add_right_eq_self (fun t ↦ f (t - c + u) * φ t) (c - u)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [show s + (c - u) - c + u = s by ring, show s + (c - u) = s + c - u by ring]

private lemma integrable_sub_translate_of_monotone {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_mono : Monotone f) (hf_nn : ∀ t, 0 ≤ f t) (hf_le : ∀ t, f t ≤ B)
    (hf_bot : Tendsto f atBot (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 B)) {h : ℝ} (hh : 0 ≤ h) :
    Integrable (fun t ↦ f t - f (t - h)) volume ∧
      ∫ t : ℝ, (f t - f (t - h)) = B * h := by
  have hf_meas : Measurable f := hf_mono.measurable
  have hf_iv : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (intervalIntegrable_const (c := B)).mono_fun' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hf_nn t)]; exact hf_le t)
  have hdiff_nn : ∀ t : ℝ, 0 ≤ f t - f (t - h) := fun t ↦ sub_nonneg.mpr (hf_mono (by linarith))
  have hdiff_meas : Measurable (fun t ↦ f t - f (t - h)) :=
    hf_meas.sub (hf_meas.comp (measurable_id.sub measurable_const))
  have hsub_eq : ∀ a b : ℝ, ∫ t in a..b, (f t - f (t - h)) =
      (∫ t in (b - h)..b, f t) - ∫ t in (a - h)..a, f t := fun a b ↦ by
    have hcomp : IntervalIntegrable (fun t ↦ f (t - h)) volume a b := by
      simpa using (hf_iv (a - h) (b - h)).comp_sub_right h
    have h1 := intervalIntegral.integral_sub (hf_iv a b) hcomp
    rw [intervalIntegral.integral_comp_sub_right f h] at h1
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hf_iv (a - h) a) (hf_iv a b)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hf_iv (a - h) (b - h)) (hf_iv (b - h) b)
    linarith
  have hlim_top : Tendsto (fun b : ℝ ↦ ∫ t in (b - h)..b, f t) atTop (𝓝 (B * h)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun b ↦ f (b - h) * h) (h := fun _ ↦ B * h) ?_ tendsto_const_nhds ?_ ?_
    · have ht : Tendsto (fun b : ℝ ↦ f (b - h)) atTop (𝓝 B) :=
        hf_top.comp (tendsto_id.atTop_add tendsto_const_nhds)
      exact ht.mul_const h
    · intro b
      dsimp only
      have hconst : ∫ _ in (b - h)..b, f (b - h) = f (b - h) * h := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hf_iv (b - h) b) fun t ht ↦ hf_mono ht.1
    · intro b
      dsimp only
      have hconst : ∫ _ in (b - h)..b, B = B * h := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith) (hf_iv (b - h) b)
        intervalIntegrable_const fun t _ ↦ hf_le t
  have hlim_bot : Tendsto (fun a : ℝ ↦ ∫ t in (a - h)..a, f t) atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ ↦ (0 : ℝ)) (h := fun a ↦ f a * h) tendsto_const_nhds ?_ ?_ ?_
    · simpa using hf_bot.mul_const h
    · intro a
      exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hf_nn t
    · intro a
      dsimp only
      have hconst : ∫ _ in (a - h)..a, f a = f a * h := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith) (hf_iv (a - h) a)
        intervalIntegrable_const fun t ht ↦ hf_mono ht.2
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
    (Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun s ↦ ENNReal.ofReal (f s - f (s - h))) t
  have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
    (ENNReal.measurable_ofReal.comp hdiff_meas).indicator measurableSet_Ioc
  have hgn_mono : Monotone gn := fun m n hmn t ↦ by
    by_cases ht : t ∈ Ioc (-(m : ℝ)) (m : ℝ)
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      dsimp only [gn]
      rw [indicator_of_mem ht, indicator_of_mem (Ioc_subset_Ioc (by linarith) hmn' ht)]
    · dsimp only [gn]; rw [indicator_of_notMem ht]; exact zero_le
  have hsup_eq : ∀ t : ℝ, (⨆ n, gn n t) = ENNReal.ofReal (f t - f (t - h)) := fun t ↦ by
    refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ t) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    refine le_trans ?_ (le_iSup (fun n ↦ gn n t) N)
    have ht_mem : t ∈ Ioc (-(N : ℝ)) (N : ℝ) := by
      have habs := abs_lt.mp hN
      exact ⟨habs.1, habs.2.le⟩
    simp [gn, indicator_of_mem ht_mem]
  have hlint_n : ∀ n : ℕ, ∫⁻ t, gn n t =
      ENNReal.ofReal ((∫ t in ((n : ℝ) - h)..(n : ℝ), f t) -
        ∫ t in (-(n : ℝ) - h)..(-(n : ℝ)), f t) := fun n ↦ by
    dsimp only [gn]
    rw [lintegral_indicator measurableSet_Ioc]
    have hle_n : -(n : ℝ) ≤ (n : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hcomp_n : IntervalIntegrable (fun t ↦ f (t - h)) volume (-(n : ℝ)) (n : ℝ) := by
      simpa using (hf_iv (-(n : ℝ) - h) ((n : ℝ) - h)).comp_sub_right h
    have hint_n : IntegrableOn (fun t ↦ f t - f (t - h)) (Ioc (-(n : ℝ)) (n : ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_n).mp ((hf_iv _ _).sub hcomp_n)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall hdiff_nn),
      ← intervalIntegral.integral_of_le hle_n, hsub_eq]
  have hlim_seq : Tendsto (fun n : ℕ ↦ (∫ t in ((n : ℝ) - h)..(n : ℝ), f t) -
      ∫ t in (-(n : ℝ) - h)..(-(n : ℝ)), f t) atTop (𝓝 (B * h)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ∫ t in ((n : ℝ) - h)..(n : ℝ), f t) atTop (𝓝 (B * h)) :=
      hlim_top.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ ∫ t in (-(n : ℝ) - h)..(-(n : ℝ)), f t) atTop (𝓝 0) :=
      hlim_bot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa using h1.sub h2
  have hlint_eq : ∫⁻ t, ENNReal.ofReal (f t - f (t - h)) = ENNReal.ofReal (B * h) := by
    simp_rw [← hsup_eq]
    rw [lintegral_iSup hgn_meas hgn_mono]
    have hmono_lint : Monotone (fun n : ℕ ↦ ∫⁻ t, gn n t) :=
      fun m n hmn ↦ lintegral_mono (hgn_mono hmn)
    have ht1 : Tendsto (fun n : ℕ ↦ ∫⁻ t, gn n t) atTop (𝓝 (⨆ n, ∫⁻ t, gn n t)) :=
      tendsto_atTop_iSup hmono_lint
    have ht2 : Tendsto (fun n : ℕ ↦ ∫⁻ t, gn n t) atTop (𝓝 (ENNReal.ofReal (B * h))) := by
      simp_rw [hlint_n]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_seq
    exact tendsto_nhds_unique ht1 ht2
  have hint : Integrable (fun t ↦ f t - f (t - h)) volume := by
    refine ⟨hdiff_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (fun t ↦ ‖f t - f (t - h)‖ₑ) = fun t ↦ ENNReal.ofReal (f t - f (t - h)) :=
      funext fun t ↦ Real.enorm_eq_ofReal (hdiff_nn t)
    rw [heq, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdiff_nn)
    hdiff_meas.aestronglyMeasurable, hlint_eq, ENNReal.toReal_ofReal (mul_nonneg hB hh)]

private lemma integral_abs_sub_translate_of_monotone {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_mono : Monotone f) (hf_nn : ∀ t, 0 ≤ f t) (hf_le : ∀ t, f t ≤ B)
    (hf_bot : Tendsto f atBot (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 B)) (j k : ℝ) :
    Integrable (fun t ↦ f (t - k) - f (t - j)) volume ∧
      ∫ t : ℝ, |f (t - k) - f (t - j)| = B * |j - k| := by
  rcases le_total k j with hkj | hjk
  · have hpos : 0 ≤ j - k := sub_nonneg.mpr hkj
    obtain ⟨hint, hval⟩ := integrable_sub_translate_of_monotone hB hf_mono hf_nn hf_le
      hf_bot hf_top hpos
    have hshift_eq : (fun t ↦ f (t - k) - f (t - j)) =
        fun t ↦ (fun s ↦ f s - f (s - (j - k))) (t - k) := by
      ext t; congr 2; ring
    have hint' : Integrable (fun t ↦ f (t - k) - f (t - j)) volume := by
      rw [hshift_eq]; exact hint.comp_sub_right k
    refine ⟨hint', ?_⟩
    have habs : (fun t ↦ |f (t - k) - f (t - j)|) =
        fun t ↦ (fun s ↦ f s - f (s - (j - k))) (t - k) := by
      ext t
      rw [abs_of_nonneg (sub_nonneg.mpr (hf_mono (by linarith)))]
      congr 2; ring
    rw [habs, integral_sub_right_eq_self (fun s ↦ f s - f (s - (j - k))) k,
      hval, abs_of_nonneg hpos]
  · have hpos : 0 ≤ k - j := sub_nonneg.mpr hjk
    obtain ⟨hint, hval⟩ := integrable_sub_translate_of_monotone hB hf_mono hf_nn hf_le
      hf_bot hf_top hpos
    have hshift_eq : (fun t ↦ f (t - k) - f (t - j)) =
        fun t ↦ -((fun s ↦ f s - f (s - (k - j))) (t - j)) := by
      ext t; simp only [neg_sub]; congr 2; ring
    have hint' : Integrable (fun t ↦ f (t - k) - f (t - j)) volume := by
      rw [hshift_eq]; exact (hint.comp_sub_right j).neg
    refine ⟨hint', ?_⟩
    have habs : (fun t ↦ |f (t - k) - f (t - j)|) =
        fun t ↦ (fun s ↦ f s - f (s - (k - j))) (t - j) := by
      ext t
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hf_mono (by linarith)))]
      congr 2; ring
    rw [habs, integral_sub_right_eq_self (fun s ↦ f s - f (s - (k - j))) j,
      hval, abs_sub_comm, abs_of_nonneg hpos]

/-! ### Time-index reparameterization `(uOfT, xOfT, xDeriv)` -/

private def activeSet (F : RegularValueDist) : Set ℝ :=
  {t : ℝ | lowerMatchingLimit F.quantileFn < (t : EReal)}

private def uOfT (F : RegularValueDist) (t : ℝ) : ℝ :=
  if lowerMatchingLimit F.quantileFn < (t : EReal) then
    shiftedRankMatch F.quantileFn F.quantileFn t (1 / 2)
  else 0

private def xOfT (F : RegularValueDist) (t : ℝ) : ℝ :=
  if lowerMatchingLimit F.quantileFn < (t : EReal) then F.quantileFn (uOfT F t) else 0

private def xDeriv (F : RegularValueDist) (t : ℝ) : ℝ :=
  if lowerMatchingLimit F.quantileFn < (t : EReal) then
    xOfT F t * (1 - uOfT F t) / F.f (xOfT F t)
  else 0

private lemma uOfT_of_mem {F : RegularValueDist} {t : ℝ} (ht : t ∈ activeSet F) :
    uOfT F t = shiftedRankMatch F.quantileFn F.quantileFn t (1 / 2) := if_pos ht

private lemma uOfT_of_notMem {F : RegularValueDist} {t : ℝ} (ht : t ∉ activeSet F) :
    uOfT F t = 0 := if_neg ht

private lemma xOfT_of_mem {F : RegularValueDist} {t : ℝ} (ht : t ∈ activeSet F) :
    xOfT F t = F.quantileFn (uOfT F t) := if_pos ht

private lemma xOfT_of_notMem {F : RegularValueDist} {t : ℝ} (ht : t ∉ activeSet F) :
    xOfT F t = 0 := if_neg ht

private lemma xDeriv_of_mem {F : RegularValueDist} {t : ℝ} (ht : t ∈ activeSet F) :
    xDeriv F t = xOfT F t * (1 - uOfT F t) / F.f (xOfT F t) := if_pos ht

private lemma xDeriv_of_notMem {F : RegularValueDist} {t : ℝ} (ht : t ∉ activeSet F) :
    xDeriv F t = 0 := if_neg ht

private lemma lowerMatchingLimit_ne_top (F : RegularValueDist) :
    lowerMatchingLimit F.quantileFn ≠ ⊤ := by
  intro ht
  have hle : lowerMatchingLimit F.quantileFn ≤ 0 := by
    unfold lowerMatchingLimit
    simpa using EReal.neg_strictAnti.antitone (EReal.coe_ennreal_nonneg _)
  rw [ht] at hle
  exact not_lt_of_ge hle (EReal.coe_lt_top 0)

private lemma isOpen_activeSet (F : RegularValueDist) : IsOpen (activeSet F) := by
  by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
  · have : activeSet F = univ := by ext t; simp [activeSet, hbot, EReal.bot_lt_coe]
    rw [this]; exact isOpen_univ
  · have htop := lowerMatchingLimit_ne_top F
    have : activeSet F = Ioi (lowerMatchingLimit F.quantileFn).toReal := by
      ext t
      simp only [activeSet, mem_ofPred_eq, mem_Ioi]
      conv_lhs => rw [← EReal.coe_toReal htop hbot]
      exact EReal.coe_lt_coe_iff
    rw [this]; exact isOpen_Ioi

private lemma matchingIndex_mem_activeSet (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    matchingIndex F.quantileFn u ∈ activeSet F := by
  have hadm0 := isAdmissibleShift_self_of_θMax_lt_top F hMax 0
  have hiff := (admissibleShift_props F F hadm0).2.2.2.1 u hu
  have hu0 : shiftedLowestRank₁ F.quantileFn F.quantileFn 0 = 0 :=
    (diagonal_shiftedRankMatch_of_eqOn F F (eqOn_refl _ _)).1
  have hmem : u ∈ Ioo (shiftedLowestRank₁ F.quantileFn F.quantileFn 0) 1 := by
    rw [hu0]; exact hu
  simpa [activeSet] using hiff.mpr hmem

private lemma hasDerivAt_matchingIndex' (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (matchingIndex F.quantileFn) (1 / (F.quantileFn u * (1 - u))) u := by
  have hcont : ContinuousOn (fun s ↦ 1 / (F.quantileFn s * (1 - s))) (Ioo (0 : ℝ) 1) := by
    refine continuousOn_const.div
      ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
        (continuousOn_const.sub continuousOn_id)) fun s hs ↦ ?_
    exact (mul_pos (F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs).1)
      (sub_pos.mpr hs.2)).ne'
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (ordConnected_Ioo.uIcc_subset h12 hu)).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hu))

private lemma strictMonoOn_matchingIndex' (F : RegularValueDist) :
    StrictMonoOn (matchingIndex F.quantileFn) (Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun u hu ↦ (hasDerivAt_matchingIndex' F hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hu
  rw [(hasDerivAt_matchingIndex' F hu).deriv]
  exact one_div_pos.mpr (mul_pos
    (F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hu).1) (sub_pos.mpr hu.2))

private lemma uOfT_spec (F : RegularValueDist) (hMax : F.θMax < ⊤) {t : ℝ} (ht : t ∈ activeSet F) :
    uOfT F t ∈ Ioo (0 : ℝ) 1 ∧
      matchingIndex F.quantileFn (uOfT F t) = t ∧
      (∀ w ∈ Ioo (0 : ℝ) 1, matchingIndex F.quantileFn w = t → w = uOfT F t) := by
  have hadm := isAdmissibleShift_self_of_θMax_lt_top F hMax t
  have hprops := admissibleShift_props F F hadm
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_zero : matchingIndex F.quantileFn (1 / 2) = 0 := by simp [matchingIndex]
  have h12_mem : (1 / 2 : ℝ) ∈ Ioo (shiftedLowestRank₁ F.quantileFn F.quantileFn t) 1 := by
    rw [← hprops.2.2.2.1 (1 / 2) h12, hhalf_zero, zero_add]
    exact ht
  have hspec := hprops.2.2.2.2.1 (1 / 2) h12_mem
  have hv₀_nn : 0 ≤ shiftedLowestRank₂ F.quantileFn F.quantileFn t := hprops.2.1.1
  have hu_eq : uOfT F t = shiftedRankMatch F.quantileFn F.quantileFn t (1 / 2) := uOfT_of_mem ht
  rw [hu_eq]
  refine ⟨⟨hv₀_nn.trans_lt hspec.1.1, hspec.1.2⟩, ?_, ?_⟩
  · have h1 := hspec.2.1
    rw [hhalf_zero, zero_add] at h1
    exact h1
  · intro w hw hwt
    exact hspec.2.2 w hw (by rw [hhalf_zero, zero_add]; exact hwt)

private lemma uOfT_matchingIndex (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    uOfT F (matchingIndex F.quantileFn u) = u :=
  ((uOfT_spec F hMax (matchingIndex_mem_activeSet F hMax hu)).2.2 u hu rfl).symm

private lemma uOfT_zero (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    uOfT F 0 = 1 / 2 := by
  have h := uOfT_matchingIndex F hMax (u := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  have h0 : matchingIndex F.quantileFn (1 / 2) = 0 := by simp [matchingIndex]
  rwa [h0] at h

private lemma zero_mem_activeSet (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    (0 : ℝ) ∈ activeSet F := by
  have h := matchingIndex_mem_activeSet F hMax (u := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  have h0 : matchingIndex F.quantileFn (1 / 2) = 0 := by simp [matchingIndex]
  rwa [h0] at h

private lemma activeSet_upward {F : RegularValueDist} {t s : ℝ}
    (ht : t ∈ activeSet F) (hts : t ≤ s) : s ∈ activeSet F :=
  lt_of_lt_of_le ht (EReal.coe_le_coe_iff.mpr hts)

private lemma uOfT_mem_Ico (F : RegularValueDist) (hMax : F.θMax < ⊤) (t : ℝ) :
    uOfT F t ∈ Ico (0 : ℝ) 1 := by
  by_cases ht : t ∈ activeSet F
  · have h := (uOfT_spec F hMax ht).1
    exact ⟨h.1.le, h.2⟩
  · rw [uOfT_of_notMem ht]
    exact ⟨le_rfl, zero_lt_one⟩

private lemma strictMonoOn_uOfT (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    StrictMonoOn (uOfT F) (activeSet F) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 := uOfT_spec F hMax ht₁
  have h2 := uOfT_spec F hMax ht₂
  by_contra hge
  push Not at hge
  have hidx := (strictMonoOn_matchingIndex' F).monotoneOn h2.1 h1.1 hge
  rw [h1.2.1, h2.2.1] at hidx
  linarith

private lemma monotone_uOfT (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Monotone (uOfT F) := by
  intro t₁ t₂ hle
  by_cases ht₁ : t₁ ∈ activeSet F
  · exact (strictMonoOn_uOfT F hMax).monotoneOn ht₁ (activeSet_upward ht₁ hle) hle
  · rw [uOfT_of_notMem ht₁]
    exact (uOfT_mem_Ico F hMax t₂).1

private lemma tendsto_uOfT_atTop (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Tendsto (uOfT F) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let w := max (1 / 2 : ℝ) ((a + 1) / 2)
    have hw : w ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith)⟩
    have ha_lt : a < w := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    filter_upwards [Ioi_mem_atTop (matchingIndex F.quantileFn w)] with t ht
    have ht_act : t ∈ activeSet F :=
      activeSet_upward (matchingIndex_mem_activeSet F hMax hw) (le_of_lt ht)
    have hw_lt : w < uOfT F t := by
      rw [← uOfT_matchingIndex F hMax hw]
      exact strictMonoOn_uOfT F hMax (matchingIndex_mem_activeSet F hMax hw) ht_act ht
    exact ha_lt.trans hw_lt
  · filter_upwards with t
    exact (uOfT_mem_Ico F hMax t).2.trans hb

private lemma tendsto_uOfT_atBot (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Tendsto (uOfT F) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards with t
    exact ha.trans_le (uOfT_mem_Ico F hMax t).1
  · let w := min (1 / 2 : ℝ) (b / 2)
    have hw : w ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (half_pos hb),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    have hw_lt : w < b := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hb)
    filter_upwards [Iio_mem_atBot (matchingIndex F.quantileFn w)] with t ht
    by_cases ht_act : t ∈ activeSet F
    · have hlt : uOfT F t < w := by
        rw [← uOfT_matchingIndex F hMax hw]
        exact strictMonoOn_uOfT F hMax ht_act (matchingIndex_mem_activeSet F hMax hw) ht
      exact hlt.trans hw_lt
    · rw [uOfT_of_notMem ht_act]
      exact hb

private lemma tendsto_uOfT_nhdsGT_lower (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {t₀ : ℝ} (ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal)) :
    Tendsto (uOfT F) (𝓝[>] t₀) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards with t
    exact ha.trans_le (uOfT_mem_Ico F hMax t).1
  · let w := min (1 / 2 : ℝ) (b / 2)
    have hw : w ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (half_pos hb),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
    have hw_lt : w < b := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hb)
    have ht₀_lt : t₀ < matchingIndex F.quantileFn w := by
      have h : lowerMatchingLimit F.quantileFn < (matchingIndex F.quantileFn w : EReal) :=
        matchingIndex_mem_activeSet F hMax hw
      rw [ht₀, EReal.coe_lt_coe_iff] at h
      exact h
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with t ht
    have ht_act : t ∈ activeSet F := by
      change lowerMatchingLimit F.quantileFn < (t : EReal)
      rw [ht₀, EReal.coe_lt_coe_iff]
      exact ht.1
    have hlt : uOfT F t < w := by
      rw [← uOfT_matchingIndex F hMax hw]
      exact strictMonoOn_uOfT F hMax ht_act (matchingIndex_mem_activeSet F hMax hw) ht.2
    exact hlt.trans hw_lt

private lemma continuousOn_uOfT_activeSet (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    ContinuousOn (uOfT F) (activeSet F) := by
  by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
  · have hact : activeSet F = univ := by ext t; simp [activeSet, hbot, EReal.bot_lt_coe]
    let e : Ioo (0 : ℝ) 1 ≃o ℝ :=
      { toFun := fun u ↦ matchingIndex F.quantileFn u.1
        invFun := fun t ↦ ⟨uOfT F t, (uOfT_spec F hMax (hact.symm ▸ mem_univ t)).1⟩
        left_inv := fun u ↦ Subtype.ext (uOfT_matchingIndex F hMax u.2)
        right_inv := fun t ↦ (uOfT_spec F hMax (hact.symm ▸ mem_univ t)).2.1
        map_rel_iff' := fun {x y} ↦ (strictMonoOn_matchingIndex' F).le_iff_le x.2 y.2 }
    rw [hact, continuousOn_univ]
    exact continuous_subtype_val.comp e.symm.continuous
  · have htop := lowerMatchingLimit_ne_top F
    set t₀ := (lowerMatchingLimit F.quantileFn).toReal
    have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    have hact : activeSet F = Ioi t₀ := by
      ext t; simp [activeSet, ht₀, EReal.coe_lt_coe_iff]
    let e : Ioo (0 : ℝ) 1 ≃o Ioi t₀ :=
      { toFun := fun u ↦ ⟨matchingIndex F.quantileFn u.1,
          hact ▸ matchingIndex_mem_activeSet F hMax u.2⟩
        invFun := fun t ↦ ⟨uOfT F t.1, (uOfT_spec F hMax (hact.symm ▸ t.2)).1⟩
        left_inv := fun u ↦ Subtype.ext (uOfT_matchingIndex F hMax u.2)
        right_inv := fun t ↦ Subtype.ext (uOfT_spec F hMax (hact.symm ▸ t.2)).2.1
        map_rel_iff' := fun {x y} ↦ (strictMonoOn_matchingIndex' F).le_iff_le x.2 y.2 }
    rw [hact, continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp e.symm.continuous

private lemma continuous_uOfT (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Continuous (uOfT F) := by
  by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
  · have hact : activeSet F = univ := by ext t; simp [activeSet, hbot, EReal.bot_lt_coe]
    rw [← continuousOn_univ, ← hact]
    exact continuousOn_uOfT_activeSet F hMax
  · have htop := lowerMatchingLimit_ne_top F
    set t₀ := (lowerMatchingLimit F.quantileFn).toReal
    have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    have hact : activeSet F = Ioi t₀ := by
      ext t; simp [activeSet, ht₀, EReal.coe_lt_coe_iff]
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hev : uOfT F =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hnot : s ∉ activeSet F := by rw [hact]; exact not_lt.mpr (mem_Iio.mp hs).le
        exact uOfT_of_notMem hnot
      exact continuousAt_const.congr hev.symm
    · rw [continuousAt_iff_continuous_left_right]
      have hu0 : uOfT F t₀ = 0 := uOfT_of_notMem (by rw [hact]; exact lt_irrefl t₀)
      refine ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, hu0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hnot : s ∉ activeSet F := by rw [hact]; exact not_lt.mpr (mem_Iic.mp hs)
        exact (uOfT_of_notMem hnot).symm
      · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hu0]
        exact tendsto_uOfT_nhdsGT_lower F hMax ht₀
    · exact (continuousOn_uOfT_activeSet F hMax).continuousAt
        ((isOpen_activeSet F).mem_nhds (by rw [hact]; exact hgt))

private lemma hasDerivAt_uOfT (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {t : ℝ} (ht : t ∈ activeSet F) :
    HasDerivAt (uOfT F) (xOfT F t * (1 - uOfT F t)) t := by
  have hu := (uOfT_spec F hMax ht).1
  have hcont : ContinuousAt (uOfT F) t := (continuous_uOfT F hMax).continuousAt
  have hf := hasDerivAt_matchingIndex' F hu
  have hh : HasDerivAt id 1 t := hasDerivAt_id t
  have hq_pos : 0 < F.quantileFn (uOfT F t) :=
    F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hu).1
  have h1u_pos : 0 < 1 - uOfT F t := sub_pos.mpr hu.2
  have hf_ne : 1 / (F.quantileFn (uOfT F t) * (1 - uOfT F t)) ≠ 0 :=
    one_div_ne_zero (mul_pos hq_pos h1u_pos).ne'
  have hcomp : matchingIndex F.quantileFn ∘ uOfT F =ᶠ[𝓝 t] id := by
    filter_upwards [(isOpen_activeSet F).mem_nhds ht] with s hs
    exact (uOfT_spec F hMax hs).2.1
  refine (HasDerivAt.of_comp_left hcont hf hh hf_ne hcomp).congr_deriv ?_
  have hx : xOfT F t = F.quantileFn (uOfT F t) := if_pos ht
  rw [hx]
  field_simp [hq_pos.ne', h1u_pos.ne']

private lemma xOfT_nonneg (F : RegularValueDist) (hMax : F.θMax < ⊤) (t : ℝ) :
    0 ≤ xOfT F t := by
  by_cases ht : t ∈ activeSet F
  · rw [xOfT_of_mem ht]
    exact F.θMin_nonneg.trans
      (F.quantileFn_mem_interiorInterval (uOfT_spec F hMax ht).1).1.le
  · rw [xOfT_of_notMem ht]

private lemma xOfT_pos_of_mem (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {t : ℝ} (ht : t ∈ activeSet F) :
    0 < xOfT F t := by
  rw [xOfT_of_mem ht]
  exact F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval (uOfT_spec F hMax ht).1).1

private lemma xOfT_le_θMax (F : RegularValueDist) (hMax : F.θMax < ⊤) (t : ℝ) :
    xOfT F t ≤ F.θMax.toReal := by
  by_cases ht : t ∈ activeSet F
  · rw [xOfT_of_mem ht]
    have hu := (uOfT_spec F hMax ht).1
    exact (quantileFn_lt_toReal_θMax F hMax ⟨hu.1.le, hu.2⟩).le
  · rw [xOfT_of_notMem ht]
    exact (toReal_θMax_pos F hMax).le

private lemma monotone_xOfT (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Monotone (xOfT F) := by
  intro t₁ t₂ hle
  by_cases ht₁ : t₁ ∈ activeSet F
  · have ht₂ := activeSet_upward ht₁ hle
    rw [xOfT_of_mem ht₁, xOfT_of_mem ht₂]
    exact F.strictMonoOn_quantileFn.monotoneOn
      (uOfT_mem_Ico F hMax t₁) (uOfT_mem_Ico F hMax t₂) (monotone_uOfT F hMax hle)
  · rw [xOfT_of_notMem ht₁]
    exact xOfT_nonneg F hMax t₂

private lemma strictMonoOn_xOfT (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    StrictMonoOn (xOfT F) (activeSet F) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [xOfT_of_mem ht₁, xOfT_of_mem ht₂]
  exact F.strictMonoOn_quantileFn (uOfT_mem_Ico F hMax t₁) (uOfT_mem_Ico F hMax t₂)
    (strictMonoOn_uOfT F hMax ht₁ ht₂ hlt)

private lemma continuousOn_xOfT_activeSet (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    ContinuousOn (xOfT F) (activeSet F) := by
  have hc : ContinuousOn (fun t ↦ F.quantileFn (uOfT F t)) (activeSet F) :=
    F.continuousOn_quantileFn.comp (continuous_uOfT F hMax).continuousOn
      (fun t _ ↦ uOfT_mem_Ico F hMax t)
  exact hc.congr fun t ht ↦ xOfT_of_mem ht

private lemma tendsto_xOfT_atTop (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Tendsto (xOfT F) atTop (𝓝 F.θMax.toReal) := by
  have h1 : Tendsto (fun t ↦ F.quantileFn (uOfT F t)) atTop (𝓝 (F.quantileFn 1)) := by
    have hc : ContinuousWithinAt F.quantileFn (Icc 0 1) 1 :=
      F.continuousOn_quantileFn_Icc hMax.ne 1 ⟨zero_le_one, le_rfl⟩
    refine hc.tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_uOfT_atTop F hMax, Eventually.of_forall fun t ↦ ?_⟩
    have hm := uOfT_mem_Ico F hMax t
    exact ⟨hm.1, hm.2.le⟩
  rw [F.quantileFn_one_of_ne_top hMax.ne] at h1
  refine h1.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  exact (xOfT_of_mem (activeSet_upward (zero_mem_activeSet F hMax) (le_of_lt ht))).symm

private lemma tendsto_xOfT_nhdsGT_lower (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {t₀ : ℝ} (ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal)) :
    Tendsto (xOfT F) (𝓝[>] t₀) (𝓝 F.θMin) := by
  have h1 : Tendsto (fun t ↦ F.quantileFn (uOfT F t)) (𝓝[>] t₀) (𝓝 (F.quantileFn 0)) := by
    have hc : ContinuousWithinAt F.quantileFn (Ico 0 1) 0 :=
      F.continuousOn_quantileFn 0 ⟨le_rfl, zero_lt_one⟩
    refine hc.tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_uOfT_nhdsGT_lower F hMax ht₀,
      Eventually.of_forall fun t ↦ uOfT_mem_Ico F hMax t⟩
  rw [F.quantileFn_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_act : t ∈ activeSet F := by
    change lowerMatchingLimit F.quantileFn < (t : EReal)
    rw [ht₀, EReal.coe_lt_coe_iff]
    exact ht
  exact (xOfT_of_mem ht_act).symm

private lemma lowerMatchingLimit_gt_bot_of_θMin_pos (F : RegularValueDist) (hℓ : 0 < F.θMin) :
    lowerMatchingLimit F.quantileFn ≠ ⊥ := by
  unfold lowerMatchingLimit
  have hlt : ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (1 / (F.quantileFn s * (1 - s))) < ⊤ := by
    calc ∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (1 / (F.quantileFn s * (1 - s)))
        ≤ ∫⁻ _ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (2 / F.θMin) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
          have hs_Ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans (by norm_num)⟩
          have hq_ge : F.θMin ≤ F.quantileFn s := (F.quantileFn_mem_halfOpenSupport hs_Ico).1
          have h1s_ge : (1 / 2 : ℝ) ≤ 1 - s := by linarith [hs.2]
          calc 1 / (F.quantileFn s * (1 - s))
              ≤ 1 / (F.θMin * (1 / 2)) :=
                one_div_le_one_div_of_le (by positivity)
                  (mul_le_mul hq_ge h1s_ge (by norm_num) (hℓ.le.trans hq_ge))
            _ = 2 / F.θMin := by ring
      _ = ENNReal.ofReal (2 / F.θMin) * volume (Ioo (0 : ℝ) (1 / 2)) := by simp
      _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  intro hbot
  rw [EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff] at hbot
  exact hlt.ne hbot

private lemma tendsto_xOfT_atBot (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Tendsto (xOfT F) atBot (𝓝 0) := by
  by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
  · have hℓ : F.θMin = 0 := by
      by_contra hne
      exact lowerMatchingLimit_gt_bot_of_θMin_pos F
        (lt_of_le_of_ne F.θMin_nonneg (Ne.symm hne)) hbot
    have h1 : Tendsto (fun t ↦ F.quantileFn (uOfT F t)) atBot (𝓝 (F.quantileFn 0)) := by
      have hc : ContinuousWithinAt F.quantileFn (Ico 0 1) 0 :=
        F.continuousOn_quantileFn 0 ⟨le_rfl, zero_lt_one⟩
      refine hc.tendsto.comp ?_
      exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_uOfT_atBot F hMax,
        Eventually.of_forall fun t ↦ uOfT_mem_Ico F hMax t⟩
    rw [F.quantileFn_zero, hℓ] at h1
    refine h1.congr fun t ↦ ?_
    exact (xOfT_of_mem (by simp [activeSet, hbot, EReal.bot_lt_coe])).symm
  · have htop := lowerMatchingLimit_ne_top F
    set t₀ := (lowerMatchingLimit F.quantileFn).toReal
    have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_atBot t₀] with t ht
    have hnot : t ∉ activeSet F := by
      change ¬ lowerMatchingLimit F.quantileFn < (t : EReal)
      rw [ht₀, EReal.coe_lt_coe_iff]
      exact not_lt.mpr (mem_Iio.mp ht).le
    exact (xOfT_of_notMem hnot).symm

private lemma continuous_xOfT_of_θMin_zero (F : RegularValueDist) (hMax : F.θMax < ⊤)
    (hℓ : F.θMin = 0) :
    Continuous (xOfT F) := by
  by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
  · have hact : activeSet F = univ := by ext t; simp [activeSet, hbot, EReal.bot_lt_coe]
    rw [← continuousOn_univ, ← hact]
    exact continuousOn_xOfT_activeSet F hMax
  · have htop := lowerMatchingLimit_ne_top F
    set t₀ := (lowerMatchingLimit F.quantileFn).toReal
    have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    have hact : activeSet F = Ioi t₀ := by
      ext t; simp [activeSet, ht₀, EReal.coe_lt_coe_iff]
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hev : xOfT F =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact xOfT_of_notMem (by rw [hact]; exact not_lt.mpr (mem_Iio.mp hs).le)
      exact continuousAt_const.congr hev.symm
    · rw [continuousAt_iff_continuous_left_right]
      have hx0 : xOfT F t₀ = 0 := xOfT_of_notMem (by rw [hact]; exact lt_irrefl t₀)
      refine ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, hx0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (xOfT_of_notMem (by rw [hact]; exact not_lt.mpr (mem_Iic.mp hs))).symm
      · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hx0, ← hℓ]
        exact tendsto_xOfT_nhdsGT_lower F hMax ht₀
    · exact (continuousOn_xOfT_activeSet F hMax).continuousAt
        ((isOpen_activeSet F).mem_nhds (by rw [hact]; exact hgt))

private lemma hasDerivAt_quantileFn (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt F.quantileFn (1 / F.f (F.quantileFn u)) u := by
  have hx := F.quantileFn_mem_interiorInterval hu
  have hcont : ContinuousAt F.quantileFn u :=
    (F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hu)
  have hf := F.hasDerivAt_cdfFn hx
  have hf_ne : F.f (F.quantileFn u) ≠ 0 := (F.f_pos _ hx.1 hx.2).ne'
  have hcomp : F.cdfFn ∘ F.quantileFn =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
    exact F.cdfFn_quantileFn ⟨hw.1.le, hw.2⟩
  exact (HasDerivAt.of_comp_left hcont hf (hasDerivAt_id u) hf_ne hcomp).congr_deriv (by ring)

private lemma hasDerivAt_xOfT (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {t : ℝ} (ht : t ∈ activeSet F) :
    HasDerivAt (xOfT F) (xDeriv F t) t := by
  have hu := (uOfT_spec F hMax ht).1
  have hd_u := hasDerivAt_uOfT F hMax ht
  have hd_q := hasDerivAt_quantileFn F hu
  have hcomp := hd_q.comp t hd_u
  have hev : xOfT F =ᶠ[𝓝 t] fun s ↦ F.quantileFn (uOfT F s) := by
    filter_upwards [(isOpen_activeSet F).mem_nhds ht] with s hs
    exact if_pos hs
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hx : xOfT F t = F.quantileFn (uOfT F t) := xOfT_of_mem ht
  rw [xDeriv_of_mem ht, ← hx]
  ring

private lemma continuousOn_xDeriv_activeSet (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    ContinuousOn (xDeriv F) (activeSet F) := by
  have hc_x := continuousOn_xOfT_activeSet F hMax
  have hc_u : ContinuousOn (uOfT F) (activeSet F) := (continuous_uOfT F hMax).continuousOn
  have hc_f : ContinuousOn (fun t ↦ F.f (xOfT F t)) (activeSet F) :=
    F.f_continuousOn.comp hc_x fun t ht ↦ by
      rw [xOfT_of_mem ht]
      exact F.quantileFn_mem_interiorInterval (uOfT_spec F hMax ht).1
  have hdiv : ContinuousOn (fun t ↦ xOfT F t * (1 - uOfT F t) / F.f (xOfT F t)) (activeSet F) :=
    (hc_x.mul (continuousOn_const.sub hc_u)).div hc_f fun t ht ↦ by
      have hx : xOfT F t ∈ F.interiorInterval := by
        rw [xOfT_of_mem ht]
        exact F.quantileFn_mem_interiorInterval (uOfT_spec F hMax ht).1
      exact (F.f_pos _ hx.1 hx.2).ne'
  exact hdiv.congr fun t ht ↦ xDeriv_of_mem ht

private lemma xDeriv_pos_of_mem (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {t : ℝ} (ht : t ∈ activeSet F) :
    0 < xDeriv F t := by
  rw [xDeriv_of_mem ht]
  have hu := (uOfT_spec F hMax ht).1
  have hx_int : xOfT F t ∈ F.interiorInterval := by
    rw [xOfT_of_mem ht]; exact F.quantileFn_mem_interiorInterval hu
  exact div_pos (mul_pos (xOfT_pos_of_mem F hMax ht) (sub_pos.mpr hu.2))
    (F.f_pos _ hx_int.1 hx_int.2)

private lemma xDeriv_nonneg (F : RegularValueDist) (hMax : F.θMax < ⊤) (t : ℝ) :
    0 ≤ xDeriv F t := by
  by_cases ht : t ∈ activeSet F
  · exact (xDeriv_pos_of_mem F hMax ht).le
  · rw [xDeriv_of_notMem ht]

private lemma measurable_xDeriv (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Measurable (xDeriv F) := by
  classical
  have heq : xDeriv F = (activeSet F).piecewise (xDeriv F) (fun _ ↦ 0) := by
    ext t
    by_cases ht : t ∈ activeSet F
    · rw [piecewise_eq_of_mem _ _ _ ht]
    · rw [piecewise_eq_of_notMem _ _ _ ht, xDeriv_of_notMem ht]
  rw [heq]
  exact (continuousOn_xDeriv_activeSet F hMax).measurable_piecewise continuousOn_const
    (isOpen_activeSet F).measurableSet

private lemma integral_xDeriv_eq_sub_of_mem (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {a b : ℝ} (ha : a ∈ activeSet F) (hab : a ≤ b) :
    ∫ t in a..b, xDeriv F t = xOfT F b - xOfT F a := by
  have hsub : Icc a b ⊆ activeSet F := fun t ht ↦ activeSet_upward ha ht.1
  have hint : IntervalIntegrable (xDeriv F) volume a b := by
    rw [← uIcc_of_le hab] at hsub
    exact ((continuousOn_xDeriv_activeSet F hMax).mono hsub).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((continuousOn_xOfT_activeSet F hMax).mono hsub)
    (fun t ht ↦ hasDerivAt_xOfT F hMax (activeSet_upward ha ht.1.le)) hint

private lemma integrable_xDeriv (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Integrable (xDeriv F) volume ∧ ∫ t : ℝ, xDeriv F t = F.θMax.toReal - F.θMin := by
  have hmeas := measurable_xDeriv F hMax
  have hnn := xDeriv_nonneg F hMax
  have hB : F.θMin < F.θMax.toReal := by
    have hlt : ENNReal.ofReal F.θMin < ENNReal.ofReal F.θMax.toReal := by
      rw [ENNReal.ofReal_toReal hMax.ne]; exact F.θMin_lt_θMax
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg F.θMin_nonneg).mp hlt
  by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
  · have hℓ : F.θMin = 0 := by
      by_contra hne
      exact lowerMatchingLimit_gt_bot_of_θMin_pos F
        (lt_of_le_of_ne F.θMin_nonneg (Ne.symm hne)) hbot
    have hact : ∀ t : ℝ, t ∈ activeSet F := fun t ↦ by simp [activeSet, hbot, EReal.bot_lt_coe]
    let gn : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
      (Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun s ↦ ENNReal.ofReal (xDeriv F s)) t
    have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
      (ENNReal.measurable_ofReal.comp hmeas).indicator measurableSet_Ioc
    have hgn_mono : Monotone gn := fun m n hmn t ↦ by
      by_cases ht : t ∈ Ioc (-(m : ℝ)) (m : ℝ)
      · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        dsimp only [gn]
        rw [indicator_of_mem ht, indicator_of_mem (Ioc_subset_Ioc (by linarith) hmn' ht)]
      · dsimp only [gn]; rw [indicator_of_notMem ht]; exact zero_le
    have hsup_eq : ∀ t : ℝ, (⨆ n, gn n t) = ENNReal.ofReal (xDeriv F t) := fun t ↦ by
      refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ t) ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |t|
      refine le_trans ?_ (le_iSup (fun n ↦ gn n t) N)
      have habs := abs_lt.mp hN
      simp [gn, indicator_of_mem (show t ∈ Ioc (-(N : ℝ)) (N : ℝ) from ⟨habs.1, habs.2.le⟩)]
    have hlint_n : ∀ n : ℕ, ∫⁻ t, gn n t =
        ENNReal.ofReal (xOfT F (n : ℝ) - xOfT F (-(n : ℝ))) := fun n ↦ by
      have hle_n : -(n : ℝ) ≤ (n : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hint_n : IntegrableOn (xDeriv F) (Ioc (-(n : ℝ)) (n : ℝ)) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle_n]
        exact ((continuousOn_xDeriv_activeSet F hMax).mono fun s _ ↦ hact s).intervalIntegrable
      dsimp only [gn]
      rw [lintegral_indicator measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall hnn),
        ← intervalIntegral.integral_of_le hle_n,
        integral_xDeriv_eq_sub_of_mem F hMax (hact _) hle_n]
    have hlim : Tendsto (fun n : ℕ ↦ xOfT F (n : ℝ) - xOfT F (-(n : ℝ))) atTop
        (𝓝 (F.θMax.toReal - F.θMin)) := by
      have h1 := (tendsto_xOfT_atTop F hMax).comp tendsto_natCast_atTop_atTop
      have h2 := (tendsto_xOfT_atBot F hMax).comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      rw [hℓ]
      exact h1.sub h2
    have hlint_eq : ∫⁻ t, ENNReal.ofReal (xDeriv F t) =
        ENNReal.ofReal (F.θMax.toReal - F.θMin) := by
      simp_rw [← hsup_eq]
      rw [lintegral_iSup hgn_meas hgn_mono]
      refine tendsto_nhds_unique
        (tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hgn_mono hmn)) ?_
      simp_rw [hlint_n]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    have hint : Integrable (xDeriv F) volume := by
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have heq : (fun t ↦ ‖xDeriv F t‖ₑ) = fun t ↦ ENNReal.ofReal (xDeriv F t) :=
        funext fun t ↦ Real.enorm_eq_ofReal (hnn t)
      rw [heq, hlint_eq]; exact ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable,
      hlint_eq, ENNReal.toReal_ofReal (sub_pos.mpr hB).le]
  · have htop : lowerMatchingLimit F.quantileFn ≠ ⊤ := by
      intro ht
      have hle : lowerMatchingLimit F.quantileFn ≤ 0 := by
        unfold lowerMatchingLimit
        simpa using EReal.neg_strictAnti.antitone (EReal.coe_ennreal_nonneg _)
      rw [ht] at hle
      exact not_lt_of_ge hle (EReal.coe_lt_top 0)
    set t₀ := (lowerMatchingLimit F.quantileFn).toReal
    have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    have hact_iff : ∀ t : ℝ, t ∈ activeSet F ↔ t₀ < t := fun t ↦ by
      simp [activeSet, ht₀, EReal.coe_lt_coe_iff]
    let an : ℕ → ℝ := fun n ↦ t₀ + 1 / ((n : ℝ) + 1)
    let bn : ℕ → ℝ := fun n ↦ t₀ + (n : ℝ) + 2
    have hab : ∀ n, an n ≤ bn n := fun n ↦ by
      dsimp [an, bn]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    let gn : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
      (Ioc (an n) (bn n)).indicator (fun s ↦ ENNReal.ofReal (xDeriv F s)) t
    have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
      (ENNReal.measurable_ofReal.comp hmeas).indicator measurableSet_Ioc
    have hgn_mono : Monotone gn := fun m n hmn t ↦ by
      by_cases ht : t ∈ Ioc (an m) (bn m)
      · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have ha_le : an n ≤ an m := by
          dsimp [an]
          linarith [one_div_le_one_div_of_le (show (0 : ℝ) < (m : ℝ) + 1 by linarith)
            (show (m : ℝ) + 1 ≤ (n : ℝ) + 1 by linarith)]
        have hb_le : bn m ≤ bn n := by dsimp [bn]; linarith
        dsimp only [gn]
        rw [indicator_of_mem ht, indicator_of_mem (Ioc_subset_Ioc ha_le hb_le ht)]
      · dsimp only [gn]; rw [indicator_of_notMem ht]; exact zero_le
    have hsup_eq : ∀ t : ℝ, (⨆ n, gn n t) = ENNReal.ofReal (xDeriv F t) := fun t ↦ by
      by_cases ht : t₀ < t
      · refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ t) ?_
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / (t - t₀))
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (t - t₀)
        let N := max N₁ N₂
        refine le_trans ?_ (le_iSup (fun n ↦ gn n t) N)
        have ha_lt : an N < t := by
          have hpos : 0 < t - t₀ := sub_pos.mpr ht
          have hgt : 1 / (t - t₀) < (N : ℝ) + 1 := by
            have hle : (N₁ : ℝ) ≤ N := Nat.cast_le.mpr (le_max_left _ _)
            linarith
          have hdiv : 1 / ((N : ℝ) + 1) < t - t₀ :=
            (one_div_lt (by positivity) hpos).mpr (by simpa [one_div] using hgt)
          dsimp [an]; linarith
        have hb_ge : t ≤ bn N := by
          have hle : (N₂ : ℝ) ≤ N := Nat.cast_le.mpr (le_max_right _ _)
          dsimp [bn]; linarith
        simp [gn, indicator_of_mem (show t ∈ Ioc (an N) (bn N) from ⟨ha_lt, hb_ge⟩)]
      · have hzero : xDeriv F t = 0 := xDeriv_of_notMem (by rw [hact_iff]; exact ht)
        rw [hzero, ENNReal.ofReal_zero]
        refine le_antisymm (iSup_le fun n ↦ ?_) zero_le
        by_cases hmem : t ∈ Ioc (an n) (bn n)
        · exfalso; apply ht
          have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
          exact lt_trans (by dsimp [an]; linarith) hmem.1
        · simp [gn, indicator_of_notMem hmem]
    have hlint_n : ∀ n : ℕ, ∫⁻ t, gn n t = ENNReal.ofReal (xOfT F (bn n) - xOfT F (an n)) :=
      fun n ↦ by
        have han_act : an n ∈ activeSet F := by
          rw [hact_iff]; dsimp [an]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        have hint_n : IntegrableOn (xDeriv F) (Ioc (an n) (bn n)) volume := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)]
          have hsub : uIcc (an n) (bn n) ⊆ activeSet F := by
            rw [uIcc_of_le (hab n)]; exact fun s hs ↦ activeSet_upward han_act hs.1
          exact ((continuousOn_xDeriv_activeSet F hMax).mono hsub).intervalIntegrable
        dsimp only [gn]
        rw [lintegral_indicator measurableSet_Ioc,
          ← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall hnn),
          ← intervalIntegral.integral_of_le (hab n),
          integral_xDeriv_eq_sub_of_mem F hMax han_act (hab n)]
    have hlim_a : Tendsto (fun n : ℕ ↦ xOfT F (an n)) atTop (𝓝 F.θMin) := by
      refine (tendsto_xOfT_nhdsGT_lower F hMax ht₀).comp ?_
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [an] using tendsto_const_nhds.add h0
      · change t₀ < an n
        dsimp [an]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hlim_b : Tendsto (fun n : ℕ ↦ xOfT F (bn n)) atTop (𝓝 F.θMax.toReal) := by
      refine (tendsto_xOfT_atTop F hMax).comp ?_
      have heq : bn = fun n : ℕ ↦ (n : ℝ) + (t₀ + 2) := funext fun n ↦ by dsimp [bn]; ring
      rw [heq]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hlint_eq : ∫⁻ t, ENNReal.ofReal (xDeriv F t) =
        ENNReal.ofReal (F.θMax.toReal - F.θMin) := by
      simp_rw [← hsup_eq]
      rw [lintegral_iSup hgn_meas hgn_mono]
      refine tendsto_nhds_unique
        (tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hgn_mono hmn)) ?_
      simp_rw [hlint_n]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim_b.sub hlim_a)
    have hint : Integrable (xDeriv F) volume := by
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have heq : (fun t ↦ ‖xDeriv F t‖ₑ) = fun t ↦ ENNReal.ofReal (xDeriv F t) :=
        funext fun t ↦ Real.enorm_eq_ofReal (hnn t)
      rw [heq, hlint_eq]; exact ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable,
      hlint_eq, ENNReal.toReal_ofReal (sub_pos.mpr hB).le]

private lemma xOfT_sub_eq_jump_add_integral (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {a b : ℝ} (hab : a ≤ b) :
    xOfT F b - xOfT F a =
      (if ¬ lowerMatchingLimit F.quantileFn < (a : EReal) ∧
          lowerMatchingLimit F.quantileFn < (b : EReal) then F.θMin else 0) +
        ∫ t in a..b, xDeriv F t := by
  have hint_all := (integrable_xDeriv F hMax).1
  by_cases ha : a ∈ activeSet F
  · have hb : b ∈ activeSet F := activeSet_upward ha hab
    have hna : ¬ (¬ lowerMatchingLimit F.quantileFn < (a : EReal) ∧
        lowerMatchingLimit F.quantileFn < (b : EReal)) := fun h ↦ h.1 ha
    rw [if_neg hna, zero_add, integral_xDeriv_eq_sub_of_mem F hMax ha hab]
  · by_cases hb : b ∈ activeSet F
    · rw [if_pos ⟨ha, hb⟩, xOfT_of_notMem ha, sub_zero]
      have hbot : lowerMatchingLimit F.quantileFn ≠ ⊥ := by
        intro h
        exact ha (by simp [activeSet, h, EReal.bot_lt_coe])
      have htop := lowerMatchingLimit_ne_top F
      set t₀ := (lowerMatchingLimit F.quantileFn).toReal
      have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
        (EReal.coe_toReal htop hbot).symm
      have hat₀ : a ≤ t₀ := by
        have h : ¬ lowerMatchingLimit F.quantileFn < (a : EReal) := ha
        rw [ht₀, EReal.coe_lt_coe_iff, not_lt] at h
        exact h
      have ht₀b : t₀ < b := by
        have h : lowerMatchingLimit F.quantileFn < (b : EReal) := hb
        rw [ht₀, EReal.coe_lt_coe_iff] at h
        exact h
      have hzero_left : ∫ t in a..t₀, xDeriv F t = 0 := by
        rw [intervalIntegral.integral_of_le hat₀]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        exact xDeriv_of_notMem (by
          change ¬ lowerMatchingLimit F.quantileFn < (t : EReal)
          rw [ht₀, EReal.coe_lt_coe_iff]; exact not_lt.mpr ht.2)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.intervalIntegrable (a := a) (b := t₀))
        (hint_all.intervalIntegrable (a := t₀) (b := b))
      rw [← hsplit, hzero_left, zero_add]
      have hlim_int : Tendsto (fun c ↦ ∫ t in c..b, xDeriv F t) (𝓝[>] t₀)
          (𝓝 (∫ t in t₀..b, xDeriv F t)) := by
        have hc :=
          (intervalIntegral.continuous_primitive (fun u v ↦ hint_all.intervalIntegrable) b).neg
        have hlim : Tendsto (fun c ↦ -∫ t in b..c, xDeriv F t) (𝓝[>] t₀)
            (𝓝 (-∫ t in b..t₀, xDeriv F t)) :=
          (hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        rw [intervalIntegral.integral_symm t₀ b, neg_neg] at hlim
        exact hlim.congr fun c ↦ (intervalIntegral.integral_symm b c).symm
      have hlim_rhs : Tendsto (fun c ↦ ∫ t in c..b, xDeriv F t) (𝓝[>] t₀)
          (𝓝 (xOfT F b - F.θMin)) := by
        have h1 : Tendsto (fun c ↦ xOfT F b - xOfT F c) (𝓝[>] t₀) (𝓝 (xOfT F b - F.θMin)) :=
          tendsto_const_nhds.sub (tendsto_xOfT_nhdsGT_lower F hMax ht₀)
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht₀b] with c hc
        have hc_act : c ∈ activeSet F := by
          change lowerMatchingLimit F.quantileFn < (c : EReal)
          rw [ht₀, EReal.coe_lt_coe_iff]; exact hc.1
        exact (integral_xDeriv_eq_sub_of_mem F hMax hc_act hc.2.le).symm
      have heq_int := tendsto_nhds_unique hlim_int hlim_rhs
      linarith
    · have hnb : ¬ (¬ lowerMatchingLimit F.quantileFn < (a : EReal) ∧
          lowerMatchingLimit F.quantileFn < (b : EReal)) := fun h ↦ hb h.2
      rw [if_neg hnb, zero_add, xOfT_of_notMem ha, xOfT_of_notMem hb, sub_self,
        intervalIntegral.integral_of_le hab]
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      exact xDeriv_of_notMem fun ht_act ↦ hb (activeSet_upward ht_act ht.2)

private lemma xOfT_sub_eq_integral_of_θMin_zero (F : RegularValueDist) (hMax : F.θMax < ⊤)
    (hℓ : F.θMin = 0) {a b : ℝ} (hab : a ≤ b) :
    xOfT F b - xOfT F a = ∫ t in a..b, xDeriv F t := by
  have h := xOfT_sub_eq_jump_add_integral F hMax hab
  rw [hℓ] at h
  simpa using h

/-! ### Survival weight `W_k`, remaining peace probability `P_k`, and conditional peace `p_k` -/

private lemma integrableOn_xOfT_Iic (F : RegularValueDist) (hMax : F.θMax < ⊤) (t : ℝ) :
    IntegrableOn (xOfT F) (Iic t) volume ∧
      ∫ s in Iic t, xOfT F s = -Real.log (1 - uOfT F t) := by
  have hmeas : Measurable (xOfT F) := (monotone_xOfT F hMax).measurable
  have hnn := xOfT_nonneg F hMax
  have h1u_pos : ∀ s, 0 < 1 - uOfT F s := fun s ↦ sub_pos.mpr (uOfT_mem_Ico F hMax s).2
  let L : ℝ → ℝ := fun s ↦ -Real.log (1 - uOfT F s)
  have hL_cont : Continuous L :=
    ((continuous_const.sub (continuous_uOfT F hMax)).log fun s ↦ (h1u_pos s).ne').neg
  have hL_bot : Tendsto L atBot (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ 1 - uOfT F s) atBot (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_uOfT_atBot F hMax)
    simpa [L] using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
  have hL_deriv : ∀ s, s ∈ activeSet F → HasDerivAt L (xOfT F s) s := fun s hs ↦ by
    have hd1 : HasDerivAt (fun r ↦ 1 - uOfT F r) (-(xOfT F s * (1 - uOfT F s))) s :=
      (hasDerivAt_uOfT F hMax hs).const_sub 1
    have hd2 := (hd1.log (h1u_pos s).ne').neg
    refine hd2.congr_deriv ?_
    field_simp [(h1u_pos s).ne']
  have hbad_list : ∃ S : List ℝ, ∀ s, s ∉ S → HasDerivAt L (xOfT F s) s := by
    by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
    · refine ⟨[], fun s _ ↦ hL_deriv s (by simp [activeSet, hbot, EReal.bot_lt_coe])⟩
    · have htop : lowerMatchingLimit F.quantileFn ≠ ⊤ := by
        intro ht
        have hle : lowerMatchingLimit F.quantileFn ≤ 0 := by
          unfold lowerMatchingLimit
          simpa using EReal.neg_strictAnti.antitone (EReal.coe_ennreal_nonneg _)
        rw [ht] at hle
        exact not_lt_of_ge hle (EReal.coe_lt_top 0)
      set t₀ := (lowerMatchingLimit F.quantileFn).toReal
      have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
        (EReal.coe_toReal htop hbot).symm
      refine ⟨[t₀], fun s hs ↦ ?_⟩
      have hne : s ≠ t₀ := by simpa using hs
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hzero : xOfT F s = 0 := xOfT_of_notMem (by
          change ¬ lowerMatchingLimit F.quantileFn < (s : EReal)
          rw [ht₀, EReal.coe_lt_coe_iff]; exact not_lt.mpr hlt.le)
        rw [hzero]
        have hev : L =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlt] with r hr
          have hr_not : r ∉ activeSet F := by
            change ¬ lowerMatchingLimit F.quantileFn < (r : EReal)
            rw [ht₀, EReal.coe_lt_coe_iff]; exact not_lt.mpr (mem_Iio.mp hr).le
          dsimp only [L]
          rw [uOfT_of_notMem hr_not, sub_zero, Real.log_one, neg_zero]
        exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
      · exact hL_deriv s (by simp [activeSet, ht₀, EReal.coe_lt_coe_iff, hgt])
  obtain ⟨S, hS⟩ := hbad_list
  have hftc : ∀ a ≤ t, ∫ s in a..t, xOfT F s = L t - L a := fun a hat ↦ by
    have hiv : IntervalIntegrable (xOfT F) volume a t :=
      (intervalIntegrable_const (c := F.θMax.toReal)).mono_fun' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by
          dsimp only; rw [Real.norm_of_nonneg (hnn s)]; exact xOfT_le_θMax F hMax s)
    exact integral_eq_sub_of_hasDerivAt_off_list hat hL_cont.continuousOn hiv S
      (fun s _ hns ↦ hS s hns)
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n s ↦
    (Ioc (t - (n : ℝ)) t).indicator (fun r ↦ ENNReal.ofReal (xOfT F r)) s
  have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
    (ENNReal.measurable_ofReal.comp hmeas).indicator measurableSet_Ioc
  have hgn_mono : Monotone gn := fun m n hmn s ↦ by
    by_cases hs : s ∈ Ioc (t - (m : ℝ)) t
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      dsimp only [gn]
      rw [indicator_of_mem hs, indicator_of_mem (Ioc_subset_Ioc_left (by linarith) hs)]
    · dsimp only [gn]; rw [indicator_of_notMem hs]; exact zero_le
  have hsup_eq : ∀ s ∈ Iic t, (⨆ n, gn n s) = ENNReal.ofReal (xOfT F s) := fun s hs ↦ by
    refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ s) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (t - s)
    refine le_trans ?_ (le_iSup (fun n ↦ gn n s) N)
    simp [gn, indicator_of_mem (show s ∈ Ioc (t - (N : ℝ)) t from ⟨by linarith, hs⟩)]
  have hlint_n : ∀ n : ℕ, ∫⁻ s in Iic t, gn n s = ENNReal.ofReal (L t - L (t - (n : ℝ))) :=
    fun n ↦ by
    have hle : t - (n : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hinter : Ioc (t - (n : ℝ)) t ∩ Iic t = Ioc (t - (n : ℝ)) t :=
      inter_eq_left.mpr Ioc_subset_Iic_self
    have hint_n : IntegrableOn (xOfT F) (Ioc (t - (n : ℝ)) t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
        ((intervalIntegrable_const (c := F.θMax.toReal)).mono_fun' hmeas.aestronglyMeasurable
          (Eventually.of_forall fun s ↦ by
            dsimp only; rw [Real.norm_of_nonneg (hnn s)]; exact xOfT_le_θMax F hMax s))
    dsimp only [gn]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hinter,
      ← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall hnn),
      ← intervalIntegral.integral_of_le hle, hftc _ hle]
  have hlim_L : Tendsto (fun n : ℕ ↦ L t - L (t - (n : ℝ))) atTop (𝓝 (L t)) := by
    have hsub : Tendsto (fun n : ℕ ↦ t - (n : ℝ)) atTop atBot := by
      have : (fun n : ℕ ↦ t - (n : ℝ)) = fun n : ℕ ↦ t + -(n : ℝ) := by ext n; ring
      rw [this]
      exact tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub (hL_bot.comp hsub)
  have hlint_eq : ∫⁻ s in Iic t, ENNReal.ofReal (xOfT F s) = ENNReal.ofReal (L t) := by
    rw [setLIntegral_congr_fun measurableSet_Iic fun s hs ↦ (hsup_eq s hs).symm,
      lintegral_iSup hgn_meas hgn_mono]
    refine tendsto_nhds_unique
      (tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hgn_mono hmn)) ?_
    simp_rw [hlint_n]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_L
  have hLt_nn : 0 ≤ L t := by
    dsimp [L]
    exact neg_nonneg.mpr (Real.log_nonpos (h1u_pos t).le (by linarith [(uOfT_mem_Ico F hMax t).1]))
  have hint : IntegrableOn (xOfT F) (Iic t) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (fun s ↦ ‖xOfT F s‖ₑ) = fun s ↦ ENNReal.ofReal (xOfT F s) :=
      funext fun s ↦ Real.enorm_eq_ofReal (hnn s)
    rw [heq, hlint_eq]; exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable,
    hlint_eq, ENNReal.toReal_ofReal hLt_nn]

private lemma integrableOn_xOfT_mul_Iic (F : RegularValueDist) (hMax : F.θMax < ⊤)
    (k t : ℝ) :
    IntegrableOn (fun s ↦ xOfT F (s - k) * xOfT F s) (Iic t) volume := by
  have hmeas : Measurable (fun s ↦ xOfT F (s - k) * xOfT F s) :=
    ((monotone_xOfT F hMax).measurable.comp (measurable_id.sub measurable_const)).mul
      (monotone_xOfT F hMax).measurable
  refine ((integrableOn_xOfT_Iic F hMax t).1.const_mul F.θMax.toReal).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (mul_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _))]
  exact mul_le_mul_of_nonneg_right (xOfT_le_θMax F hMax _) (xOfT_nonneg F hMax _)

private def weightW (F : RegularValueDist) (k t : ℝ) : ℝ :=
  (1 - uOfT F (t - k)) * (1 - uOfT F t) *
    Real.exp (-∫ s in Iic t, xOfT F (s - k) * xOfT F s)

private def peaceTailP (F : RegularValueDist) (k t : ℝ) : ℝ :=
  ∫ s in Ioi t, (xOfT F (s - k) + xOfT F s) * weightW F k s

private def condPeaceP (F : RegularValueDist) (k t : ℝ) : ℝ :=
  peaceTailP F k t / weightW F k t

private def peaceShiftG (F : RegularValueDist) (k : ℝ) : ℝ :=
  shiftedPeaceProb expTech F F k

private lemma integrableOn_xOfT_sub_Iic (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    IntegrableOn (fun s ↦ xOfT F (s - k)) (Iic t) volume ∧
      ∫ s in Iic t, xOfT F (s - k) = -Real.log (1 - uOfT F (t - k)) := by
  have h := integrableOn_xOfT_Iic F hMax (t - k)
  have hind : (Iic t).indicator (fun s ↦ xOfT F (s - k)) =
      fun s ↦ (Iic (t - k)).indicator (xOfT F) (s - k) := by
    ext s; by_cases hs : s ≤ t <;> simp [hs]
  have hint : Integrable ((Iic t).indicator (fun s ↦ xOfT F (s - k))) volume := by
    rw [hind]
    exact ((integrable_indicator_iff measurableSet_Iic).mpr h.1).comp_sub_right k
  refine ⟨(integrable_indicator_iff measurableSet_Iic).mp hint, ?_⟩
  rw [← integral_indicator measurableSet_Iic, hind,
    integral_sub_right_eq_self ((Iic (t - k)).indicator (xOfT F)) k,
    integral_indicator measurableSet_Iic, h.2]

private lemma tendsto_integral_Ioi_atBot {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun t : ℝ ↦ ∫ s in Ioi t, f s) atBot (𝓝 (∫ s : ℝ, f s)) := by
  have hunion : (⋃ n : ℝ, Ioi (-n)) = univ := by
    ext x; simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]; exact ⟨-x + 1, by linarith⟩
  have h1 := tendsto_setIntegral_of_monotone (f := f) (μ := volume)
    (s := fun n : ℝ ↦ Ioi (-n)) (fun _ ↦ measurableSet_Ioi)
    (fun a b hab ↦ Ioi_subset_Ioi (neg_le_neg hab)) (by rw [hunion]; exact hf.integrableOn)
  rw [hunion, setIntegral_univ] at h1
  exact (h1.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp

private lemma weightW_eq_exp_neg_integral (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    weightW F k t =
      Real.exp (-∫ s in Iic t, (xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s)) := by
  have h1 := integrableOn_xOfT_sub_Iic F hMax k t
  have h2 := integrableOn_xOfT_Iic F hMax t
  have h3 := integrableOn_xOfT_mul_Iic F hMax k t
  have h12 : IntegrableOn (fun s ↦ xOfT F (s - k) + xOfT F s) (Iic t) volume := h1.1.add h2.1
  rw [integral_add h12 h3, integral_add h1.1 h2.1, h1.2, h2.2]
  have hpos1 : 0 < 1 - uOfT F (t - k) := sub_pos.mpr (uOfT_mem_Ico F hMax (t - k)).2
  have hpos2 : 0 < 1 - uOfT F t := sub_pos.mpr (uOfT_mem_Ico F hMax t).2
  unfold weightW
  rw [show -(-Real.log (1 - uOfT F (t - k)) + -Real.log (1 - uOfT F t) +
      ∫ s in Iic t, xOfT F (s - k) * xOfT F s) =
      Real.log (1 - uOfT F (t - k)) + Real.log (1 - uOfT F t) +
      (-∫ s in Iic t, xOfT F (s - k) * xOfT F s) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hpos1, Real.exp_log hpos2]

private lemma weightW_pos (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    0 < weightW F k t := by
  rw [weightW_eq_exp_neg_integral F hMax k t]
  exact Real.exp_pos _

private lemma weightW_le_one (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    weightW F k t ≤ 1 := by
  rw [weightW_eq_exp_neg_integral F hMax k t, Real.exp_le_one_iff, neg_nonpos]
  refine setIntegral_nonneg measurableSet_Iic fun s _ ↦ ?_
  have h1 := xOfT_nonneg F hMax (s - k)
  have h2 := xOfT_nonneg F hMax s
  nlinarith

private lemma weightW_le_one_sub_uOfT (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    weightW F k t ≤ 1 - uOfT F t := by
  unfold weightW
  have h1 : 1 - uOfT F (t - k) ≤ 1 := by linarith [(uOfT_mem_Ico F hMax (t - k)).1]
  have h2 : 0 ≤ 1 - uOfT F t := sub_nonneg.mpr (uOfT_mem_Ico F hMax t).2.le
  have h3 : Real.exp (-∫ s in Iic t, xOfT F (s - k) * xOfT F s) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact setIntegral_nonneg measurableSet_Iic fun s _ ↦
      mul_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _)
  have h4 : (1 - uOfT F (t - k)) * (1 - uOfT F t) ≤ 1 - uOfT F t :=
    mul_le_of_le_one_left h2 h1
  nlinarith [Real.exp_pos (-∫ s in Iic t, xOfT F (s - k) * xOfT F s)]

private lemma weightW_exp_decay (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    weightW F k t ≤ Real.exp (-F.quantileFn (1 / 2) * t) := by
  refine (weightW_le_one_sub_uOfT F hMax k t).trans ?_
  have h1u : 1 - uOfT F t = Real.exp (-∫ s in Iic t, xOfT F s) := by
    rw [(integrableOn_xOfT_Iic F hMax t).2, neg_neg,
      Real.exp_log (sub_pos.mpr (uOfT_mem_Ico F hMax t).2)]
  rw [h1u]
  refine Real.exp_le_exp.mpr ?_
  have hq0 : xOfT F 0 = F.quantileFn (1 / 2) := by
    rw [xOfT_of_mem (zero_mem_activeSet F hMax), uOfT_zero F hMax]
  have hge : F.quantileFn (1 / 2) * t ≤ ∫ s in Iic t, xOfT F s := by
    have hconst : F.quantileFn (1 / 2) * t = ∫ _ in Ioc (0 : ℝ) t, F.quantileFn (1 / 2) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht, mul_comm]
    rw [hconst]
    calc ∫ _ in Ioc (0 : ℝ) t, F.quantileFn (1 / 2)
        ≤ ∫ s in Ioc (0 : ℝ) t, xOfT F s := by
          refine setIntegral_mono_on
            (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            ((integrableOn_xOfT_Iic F hMax t).1.mono_set Ioc_subset_Iic_self)
            measurableSet_Ioc fun s hs ↦ ?_
          rw [← hq0]
          exact monotone_xOfT F hMax hs.1.le
      _ ≤ ∫ s in Iic t, xOfT F s :=
          setIntegral_mono_set (integrableOn_xOfT_Iic F hMax t).1
            (Eventually.of_forall fun s ↦ xOfT_nonneg F hMax s)
            Ioc_subset_Iic_self.eventuallyLE
  linarith

private lemma antitone_weightW (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    Antitone (weightW F k) := by
  intro t₁ t₂ hle
  rw [weightW_eq_exp_neg_integral F hMax k t₁, weightW_eq_exp_neg_integral F hMax k t₂]
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hint_t₂ : IntegrableOn (fun s ↦ xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s)
      (Iic t₂) volume :=
    ((integrableOn_xOfT_sub_Iic F hMax k t₂).1.add (integrableOn_xOfT_Iic F hMax t₂).1).add
      (integrableOn_xOfT_mul_Iic F hMax k t₂)
  exact setIntegral_mono_set hint_t₂
    (Eventually.of_forall fun s ↦ by
      change 0 ≤ xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s
      have h1 := xOfT_nonneg F hMax (s - k)
      have h2 := xOfT_nonneg F hMax s
      nlinarith)
    (Iic_subset_Iic.mpr hle).eventuallyLE

private lemma continuous_weightW (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    Continuous (weightW F k) := by
  unfold weightW
  refine ((continuous_const.sub ((continuous_uOfT F hMax).comp
    (continuous_id.sub continuous_const))).mul
    (continuous_const.sub (continuous_uOfT F hMax))).mul ?_
  refine Real.continuous_exp.comp (Continuous.neg ?_)
  rw [continuous_iff_continuousAt]
  intro t
  have heq : (fun r ↦ ∫ s in Iic r, xOfT F (s - k) * xOfT F s) =
      fun r ↦ (∫ s in Iic t, xOfT F (s - k) * xOfT F s) +
        ∫ s in t..r, xOfT F (s - k) * xOfT F s := by
    ext r
    have hmeas : Measurable (fun s ↦ xOfT F (s - k) * xOfT F s) :=
      ((monotone_xOfT F hMax).measurable.comp (measurable_id.sub measurable_const)).mul
        (monotone_xOfT F hMax).measurable
    have hiv : ∀ a b, IntervalIntegrable (fun s ↦ xOfT F (s - k) * xOfT F s) volume a b :=
      fun a b ↦ (intervalIntegrable_const (c := F.θMax.toReal ^ 2)).mono_fun'
        hmeas.aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by
          dsimp only
          rw [Real.norm_of_nonneg (mul_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _))]
          nlinarith [xOfT_nonneg F hMax (s - k), xOfT_nonneg F hMax s,
            xOfT_le_θMax F hMax (s - k), xOfT_le_θMax F hMax s])
    rcases le_total t r with htr | hrt
    · have hunion : Iic r = Iic t ∪ Ioc t r := (Iic_union_Ioc_eq_Iic htr).symm
      rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrableOn_xOfT_mul_Iic F hMax k t)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le htr).mp (hiv t r)),
        intervalIntegral.integral_of_le htr]
    · have hunion : Iic t = Iic r ∪ Ioc r t := (Iic_union_Ioc_eq_Iic hrt).symm
      rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrableOn_xOfT_mul_Iic F hMax k r)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mp (hiv r t)),
        intervalIntegral.integral_symm r t, intervalIntegral.integral_of_le hrt]
      ring
  rw [heq]
  have hmeas : Measurable (fun s ↦ xOfT F (s - k) * xOfT F s) :=
    ((monotone_xOfT F hMax).measurable.comp (measurable_id.sub measurable_const)).mul
      (monotone_xOfT F hMax).measurable
  have hiv : ∀ a b, IntervalIntegrable (fun s ↦ xOfT F (s - k) * xOfT F s) volume a b :=
    fun a b ↦ (intervalIntegrable_const (c := F.θMax.toReal ^ 2)).mono_fun'
      hmeas.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _))]
        nlinarith [xOfT_nonneg F hMax (s - k), xOfT_nonneg F hMax s,
          xOfT_le_θMax F hMax (s - k), xOfT_le_θMax F hMax s])
  exact (continuous_const.add (intervalIntegral.continuous_primitive hiv t)).continuousAt

private lemma tendsto_weightW_atBot (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    Tendsto (weightW F k) atBot (𝓝 1) := by
  unfold weightW
  have h1 : Tendsto (fun t ↦ 1 - uOfT F (t - k)) atBot (𝓝 1) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - k) atBot atBot :=
      tendsto_id.atBot_add tendsto_const_nhds
    simpa using tendsto_const_nhds.sub ((tendsto_uOfT_atBot F hMax).comp hsub)
  have h2 : Tendsto (fun t ↦ 1 - uOfT F t) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_uOfT_atBot F hMax)
  have h3 : Tendsto (fun t ↦ ∫ s in Iic t, xOfT F (s - k) * xOfT F s) atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ ↦ (0 : ℝ)) (h := fun t ↦ F.θMax.toReal * (-Real.log (1 - uOfT F t)))
      tendsto_const_nhds ?_ ?_ ?_
    · have hlog : Tendsto (fun t ↦ -Real.log (1 - uOfT F t)) atBot (𝓝 0) := by
        simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).neg
      simpa using hlog.const_mul F.θMax.toReal
    · intro t
      exact setIntegral_nonneg measurableSet_Iic fun s _ ↦
        mul_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _)
    · intro t
      dsimp only
      rw [← (integrableOn_xOfT_Iic F hMax t).2, ← integral_const_mul]
      exact setIntegral_mono_on (integrableOn_xOfT_mul_Iic F hMax k t)
        ((integrableOn_xOfT_Iic F hMax t).1.const_mul F.θMax.toReal) measurableSet_Iic
        fun s _ ↦ mul_le_mul_of_nonneg_right (xOfT_le_θMax F hMax _) (xOfT_nonneg F hMax _)
  have h4 : Tendsto (fun t ↦ Real.exp (-∫ s in Iic t, xOfT F (s - k) * xOfT F s)) atBot (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h3.neg
  simpa using (h1.mul h2).mul h4

private lemma tendsto_weightW_atTop (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    Tendsto (weightW F k) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ 1 - uOfT F t) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_uOfT_atTop F hMax)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t ↦ (weightW_pos F hMax k t).le)
    (Eventually.of_forall fun t ↦ weightW_le_one_sub_uOfT F hMax k t)

private lemma hasDerivAt_weightW (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ)
    (h1 : ContinuousAt (xOfT F) (t - k)) (h2 : ContinuousAt (xOfT F) t) :
    HasDerivAt (weightW F k)
      (-(xOfT F (t - k) + xOfT F t + xOfT F (t - k) * xOfT F t) * weightW F k t) t := by
  let f : ℝ → ℝ := fun s ↦ xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s
  have h1c : ContinuousAt (fun s ↦ xOfT F (s - k)) t :=
    ContinuousAt.comp (f := fun s ↦ s - k) h1 (continuousAt_id.sub continuousAt_const)
  have hf_cont : ContinuousAt f t := (h1c.add h2).add (h1c.mul h2)
  have hf_meas : Measurable f := by
    have hm := (monotone_xOfT F hMax).measurable
    exact ((hm.comp (measurable_id.sub measurable_const)).add hm).add
      ((hm.comp (measurable_id.sub measurable_const)).mul hm)
  have hf_iv : ∀ a b, IntervalIntegrable f volume a b := fun a b ↦
    (intervalIntegrable_const (c := 2 * F.θMax.toReal + F.θMax.toReal ^ 2)).mono_fun'
      hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        dsimp only
        have hx1 := xOfT_nonneg F hMax (s - k)
        have hx2 := xOfT_nonneg F hMax s
        have hb1 := xOfT_le_θMax F hMax (s - k)
        have hb2 := xOfT_le_θMax F hMax s
        rw [Real.norm_of_nonneg (by dsimp [f]; nlinarith)]
        dsimp [f]; nlinarith)
  have hf_Iic : ∀ r, IntegrableOn f (Iic r) volume := fun r ↦
    ((integrableOn_xOfT_sub_Iic F hMax k r).1.add (integrableOn_xOfT_Iic F hMax r).1).add
      (integrableOn_xOfT_mul_Iic F hMax k r)
  have hI_eq : (fun r ↦ ∫ s in Iic r, f s) =
      fun r ↦ (∫ s in Iic t, f s) + ∫ s in t..r, f s := by
    ext r
    rcases le_total t r with htr | hrt
    · rw [← Iic_union_Ioc_eq_Iic htr,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hf_Iic t)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le htr).mp (hf_iv t r)),
        intervalIntegral.integral_of_le htr]
    · rw [← Iic_union_Ioc_eq_Iic hrt,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hf_Iic r)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mp (hf_iv r t)),
        intervalIntegral.integral_symm r t, intervalIntegral.integral_of_le hrt]
      ring
  have hd_prim : HasDerivAt (fun r ↦ ∫ s in t..r, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf_iv t t)
      hf_meas.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont
  have hd_I : HasDerivAt (fun r ↦ ∫ s in Iic r, f s) (f t) t := by
    rw [hI_eq]
    simpa using hd_prim.const_add (∫ s in Iic t, f s)
  have hW_eq : weightW F k = fun r ↦ Real.exp (-∫ s in Iic r, f s) :=
    funext fun r ↦ weightW_eq_exp_neg_integral F hMax k r
  rw [hW_eq]
  refine (hd_I.neg.exp).congr_deriv ?_
  change Real.exp (-∫ s in Iic t, f s) * (-f t) = _
  dsimp only [f]
  ring

private lemma continuousAt_xOfT_off_list (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    ∃ S : List ℝ, ∀ t, t ∉ S → ContinuousAt (xOfT F) t := by
  by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
  · refine ⟨[], fun t _ ↦ (continuousOn_xOfT_activeSet F hMax).continuousAt
      ((isOpen_activeSet F).mem_nhds (by simp [activeSet, hbot, EReal.bot_lt_coe]))⟩
  · have htop : lowerMatchingLimit F.quantileFn ≠ ⊤ := by
      intro ht
      have hle : lowerMatchingLimit F.quantileFn ≤ 0 := by
        unfold lowerMatchingLimit
        simpa using EReal.neg_strictAnti.antitone (EReal.coe_ennreal_nonneg _)
      rw [ht] at hle
      exact not_lt_of_ge hle (EReal.coe_lt_top 0)
    set t₀ := (lowerMatchingLimit F.quantileFn).toReal
    have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    refine ⟨[t₀], fun t ht ↦ ?_⟩
    have hne : t ≠ t₀ := by simpa using ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : xOfT F =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact xOfT_of_notMem (by
          change ¬ lowerMatchingLimit F.quantileFn < (s : EReal)
          rw [ht₀, EReal.coe_lt_coe_iff]; exact not_lt.mpr (mem_Iio.mp hs).le)
      exact continuousAt_const.congr hev.symm
    · exact (continuousOn_xOfT_activeSet F hMax).continuousAt
        ((isOpen_activeSet F).mem_nhds (by simp [activeSet, ht₀, EReal.coe_lt_coe_iff, hgt]))

private lemma integrable_rate_mul_weightW (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    Integrable (fun s ↦ (xOfT F (s - k) + xOfT F s) * weightW F k s) volume ∧
      Integrable (fun s ↦ xOfT F (s - k) * xOfT F s * weightW F k s) volume := by
  have hm := (monotone_xOfT F hMax).measurable
  have hW_meas := (continuous_weightW F hMax k).measurable
  have hq_pos : 0 < F.quantileFn (1 / 2) :=
    F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval ⟨by norm_num, by norm_num⟩).1
  have hexp_int :
      IntegrableOn (fun s ↦ Real.exp (-F.quantileFn (1 / 2) * s)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h1_Iic : IntegrableOn (fun s ↦ xOfT F (s - k)) (Iic (0 : ℝ)) volume :=
    (integrableOn_xOfT_sub_Iic F hMax k 0).1
  have h2_Iic : IntegrableOn (xOfT F) (Iic (0 : ℝ)) volume :=
    (integrableOn_xOfT_Iic F hMax 0).1
  have hsplit : ∀ {g : ℝ → ℝ}, IntegrableOn g (Iic (0 : ℝ)) volume →
      IntegrableOn g (Ioi (0 : ℝ)) volume → Integrable g volume := fun hle hgt ↦ by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hle.union hgt
  refine ⟨hsplit ?_ ?_, hsplit ?_ ?_⟩
  · refine (h1_Iic.add h2_Iic).mono'
      (((hm.comp (measurable_id.sub measurable_const)).add hm).mul hW_meas).aestronglyMeasurable ?_
    filter_upwards with s
    have hnn : 0 ≤ xOfT F (s - k) + xOfT F s :=
      add_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _)
    rw [Real.norm_of_nonneg (mul_nonneg hnn (weightW_pos F hMax k s).le)]
    exact mul_le_of_le_one_right hnn (weightW_le_one F hMax k s)
  · refine (hexp_int.const_mul (2 * F.θMax.toReal)).mono'
      (((hm.comp (measurable_id.sub measurable_const)).add hm).mul hW_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hnn : 0 ≤ xOfT F (s - k) + xOfT F s :=
      add_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _)
    rw [Real.norm_of_nonneg (mul_nonneg hnn (weightW_pos F hMax k s).le)]
    have hsum : xOfT F (s - k) + xOfT F s ≤ 2 * F.θMax.toReal := by
      linarith [xOfT_le_θMax F hMax (s - k), xOfT_le_θMax F hMax s]
    exact mul_le_mul hsum (weightW_exp_decay F hMax k hs.le) (weightW_pos F hMax k s).le
      (by linarith [toReal_θMax_pos F hMax])
  · refine (integrableOn_xOfT_mul_Iic F hMax k 0).mono'
      (((hm.comp (measurable_id.sub measurable_const)).mul hm).mul
        hW_meas).aestronglyMeasurable ?_
    filter_upwards with s
    have hnn : 0 ≤ xOfT F (s - k) * xOfT F s :=
      mul_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _)
    rw [Real.norm_of_nonneg (mul_nonneg hnn (weightW_pos F hMax k s).le)]
    exact mul_le_of_le_one_right hnn (weightW_le_one F hMax k s)
  · refine (hexp_int.const_mul (F.θMax.toReal ^ 2)).mono'
      (((hm.comp (measurable_id.sub measurable_const)).mul hm).mul
        hW_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hnn : 0 ≤ xOfT F (s - k) * xOfT F s :=
      mul_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _)
    rw [Real.norm_of_nonneg (mul_nonneg hnn (weightW_pos F hMax k s).le)]
    have hprod : xOfT F (s - k) * xOfT F s ≤ F.θMax.toReal ^ 2 := by
      nlinarith [xOfT_nonneg F hMax (s - k), xOfT_nonneg F hMax s,
        xOfT_le_θMax F hMax (s - k), xOfT_le_θMax F hMax s]
    exact mul_le_mul hprod (weightW_exp_decay F hMax k hs.le) (weightW_pos F hMax k s).le
      (sq_nonneg _)

private lemma integral_total_rate_Ioi (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    ∫ s in Ioi t, (xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s) * weightW F k s =
      weightW F k t := by
  let f : ℝ → ℝ := fun s ↦ (xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s) * weightW F k s
  have hint_all : Integrable f volume := by
    have h := integrable_rate_mul_weightW F hMax k
    have heq : f = fun s ↦ (xOfT F (s - k) + xOfT F s) * weightW F k s +
        xOfT F (s - k) * xOfT F s * weightW F k s := funext fun s ↦ by dsimp [f]; ring
    rw [heq]; exact h.1.add h.2
  obtain ⟨S, hS⟩ := continuousAt_xOfT_off_list F hMax
  let S' := S ++ S.map (· + k)
  have hftc : ∀ b ≥ t, ∫ s in t..b, f s = weightW F k t - weightW F k b := fun b hbt ↦ by
    have h := integral_eq_sub_of_hasDerivAt_off_list (f := fun s ↦ -weightW F k s) (f' := f)
      hbt (continuous_weightW F hMax k).neg.continuousOn hint_all.intervalIntegrable S'
      fun s _ hns ↦ by
        have hs1 : s - k ∉ S := fun hm ↦ hns (List.mem_append_right _
          (List.mem_map.mpr ⟨s - k, hm, by ring⟩))
        have hs2 : s ∉ S := fun hm ↦ hns (List.mem_append_left _ hm)
        exact ((hasDerivAt_weightW F hMax k s (hS _ hs1) (hS _ hs2)).neg).congr_deriv
          (by dsimp [f]; ring)
    linarith
  have hlim1 : Tendsto (fun b ↦ ∫ s in t..b, f s) atTop (𝓝 (∫ s in Ioi t, f s)) :=
    intervalIntegral_tendsto_integral_Ioi t hint_all.integrableOn tendsto_id
  have hlim2 : Tendsto (fun b ↦ ∫ s in t..b, f s) atTop (𝓝 (weightW F k t)) := by
    have h : Tendsto (fun b ↦ weightW F k t - weightW F k b) atTop (𝓝 (weightW F k t)) := by
      simpa using tendsto_const_nhds.sub (tendsto_weightW_atTop F hMax k)
    exact h.congr' (by filter_upwards [Ici_mem_atTop t] with b hb using (hftc b hb).symm)
  exact tendsto_nhds_unique hlim1 hlim2

private lemma integral_total_rate_univ (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    ∫ s : ℝ, (xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s) * weightW F k s = 1 := by
  let f : ℝ → ℝ := fun s ↦ (xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s) * weightW F k s
  have hint_all : Integrable f volume := by
    have h := integrable_rate_mul_weightW F hMax k
    have heq : f = fun s ↦ (xOfT F (s - k) + xOfT F s) * weightW F k s +
        xOfT F (s - k) * xOfT F s * weightW F k s := funext fun s ↦ by dsimp [f]; ring
    rw [heq]; exact h.1.add h.2
  have hlim1 : Tendsto (fun t ↦ ∫ s in Ioi t, f s) atBot (𝓝 (∫ s : ℝ, f s)) :=
    tendsto_integral_Ioi_atBot hint_all
  have hlim2 : Tendsto (fun t ↦ ∫ s in Ioi t, f s) atBot (𝓝 1) := by
    dsimp only [f]
    simp_rw [integral_total_rate_Ioi F hMax k]
    exact tendsto_weightW_atBot F hMax k
  exact tendsto_nhds_unique hlim1 hlim2

private lemma peaceShiftG_eq_integral_add (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {k : ℝ} (hk : 0 ≤ k) :
    peaceShiftG F k = ∫ s : ℝ, (xOfT F (s - k) + xOfT F s) * weightW F k s := by
  let Q := F.quantileFn
  have hadm := isAdmissibleShift_self_of_θMax_lt_top F hMax k
  have hprops := admissibleShift_props F F hadm
  have hu₀_zero : shiftedLowestRank₁ Q Q k = 0 := by
    have hu₀_Ico : shiftedLowestRank₁ Q Q k ∈ Ico (0 : ℝ) 1 := hprops.1
    refine le_antisymm ?_ hu₀_Ico.1
    by_contra hpos
    push Not at hpos
    let u := shiftedLowestRank₁ Q Q k / 2
    have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hpos, by dsimp [u]; linarith [hu₀_Ico.2]⟩
    have hact := matchingIndex_mem_activeSet F hMax hu_01
    have hlt : lowerMatchingLimit Q < ((matchingIndex Q u + k : ℝ) : EReal) :=
      activeSet_upward hact (by linarith)
    have hmem : u ∈ Ioo (shiftedLowestRank₁ Q Q k) 1 := (hprops.2.2.2.1 u hu_01).mp hlt
    dsimp [u] at hmem
    linarith [hmem.1]
  have hdis := (lemmaDisasterFormula F F k hadm expTech expTech).2.1
  change 1 - peaceShiftG F k =
    ∫ u in shiftedLowestRank₁ Q Q k..1,
      (1 - shiftedRankMatch Q Q k u) * Q (shiftedRankMatch Q Q k u) *
        Real.exp (-shiftedExposure₁ Q Q k u) at hdis
  rw [hu₀_zero, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hdis
  -- Change of variables u = uOfT F (t - k) on T_k := {t | t - k ∈ activeSet F}
  let Tk : Set ℝ := {t : ℝ | t - k ∈ activeSet F}
  have hTk_meas : MeasurableSet Tk :=
    (isOpen_activeSet F).measurableSet.preimage (measurable_id.sub measurable_const)
  have hmatch_t : ∀ t ∈ Tk, shiftedRankMatch Q Q k (uOfT F (t - k)) = uOfT F t := by
    intro t ht
    have ht_act : t ∈ activeSet F := activeSet_upward ht (by linarith)
    have hu_mem : uOfT F (t - k) ∈ Ioo (shiftedLowestRank₁ Q Q k) 1 := by
      rw [hu₀_zero]; exact (uOfT_spec F hMax ht).1
    have hspec := hprops.2.2.2.2.1 (uOfT F (t - k)) hu_mem
    have hidx : matchingIndex Q (uOfT F t) = matchingIndex Q (uOfT F (t - k)) + k := by
      rw [(uOfT_spec F hMax ht_act).2.1, (uOfT_spec F hMax ht).2.1]; ring
    exact (hspec.2.2 (uOfT F t) (uOfT_spec F hMax ht_act).1 hidx).symm
  have hZ_eq : ∀ t ∈ Tk,
      shiftedExposure₁ Q Q k (uOfT F (t - k)) = ∫ s in Iic t, xOfT F (s - k) * xOfT F s := by
    intro t ht
    have hu_mem := (uOfT_spec F hMax ht).1
    rw [shiftedExposure₁, hu₀_zero, if_neg (not_le_of_gt hu_mem.1),
      intervalIntegral.integral_of_le hu_mem.1.le, integral_Ioc_eq_integral_Ioo]
    let St : Set ℝ := Tk ∩ Iio t
    have hSt_meas : MeasurableSet St := hTk_meas.inter measurableSet_Iio
    have himg : (fun s ↦ uOfT F (s - k)) '' St = Ioo (0 : ℝ) (uOfT F (t - k)) := by
      ext r
      refine ⟨?_, fun hr ↦ ?_⟩
      · rintro ⟨s, ⟨hs, hst⟩, rfl⟩
        have hst' : s < t := hst
        exact ⟨(uOfT_spec F hMax hs).1.1,
          strictMonoOn_uOfT F hMax hs ht (by linarith)⟩
      · have hr_01 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hu_mem.2⟩
        let s := matchingIndex Q r + k
        have hs_sub : s - k ∈ activeSet F := by
          simpa [s] using matchingIndex_mem_activeSet F hMax hr_01
        have hst : s < t := by
          have hidx_lt := strictMonoOn_matchingIndex' F hr_01 hu_mem hr.2
          rw [(uOfT_spec F hMax ht).2.1] at hidx_lt
          dsimp [s]; linarith
        refine ⟨s, ⟨hs_sub, hst⟩, ?_⟩
        simpa [s] using uOfT_matchingIndex F hMax hr_01
    have hderiv_s : ∀ s ∈ St,
        HasDerivWithinAt (fun r ↦ uOfT F (r - k))
          (xOfT F (s - k) * (1 - uOfT F (s - k))) St s := fun s hs ↦ by
      have hd : HasDerivAt (fun r ↦ uOfT F (r - k)) (xOfT F (s - k) * (1 - uOfT F (s - k))) s := by
        simpa [Function.comp_def] using
          (hasDerivAt_uOfT F hMax hs.1).comp s ((hasDerivAt_id s).sub_const k)
      exact hd.hasDerivWithinAt
    have hmono_s : MonotoneOn (fun r ↦ uOfT F (r - k)) St :=
      fun s₁ _ s₂ _ hle ↦ monotone_uOfT F hMax (by linarith)
    rw [← himg, integral_image_eq_integral_deriv_smul_of_monotoneOn hSt_meas hderiv_s hmono_s]
    have hcongr_St : ∫ s in St, (xOfT F (s - k) * (1 - uOfT F (s - k))) •
        (Q (shiftedRankMatch Q Q k (uOfT F (s - k))) / (1 - uOfT F (s - k))) =
        ∫ s in St, xOfT F (s - k) * xOfT F s := by
      refine setIntegral_congr_fun hSt_meas fun s hs ↦ ?_
      have hs_act : s ∈ activeSet F := activeSet_upward hs.1 (by linarith)
      have h1u : 1 - uOfT F (s - k) ≠ 0 := (sub_pos.mpr (uOfT_spec F hMax hs.1).1.2).ne'
      dsimp only [Q]
      rw [smul_eq_mul, hmatch_t s hs.1, (xOfT_of_mem hs_act).symm]
      field_simp [h1u]
    rw [hcongr_St, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    have hcompl : ∫ s in Iio t, xOfT F (s - k) * xOfT F s =
        ∫ s in St, xOfT F (s - k) * xOfT F s := by
      have heq : EqOn (Tk.indicator (fun s ↦ xOfT F (s - k) * xOfT F s))
          (fun s ↦ xOfT F (s - k) * xOfT F s) (Iio t) := fun s _ ↦ by
        by_cases h : s ∈ Tk
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h]
          dsimp only
          rw [xOfT_of_notMem h, zero_mul]
      rw [← setIntegral_congr_fun measurableSet_Iio heq,
        setIntegral_indicator hTk_meas, inter_comm]
    rw [hcompl]
  have himg_full : (fun t ↦ uOfT F (t - k)) '' Tk = Ioo (0 : ℝ) 1 := by
    ext u
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨t, ht, rfl⟩; exact (uOfT_spec F hMax ht).1
    · refine ⟨matchingIndex Q u + k, ?_, ?_⟩
      · change (matchingIndex Q u + k) - k ∈ activeSet F
        simpa [Q] using matchingIndex_mem_activeSet F hMax hu
      · simpa using uOfT_matchingIndex F hMax hu
  have hderiv_full : ∀ t ∈ Tk,
      HasDerivWithinAt (fun r ↦ uOfT F (r - k))
        (xOfT F (t - k) * (1 - uOfT F (t - k))) Tk t := fun t ht ↦ by
    have hd : HasDerivAt (fun r ↦ uOfT F (r - k)) (xOfT F (t - k) * (1 - uOfT F (t - k))) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_uOfT F hMax ht).comp t ((hasDerivAt_id t).sub_const k)
    exact hd.hasDerivWithinAt
  have hmono_full : MonotoneOn (fun r ↦ uOfT F (r - k)) Tk :=
    fun t₁ _ t₂ _ hle ↦ monotone_uOfT F hMax (by linarith)
  rw [← himg_full, integral_image_eq_integral_deriv_smul_of_monotoneOn hTk_meas hderiv_full
    hmono_full] at hdis
  have hdis_Tk : 1 - peaceShiftG F k = ∫ t in Tk, xOfT F (t - k) * xOfT F t * weightW F k t := by
    rw [hdis]
    refine setIntegral_congr_fun hTk_meas fun t ht ↦ ?_
    have ht_act : t ∈ activeSet F := activeSet_upward ht (by linarith)
    dsimp only [Q]
    rw [smul_eq_mul, hmatch_t t ht, hZ_eq t ht, (xOfT_of_mem ht_act).symm, weightW]
    ring
  have hdis_univ : 1 - peaceShiftG F k = ∫ t : ℝ, xOfT F (t - k) * xOfT F t * weightW F k t := by
    rw [hdis_Tk, ← integral_indicator hTk_meas]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Tk
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      dsimp only
      rw [xOfT_of_notMem ht, zero_mul, zero_mul]
  have htot := integral_total_rate_univ F hMax k
  have hint := integrable_rate_mul_weightW F hMax k
  have hsum : ∫ s : ℝ, (xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s) * weightW F k s =
      (∫ s : ℝ, (xOfT F (s - k) + xOfT F s) * weightW F k s) +
        ∫ s : ℝ, xOfT F (s - k) * xOfT F s * weightW F k s := by
    rw [← integral_add hint.1 hint.2]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
  linarith

private lemma peaceTailP_nonneg (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    0 ≤ peaceTailP F k t :=
  setIntegral_nonneg measurableSet_Ioi fun s _ ↦
    mul_nonneg (add_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _))
      (weightW_pos F hMax k s).le

private lemma peaceTailP_pos (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    0 < peaceTailP F k t := by
  let a := max t 0
  have ha_act : ∀ s ∈ Ioo a (a + 1), s ∈ activeSet F := fun s hs ↦
    activeSet_upward (zero_mem_activeSet F hMax) ((le_max_right t 0).trans hs.1.le)
  have hsub : Ioo a (a + 1) ⊆ Ioi t := fun s hs ↦
    lt_of_le_of_lt (le_max_left t 0) hs.1
  have hpos_sub : 0 < ∫ s in Ioo a (a + 1), (xOfT F (s - k) + xOfT F s) * weightW F k s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (integrable_rate_mul_weightW F hMax k).1.intervalIntegrable
      (fun s hs ↦ mul_pos (add_pos_of_nonneg_of_pos (xOfT_nonneg F hMax _)
        (xOfT_pos_of_mem F hMax (ha_act s hs))) (weightW_pos F hMax k s))
      (by linarith)
  refine lt_of_lt_of_le hpos_sub (setIntegral_mono_set
    (integrable_rate_mul_weightW F hMax k).1.integrableOn
    (Eventually.of_forall fun s ↦ mul_nonneg
      (add_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _)) (weightW_pos F hMax k s).le)
    hsub.eventuallyLE)

private lemma peaceTailP_le_weightW (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    peaceTailP F k t ≤ weightW F k t := by
  rw [← integral_total_rate_Ioi F hMax k t]
  have hint := integrable_rate_mul_weightW F hMax k
  have hint_tot : IntegrableOn
      (fun s ↦ (xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s) * weightW F k s)
      (Ioi t) volume := by
    have heq : (fun s ↦ (xOfT F (s - k) + xOfT F s + xOfT F (s - k) * xOfT F s) * weightW F k s) =
        fun s ↦ (xOfT F (s - k) + xOfT F s) * weightW F k s +
          xOfT F (s - k) * xOfT F s * weightW F k s := funext fun s ↦ by ring
    rw [heq]; exact (hint.1.add hint.2).integrableOn
  refine setIntegral_mono_on hint.1.integrableOn hint_tot measurableSet_Ioi fun s _ ↦ ?_
  have hnn : 0 ≤ xOfT F (s - k) * xOfT F s * weightW F k s :=
    mul_nonneg (mul_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _))
      (weightW_pos F hMax k s).le
  linarith

private lemma condPeaceP_mem_Icc (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    condPeaceP F k t ∈ Icc (0 : ℝ) 1 := by
  have hW := weightW_pos F hMax k t
  exact ⟨div_nonneg (peaceTailP_nonneg F hMax k t) hW.le,
    (div_le_one hW).mpr (peaceTailP_le_weightW F hMax k t)⟩

private lemma continuous_peaceTailP (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    Continuous (peaceTailP F k) := by
  let f : ℝ → ℝ := fun s ↦ (xOfT F (s - k) + xOfT F s) * weightW F k s
  have hint := (integrable_rate_mul_weightW F hMax k).1
  have heq : peaceTailP F k = fun t ↦ (∫ s in Ioi (0 : ℝ), f s) - ∫ s in (0 : ℝ)..t, f s := by
    ext t
    dsimp only [peaceTailP]
    rcases le_total 0 t with h0t | ht0
    · have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi h0t).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, intervalIntegral.integral_of_le h0t]
      ring
    · have hunion : Ioi t = Ioc t (0 : ℝ) ∪ Ioi (0 : ℝ) := (Ioc_union_Ioi_eq_Ioi ht0).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, intervalIntegral.integral_symm t 0,
        intervalIntegral.integral_of_le ht0]
      ring
  rw [heq]
  exact continuous_const.sub (intervalIntegral.continuous_primitive
    (fun a b ↦ hint.intervalIntegrable) 0)

private lemma continuous_condPeaceP (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    Continuous (condPeaceP F k) :=
  (continuous_peaceTailP F hMax k).div (continuous_weightW F hMax k)
    fun t ↦ (weightW_pos F hMax k t).ne'

private lemma tendsto_peaceTailP_atBot (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (peaceTailP F k) atBot (𝓝 (peaceShiftG F k)) := by
  rw [peaceShiftG_eq_integral_add F hMax hk]
  exact tendsto_integral_Ioi_atBot (integrable_rate_mul_weightW F hMax k).1

private lemma tendsto_condPeaceP_atBot (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (condPeaceP F k) atBot (𝓝 (peaceShiftG F k)) := by
  have h := (tendsto_peaceTailP_atBot F hMax hk).div (tendsto_weightW_atBot F hMax k) one_ne_zero
  rw [div_one] at h
  exact h.congr fun _ ↦ rfl

private lemma tendsto_peaceTailP_atTop (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    Tendsto (peaceTailP F k) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_weightW_atTop F hMax k)
    (peaceTailP_nonneg F hMax k) (peaceTailP_le_weightW F hMax k)

private lemma hasDerivAt_peaceTailP (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ)
    (h1 : ContinuousAt (xOfT F) (t - k)) (h2 : ContinuousAt (xOfT F) t) :
    HasDerivAt (peaceTailP F k) (-((xOfT F (t - k) + xOfT F t) * weightW F k t)) t := by
  let f : ℝ → ℝ := fun s ↦ (xOfT F (s - k) + xOfT F s) * weightW F k s
  have hint := (integrable_rate_mul_weightW F hMax k).1
  have h1c : ContinuousAt (fun s ↦ xOfT F (s - k)) t :=
    ContinuousAt.comp (f := fun s ↦ s - k) h1 (continuousAt_id.sub continuousAt_const)
  have hf_cont : ContinuousAt f t :=
    (h1c.add h2).mul (continuous_weightW F hMax k).continuousAt
  have heq : peaceTailP F k = fun r ↦ (∫ s in Ioi (0 : ℝ), f s) - ∫ s in (0 : ℝ)..r, f s := by
    ext r
    dsimp only [peaceTailP]
    rcases le_total 0 r with h0r | hr0
    · rw [← Ioc_union_Ioi_eq_Ioi h0r,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint.integrableOn hint.integrableOn, intervalIntegral.integral_of_le h0r]
      ring
    · rw [← Ioc_union_Ioi_eq_Ioi hr0,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint.integrableOn hint.integrableOn, intervalIntegral.integral_symm r 0,
        intervalIntegral.integral_of_le hr0]
      ring
  rw [heq]
  have hd := intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable (a := 0) (b := t))
    hint.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont
  exact hd.const_sub _

/-! ## 4. Exact Difference Identity, Lipschitz Bounds, Derivative `g'(k)`, and IBP -/

private lemma hasDerivAt_condPeaceP (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ)
    (h1 : ContinuousAt (xOfT F) (t - k)) (h2 : ContinuousAt (xOfT F) t) :
    HasDerivAt (condPeaceP F k)
      ((xOfT F (t - k) + xOfT F t + xOfT F (t - k) * xOfT F t) * condPeaceP F k t -
        xOfT F (t - k) - xOfT F t) t := by
  have hdP := hasDerivAt_peaceTailP F hMax k t h1 h2
  have hdW := hasDerivAt_weightW F hMax k t h1 h2
  have hW_ne : weightW F k t ≠ 0 := (weightW_pos F hMax k t).ne'
  have hdiv : HasDerivAt (fun s ↦ peaceTailP F k s / weightW F k s)
      ((-((xOfT F (t - k) + xOfT F t) * weightW F k t) * weightW F k t -
        peaceTailP F k t *
          (-(xOfT F (t - k) + xOfT F t + xOfT F (t - k) * xOfT F t) * weightW F k t)) /
        (weightW F k t) ^ 2) t := hdP.div hdW hW_ne
  refine hdiv.congr_deriv ?_
  unfold condPeaceP
  field_simp [hW_ne]
  ring

private lemma abs_one_add_xOfT_mul_condPeaceP_sub_one_le (F : RegularValueDist)
    (hMax : F.θMax < ⊤) (j s : ℝ) :
    |(1 + xOfT F s) * condPeaceP F j s - 1| ≤ max 1 F.θMax.toReal := by
  have hp := condPeaceP_mem_Icc F hMax j s
  have hx0 := xOfT_nonneg F hMax s
  have hxB := xOfT_le_θMax F hMax s
  rw [abs_le]
  constructor
  · have h1 : (1 : ℝ) ≤ max 1 F.θMax.toReal := le_max_left _ _
    have h2 : 0 ≤ (1 + xOfT F s) * condPeaceP F j s := mul_nonneg (by linarith) hp.1
    linarith
  · have h1 : F.θMax.toReal ≤ max 1 F.θMax.toReal := le_max_right _ _
    have h2 : (1 + xOfT F s) * condPeaceP F j s ≤ 1 + F.θMax.toReal := by
      nlinarith [hp.1, hp.2]
    linarith

private lemma integrable_diff_integrand (F : RegularValueDist) (hMax : F.θMax < ⊤) (j k : ℝ) :
    Integrable (fun s ↦ (xOfT F (s - k) - xOfT F (s - j)) * weightW F k s *
      ((1 + xOfT F s) * condPeaceP F j s - 1)) volume := by
  have hB := (toReal_θMax_pos F hMax).le
  have hx_diff := (integral_abs_sub_translate_of_monotone hB (monotone_xOfT F hMax)
    (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax) (tendsto_xOfT_atBot F hMax)
    (tendsto_xOfT_atTop F hMax) j k).1
  have hm_x := (monotone_xOfT F hMax).measurable
  have hmeas : Measurable (fun s ↦ (xOfT F (s - k) - xOfT F (s - j)) * weightW F k s *
      ((1 + xOfT F s) * condPeaceP F j s - 1)) :=
    (((hm_x.comp (measurable_id.sub measurable_const)).sub
      (hm_x.comp (measurable_id.sub measurable_const))).mul
      (continuous_weightW F hMax k).measurable).mul
      (((measurable_const.add hm_x).mul (continuous_condPeaceP F hMax j).measurable).sub
        measurable_const)
  refine (hx_diff.norm.const_mul (max 1 F.θMax.toReal)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (weightW_pos F hMax k s), Real.norm_eq_abs]
  have h1 : |(1 + xOfT F s) * condPeaceP F j s - 1| ≤ max 1 F.θMax.toReal :=
    abs_one_add_xOfT_mul_condPeaceP_sub_one_le F hMax j s
  have h2 : |xOfT F (s - k) - xOfT F (s - j)| * weightW F k s ≤
      |xOfT F (s - k) - xOfT F (s - j)| :=
    mul_le_of_le_one_right (abs_nonneg _) (weightW_le_one F hMax k s)
  have hM_nn : 0 ≤ max 1 F.θMax.toReal := le_trans zero_le_one (le_max_left _ _)
  calc |xOfT F (s - k) - xOfT F (s - j)| * weightW F k s *
        |(1 + xOfT F s) * condPeaceP F j s - 1|
      ≤ |xOfT F (s - k) - xOfT F (s - j)| * max 1 F.θMax.toReal :=
        mul_le_mul h2 h1 (abs_nonneg _) (abs_nonneg _)
    _ = max 1 F.θMax.toReal * |xOfT F (s - k) - xOfT F (s - j)| := mul_comm _ _

private lemma diff_identity_Ioi (F : RegularValueDist) (hMax : F.θMax < ⊤) (j k t : ℝ) :
    weightW F k t * (condPeaceP F j t - condPeaceP F k t) =
      ∫ s in Ioi t, (xOfT F (s - k) - xOfT F (s - j)) * weightW F k s *
        ((1 + xOfT F s) * condPeaceP F j s - 1) := by
  let H : ℝ → ℝ := fun s ↦ weightW F k s * (condPeaceP F j s - condPeaceP F k s)
  let f : ℝ → ℝ := fun s ↦ (xOfT F (s - k) - xOfT F (s - j)) * weightW F k s *
    ((1 + xOfT F s) * condPeaceP F j s - 1)
  have hH_cont : Continuous H :=
    (continuous_weightW F hMax k).mul
      ((continuous_condPeaceP F hMax j).sub (continuous_condPeaceP F hMax k))
  have hint := integrable_diff_integrand F hMax j k
  obtain ⟨S, hS⟩ := continuousAt_xOfT_off_list F hMax
  let S' := S ++ S.map (· + j) ++ S.map (· + k)
  have hftc : ∀ b ≥ t, ∫ s in t..b, f s = H t - H b := fun b hbt ↦ by
    have h := integral_eq_sub_of_hasDerivAt_off_list (f := fun s ↦ -H s) (f' := f)
      hbt hH_cont.neg.continuousOn hint.intervalIntegrable S' fun s _ hns ↦ by
        have hs0 : s ∉ S := fun hm ↦
          hns (List.mem_append_left _ (List.mem_append_left _ hm))
        have hsj : s - j ∉ S := fun hm ↦
          hns (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨s - j, hm, by ring⟩)))
        have hsk : s - k ∉ S := fun hm ↦
          hns (List.mem_append_right _ (List.mem_map.mpr ⟨s - k, hm, by ring⟩))
        have hdW := hasDerivAt_weightW F hMax k s (hS _ hsk) (hS _ hs0)
        have hdpj := hasDerivAt_condPeaceP F hMax j s (hS _ hsj) (hS _ hs0)
        have hdpk := hasDerivAt_condPeaceP F hMax k s (hS _ hsk) (hS _ hs0)
        exact ((hdW.mul (hdpj.sub hdpk)).neg).congr_deriv (by dsimp [f]; ring)
    linarith
  have hH_top : Tendsto H atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s ↦ weightW F k s) (fun s ↦ ?_)
      (tendsto_weightW_atTop F hMax k)
    rw [Real.norm_eq_abs]
    dsimp only [H]
    rw [abs_mul, abs_of_pos (weightW_pos F hMax k s)]
    have hpj := condPeaceP_mem_Icc F hMax j s
    have hpk := condPeaceP_mem_Icc F hMax k s
    have hdiff_le : |condPeaceP F j s - condPeaceP F k s| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hpj.1, hpj.2, hpk.1, hpk.2]
    exact mul_le_of_le_one_right (weightW_pos F hMax k s).le hdiff_le
  have hlim1 : Tendsto (fun b ↦ ∫ s in t..b, f s) atTop (𝓝 (∫ s in Ioi t, f s)) :=
    intervalIntegral_tendsto_integral_Ioi t hint.integrableOn tendsto_id
  have hlim2 : Tendsto (fun b ↦ ∫ s in t..b, f s) atTop (𝓝 (H t)) := by
    have h : Tendsto (fun b ↦ H t - H b) atTop (𝓝 (H t)) := by
      simpa using tendsto_const_nhds.sub hH_top
    exact h.congr' (by filter_upwards [Ici_mem_atTop t] with b hb using (hftc b hb).symm)
  exact (tendsto_nhds_unique hlim1 hlim2).symm

private lemma diff_identity_g (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {j k : ℝ} (hj : 0 ≤ j) (hk : 0 ≤ k) :
    peaceShiftG F j - peaceShiftG F k =
      ∫ s : ℝ, (xOfT F (s - k) - xOfT F (s - j)) * weightW F k s *
        ((1 + xOfT F s) * condPeaceP F j s - 1) := by
  have hlim1 : Tendsto (fun t ↦ weightW F k t * (condPeaceP F j t - condPeaceP F k t))
      atBot (𝓝 (peaceShiftG F j - peaceShiftG F k)) := by
    simpa using (tendsto_weightW_atBot F hMax k).mul
      ((tendsto_condPeaceP_atBot F hMax hj).sub (tendsto_condPeaceP_atBot F hMax hk))
  have hlim2 : Tendsto (fun t ↦ ∫ s in Ioi t, (xOfT F (s - k) - xOfT F (s - j)) * weightW F k s *
      ((1 + xOfT F s) * condPeaceP F j s - 1)) atBot
      (𝓝 (∫ s : ℝ, (xOfT F (s - k) - xOfT F (s - j)) * weightW F k s *
        ((1 + xOfT F s) * condPeaceP F j s - 1))) :=
    tendsto_integral_Ioi_atBot (integrable_diff_integrand F hMax j k)
  simp_rw [← diff_identity_Ioi F hMax j k] at hlim2
  exact tendsto_nhds_unique hlim1 hlim2

private lemma abs_condPeaceP_sub_le (F : RegularValueDist) (hMax : F.θMax < ⊤) (j k t : ℝ) :
    |condPeaceP F j t - condPeaceP F k t| ≤
      max 1 F.θMax.toReal * F.θMax.toReal * |j - k| := by
  have hW_pos := weightW_pos F hMax k t
  have hB := (toReal_θMax_pos F hMax).le
  obtain ⟨hx_int, hx_val⟩ := integral_abs_sub_translate_of_monotone hB (monotone_xOfT F hMax)
    (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax) (tendsto_xOfT_atBot F hMax)
    (tendsto_xOfT_atTop F hMax) j k
  have hM_nn : 0 ≤ max 1 F.θMax.toReal := le_trans zero_le_one (le_max_left _ _)
  have hid := diff_identity_Ioi F hMax j k t
  have hnorm_le : |weightW F k t * (condPeaceP F j t - condPeaceP F k t)| ≤
      weightW F k t * (max 1 F.θMax.toReal * F.θMax.toReal * |j - k|) := by
    rw [hid, ← Real.norm_eq_abs]
    calc ‖∫ s in Ioi t, (xOfT F (s - k) - xOfT F (s - j)) * weightW F k s *
            ((1 + xOfT F s) * condPeaceP F j s - 1)‖
        ≤ ∫ s in Ioi t, ‖(xOfT F (s - k) - xOfT F (s - j)) * weightW F k s *
            ((1 + xOfT F s) * condPeaceP F j s - 1)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi t, (weightW F k t * max 1 F.θMax.toReal) *
            |xOfT F (s - k) - xOfT F (s - j)| := by
          refine setIntegral_mono_on (integrable_diff_integrand F hMax j k).norm.integrableOn
            (hx_int.abs.const_mul _).integrableOn measurableSet_Ioi fun s hs ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (weightW_pos F hMax k s)]
          have hW_le : weightW F k s ≤ weightW F k t := antitone_weightW F hMax k hs.le
          have h1 := abs_one_add_xOfT_mul_condPeaceP_sub_one_le F hMax j s
          have hprod : weightW F k s * |(1 + xOfT F s) * condPeaceP F j s - 1| ≤
              weightW F k t * max 1 F.θMax.toReal :=
            mul_le_mul hW_le h1 (abs_nonneg _) hW_pos.le
          calc |xOfT F (s - k) - xOfT F (s - j)| * weightW F k s *
                |(1 + xOfT F s) * condPeaceP F j s - 1|
              = |xOfT F (s - k) - xOfT F (s - j)| *
                  (weightW F k s * |(1 + xOfT F s) * condPeaceP F j s - 1|) := by ring
            _ ≤ |xOfT F (s - k) - xOfT F (s - j)| * (weightW F k t * max 1 F.θMax.toReal) :=
                mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
            _ = (weightW F k t * max 1 F.θMax.toReal) * |xOfT F (s - k) - xOfT F (s - j)| := by
                ring
      _ = (weightW F k t * max 1 F.θMax.toReal) * ∫ s in Ioi t, |xOfT F (s - k) - xOfT F (s - j)| :=
          integral_const_mul _ _
      _ ≤ (weightW F k t * max 1 F.θMax.toReal) * ∫ s : ℝ, |xOfT F (s - k) - xOfT F (s - j)| := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hW_pos.le hM_nn)
          conv_rhs => rw [← setIntegral_univ]
          exact setIntegral_mono_set hx_int.abs.integrableOn
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (subset_univ _).eventuallyLE
      _ = weightW F k t * (max 1 F.θMax.toReal * F.θMax.toReal * |j - k|) := by
          rw [hx_val]; ring
  rw [abs_mul, abs_of_pos hW_pos] at hnorm_le
  exact le_of_mul_le_mul_left hnorm_le hW_pos

private lemma abs_peaceShiftG_sub_le (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {j k : ℝ} (hj : 0 ≤ j) (hk : 0 ≤ k) :
    |peaceShiftG F j - peaceShiftG F k| ≤
      max 1 F.θMax.toReal * F.θMax.toReal * |j - k| := by
  have hlim : Tendsto (fun t ↦ |condPeaceP F j t - condPeaceP F k t|) atBot
      (𝓝 |peaceShiftG F j - peaceShiftG F k|) :=
    ((tendsto_condPeaceP_atBot F hMax hj).sub (tendsto_condPeaceP_atBot F hMax hk)).abs
  exact le_of_tendsto hlim (Eventually.of_forall fun t ↦ abs_condPeaceP_sub_le F hMax j k t)

private lemma continuousOn_peaceShiftG_Ici (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    ContinuousOn (peaceShiftG F) (Ici (0 : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro k hk ε hε
  let L := max 1 F.θMax.toReal * F.θMax.toReal + 1
  have hL : 0 < L := by
    have h1 : (1 : ℝ) ≤ max 1 F.θMax.toReal := le_max_left _ _
    have h2 : 0 < F.θMax.toReal := toReal_θMax_pos F hMax
    dsimp [L]; nlinarith
  refine ⟨ε / L, div_pos hε hL, fun j hj hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |peaceShiftG F j - peaceShiftG F k|
      ≤ max 1 F.θMax.toReal * F.θMax.toReal * |j - k| := abs_peaceShiftG_sub_le F hMax hj hk
    _ ≤ L * |j - k| := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ _ hL.ne'

private lemma abs_weightW_shift_sub_zero_le (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {k : ℝ} (hk : 0 ≤ k) (s : ℝ) :
    |weightW F k (s + k) - weightW F 0 s| ≤ (1 + F.θMax.toReal) * F.θMax.toReal * k := by
  let fk : ℝ → ℝ := fun r ↦ xOfT F r + xOfT F (r + k) + xOfT F r * xOfT F (r + k)
  let f0 : ℝ → ℝ := fun r ↦ xOfT F r + xOfT F r + xOfT F r * xOfT F r
  have hint_shift : IntegrableOn (fun r ↦ xOfT F (r + k)) (Iic s) volume := by
    simpa [sub_neg_eq_add] using (integrableOn_xOfT_sub_Iic F hMax (-k) s).1
  have hint_mul_shift : IntegrableOn (fun r ↦ xOfT F r * xOfT F (r + k)) (Iic s) volume := by
    have hm := (monotone_xOfT F hMax).measurable
    refine ((integrableOn_xOfT_Iic F hMax s).1.const_mul F.θMax.toReal).mono'
      (hm.mul (hm.comp (measurable_id.add measurable_const))).aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_of_nonneg (mul_nonneg (xOfT_nonneg F hMax _) (xOfT_nonneg F hMax _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (xOfT_le_θMax F hMax _) (xOfT_nonneg F hMax _)
  have hint_fk : IntegrableOn fk (Iic s) volume :=
    ((integrableOn_xOfT_Iic F hMax s).1.add hint_shift).add hint_mul_shift
  have hint_f0 : IntegrableOn f0 (Iic s) volume :=
    ((integrableOn_xOfT_Iic F hMax s).1.add (integrableOn_xOfT_Iic F hMax s).1).add
      (by simpa using integrableOn_xOfT_mul_Iic F hMax 0 s)
  have hWk_eq : weightW F k (s + k) = Real.exp (-∫ r in Iic s, fk r) := by
    rw [weightW_eq_exp_neg_integral F hMax k (s + k)]
    congr 2
    let g : ℝ → ℝ := fun τ ↦ xOfT F (τ - k) + xOfT F τ + xOfT F (τ - k) * xOfT F τ
    have hind : (Iic s).indicator fk = fun r ↦ (Iic (s + k)).indicator g (r + k) := by
      ext r
      by_cases hr : r ≤ s
      · simp [hr, fk, g]
      · simp [hr, fk, g]
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      hind, integral_add_right_eq_self ((Iic (s + k)).indicator g) k]
  have hW0_eq : weightW F 0 s = Real.exp (-∫ r in Iic s, f0 r) := by
    rw [weightW_eq_exp_neg_integral F hMax 0 s]
    congr 2
    refine setIntegral_congr_fun measurableSet_Iic fun r _ ↦ by simp [f0]
  set Ik := ∫ r in Iic s, fk r
  set I0 := ∫ r in Iic s, f0 r
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Iic fun r _ ↦ by
    have hx := xOfT_nonneg F hMax r; dsimp [f0]; nlinarith
  have hI_le : I0 ≤ Ik := setIntegral_mono_on hint_f0 hint_fk measurableSet_Iic fun r _ ↦ by
    have hx_le : xOfT F r ≤ xOfT F (r + k) := monotone_xOfT F hMax (by linarith)
    have hx_nn := xOfT_nonneg F hMax r
    dsimp [f0, fk]; nlinarith
  have hdiff_exp : |Real.exp (-Ik) - Real.exp (-I0)| ≤ Ik - I0 := by
    have hle : Real.exp (-Ik) ≤ Real.exp (-I0) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hfac : Real.exp (-I0) - Real.exp (-Ik) =
        Real.exp (-I0) * (1 - Real.exp (-(Ik - I0))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfac]
    have h1 : Real.exp (-I0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - Real.exp (-(Ik - I0)) ≤ Ik - I0 := by linarith [Real.add_one_le_exp (-(Ik - I0))]
    have h3 : 0 ≤ 1 - Real.exp (-(Ik - I0)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    nlinarith [Real.exp_pos (-I0)]
  rw [hWk_eq, hW0_eq]
  refine hdiff_exp.trans ?_
  have hB := (toReal_θMax_pos F hMax).le
  obtain ⟨hx_int, hx_val⟩ := integral_abs_sub_translate_of_monotone hB (monotone_xOfT F hMax)
    (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax) (tendsto_xOfT_atBot F hMax)
    (tendsto_xOfT_atTop F hMax) 0 (-k)
  have hsub_int : Ik - I0 = ∫ r in Iic s, (xOfT F (r + k) - xOfT F r) * (1 + xOfT F r) := by
    dsimp only [Ik, I0]
    rw [← integral_sub hint_fk hint_f0]
    exact setIntegral_congr_fun measurableSet_Iic fun r _ ↦ by dsimp [fk, f0]; ring
  have hshift_abs : ∀ r : ℝ,
      |xOfT F (r - (-k)) - xOfT F (r - 0)| = xOfT F (r + k) - xOfT F r := by
    intro r
    rw [sub_neg_eq_add, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (monotone_xOfT F hMax (by linarith)))]
  rw [hsub_int]
  calc ∫ r in Iic s, (xOfT F (r + k) - xOfT F r) * (1 + xOfT F r)
      ≤ ∫ r in Iic s, (1 + F.θMax.toReal) * |xOfT F (r - (-k)) - xOfT F (r - 0)| := by
        refine setIntegral_mono_on (hint_fk.sub hint_f0 |>.congr_fun
            (fun r _ ↦ by dsimp [fk, f0]; ring) measurableSet_Iic)
          (hx_int.abs.const_mul _).integrableOn measurableSet_Iic fun r _ ↦ ?_
        rw [hshift_abs r, mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [xOfT_le_θMax F hMax r])
          (sub_nonneg.mpr (monotone_xOfT F hMax (by linarith)))
    _ = (1 + F.θMax.toReal) * ∫ r in Iic s, |xOfT F (r - (-k)) - xOfT F (r - 0)| :=
        integral_const_mul _ _
    _ ≤ (1 + F.θMax.toReal) * ∫ r : ℝ, |xOfT F (r - (-k)) - xOfT F (r - 0)| := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set hx_int.abs.integrableOn
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (subset_univ _).eventuallyLE
    _ = (1 + F.θMax.toReal) * F.θMax.toReal * k := by
        rw [hx_val, zero_sub, neg_neg, abs_of_nonneg hk]; ring

/-! ### Exact Derivative `g'(k)` for `k > 0` via Fubini + DCT -/

private def psiK (F : RegularValueDist) (k t : ℝ) : ℝ :=
  (1 + xOfT F t) * peaceTailP F k t - weightW F k t

private def gDeriv (F : RegularValueDist) (k : ℝ) : ℝ :=
  (if lowerMatchingLimit F.quantileFn = ⊥ then 0
   else F.θMin * psiK F k ((lowerMatchingLimit F.quantileFn).toReal + k)) +
    ∫ s : ℝ, xDeriv F s * psiK F k (s + k)

private lemma psiK_eq_mul (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    psiK F k t = weightW F k t * ((1 + xOfT F t) * condPeaceP F k t - 1) := by
  unfold psiK condPeaceP
  have hW := (weightW_pos F hMax k t).ne'
  field_simp [hW]

private lemma measurable_psiK (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ) :
    Measurable (psiK F k) :=
  ((measurable_const.add (monotone_xOfT F hMax).measurable).mul
    (continuous_peaceTailP F hMax k).measurable).sub (continuous_weightW F hMax k).measurable

private lemma abs_psiK_le (F : RegularValueDist) (hMax : F.θMax < ⊤) (k t : ℝ) :
    |psiK F k t| ≤ max 1 F.θMax.toReal := by
  rw [psiK_eq_mul F hMax k t, abs_mul, abs_of_pos (weightW_pos F hMax k t)]
  calc weightW F k t * |(1 + xOfT F t) * condPeaceP F k t - 1|
      ≤ 1 * max 1 F.θMax.toReal :=
        mul_le_mul (weightW_le_one F hMax k t)
          (abs_one_add_xOfT_mul_condPeaceP_sub_one_le F hMax k t) (abs_nonneg _) zero_le_one
    _ = max 1 F.θMax.toReal := one_mul _

private lemma continuousAt_psiK_of_mem (F : RegularValueDist) (hMax : F.θMax < ⊤) (k : ℝ)
    {t : ℝ} (ht : t ∈ activeSet F) :
    ContinuousAt (psiK F k) t :=
  ((continuousAt_const.add ((continuousOn_xOfT_activeSet F hMax).continuousAt
    ((isOpen_activeSet F).mem_nhds ht))).mul (continuous_peaceTailP F hMax k).continuousAt).sub
    (continuous_weightW F hMax k).continuousAt

private lemma hasDerivAt_peaceShiftG_pos (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (peaceShiftG F) (gDeriv F k) k := by
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  let M := max 1 B
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hψ_meas := measurable_psiK F hMax k
  have hψ_bdd := abs_psiK_le F hMax k
  have hx'_meas := measurable_xDeriv F hMax
  have hx'_int := (integrable_xDeriv F hMax).1
  -- Step 1: Error between difference quotient and linear approximation with psiK
  have herr_tendsto :
      Tendsto (fun j : ℝ ↦
          (j - k)⁻¹ * (peaceShiftG F j - peaceShiftG F k) -
            (j - k)⁻¹ * ∫ t : ℝ, (xOfT F (t - k) - xOfT F (t - j)) * psiK F k t)
        (𝓝[≠] k) (𝓝 0) := by
    let C := (1 + B) * M * B ^ 2
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hC_lim : Tendsto (fun j : ℝ ↦ C * |j - k|) (𝓝[≠] k) (𝓝 0) := by
      have h0 : Tendsto (fun j : ℝ ↦ |j - k|) (𝓝[≠] k) (𝓝 0) := by
        have hc : ContinuousAt (fun j : ℝ ↦ |j - k|) k :=
          (continuousAt_id.sub continuousAt_const).abs
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul C
    refine squeeze_zero_norm' (a := fun j ↦ C * |j - k|) ?_ hC_lim
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hk), self_mem_nhdsWithin] with j hj_pos hj_ne
    have hj_nn : 0 ≤ j := (mem_Ioi.mp hj_pos).le
    have hjk_ne : j - k ≠ 0 := sub_ne_zero.mpr hj_ne
    obtain ⟨hx_int, hx_val⟩ := integral_abs_sub_translate_of_monotone hB.le (monotone_xOfT F hMax)
      (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax) (tendsto_xOfT_atBot F hMax)
      (tendsto_xOfT_atTop F hMax) j k
    have hpsi_int : Integrable (fun t ↦ (xOfT F (t - k) - xOfT F (t - j)) * psiK F k t) volume := by
      refine (hx_int.norm.const_mul M).mono'
        ((((monotone_xOfT F hMax).measurable.comp (measurable_id.sub measurable_const)).sub
          ((monotone_xOfT F hMax).measurable.comp (measurable_id.sub measurable_const))).mul
          hψ_meas).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hψ_bdd t) (abs_nonneg _)
    rw [diff_identity_g F hMax hj_nn hk.le, ← mul_sub,
      ← integral_sub (integrable_diff_integrand F hMax j k) hpsi_int, Real.norm_eq_abs, abs_mul,
      abs_inv]
    have hsub_eq : ∀ t : ℝ, (xOfT F (t - k) - xOfT F (t - j)) * weightW F k t *
          ((1 + xOfT F t) * condPeaceP F j t - 1) -
          (xOfT F (t - k) - xOfT F (t - j)) * psiK F k t =
        (xOfT F (t - k) - xOfT F (t - j)) * weightW F k t * (1 + xOfT F t) *
          (condPeaceP F j t - condPeaceP F k t) := fun t ↦ by
      rw [psiK_eq_mul F hMax k t]; ring
    simp_rw [hsub_eq]
    have hbound : |∫ t : ℝ, (xOfT F (t - k) - xOfT F (t - j)) * weightW F k t *
        (1 + xOfT F t) * (condPeaceP F j t - condPeaceP F k t)| ≤
        ((1 + B) * (M * B * |j - k|)) * (B * |j - k|) := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ t : ℝ, (xOfT F (t - k) - xOfT F (t - j)) * weightW F k t *
              (1 + xOfT F t) * (condPeaceP F j t - condPeaceP F k t)‖
          ≤ ∫ t : ℝ, ‖(xOfT F (t - k) - xOfT F (t - j)) * weightW F k t *
              (1 + xOfT F t) * (condPeaceP F j t - condPeaceP F k t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, ((1 + B) * (M * B * |j - k|)) * |xOfT F (t - k) - xOfT F (t - j)| := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hx_int.abs.const_mul _) (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_of_pos (weightW_pos F hMax k t),
              abs_of_nonneg (show 0 ≤ 1 + xOfT F t by linarith [xOfT_nonneg F hMax t])]
            have h1 : weightW F k t ≤ 1 := weightW_le_one F hMax k t
            have h2 : 1 + xOfT F t ≤ 1 + B := by linarith [xOfT_le_θMax F hMax t]
            have h3 := abs_condPeaceP_sub_le F hMax j k t
            have hprod1 : weightW F k t * (1 + xOfT F t) ≤ 1 + B := by
              nlinarith [xOfT_nonneg F hMax t, weightW_pos F hMax k t]
            have hprod2 : weightW F k t * (1 + xOfT F t) * |condPeaceP F j t - condPeaceP F k t| ≤
                (1 + B) * (M * B * |j - k|) :=
              mul_le_mul hprod1 h3 (abs_nonneg _) (by linarith)
            calc |xOfT F (t - k) - xOfT F (t - j)| * weightW F k t * (1 + xOfT F t) *
                  |condPeaceP F j t - condPeaceP F k t|
                = |xOfT F (t - k) - xOfT F (t - j)| *
                    (weightW F k t * (1 + xOfT F t) * |condPeaceP F j t - condPeaceP F k t|) := by
                  ring
              _ ≤ |xOfT F (t - k) - xOfT F (t - j)| * ((1 + B) * (M * B * |j - k|)) :=
                  mul_le_mul_of_nonneg_left hprod2 (abs_nonneg _)
              _ = ((1 + B) * (M * B * |j - k|)) * |xOfT F (t - k) - xOfT F (t - j)| := mul_comm _ _
        _ = ((1 + B) * (M * B * |j - k|)) * ∫ t : ℝ, |xOfT F (t - k) - xOfT F (t - j)| :=
            integral_const_mul _ _
        _ = ((1 + B) * (M * B * |j - k|)) * (B * |j - k|) := by rw [hx_val]
    calc |j - k|⁻¹ * |∫ t : ℝ, (xOfT F (t - k) - xOfT F (t - j)) * weightW F k t *
            (1 + xOfT F t) * (condPeaceP F j t - condPeaceP F k t)|
        ≤ |j - k|⁻¹ * (((1 + B) * (M * B * |j - k|)) * (B * |j - k|)) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (abs_nonneg _))
      _ = C * |j - k| := by
          have habs_ne : |j - k| ≠ 0 := abs_ne_zero.mpr hjk_ne
          dsimp [C]; field_simp [habs_ne]
  -- Step 2: Right-hand limit of linear approximation (h > 0, j = k + h)
  have hlin_right :
      Tendsto (fun h : ℝ ↦ (1 / h) * ∫ t : ℝ, (xOfT F (t - k) - xOfT F (t - (k + h))) * psiK F k t)
        (𝓝[>] (0 : ℝ)) (𝓝 (gDeriv F k)) := by
    have hsmooth : Tendsto (fun h : ℝ ↦ ∫ s : ℝ, xDeriv F s *
        ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s : ℝ, xDeriv F s * psiK F k (s + k))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ M * xDeriv F s)
        ?_ ?_ (hx'_int.const_mul M) ?_
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hhh : 0 < h := hh
        have hm_inner :
            StronglyMeasurable (fun s : ℝ ↦ ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)) :=
          StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦ psiK F k (p.1 + k + p.2))
            (hψ_meas.comp
              ((measurable_fst.add measurable_const).add measurable_snd)).stronglyMeasurable
        exact (hx'_meas.stronglyMeasurable.mul
          (stronglyMeasurable_const.mul hm_inner)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hhh : 0 < h := hh
        refine Eventually.of_forall fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (xDeriv_nonneg F hMax s), abs_mul,
          abs_of_pos (one_div_pos.mpr hhh)]
        have hnorm : |∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)| ≤ M * h := by
          rw [← Real.norm_eq_abs]
          have hle := norm_setIntegral_le_of_norm_le_const (s := Ioo (0 : ℝ) h)
            (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
            (C := M) (f := fun u ↦ psiK F k (s + k + u))
            (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd _)
          rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hhh.le] at hle
          exact hle
        have h1 : (1 / h) * |∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)| ≤ M := by
          calc (1 / h) * |∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)|
              ≤ (1 / h) * (M * h) := mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hhh).le
            _ = M := by field_simp [hhh.ne']
        calc xDeriv F s * ((1 / h) * |∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)|)
            ≤ xDeriv F s * M := mul_le_mul_of_nonneg_left h1 (xDeriv_nonneg F hMax s)
          _ = M * xDeriv F s := mul_comm _ _
      · refine Eventually.of_forall fun s ↦ ?_
        by_cases hs : s ∈ activeSet F
        · exact (tendsto_avg_add_right hψ_meas hψ_bdd
            (continuousAt_psiK_of_mem F hMax k (activeSet_upward hs (by linarith)))).const_mul _
        · simp [xDeriv_of_notMem hs]
    by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
    · have heq : ∀ h > (0 : ℝ),
          (1 / h) * ∫ t : ℝ, (xOfT F (t - k) - xOfT F (t - (k + h))) * psiK F k t =
            ∫ s : ℝ, xDeriv F s * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)) := by
        intro h hh
        have hpt : ∀ t : ℝ, xOfT F (t - k) - xOfT F (t - (k + h)) =
            ∫ s in (t - k - h)..(t - k), xDeriv F s := fun t ↦ by
          have h1 := xOfT_sub_eq_jump_add_integral F hMax
            (a := t - k - h) (b := t - k) (by linarith)
          have ha : lowerMatchingLimit F.quantileFn < ((t - k - h : ℝ) : EReal) := by
            rw [hbot]; exact EReal.bot_lt_coe _
          rw [if_neg (fun hm ↦ hm.1 ha), zero_add] at h1
          rwa [show t - (k + h) = t - k - h by ring]
        simp_rw [hpt]
        rw [fubini_interval_integral_sub hx'_meas hx'_int hψ_meas hψ_bdd k hh,
          ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
      unfold gDeriv
      rw [if_pos hbot, zero_add]
      exact hsmooth.congr'
        (by filter_upwards [self_mem_nhdsWithin] with h hh using (heq h hh).symm)
    · have htop := lowerMatchingLimit_ne_top F
      set t₀ := (lowerMatchingLimit F.quantileFn).toReal
      have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
        (EReal.coe_toReal htop hbot).symm
      have ht₀k_act : t₀ + k ∈ activeSet F := by
        change lowerMatchingLimit F.quantileFn < ((t₀ + k : ℝ) : EReal)
        rw [ht₀, EReal.coe_lt_coe_iff]; linarith
      have hjump : Tendsto (fun h : ℝ ↦
          F.θMin * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (t₀ + k + u)))
          (𝓝[>] (0 : ℝ)) (𝓝 (F.θMin * psiK F k (t₀ + k))) :=
        (tendsto_avg_add_right hψ_meas hψ_bdd
          (continuousAt_psiK_of_mem F hMax k ht₀k_act)).const_mul F.θMin
      have hcomb := hjump.add hsmooth
      unfold gDeriv
      rw [if_neg hbot]
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hhh : 0 < h := hh
      have hpt : ∀ t : ℝ, (xOfT F (t - k) - xOfT F (t - (k + h))) * psiK F k t =
          (Ioc (t₀ + k) (t₀ + k + h)).indicator (fun r ↦ F.θMin * psiK F k r) t +
            (∫ s in (t - k - h)..(t - k), xDeriv F s) * psiK F k t := fun t ↦ by
        have h1 := xOfT_sub_eq_jump_add_integral F hMax
          (a := t - k - h) (b := t - k) (by linarith)
        rw [show t - (k + h) = t - k - h by ring, h1, add_mul]
        congr 1
        by_cases hmem : t ∈ Ioc (t₀ + k) (t₀ + k + h)
        · have hc : ¬ lowerMatchingLimit F.quantileFn < ((t - k - h : ℝ) : EReal) ∧
              lowerMatchingLimit F.quantileFn < ((t - k : ℝ) : EReal) := by
            rw [ht₀, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
            exact ⟨not_lt.mpr (by linarith [hmem.2]), by linarith [hmem.1]⟩
          rw [if_pos hc, indicator_of_mem hmem]
        · have hc : ¬ (¬ lowerMatchingLimit F.quantileFn < ((t - k - h : ℝ) : EReal) ∧
              lowerMatchingLimit F.quantileFn < ((t - k : ℝ) : EReal)) := by
            rw [ht₀, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
            intro ⟨h1', h2'⟩
            exact hmem ⟨by linarith, by linarith [not_lt.mp h1']⟩
          rw [if_neg hc, indicator_of_notMem hmem, zero_mul]
      have hint_ind : Integrable
          ((Ioc (t₀ + k) (t₀ + k + h)).indicator (fun r ↦ F.θMin * psiK F k r)) volume := by
        rw [integrable_indicator_iff measurableSet_Ioc]
        refine (integrableOn_const (C := F.θMin * M)
          (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
          (hψ_meas.const_mul F.θMin).aestronglyMeasurable ?_
        filter_upwards with r
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg F.θMin_nonneg]
        exact mul_le_mul_of_nonneg_left (hψ_bdd r) F.θMin_nonneg
      have hint_sm : Integrable
          (fun t ↦ (∫ s in (t - k - h)..(t - k), xDeriv F s) * psiK F k t) volume := by
        have htot : Integrable (fun t ↦ (xOfT F (t - k) - xOfT F (t - (k + h))) * psiK F k t)
            volume := by
          have hx_int := (integral_abs_sub_translate_of_monotone hB.le (monotone_xOfT F hMax)
            (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax) (tendsto_xOfT_atBot F hMax)
            (tendsto_xOfT_atTop F hMax) (k + h) k).1
          refine (hx_int.norm.const_mul M).mono'
            ((((monotone_xOfT F hMax).measurable.comp (measurable_id.sub measurable_const)).sub
              ((monotone_xOfT F hMax).measurable.comp (measurable_id.sub measurable_const))).mul
              hψ_meas).aestronglyMeasurable ?_
          filter_upwards with t
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hψ_bdd t) (abs_nonneg _)
        have hsub : (fun t ↦ (∫ s in (t - k - h)..(t - k), xDeriv F s) * psiK F k t) =
            fun t ↦ (xOfT F (t - k) - xOfT F (t - (k + h))) * psiK F k t -
              (Ioc (t₀ + k) (t₀ + k + h)).indicator (fun r ↦ F.θMin * psiK F k r) t :=
          funext fun t ↦ by linarith [hpt t]
        rw [hsub]; exact htot.sub hint_ind
      have hj_eq : (1 / h) * ∫ r in Ioc (t₀ + k) (t₀ + k + h), F.θMin * psiK F k r =
          F.θMin * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (t₀ + k + u)) := by
        have hcomp := intervalIntegral.integral_comp_add_left (psiK F k) (t₀ + k)
          (a := (0 : ℝ)) (b := h)
        rw [add_zero] at hcomp
        rw [integral_const_mul,
          ← intervalIntegral.integral_of_le (by linarith : t₀ + k ≤ t₀ + k + h),
          ← hcomp, intervalIntegral.integral_of_le hhh.le, integral_Ioc_eq_integral_Ioo]
        ring
      have hs_eq : (1 / h) * ∫ s : ℝ, xDeriv F s * (∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)) =
          ∫ s : ℝ, xDeriv F s * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
      symm
      calc (1 / h) * ∫ t : ℝ, (xOfT F (t - k) - xOfT F (t - (k + h))) * psiK F k t
          = (1 / h) * ∫ t : ℝ,
              ((Ioc (t₀ + k) (t₀ + k + h)).indicator (fun r ↦ F.θMin * psiK F k r) t +
                (∫ s in (t - k - h)..(t - k), xDeriv F s) * psiK F k t) := by
            simp_rw [hpt]
        _ = (1 / h) * (∫ r in Ioc (t₀ + k) (t₀ + k + h), F.θMin * psiK F k r) +
              (1 / h) * ∫ s : ℝ, xDeriv F s * (∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)) := by
            rw [integral_add hint_ind hint_sm, mul_add, integral_indicator measurableSet_Ioc,
              fubini_interval_integral_sub hx'_meas hx'_int hψ_meas hψ_bdd k hhh]
        _ = F.θMin * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (t₀ + k + u)) +
              ∫ s : ℝ, xDeriv F s * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k + u)) := by
            rw [hj_eq, hs_eq]
  -- Step 3: Left-hand limit of linear approximation (0 < h < k, j = k - h)
  have hlin_left :
      Tendsto (fun h : ℝ ↦ (1 / h) * ∫ t : ℝ, (xOfT F (t - (k - h)) - xOfT F (t - k)) * psiK F k t)
        (𝓝[>] (0 : ℝ)) (𝓝 (gDeriv F k)) := by
    have hsmooth : Tendsto (fun h : ℝ ↦ ∫ s : ℝ, xDeriv F s *
        ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s : ℝ, xDeriv F s * psiK F k (s + k))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ M * xDeriv F s)
        ?_ ?_ (hx'_int.const_mul M) ?_
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hhh : 0 < h := hh
        have hm_inner :
            StronglyMeasurable (fun s : ℝ ↦ ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)) :=
          StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦ psiK F k (p.1 + k - p.2))
            (hψ_meas.comp
              ((measurable_fst.add measurable_const).sub measurable_snd)).stronglyMeasurable
        exact (hx'_meas.stronglyMeasurable.mul
          (stronglyMeasurable_const.mul hm_inner)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hhh : 0 < h := hh
        refine Eventually.of_forall fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (xDeriv_nonneg F hMax s), abs_mul,
          abs_of_pos (one_div_pos.mpr hhh)]
        have hnorm : |∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)| ≤ M * h := by
          rw [← Real.norm_eq_abs]
          have hle := norm_setIntegral_le_of_norm_le_const (s := Ioo (0 : ℝ) h)
            (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
            (C := M) (f := fun u ↦ psiK F k (s + k - u))
            (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd _)
          rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hhh.le] at hle
          exact hle
        have h1 : (1 / h) * |∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)| ≤ M := by
          calc (1 / h) * |∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)|
              ≤ (1 / h) * (M * h) := mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hhh).le
            _ = M := by field_simp [hhh.ne']
        calc xDeriv F s * ((1 / h) * |∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)|)
            ≤ xDeriv F s * M := mul_le_mul_of_nonneg_left h1 (xDeriv_nonneg F hMax s)
          _ = M * xDeriv F s := mul_comm _ _
      · refine Eventually.of_forall fun s ↦ ?_
        by_cases hs : s ∈ activeSet F
        · exact (tendsto_avg_sub_right hψ_meas hψ_bdd
            (continuousAt_psiK_of_mem F hMax k (activeSet_upward hs (by linarith)))).const_mul _
        · simp [xDeriv_of_notMem hs]
    by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
    · have heq : ∀ h > (0 : ℝ),
          (1 / h) * ∫ t : ℝ, (xOfT F (t - (k - h)) - xOfT F (t - k)) * psiK F k t =
            ∫ s : ℝ, xDeriv F s * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)) := by
        intro h hh
        have hpt : ∀ t : ℝ, xOfT F (t - (k - h)) - xOfT F (t - k) =
            ∫ s in (t - k)..(t - k + h), xDeriv F s := fun t ↦ by
          have h1 := xOfT_sub_eq_jump_add_integral F hMax
            (a := t - k) (b := t - k + h) (by linarith)
          have ha : lowerMatchingLimit F.quantileFn < ((t - k : ℝ) : EReal) := by
            rw [hbot]; exact EReal.bot_lt_coe _
          rw [if_neg (fun hm ↦ hm.1 ha), zero_add] at h1
          rwa [show t - (k - h) = t - k + h by ring]
        simp_rw [hpt]
        rw [fubini_interval_integral_add hx'_meas hx'_int hψ_meas hψ_bdd k hh,
          ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
      unfold gDeriv
      rw [if_pos hbot, zero_add]
      exact hsmooth.congr'
        (by filter_upwards [self_mem_nhdsWithin] with h hh using (heq h hh).symm)
    · have htop := lowerMatchingLimit_ne_top F
      set t₀ := (lowerMatchingLimit F.quantileFn).toReal
      have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
        (EReal.coe_toReal htop hbot).symm
      have ht₀k_act : t₀ + k ∈ activeSet F := by
        change lowerMatchingLimit F.quantileFn < ((t₀ + k : ℝ) : EReal)
        rw [ht₀, EReal.coe_lt_coe_iff]; linarith
      have hjump : Tendsto (fun h : ℝ ↦
          F.θMin * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (t₀ + k - u)))
          (𝓝[>] (0 : ℝ)) (𝓝 (F.θMin * psiK F k (t₀ + k))) :=
        (tendsto_avg_sub_right hψ_meas hψ_bdd
          (continuousAt_psiK_of_mem F hMax k ht₀k_act)).const_mul F.θMin
      have hcomb := hjump.add hsmooth
      unfold gDeriv
      rw [if_neg hbot]
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hhh : 0 < h := hh
      have hpt : ∀ t : ℝ, (xOfT F (t - (k - h)) - xOfT F (t - k)) * psiK F k t =
          (Ioc (t₀ + k - h) (t₀ + k)).indicator (fun r ↦ F.θMin * psiK F k r) t +
            (∫ s in (t - k)..(t - k + h), xDeriv F s) * psiK F k t := fun t ↦ by
        have h1 := xOfT_sub_eq_jump_add_integral F hMax
          (a := t - k) (b := t - k + h) (by linarith)
        rw [show t - (k - h) = t - k + h by ring, h1, add_mul]
        congr 1
        by_cases hmem : t ∈ Ioc (t₀ + k - h) (t₀ + k)
        · have hc : ¬ lowerMatchingLimit F.quantileFn < ((t - k : ℝ) : EReal) ∧
              lowerMatchingLimit F.quantileFn < ((t - k + h : ℝ) : EReal) := by
            rw [ht₀, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
            exact ⟨not_lt.mpr (by linarith [hmem.2]), by linarith [hmem.1]⟩
          rw [if_pos hc, indicator_of_mem hmem]
        · have hc : ¬ (¬ lowerMatchingLimit F.quantileFn < ((t - k : ℝ) : EReal) ∧
              lowerMatchingLimit F.quantileFn < ((t - k + h : ℝ) : EReal)) := by
            rw [ht₀, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
            intro ⟨h1', h2'⟩
            exact hmem ⟨by linarith, by linarith [not_lt.mp h1']⟩
          rw [if_neg hc, indicator_of_notMem hmem, zero_mul]
      have hint_ind : Integrable
          ((Ioc (t₀ + k - h) (t₀ + k)).indicator (fun r ↦ F.θMin * psiK F k r)) volume := by
        rw [integrable_indicator_iff measurableSet_Ioc]
        refine (integrableOn_const (C := F.θMin * M)
          (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
          (hψ_meas.const_mul F.θMin).aestronglyMeasurable ?_
        filter_upwards with r
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg F.θMin_nonneg]
        exact mul_le_mul_of_nonneg_left (hψ_bdd r) F.θMin_nonneg
      have hint_sm : Integrable
          (fun t ↦ (∫ s in (t - k)..(t - k + h), xDeriv F s) * psiK F k t) volume := by
        have htot : Integrable (fun t ↦ (xOfT F (t - (k - h)) - xOfT F (t - k)) * psiK F k t)
            volume := by
          have hx_int := (integral_abs_sub_translate_of_monotone hB.le (monotone_xOfT F hMax)
            (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax) (tendsto_xOfT_atBot F hMax)
            (tendsto_xOfT_atTop F hMax) k (k - h)).1
          refine (hx_int.norm.const_mul M).mono'
            ((((monotone_xOfT F hMax).measurable.comp (measurable_id.sub measurable_const)).sub
              ((monotone_xOfT F hMax).measurable.comp (measurable_id.sub measurable_const))).mul
              hψ_meas).aestronglyMeasurable ?_
          filter_upwards with t
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hψ_bdd t) (abs_nonneg _)
        have hsub : (fun t ↦ (∫ s in (t - k)..(t - k + h), xDeriv F s) * psiK F k t) =
            fun t ↦ (xOfT F (t - (k - h)) - xOfT F (t - k)) * psiK F k t -
              (Ioc (t₀ + k - h) (t₀ + k)).indicator (fun r ↦ F.θMin * psiK F k r) t :=
          funext fun t ↦ by linarith [hpt t]
        rw [hsub]; exact htot.sub hint_ind
      have hj_eq : (1 / h) * ∫ r in Ioc (t₀ + k - h) (t₀ + k), F.θMin * psiK F k r =
          F.θMin * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (t₀ + k - u)) := by
        have hcomp := intervalIntegral.integral_comp_sub_left (psiK F k) (t₀ + k)
          (a := (0 : ℝ)) (b := h)
        rw [sub_zero] at hcomp
        rw [integral_const_mul,
          ← intervalIntegral.integral_of_le (by linarith : t₀ + k - h ≤ t₀ + k),
          ← hcomp, intervalIntegral.integral_of_le hhh.le, integral_Ioc_eq_integral_Ioo]
        ring
      have hs_eq : (1 / h) * ∫ s : ℝ, xDeriv F s * (∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)) =
          ∫ s : ℝ, xDeriv F s * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
      symm
      calc (1 / h) * ∫ t : ℝ, (xOfT F (t - (k - h)) - xOfT F (t - k)) * psiK F k t
          = (1 / h) * ∫ t : ℝ,
              ((Ioc (t₀ + k - h) (t₀ + k)).indicator (fun r ↦ F.θMin * psiK F k r) t +
                (∫ s in (t - k)..(t - k + h), xDeriv F s) * psiK F k t) := by
            simp_rw [hpt]
        _ = (1 / h) * (∫ r in Ioc (t₀ + k - h) (t₀ + k), F.θMin * psiK F k r) +
              (1 / h) * ∫ s : ℝ, xDeriv F s * (∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)) := by
            rw [integral_add hint_ind hint_sm, mul_add, integral_indicator measurableSet_Ioc,
              fubini_interval_integral_add hx'_meas hx'_int hψ_meas hψ_bdd k hhh]
        _ = F.θMin * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (t₀ + k - u)) +
              ∫ s : ℝ, xDeriv F s * ((1 / h) * ∫ u in Ioo (0 : ℝ) h, psiK F k (s + k - u)) := by
            rw [hj_eq, hs_eq]
  -- Step 4: Combine left and right linear limits with Step 1
  have hlin_ne :
      Tendsto (fun j : ℝ ↦ (j - k)⁻¹ * ∫ t : ℝ, (xOfT F (t - k) - xOfT F (t - j)) * psiK F k t)
        (𝓝[≠] k) (𝓝 (gDeriv F k)) := by
    have hsplit : 𝓝[≠] k = 𝓝[<] k ⊔ 𝓝[>] k := by
      rw [← nhdsWithin_union, Iio_union_Ioi]
    rw [hsplit, tendsto_sup]
    refine ⟨?_, ?_⟩
    · have hmap : Tendsto (fun j : ℝ ↦ k - j) (𝓝[<] k) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun j : ℝ ↦ k - j) k :=
            continuousAt_const.sub continuousAt_id
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with j hj using sub_pos.mpr (mem_Iio.mp hj)
      refine (hlin_left.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with j hj
      have hj_lt : j < k := hj
      have hsub_eq : k - (k - j) = j := by ring
      have hneg_int : (∫ t : ℝ, (xOfT F (t - k) - xOfT F (t - j)) * psiK F k t) =
          -∫ t : ℝ, (xOfT F (t - j) - xOfT F (t - k)) * psiK F k t := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
      dsimp only [Function.comp_def]
      rw [hsub_eq, hneg_int]
      have hne : j - k ≠ 0 := (sub_neg.mpr hj_lt).ne
      have hne' : k - j ≠ 0 := (sub_pos.mpr hj_lt).ne'
      field_simp [hne, hne']
      ring
    · have hmap : Tendsto (fun j : ℝ ↦ j - k) (𝓝[>] k) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun j : ℝ ↦ j - k) k :=
            continuousAt_id.sub continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with j hj using sub_pos.mpr (mem_Ioi.mp hj)
      refine (hlin_right.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with j _
      dsimp only [Function.comp_def]
      rw [show k + (j - k) = j by ring, one_div]
  rw [hasDerivAt_iff_tendsto_slope]
  have hsum := herr_tendsto.add hlin_ne
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with j _
  simp [slope_def_field, inv_mul_eq_div]

/-! ### Integration by Parts Identity for `g'(k)` -/

private lemma gDeriv_eq_ibp (F : RegularValueDist) (hMax : F.θMax < ⊤) {k : ℝ} (hk : 0 < k) :
    gDeriv F k =
      (if lowerMatchingLimit F.quantileFn = ⊥ then 0
       else F.θMin * (xOfT F ((lowerMatchingLimit F.quantileFn).toReal + k) - F.θMin / 2) *
         peaceTailP F k ((lowerMatchingLimit F.quantileFn).toReal + k)) +
      (∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s) -
      (1 / 2) * ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k) := by
  let B := F.θMax.toReal
  have hB := (toReal_θMax_pos F hMax).le
  have hx'_int := (integrable_xDeriv F hMax).1
  have hx'_meas := measurable_xDeriv F hMax
  have hm_x := (monotone_xOfT F hMax).measurable
  have hP_meas := (continuous_peaceTailP F hMax k).measurable
  have hW_meas := (continuous_weightW F hMax k).measurable
  -- Integrability of the three pieces
  have hint_main : Integrable (fun s ↦ xDeriv F s * psiK F k (s + k)) volume := by
    refine (hx'_int.const_mul (max 1 B)).mono'
      (hx'_meas.mul ((measurable_psiK F hMax k).comp
        (measurable_id.add measurable_const))).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (xDeriv_nonneg F hMax s), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_psiK_le F hMax k (s + k)) (xDeriv_nonneg F hMax s)
  have hint_t1 : Integrable
      (fun s ↦ (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s) volume := by
    refine (hx'_int.const_mul B).mono'
      ((((hm_x.comp (measurable_id.add measurable_const)).sub hm_x).mul
        (hP_meas.comp (measurable_id.add measurable_const))).mul hx'_meas).aestronglyMeasurable ?_
    filter_upwards with s
    have hdx : 0 ≤ xOfT F (s + k) - xOfT F s :=
      sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))
    have hP_le : peaceTailP F k (s + k) ≤ 1 :=
      (peaceTailP_le_weightW F hMax k (s + k)).trans (weightW_le_one F hMax k (s + k))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hdx (peaceTailP_nonneg F hMax k _))
      (xDeriv_nonneg F hMax s))]
    have h1 : (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) ≤ B := by
      calc (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k)
          ≤ (xOfT F (s + k) - xOfT F s) * 1 := mul_le_mul_of_nonneg_left hP_le hdx
        _ ≤ B := by linarith [xOfT_le_θMax F hMax (s + k), xOfT_nonneg F hMax s]
    exact mul_le_mul_of_nonneg_right h1 (xDeriv_nonneg F hMax s)
  have hint_t2 : Integrable
      (fun s ↦ (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)) volume := by
    have hx_diff := (integral_abs_sub_translate_of_monotone hB (monotone_xOfT F hMax)
      (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax) (tendsto_xOfT_atBot F hMax)
      (tendsto_xOfT_atTop F hMax) 0 (-k)).1
    refine (hx_diff.abs.const_mul (B ^ 2)).mono'
      ((((hm_x.comp (measurable_id.add measurable_const)).sub hm_x).mul (hm_x.pow_const 2)).mul
        (hW_meas.comp (measurable_id.add measurable_const))).aestronglyMeasurable ?_
    filter_upwards with s
    have hdx : 0 ≤ xOfT F (s + k) - xOfT F s :=
      sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))
    have hdx_eq : xOfT F (s + k) - xOfT F s = |xOfT F (s - (-k)) - xOfT F (s - 0)| := by
      rw [sub_neg_eq_add, sub_zero, abs_of_nonneg hdx]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hdx (sq_nonneg _))
      (weightW_pos F hMax k _).le), hdx_eq]
    have h1 : (xOfT F s) ^ 2 * weightW F k (s + k) ≤ B ^ 2 := by
      have hsq : (xOfT F s) ^ 2 ≤ B ^ 2 :=
        sq_le_sq' (by linarith [xOfT_nonneg F hMax s]) (xOfT_le_θMax F hMax s)
      nlinarith [weightW_le_one F hMax k (s + k), weightW_pos F hMax k (s + k),
        sq_nonneg (xOfT F s)]
    calc |xOfT F (s - (-k)) - xOfT F (s - 0)| * (xOfT F s) ^ 2 * weightW F k (s + k)
        = |xOfT F (s - (-k)) - xOfT F (s - 0)| * ((xOfT F s) ^ 2 * weightW F k (s + k)) := by ring
      _ ≤ |xOfT F (s - (-k)) - xOfT F (s - 0)| * B ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = B ^ 2 * |xOfT F (s - (-k)) - xOfT F (s - 0)| := mul_comm _ _
  -- Antiderivative Fk on activeSet F
  let Fk : ℝ → ℝ := fun s ↦
    (xOfT F s + (xOfT F s) ^ 2 / 2) * peaceTailP F k (s + k) - xOfT F s * weightW F k (s + k)
  let ibpInt : ℝ → ℝ := fun s ↦
    xDeriv F s * ((1 + xOfT F s) * peaceTailP F k (s + k) - weightW F k (s + k)) +
      (1 / 2) * ((xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k))
  have hint_ibp : Integrable ibpInt volume := by
    have heq : ibpInt = fun s ↦ xDeriv F s * psiK F k (s + k) -
        (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s +
        (1 / 2) * ((xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)) :=
      funext fun s ↦ by dsimp [ibpInt, psiK]; ring
    rw [heq]; exact (hint_main.sub hint_t1).add (hint_t2.const_mul (1 / 2))
  have hFk_deriv : ∀ s ∈ activeSet F, HasDerivAt Fk (ibpInt s) s := fun s hs ↦ by
    have hsk : s + k ∈ activeSet F := activeSet_upward hs (by linarith)
    have hcx_s : ContinuousAt (xOfT F) s :=
      (continuousOn_xOfT_activeSet F hMax).continuousAt ((isOpen_activeSet F).mem_nhds hs)
    have hcx_sk : ContinuousAt (xOfT F) (s + k) :=
      (continuousOn_xOfT_activeSet F hMax).continuousAt ((isOpen_activeSet F).mem_nhds hsk)
    have hdx := hasDerivAt_xOfT F hMax hs
    have hdP : HasDerivAt (fun r ↦ peaceTailP F k (r + k))
        (-((xOfT F s + xOfT F (s + k)) * weightW F k (s + k))) s := by
      have h := (hasDerivAt_peaceTailP F hMax k (s + k) (by simpa using hcx_s) hcx_sk).comp s
        ((hasDerivAt_id s).add_const k)
      simpa [Function.comp_def] using h
    have hdW : HasDerivAt (fun r ↦ weightW F k (r + k))
        (-(xOfT F s + xOfT F (s + k) + xOfT F s * xOfT F (s + k)) * weightW F k (s + k)) s := by
      have h := (hasDerivAt_weightW F hMax k (s + k) (by simpa using hcx_s) hcx_sk).comp s
        ((hasDerivAt_id s).add_const k)
      simpa [Function.comp_def] using h
    have hdx_poly : HasDerivAt (fun r ↦ xOfT F r + (xOfT F r) ^ 2 / 2)
        ((1 + xOfT F s) * xDeriv F s) s := by
      have hsq := (hdx.pow 2).div_const 2
      exact (hdx.add hsq).congr_deriv (by ring)
    exact ((hdx_poly.mul hdP).sub (hdx.mul hdW)).congr_deriv (by dsimp [ibpInt]; ring)
  have hFk_top : Tendsto Fk atTop (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ peaceTailP F k (s + k)) atTop (𝓝 0) :=
      (tendsto_peaceTailP_atTop F hMax k).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun s ↦ weightW F k (s + k)) atTop (𝓝 0) :=
      (tendsto_weightW_atTop F hMax k).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h3 : Tendsto (fun s ↦ xOfT F s + (xOfT F s) ^ 2 / 2) atTop (𝓝 (B + B ^ 2 / 2)) :=
      (tendsto_xOfT_atTop F hMax).add (((tendsto_xOfT_atTop F hMax).pow 2).div_const 2)
    simpa [Fk] using (h3.mul h1).sub ((tendsto_xOfT_atTop F hMax).mul h2)
  have hftc_Ioi : ∀ a ∈ activeSet F, ∫ s in Ioi a, ibpInt s = -Fk a := fun a ha ↦ by
    have hftc : ∀ b ≥ a, ∫ s in a..b, ibpInt s = Fk b - Fk a := fun b hab ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (fun s hs ↦ (hFk_deriv s (activeSet_upward ha hs.1)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hFk_deriv s (activeSet_upward ha hs.1.le))
        hint_ibp.intervalIntegrable
    have hlim1 : Tendsto (fun b ↦ ∫ s in a..b, ibpInt s) atTop (𝓝 (∫ s in Ioi a, ibpInt s)) :=
      intervalIntegral_tendsto_integral_Ioi a hint_ibp.integrableOn tendsto_id
    have hlim2 : Tendsto (fun b ↦ ∫ s in a..b, ibpInt s) atTop (𝓝 (-Fk a)) := by
      have h : Tendsto (fun b ↦ Fk b - Fk a) atTop (𝓝 (0 - Fk a)) := hFk_top.sub tendsto_const_nhds
      rw [zero_sub] at h
      exact h.congr' (by filter_upwards [Ici_mem_atTop a] with b hb using (hftc b hb).symm)
    exact tendsto_nhds_unique hlim1 hlim2
  have hsplit_int : ∫ s : ℝ, ibpInt s =
      (∫ s : ℝ, xDeriv F s * psiK F k (s + k)) -
      (∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s) +
      (1 / 2) * ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k) := by
    have hint_sub : Integrable (fun s ↦ xDeriv F s * psiK F k (s + k) -
        (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s) volume :=
      hint_main.sub hint_t1
    have heq : ∀ s, ibpInt s = (xDeriv F s * psiK F k (s + k) -
        (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s) +
        (1 / 2) * ((xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)) :=
      fun s ↦ by dsimp [ibpInt, psiK]; ring
    simp_rw [heq]
    rw [integral_add hint_sub (hint_t2.const_mul (1 / 2)),
      integral_sub hint_main hint_t1, integral_const_mul]
  by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
  · have hact : ∀ a : ℝ, a ∈ activeSet F := fun a ↦ by simp [activeSet, hbot, EReal.bot_lt_coe]
    have hFk_bot : Tendsto Fk atBot (𝓝 0) := by
      have h1 : Tendsto (fun s ↦ xOfT F s + (xOfT F s) ^ 2 / 2) atBot (𝓝 0) := by
        simpa using
          (tendsto_xOfT_atBot F hMax).add (((tendsto_xOfT_atBot F hMax).pow 2).div_const 2)
      have h2 : Tendsto (fun s ↦ peaceTailP F k (s + k)) atBot (𝓝 (peaceShiftG F k)) :=
        (tendsto_peaceTailP_atBot F hMax hk.le).comp (tendsto_id.atBot_add tendsto_const_nhds)
      have h3 : Tendsto (fun s ↦ weightW F k (s + k)) atBot (𝓝 1) :=
        (tendsto_weightW_atBot F hMax k).comp (tendsto_id.atBot_add tendsto_const_nhds)
      simpa [Fk] using (h1.mul h2).sub ((tendsto_xOfT_atBot F hMax).mul h3)
    have hlim1 := tendsto_integral_Ioi_atBot hint_ibp
    have hlim2 : Tendsto (fun a ↦ ∫ s in Ioi a, ibpInt s) atBot (𝓝 0) := by
      have h : Tendsto (fun a ↦ -Fk a) atBot (𝓝 0) := by simpa using hFk_bot.neg
      exact h.congr fun a ↦ (hftc_Ioi a (hact a)).symm
    have hzero := tendsto_nhds_unique hlim1 hlim2
    unfold gDeriv
    rw [if_pos hbot, if_pos hbot, zero_add, zero_add]
    linarith
  · have htop := lowerMatchingLimit_ne_top F
    set t₀ := (lowerMatchingLimit F.quantileFn).toReal
    have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    have hzero_le : ∀ s ≤ t₀, ibpInt s = 0 := fun s hs ↦ by
      have hnot : s ∉ activeSet F := by
        change ¬ lowerMatchingLimit F.quantileFn < (s : EReal)
        rw [ht₀, EReal.coe_lt_coe_iff]; exact not_lt.mpr hs
      simp [ibpInt, xDeriv_of_notMem hnot, xOfT_of_notMem hnot]
    have hIoi_eq_univ : ∫ s in Ioi t₀, ibpInt s = ∫ s : ℝ, ibpInt s := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioi t₀
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs, hzero_le s (not_lt.mp hs)]
    have hlim1 : Tendsto (fun a ↦ ∫ s in Ioi a, ibpInt s) (𝓝[>] t₀)
        (𝓝 (∫ s in Ioi t₀, ibpInt s)) := by
      have heq : ∀ a > t₀, ∫ s in Ioi a, ibpInt s =
          (∫ s in Ioi t₀, ibpInt s) - ∫ s in t₀..a, ibpInt s := fun a ha ↦ by
        have hunion : Ioi t₀ = Ioc t₀ a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
        rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_ibp.integrableOn hint_ibp.integrableOn, intervalIntegral.integral_of_le ha.le]
        ring
      have hcont := intervalIntegral.continuous_primitive (fun u v ↦ hint_ibp.intervalIntegrable) t₀
      have h0 : Tendsto (fun a ↦ (∫ s in Ioi t₀, ibpInt s) - ∫ s in t₀..a, ibpInt s) (𝓝[>] t₀)
          (𝓝 (∫ s in Ioi t₀, ibpInt s)) := by
        have hc : Tendsto (fun a ↦ (∫ s in Ioi t₀, ibpInt s) - ∫ s in t₀..a, ibpInt s) (𝓝[>] t₀)
            (𝓝 ((∫ s in Ioi t₀, ibpInt s) - ∫ s in t₀..t₀, ibpInt s)) :=
          (tendsto_const_nhds.sub (hcont.continuousAt (x := t₀)).tendsto).mono_left
            nhdsWithin_le_nhds
        simpa using hc
      exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with a ha using (heq a ha).symm)
    have hFk_bot : Tendsto Fk (𝓝[>] t₀)
        (𝓝 ((F.θMin + F.θMin ^ 2 / 2) * peaceTailP F k (t₀ + k) -
          F.θMin * weightW F k (t₀ + k))) := by
      have hx_lim := tendsto_xOfT_nhdsGT_lower F hMax ht₀
      have hP_lim : Tendsto (fun s ↦ peaceTailP F k (s + k)) (𝓝[>] t₀)
          (𝓝 (peaceTailP F k (t₀ + k))) :=
        (((continuous_peaceTailP F hMax k).comp (continuous_id.add continuous_const)).continuousAt
          |>.tendsto).mono_left nhdsWithin_le_nhds
      have hW_lim : Tendsto (fun s ↦ weightW F k (s + k)) (𝓝[>] t₀)
          (𝓝 (weightW F k (t₀ + k))) :=
        (((continuous_weightW F hMax k).comp (continuous_id.add continuous_const)).continuousAt
          |>.tendsto).mono_left nhdsWithin_le_nhds
      exact ((hx_lim.add ((hx_lim.pow 2).div_const 2)).mul hP_lim).sub (hx_lim.mul hW_lim)
    have hlim2 : Tendsto (fun a ↦ ∫ s in Ioi a, ibpInt s) (𝓝[>] t₀)
        (𝓝 (-((F.θMin + F.θMin ^ 2 / 2) * peaceTailP F k (t₀ + k) -
          F.θMin * weightW F k (t₀ + k)))) := by
      refine hFk_bot.neg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha_act : a ∈ activeSet F := by
        change lowerMatchingLimit F.quantileFn < (a : EReal)
        rw [ht₀, EReal.coe_lt_coe_iff]; exact ha
      exact (hftc_Ioi a ha_act).symm
    have hval := tendsto_nhds_unique hlim1 hlim2
    rw [hIoi_eq_univ] at hval
    unfold gDeriv
    rw [if_neg hbot, if_neg hbot]
    change F.θMin * psiK F k (t₀ + k) + ∫ s : ℝ, xDeriv F s * psiK F k (s + k) = _
    have hmain_val : ∫ s : ℝ, xDeriv F s * psiK F k (s + k) =
        (∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s) -
        ((1 / 2) * ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)) -
        ((F.θMin + F.θMin ^ 2 / 2) * peaceTailP F k (t₀ + k) -
          F.θMin * weightW F k (t₀ + k)) := by linarith
    rw [hmain_val]
    dsimp only [psiK]
    ring

/-! ## 5. Positivity of `g'(k)` for Small `k > 0` and Local Strict Minimum -/

private lemma tendsto_peaceTailP_shift (F : RegularValueDist) (hMax : F.θMax < ⊤) (s : ℝ) :
    Tendsto (fun k : ℝ ↦ peaceTailP F k (s + k)) (𝓝[≥] (0 : ℝ)) (𝓝 (peaceTailP F 0 s)) := by
  let B := F.θMax.toReal
  have hW_lim : Tendsto (fun k : ℝ ↦ weightW F k (s + k)) (𝓝[≥] (0 : ℝ)) (𝓝 (weightW F 0 s)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let C := (1 + B) * B + 1
    have hC : 0 < C := by
      have hB := toReal_θMax_pos F hMax
      dsimp [C, B]; nlinarith
    refine ⟨ε / C, div_pos hε hC, fun k hk hdist ↦ ?_⟩
    have hk_nn : 0 ≤ k := hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hk_nn] at hdist
    rw [Real.dist_eq]
    calc |weightW F k (s + k) - weightW F 0 s|
        ≤ (1 + B) * B * k := abs_weightW_shift_sub_zero_le F hMax hk_nn s
      _ ≤ C * k := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hk_nn
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
      _ = ε := mul_div_cancel₀ _ hC.ne'
  have hp_lim : Tendsto (fun k : ℝ ↦ condPeaceP F k (s + k))
      (𝓝[≥] (0 : ℝ)) (𝓝 (condPeaceP F 0 s)) := by
    have h0 : Tendsto (fun k : ℝ ↦ condPeaceP F 0 (s + k)) (𝓝[≥] (0 : ℝ))
        (𝓝 (condPeaceP F 0 s)) := by
      have hc : ContinuousAt (fun k : ℝ ↦ condPeaceP F 0 (s + k)) 0 :=
        ((continuous_condPeaceP F hMax 0).comp (continuous_const.add continuous_id)).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hdiff : Tendsto (fun k : ℝ ↦ condPeaceP F k (s + k) - condPeaceP F 0 (s + k))
        (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let C := max 1 B * B + 1
      have hC : 0 < C := by
        have h1 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
        have hB := toReal_θMax_pos F hMax
        dsimp [C, B]; nlinarith
      refine ⟨ε / C, div_pos hε hC, fun k hk hdist ↦ ?_⟩
      have hk_nn : 0 ≤ k := hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hk_nn] at hdist
      rw [Real.dist_eq, sub_zero]
      calc |condPeaceP F k (s + k) - condPeaceP F 0 (s + k)|
          ≤ max 1 B * B * |k - 0| := abs_condPeaceP_sub_le F hMax k 0 (s + k)
        _ = max 1 B * B * k := by rw [sub_zero, abs_of_nonneg hk_nn]
        _ ≤ C * k := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hk_nn
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
        _ = ε := mul_div_cancel₀ _ hC.ne'
    have hsum := hdiff.add h0
    rw [zero_add] at hsum
    exact hsum.congr fun k ↦ by ring
  have hprod := hW_lim.mul hp_lim
  have hrhs : weightW F 0 s * condPeaceP F 0 s = peaceTailP F 0 s := by
    unfold condPeaceP
    exact mul_div_cancel₀ _ (weightW_pos F hMax 0 s).ne'
  rw [hrhs] at hprod
  refine hprod.congr fun k ↦ ?_
  unfold condPeaceP
  exact mul_div_cancel₀ _ (weightW_pos F hMax k (s + k)).ne'

/-! ### Case 1: Positive Lower Support Endpoint (`0 < F.θMin`) -/

private lemma exists_pos_gDeriv_of_θMin_pos (F : RegularValueDist) (hMax : F.θMax < ⊤)
    (hℓ : 0 < F.θMin) :
    ∃ δ > 0, ∀ k ∈ Ioo (0 : ℝ) δ, 0 < gDeriv F k := by
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hbot : lowerMatchingLimit F.quantileFn ≠ ⊥ := lowerMatchingLimit_gt_bot_of_θMin_pos F hℓ
  have htop : lowerMatchingLimit F.quantileFn ≠ ⊤ := lowerMatchingLimit_ne_top F
  set t₀ := (lowerMatchingLimit F.quantileFn).toReal
  have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  have hP0_pos : 0 < peaceTailP F 0 t₀ := peaceTailP_pos F hMax 0 t₀
  have hlim := tendsto_peaceTailP_shift F hMax t₀
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlim (peaceTailP F 0 t₀ / 2) (half_pos hP0_pos)
  let δ := min δ₁ (F.θMin ^ 2 * peaceTailP F 0 t₀ / (2 * (B ^ 3 + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos (mul_pos (sq_pos_of_pos hℓ) hP0_pos)
    (by positivity))
  refine ⟨δ, hδ_pos, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := hk.1
  have hk_lt_δ₁ : k < δ₁ := hk.2.trans_le (min_le_left _ _)
  have hk_lt_δ₂ : k < F.θMin ^ 2 * peaceTailP F 0 t₀ / (2 * (B ^ 3 + 1)) :=
    hk.2.trans_le (min_le_right _ _)
  have hPk_ge : peaceTailP F 0 t₀ / 2 ≤ peaceTailP F k (t₀ + k) := by
    have hd := hδ₁ hk_pos.le (by rw [Real.dist_eq, sub_zero, abs_of_pos hk_pos]; exact hk_lt_δ₁)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hx_ge : F.θMin ≤ xOfT F (t₀ + k) := by
    have hlim_x := tendsto_xOfT_nhdsGT_lower F hMax ht₀
    exact le_of_tendsto hlim_x (by
      filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + k by linarith)] with s hs
      exact monotone_xOfT F hMax hs.2.le)
  have hT0 : F.θMin ^ 2 * peaceTailP F 0 t₀ / 4 ≤
      F.θMin * (xOfT F (t₀ + k) - F.θMin / 2) * peaceTailP F k (t₀ + k) := by
    have h1 : F.θMin / 2 ≤ xOfT F (t₀ + k) - F.θMin / 2 := by linarith
    have h2 : F.θMin * (F.θMin / 2) ≤ F.θMin * (xOfT F (t₀ + k) - F.θMin / 2) :=
      mul_le_mul_of_nonneg_left h1 hℓ.le
    calc F.θMin ^ 2 * peaceTailP F 0 t₀ / 4
        = (F.θMin * (F.θMin / 2)) * (peaceTailP F 0 t₀ / 2) := by ring
      _ ≤ (F.θMin * (xOfT F (t₀ + k) - F.θMin / 2)) * peaceTailP F k (t₀ + k) :=
          mul_le_mul h2 hPk_ge (half_pos hP0_pos).le (mul_nonneg hℓ.le (by linarith))
  have hT1 : 0 ≤ ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s :=
    integral_nonneg fun s ↦ mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (monotone_xOfT F hMax (by linarith)))
        (peaceTailP_nonneg F hMax k _))
      (xDeriv_nonneg F hMax s)
  have hT2 : (1 / 2) * ∫ s : ℝ,
        (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k) ≤
      (1 / 2) * B ^ 3 * k := by
    obtain ⟨hx_int, hx_val⟩ := integral_abs_sub_translate_of_monotone hB.le
      (monotone_xOfT F hMax) (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax)
      (tendsto_xOfT_atBot F hMax) (tendsto_xOfT_atTop F hMax) 0 (-k)
    have hm_x := (monotone_xOfT F hMax).measurable
    have hW_meas := (continuous_weightW F hMax k).measurable
    have hint_t2 : Integrable
        (fun s ↦ (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)) volume := by
      refine (hx_int.abs.const_mul (B ^ 2)).mono'
        ((((hm_x.comp (measurable_id.add measurable_const)).sub hm_x).mul (hm_x.pow_const 2)).mul
          (hW_meas.comp (measurable_id.add measurable_const))).aestronglyMeasurable ?_
      filter_upwards with s
      have hdx : 0 ≤ xOfT F (s + k) - xOfT F s :=
        sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))
      have hdx_eq : xOfT F (s + k) - xOfT F s = |xOfT F (s - (-k)) - xOfT F (s - 0)| := by
        rw [sub_neg_eq_add, sub_zero, abs_of_nonneg hdx]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hdx (sq_nonneg _))
        (weightW_pos F hMax k _).le), hdx_eq]
      have hsq : (xOfT F s) ^ 2 * weightW F k (s + k) ≤ B ^ 2 := by
        have h1 : (xOfT F s) ^ 2 ≤ B ^ 2 :=
          sq_le_sq' (by linarith [xOfT_nonneg F hMax s]) (xOfT_le_θMax F hMax s)
        nlinarith [weightW_le_one F hMax k (s + k), weightW_pos F hMax k (s + k),
          sq_nonneg (xOfT F s)]
      calc |xOfT F (s - (-k)) - xOfT F (s - 0)| * (xOfT F s) ^ 2 * weightW F k (s + k)
          = |xOfT F (s - (-k)) - xOfT F (s - 0)| * ((xOfT F s) ^ 2 * weightW F k (s + k)) := by
            ring
        _ ≤ |xOfT F (s - (-k)) - xOfT F (s - 0)| * B ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
        _ = B ^ 2 * |xOfT F (s - (-k)) - xOfT F (s - 0)| := mul_comm _ _
    have hle : ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k) ≤
        B ^ 3 * k := by
      calc ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)
          ≤ ∫ s : ℝ, B ^ 2 * |xOfT F (s - (-k)) - xOfT F (s - 0)| := by
            refine integral_mono hint_t2 (hx_int.abs.const_mul (B ^ 2)) fun s ↦ ?_
            have hdx : 0 ≤ xOfT F (s + k) - xOfT F s :=
              sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))
            have hdx_eq : xOfT F (s + k) - xOfT F s = |xOfT F (s - (-k)) - xOfT F (s - 0)| := by
              rw [sub_neg_eq_add, sub_zero, abs_of_nonneg hdx]
            rw [hdx_eq]
            have hsq : (xOfT F s) ^ 2 * weightW F k (s + k) ≤ B ^ 2 := by
              have h1 : (xOfT F s) ^ 2 ≤ B ^ 2 :=
                sq_le_sq' (by linarith [xOfT_nonneg F hMax s]) (xOfT_le_θMax F hMax s)
              nlinarith [weightW_le_one F hMax k (s + k), weightW_pos F hMax k (s + k),
                sq_nonneg (xOfT F s)]
            calc |xOfT F (s - (-k)) - xOfT F (s - 0)| * (xOfT F s) ^ 2 * weightW F k (s + k)
                = |xOfT F (s - (-k)) - xOfT F (s - 0)| *
                    ((xOfT F s) ^ 2 * weightW F k (s + k)) := by ring
              _ ≤ |xOfT F (s - (-k)) - xOfT F (s - 0)| * B ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
              _ = B ^ 2 * |xOfT F (s - (-k)) - xOfT F (s - 0)| := mul_comm _ _
        _ = B ^ 2 * ∫ s : ℝ, |xOfT F (s - (-k)) - xOfT F (s - 0)| := integral_const_mul _ _
        _ = B ^ 2 * (B * |0 - (-k)|) := by rw [hx_val]
        _ = B ^ 3 * k := by rw [sub_neg_eq_add, zero_add, abs_of_pos hk_pos]; ring
    linarith
  have hT2_lt : (1 / 2) * B ^ 3 * k < F.θMin ^ 2 * peaceTailP F 0 t₀ / 4 := by
    have h1 : k * (2 * (B ^ 3 + 1)) < F.θMin ^ 2 * peaceTailP F 0 t₀ :=
      (lt_div_iff₀ (by positivity)).mp hk_lt_δ₂
    nlinarith
  rw [gDeriv_eq_ibp F hMax hk_pos, if_neg hbot]
  linarith

/-! ### Case 2: Zero Lower Support Endpoint (`F.θMin = 0`) — Sharp Integral Inequality -/

private lemma integrableOn_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) (c : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-α * r)) (Ioi c) volume :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) c

private lemma integral_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) (c : ℝ) :
    ∫ r in Ioi c, Real.exp (-α * r) = Real.exp (-α * c) / α := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) c, neg_div_neg_eq]

private lemma integral_Ioi_add_left (f : ℝ → ℝ) (z : ℝ) :
    ∫ r in Ioi (0 : ℝ), f (z + r) = ∫ y in Ioi z, f y := by
  have hind : (Ioi (0 : ℝ)).indicator (fun r ↦ f (z + r)) =
      fun r ↦ (Ioi z).indicator f (z + r) := by
    ext r; by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr,
        indicator_of_mem (show z + r ∈ Ioi z by dsimp [Ioi]; linarith [mem_Ioi.mp hr])]
    · rw [indicator_of_notMem hr,
        indicator_of_notMem (show z + r ∉ Ioi z by
          dsimp [Ioi]; linarith [not_lt.mp (show ¬ (0 : ℝ) < r from hr)])]
  rw [← integral_indicator measurableSet_Ioi, hind,
    integral_add_left_eq_self ((Ioi z).indicator f) z, integral_indicator measurableSet_Ioi]

private lemma integrableOn_Ioi_add_left {f : ℝ → ℝ} {z : ℝ}
    (hf : IntegrableOn f (Ioi z) volume) :
    IntegrableOn (fun r ↦ f (z + r)) (Ioi (0 : ℝ)) volume := by
  have hind : (Ioi (0 : ℝ)).indicator (fun r ↦ f (z + r)) =
      fun r ↦ (Ioi z).indicator f (z + r) := by
    ext r; by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr,
        indicator_of_mem (show z + r ∈ Ioi z by dsimp [Ioi]; linarith [mem_Ioi.mp hr])]
    · rw [indicator_of_notMem hr,
        indicator_of_notMem (show z + r ∉ Ioi z by
          dsimp [Ioi]; linarith [not_lt.mp (show ¬ (0 : ℝ) < r from hr)])]
  rw [← integrable_indicator_iff measurableSet_Ioi, hind]
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr hf).comp_add_left z

private lemma sq_integral_mul_le_mul_sq {s : Set ℝ} {A C : ℝ → ℝ}
    (hA2 : IntegrableOn (fun x ↦ A x ^ 2) s volume)
    (hC2 : IntegrableOn (fun x ↦ C x ^ 2) s volume)
    (hAC : IntegrableOn (fun x ↦ A x * C x) s volume) :
    (∫ x in s, A x * C x) ^ 2 ≤ (∫ x in s, A x ^ 2) * (∫ x in s, C x ^ 2) := by
  set I_A := ∫ x in s, A x ^ 2
  set I_C := ∫ x in s, C x ^ 2
  set I_AC := ∫ x in s, A x * C x
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I_A - 2 * t * I_AC + I_C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in s, (t * A x - C x) ^ 2 :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hexp : ∀ x, (t * A x - C x) ^ 2 =
        (t ^ 2 * A x ^ 2 - 2 * t * (A x * C x)) + C x ^ 2 := fun x ↦ by ring
    have h1 : IntegrableOn (fun x ↦ t ^ 2 * A x ^ 2) s volume := hA2.const_mul (t ^ 2)
    have h2 : IntegrableOn (fun x ↦ 2 * t * (A x * C x)) s volume := hAC.const_mul (2 * t)
    have h12 : IntegrableOn (fun x ↦ t ^ 2 * A x ^ 2 - 2 * t * (A x * C x)) s volume := h1.sub h2
    simp_rw [hexp] at hnn
    rw [integral_add h12 hC2, integral_sub h1 h2, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hIA_nn : 0 ≤ I_A := integral_nonneg fun x ↦ sq_nonneg _
  rcases hIA_nn.eq_or_lt with hIA0 | hIA_pos
  · have hIAC0 : I_AC = 0 := by
      by_contra hne
      have hq := hquad ((I_C + 1) / (2 * I_AC))
      rw [← hIA0, mul_zero, zero_sub] at hq
      have h2ne : 2 * I_AC ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : 2 * ((I_C + 1) / (2 * I_AC)) * I_AC = I_C + 1 := by
        field_simp [h2ne]
      linarith
    rw [hIAC0, ← hIA0]; norm_num
  · have hq := hquad (I_AC / I_A)
    have hsimp : (I_AC / I_A) ^ 2 * I_A - 2 * (I_AC / I_A) * I_AC + I_C =
        (I_A * I_C - I_AC ^ 2) / I_A := by field_simp [hIA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma convex_activeSet (F : RegularValueDist) : Convex ℝ (activeSet F) := by
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · refine activeSet_upward hx ?_
    have h1 : b * x ≤ b * y := mul_le_mul_of_nonneg_left hxy hb
    have h2 : x = a * x + b * x := by rw [← add_mul, hab, one_mul]
    linarith
  · refine activeSet_upward hy ?_
    have h1 : a * y ≤ a * x := mul_le_mul_of_nonneg_left hyx ha
    have h2 : y = a * y + b * y := by rw [← add_mul, hab, one_mul]
    linarith

private def zMap (F : RegularValueDist) (s : ℝ) : ℝ :=
  -Real.log (weightW F 0 s)

open Classical in
private def sOfZ (F : RegularValueDist) (z : ℝ) : ℝ :=
  if h : ∃ s ∈ activeSet F, zMap F s = z then Classical.choose h else 0

private def VOfZ (F : RegularValueDist) (z : ℝ) : ℝ :=
  if 0 < z then xOfT F (sOfZ F z) else 0

private def ROfZ (F : RegularValueDist) (z : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), Real.exp (-r) / (2 + VOfZ F (z + r))

private lemma exp_neg_zMap (F : RegularValueDist) (hMax : F.θMax < ⊤) (s : ℝ) :
    Real.exp (-zMap F s) = weightW F 0 s := by
  unfold zMap
  rw [neg_neg, Real.exp_log (weightW_pos F hMax 0 s)]

private lemma zMap_pos_of_mem (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {s : ℝ} (hs : s ∈ activeSet F) :
    0 < zMap F s := by
  unfold zMap
  rw [neg_pos]
  have hu := (uOfT_spec F hMax hs).1
  have hlt : weightW F 0 s < 1 :=
    lt_of_le_of_lt (weightW_le_one_sub_uOfT F hMax 0 s) (by linarith [hu.1])
  exact Real.log_neg (weightW_pos F hMax 0 s) hlt

private lemma continuous_zMap (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Continuous (zMap F) :=
  ((continuous_weightW F hMax 0).log fun s ↦ (weightW_pos F hMax 0 s).ne').neg

private lemma hasDerivAt_zMap (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {s : ℝ} (hs : s ∈ activeSet F) :
    HasDerivAt (zMap F) (xOfT F s * (2 + xOfT F s)) s := by
  have hcx : ContinuousAt (xOfT F) s :=
    (continuousOn_xOfT_activeSet F hMax).continuousAt ((isOpen_activeSet F).mem_nhds hs)
  have hdW := hasDerivAt_weightW F hMax 0 s (by simpa using hcx) hcx
  have hW_ne := (weightW_pos F hMax 0 s).ne'
  refine (hdW.log hW_ne).neg.congr_deriv ?_
  rw [sub_zero]
  field_simp [hW_ne]
  ring

private lemma strictMonoOn_zMap (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    StrictMonoOn (zMap F) (activeSet F) := by
  refine strictMonoOn_of_deriv_pos (convex_activeSet F) (continuous_zMap F hMax).continuousOn ?_
  intro s hs
  have hs_act : s ∈ activeSet F := interior_subset hs
  rw [(hasDerivAt_zMap F hMax hs_act).deriv]
  have hx := xOfT_pos_of_mem F hMax hs_act
  positivity

private lemma tendsto_zMap_atTop (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Tendsto (zMap F) atTop atTop := by
  have hW : Tendsto (weightW F 0) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_weightW_atTop F hMax 0,
      Eventually.of_forall fun s ↦ weightW_pos F hMax 0 s⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hW)

private lemma zMap_image_activeSet (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    zMap F '' activeSet F = Ioi (0 : ℝ) := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact zMap_pos_of_mem F hMax hs
  · intro hz
    have hz_pos : 0 < z := hz
    obtain ⟨b0, hb0⟩ :=
      (tendsto_atTop.mp (tendsto_zMap_atTop F hMax) (z + 1)).exists_forall_of_atTop
    let b := max b0 0
    have hb_act : b ∈ activeSet F := activeSet_upward (zero_mem_activeSet F hMax) (le_max_right _ _)
    have hzb : z < zMap F b := lt_of_lt_of_le (by linarith) (hb0 b (le_max_left _ _))
    have hex_a : ∃ a ∈ activeSet F, a ≤ b ∧ zMap F a < z := by
      by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
      · have hW_bot : Tendsto (zMap F) atBot (𝓝 0) := by
          have h : Tendsto (fun s ↦ -Real.log (weightW F 0 s)) atBot (𝓝 0) := by
            simpa using ((tendsto_weightW_atBot F hMax 0).log (by norm_num)).neg
          exact h
        obtain ⟨a0, ha0⟩ := (hW_bot.eventually (Iio_mem_nhds hz_pos)).exists_forall_of_atBot
        let a := min a0 b
        refine ⟨a, ?_, min_le_right _ _, ha0 a (min_le_left _ _)⟩
        change lowerMatchingLimit F.quantileFn < (a : EReal)
        rw [hbot]; exact EReal.bot_lt_coe _
      · have htop := lowerMatchingLimit_ne_top F
        set t₀ := (lowerMatchingLimit F.quantileFn).toReal
        have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
          (EReal.coe_toReal htop hbot).symm
        have ht₀_lt_b : t₀ < b := by
          have hb' : lowerMatchingLimit F.quantileFn < (b : EReal) := hb_act
          rwa [ht₀, EReal.coe_lt_coe_iff] at hb'
        have hWt₀ : weightW F 0 t₀ = 1 := by
          rw [weightW_eq_exp_neg_integral F hMax 0 t₀]
          have hzero :
              ∫ s in Iic t₀, (xOfT F (s - 0) + xOfT F s + xOfT F (s - 0) * xOfT F s) = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
            have hnot : s ∉ activeSet F := by
              change ¬ lowerMatchingLimit F.quantileFn < (s : EReal)
              rw [ht₀, EReal.coe_lt_coe_iff]; exact not_lt.mpr hs
            simp [xOfT_of_notMem hnot]
          rw [hzero, neg_zero, Real.exp_zero]
        have hzt₀ : zMap F t₀ = 0 := by unfold zMap; rw [hWt₀, Real.log_one, neg_zero]
        have hlim : Tendsto (zMap F) (𝓝[>] t₀) (𝓝 0) := by
          rw [← hzt₀]
          exact (continuous_zMap F hMax).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h1 : ∀ᶠ a in 𝓝[>] t₀, a < b := nhdsWithin_le_nhds (Iio_mem_nhds ht₀_lt_b)
        have hev : ∀ᶠ a in 𝓝[>] t₀, a < b ∧ zMap F a < z :=
          h1.and (hlim.eventually (Iio_mem_nhds hz_pos))
        obtain ⟨a, ⟨ha_lt_b, haz⟩, ha_gt⟩ :=
          (hev.and self_mem_nhdsWithin).exists
        refine ⟨a, ?_, ha_lt_b.le, haz⟩
        change lowerMatchingLimit F.quantileFn < (a : EReal)
        rw [ht₀, EReal.coe_lt_coe_iff]; exact ha_gt
    obtain ⟨a, ha_act, hab, hza⟩ := hex_a
    have hmem : z ∈ Icc (zMap F a) (zMap F b) := ⟨hza.le, hzb.le⟩
    obtain ⟨s, hs_Icc, hzs⟩ := intermediate_value_Icc hab (continuous_zMap F hMax).continuousOn hmem
    exact ⟨s, activeSet_upward ha_act hs_Icc.1, hzs⟩

private lemma sOfZ_spec (F : RegularValueDist) (hMax : F.θMax < ⊤) {z : ℝ} (hz : 0 < z) :
    sOfZ F z ∈ activeSet F ∧ zMap F (sOfZ F z) = z := by
  have hex : ∃ s ∈ activeSet F, zMap F s = z := by
    have hmem : z ∈ zMap F '' activeSet F := by rw [zMap_image_activeSet F hMax]; exact hz
    exact hmem
  unfold sOfZ
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private lemma sOfZ_zMap (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {s : ℝ} (hs : s ∈ activeSet F) :
    sOfZ F (zMap F s) = s := by
  have hspec := sOfZ_spec F hMax (zMap_pos_of_mem F hMax hs)
  exact (strictMonoOn_zMap F hMax).injOn hspec.1 hs hspec.2

private lemma strictMonoOn_sOfZ (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    StrictMonoOn (sOfZ F) (Ioi (0 : ℝ)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have h1 := sOfZ_spec F hMax hz₁
  have h2 := sOfZ_spec F hMax hz₂
  by_contra hle
  push Not at hle
  have hge := (strictMonoOn_zMap F hMax).monotoneOn h2.1 h1.1 hle
  rw [h1.2, h2.2] at hge
  linarith

private lemma monotone_VOfZ (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Monotone (VOfZ F) := by
  intro z₁ z₂ hle
  by_cases h1 : 0 < z₁
  · have h2 : 0 < z₂ := lt_of_lt_of_le h1 hle
    unfold VOfZ
    rw [if_pos h1, if_pos h2]
    exact monotone_xOfT F hMax ((strictMonoOn_sOfZ F hMax).monotoneOn h1 h2 hle)
  · unfold VOfZ
    rw [if_neg h1]
    split_ifs
    · exact xOfT_nonneg F hMax _
    · exact le_rfl

private lemma VOfZ_pos (F : RegularValueDist) (hMax : F.θMax < ⊤) {z : ℝ} (hz : 0 < z) :
    0 < VOfZ F z := by
  unfold VOfZ
  rw [if_pos hz]
  exact xOfT_pos_of_mem F hMax (sOfZ_spec F hMax hz).1

private lemma VOfZ_nonneg (F : RegularValueDist) (hMax : F.θMax < ⊤) (z : ℝ) :
    0 ≤ VOfZ F z := by
  unfold VOfZ
  split_ifs
  · exact xOfT_nonneg F hMax _
  · exact le_rfl

private lemma VOfZ_le_θMax (F : RegularValueDist) (hMax : F.θMax < ⊤) (z : ℝ) :
    VOfZ F z ≤ F.θMax.toReal := by
  unfold VOfZ
  split_ifs
  · exact xOfT_le_θMax F hMax _
  · exact (toReal_θMax_pos F hMax).le

private lemma VOfZ_zMap (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {s : ℝ} (hs : s ∈ activeSet F) :
    VOfZ F (zMap F s) = xOfT F s := by
  unfold VOfZ
  rw [if_pos (zMap_pos_of_mem F hMax hs), sOfZ_zMap F hMax hs]

private lemma integrableOn_ROfZ_integrand (F : RegularValueDist) (hMax : F.θMax < ⊤) (z : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r) / (2 + VOfZ F (z + r))) (Ioi (0 : ℝ)) volume := by
  have hm := (monotone_VOfZ F hMax).measurable
  have hmeas : Measurable (fun r : ℝ ↦ Real.exp (-r) / (2 + VOfZ F (z + r))) :=
    (Real.continuous_exp.measurable.comp measurable_neg).div
      (measurable_const.add (hm.comp (measurable_const.add measurable_id)))
  have hexp : IntegrableOn (fun r : ℝ ↦ (1 / 2) * Real.exp (-1 * r)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_mul_Ioi one_pos 0).const_mul (1 / 2)
  refine hexp.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with r
  have hden : (2 : ℝ) ≤ 2 + VOfZ F (z + r) := by linarith [VOfZ_nonneg F hMax (z + r)]
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith)),
    neg_one_mul]
  calc Real.exp (-r) / (2 + VOfZ F (z + r))
      ≤ Real.exp (-r) / 2 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hden
    _ = 1 / 2 * Real.exp (-r) := by ring

private lemma ROfZ_ge (F : RegularValueDist) (hMax : F.θMax < ⊤) (z : ℝ) :
    1 / (2 + F.θMax.toReal) ≤ ROfZ F z := by
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  have h1 : ∫ r in Ioi (0 : ℝ), (1 / (2 + B)) * Real.exp (-1 * r) = 1 / (2 + B) := by
    rw [integral_const_mul, integral_exp_neg_mul_Ioi one_pos 0]
    simp
  rw [← h1]
  refine setIntegral_mono_on ((integrableOn_exp_neg_mul_Ioi one_pos 0).const_mul _)
    (integrableOn_ROfZ_integrand F hMax z) measurableSet_Ioi fun r _ ↦ ?_
  rw [neg_one_mul]
  have hden : 2 + VOfZ F (z + r) ≤ 2 + B := by linarith [VOfZ_le_θMax F hMax (z + r)]
  have hpos : 0 < 2 + VOfZ F (z + r) := by linarith [VOfZ_nonneg F hMax (z + r)]
  calc 1 / (2 + B) * Real.exp (-r)
      = Real.exp (-r) / (2 + B) := by ring
    _ ≤ Real.exp (-r) / (2 + VOfZ F (z + r)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hpos hden

private lemma ROfZ_pos (F : RegularValueDist) (hMax : F.θMax < ⊤) (z : ℝ) :
    0 < ROfZ F z :=
  lt_of_lt_of_le (div_pos one_pos (by linarith [toReal_θMax_pos F hMax])) (ROfZ_ge F hMax z)

private lemma ROfZ_le_half (F : RegularValueDist) (hMax : F.θMax < ⊤) (z : ℝ) :
    ROfZ F z ≤ 1 / 2 := by
  have h1 : ∫ r in Ioi (0 : ℝ), (1 / 2 : ℝ) * Real.exp (-1 * r) = 1 / 2 := by
    rw [integral_const_mul, integral_exp_neg_mul_Ioi one_pos 0]
    simp
  rw [← h1]
  refine setIntegral_mono_on (integrableOn_ROfZ_integrand F hMax z)
    ((integrableOn_exp_neg_mul_Ioi one_pos 0).const_mul _) measurableSet_Ioi fun r _ ↦ ?_
  rw [neg_one_mul]
  have hden : (2 : ℝ) ≤ 2 + VOfZ F (z + r) := by linarith [VOfZ_nonneg F hMax (z + r)]
  calc Real.exp (-r) / (2 + VOfZ F (z + r))
      ≤ Real.exp (-r) / 2 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hden
    _ = 1 / 2 * Real.exp (-r) := by ring

private lemma antitone_ROfZ (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    Antitone (ROfZ F) := by
  intro z₁ z₂ hle
  refine setIntegral_mono_on (integrableOn_ROfZ_integrand F hMax z₂)
    (integrableOn_ROfZ_integrand F hMax z₁) measurableSet_Ioi fun r _ ↦ ?_
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le
    (by linarith [VOfZ_nonneg F hMax (z₁ + r)])
    (by linarith [monotone_VOfZ F hMax (by linarith : z₁ + r ≤ z₂ + r)])

private lemma peaceTailP_eq_two_mul_exp_mul_ROfZ (F : RegularValueDist) (hMax : F.θMax < ⊤)
    {s : ℝ} (hs : s ∈ activeSet F) :
    peaceTailP F 0 s = 2 * weightW F 0 s * ROfZ F (zMap F s) := by
  set z := zMap F s
  have hz_pos : 0 < z := zMap_pos_of_mem F hMax hs
  have himg : zMap F '' Ioi s = Ioi z := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact strictMonoOn_zMap F hMax hs (activeSet_upward hs (le_of_lt hr)) hr
    · intro hy
      have hy_pos : 0 < y := hz_pos.trans hy
      have hspec := sOfZ_spec F hMax hy_pos
      refine ⟨sOfZ F y, ?_, hspec.2⟩
      change s < sOfZ F y
      by_contra hle
      push Not at hle
      have hge := (strictMonoOn_zMap F hMax).monotoneOn hspec.1 hs hle
      rw [hspec.2] at hge
      linarith [mem_Ioi.mp hy]
  have hchg := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun r hr ↦ (hasDerivAt_zMap F hMax (activeSet_upward hs (le_of_lt hr))).hasDerivWithinAt)
    ((strictMonoOn_zMap F hMax).monotoneOn.mono fun r hr ↦ activeSet_upward hs (le_of_lt hr))
    (fun y ↦ 2 * Real.exp (-y) / (2 + VOfZ F y))
  rw [himg] at hchg
  have hsimp_rhs : ∫ r in Ioi s,
        (xOfT F r * (2 + xOfT F r)) • (2 * Real.exp (-zMap F r) / (2 + VOfZ F (zMap F r))) =
      peaceTailP F 0 s := by
    unfold peaceTailP
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_act : r ∈ activeSet F := activeSet_upward hs (le_of_lt hr)
    rw [smul_eq_mul, exp_neg_zMap F hMax r, VOfZ_zMap F hMax hr_act, sub_zero]
    have hden : 2 + xOfT F r ≠ 0 := by linarith [xOfT_nonneg F hMax r]
    field_simp [hden]
    ring
  rw [hsimp_rhs] at hchg
  rw [← hchg, ← integral_Ioi_add_left]
  unfold ROfZ
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [show -(z + r) = -z + -r by ring, Real.exp_add, exp_neg_zMap F hMax s]
  ring

private lemma three_mul_J_eq_N_of_θMin_zero (F : RegularValueDist) (hMax : F.θMax < ⊤)
    (hℓ : F.θMin = 0) :
    3 * (∫ s : ℝ, weightW F 0 s * (xOfT F s) ^ 2 * xDeriv F s) =
      ∫ z in Ioi (0 : ℝ), Real.exp (-z) * (VOfZ F z) ^ 3 := by
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hx'_int := (integrable_xDeriv F hMax).1
  have hx'_meas := measurable_xDeriv F hMax
  have hm_x := (monotone_xOfT F hMax).measurable
  have hW_meas := (continuous_weightW F hMax 0).measurable
  -- Integrability of J integrand and N integrand in s-coordinates
  have hint_J : Integrable (fun s ↦ weightW F 0 s * (xOfT F s) ^ 2 * xDeriv F s) volume := by
    refine (hx'_int.const_mul (B ^ 2)).mono'
      ((hW_meas.mul (hm_x.pow_const 2)).mul hx'_meas).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (weightW_pos F hMax 0 s).le (sq_nonneg _))
      (xDeriv_nonneg F hMax s))]
    have hsq : weightW F 0 s * (xOfT F s) ^ 2 ≤ B ^ 2 := by
      have h1 : (xOfT F s) ^ 2 ≤ B ^ 2 :=
        sq_le_sq' (by linarith [xOfT_nonneg F hMax s]) (xOfT_le_θMax F hMax s)
      nlinarith [weightW_le_one F hMax 0 s, weightW_pos F hMax 0 s, sq_nonneg (xOfT F s)]
    exact mul_le_mul_of_nonneg_right hsq (xDeriv_nonneg F hMax s)
  have hint_Ns : Integrable
      (fun s ↦ (xOfT F s * (2 + xOfT F s)) * weightW F 0 s * (xOfT F s) ^ 3) volume := by
    have hrate : Integrable
        (fun s ↦ (xOfT F (s - 0) + xOfT F s) * weightW F 0 s +
          xOfT F (s - 0) * xOfT F s * weightW F 0 s) volume :=
      (integrable_rate_mul_weightW F hMax 0).1.add (integrable_rate_mul_weightW F hMax 0).2
    refine (hrate.const_mul (B ^ 3)).mono'
      ((((hm_x.mul (measurable_const.add hm_x)).mul hW_meas)).mul
        (hm_x.pow_const 3)).aestronglyMeasurable ?_
    filter_upwards with s
    have hx := xOfT_nonneg F hMax s
    have hW := (weightW_pos F hMax 0 s).le
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : (xOfT F s) ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ hx (xOfT_le_θMax F hMax s) 3
    have hrate_eq : (xOfT F (s - 0) + xOfT F s) * weightW F 0 s +
        xOfT F (s - 0) * xOfT F s * weightW F 0 s =
        (xOfT F s * (2 + xOfT F s)) * weightW F 0 s := by rw [sub_zero]; ring
    rw [hrate_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  -- FTC on activeSet F for H(s) = weightW F 0 s * (xOfT F s)^3
  let H : ℝ → ℝ := fun s ↦ weightW F 0 s * (xOfT F s) ^ 3
  let H' : ℝ → ℝ := fun s ↦
    3 * (weightW F 0 s * (xOfT F s) ^ 2 * xDeriv F s) -
      (xOfT F s * (2 + xOfT F s)) * weightW F 0 s * (xOfT F s) ^ 3
  have hint_H' : Integrable H' volume := (hint_J.const_mul 3).sub hint_Ns
  have hH_deriv : ∀ s ∈ activeSet F, HasDerivAt H (H' s) s := fun s hs ↦ by
    have hcx : ContinuousAt (xOfT F) s :=
      (continuousOn_xOfT_activeSet F hMax).continuousAt ((isOpen_activeSet F).mem_nhds hs)
    have hdW := hasDerivAt_weightW F hMax 0 s (by simpa using hcx) hcx
    have hdx := hasDerivAt_xOfT F hMax hs
    exact (hdW.mul (hdx.pow 3)).congr_deriv (by dsimp [H']; rw [sub_zero]; ring)
  have hH_top : Tendsto H atTop (𝓝 0) := by
    simpa [H] using (tendsto_weightW_atTop F hMax 0).mul ((tendsto_xOfT_atTop F hMax).pow 3)
  have hftc_Ioi : ∀ a ∈ activeSet F, ∫ s in Ioi a, H' s = -H a := fun a ha ↦ by
    have hftc : ∀ b ≥ a, ∫ s in a..b, H' s = H b - H a := fun b hab ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (fun s hs ↦ (hH_deriv s (activeSet_upward ha hs.1)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hH_deriv s (activeSet_upward ha hs.1.le))
        hint_H'.intervalIntegrable
    have hlim1 := intervalIntegral_tendsto_integral_Ioi a hint_H'.integrableOn tendsto_id
    have hlim2 : Tendsto (fun b ↦ ∫ s in a..b, H' s) atTop (𝓝 (-H a)) := by
      have h : Tendsto (fun b ↦ H b - H a) atTop (𝓝 (0 - H a)) := hH_top.sub tendsto_const_nhds
      rw [zero_sub] at h
      exact h.congr' (by filter_upwards [Ici_mem_atTop a] with b hb using (hftc b hb).symm)
    exact tendsto_nhds_unique hlim1 hlim2
  have hH'_zero : ∫ s : ℝ, H' s = 0 := by
    by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
    · have hact : ∀ a : ℝ, a ∈ activeSet F := fun a ↦ by simp [activeSet, hbot, EReal.bot_lt_coe]
      have hH_bot : Tendsto H atBot (𝓝 0) := by
        simpa [H] using (tendsto_weightW_atBot F hMax 0).mul ((tendsto_xOfT_atBot F hMax).pow 3)
      have hlim1 := tendsto_integral_Ioi_atBot hint_H'
      have hlim2 : Tendsto (fun a ↦ ∫ s in Ioi a, H' s) atBot (𝓝 0) :=
        (by simpa using hH_bot.neg : Tendsto (fun a ↦ -H a) atBot (𝓝 0)).congr fun a ↦
          (hftc_Ioi a (hact a)).symm
      exact tendsto_nhds_unique hlim1 hlim2
    · have htop := lowerMatchingLimit_ne_top F
      set t₀ := (lowerMatchingLimit F.quantileFn).toReal
      have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
        (EReal.coe_toReal htop hbot).symm
      have hzero_le : ∀ s ≤ t₀, H' s = 0 := fun s hs ↦ by
        have hnot : s ∉ activeSet F := by
          change ¬ lowerMatchingLimit F.quantileFn < (s : EReal)
          rw [ht₀, EReal.coe_lt_coe_iff]; exact not_lt.mpr hs
        simp [H', xOfT_of_notMem hnot, xDeriv_of_notMem hnot]
      have hIoi_eq : ∫ s in Ioi t₀, H' s = ∫ s : ℝ, H' s := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Ioi t₀
        · rw [indicator_of_mem hs]
        · rw [indicator_of_notMem hs, hzero_le s (not_lt.mp hs)]
      have hlim1 : Tendsto (fun a ↦ ∫ s in Ioi a, H' s) (𝓝[>] t₀) (𝓝 (∫ s in Ioi t₀, H' s)) := by
        have heq : ∀ a > t₀, ∫ s in Ioi a, H' s =
            (∫ s in Ioi t₀, H' s) - ∫ s in t₀..a, H' s := fun a ha ↦ by
          have hunion : Ioi t₀ = Ioc t₀ a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
          rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            hint_H'.integrableOn hint_H'.integrableOn, intervalIntegral.integral_of_le ha.le]
          ring
        have hcont :=
          intervalIntegral.continuous_primitive (fun u v ↦ hint_H'.intervalIntegrable) t₀
        have h0 : Tendsto (fun a ↦ (∫ s in Ioi t₀, H' s) - ∫ s in t₀..a, H' s) (𝓝[>] t₀)
            (𝓝 (∫ s in Ioi t₀, H' s)) := by
          have hc : Tendsto (fun a ↦ (∫ s in Ioi t₀, H' s) - ∫ s in t₀..a, H' s) (𝓝[>] t₀)
              (𝓝 ((∫ s in Ioi t₀, H' s) - ∫ s in t₀..t₀, H' s)) :=
            (tendsto_const_nhds.sub (hcont.continuousAt (x := t₀)).tendsto).mono_left
              nhdsWithin_le_nhds
          simpa using hc
        exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with a ha using (heq a ha).symm)
      have hH_bot : Tendsto H (𝓝[>] t₀) (𝓝 0) := by
        have h1 : Tendsto (weightW F 0) (𝓝[>] t₀) (𝓝 (weightW F 0 t₀)) :=
          (continuous_weightW F hMax 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (xOfT F) (𝓝[>] t₀) (𝓝 0) := by
          simpa [hℓ] using tendsto_xOfT_nhdsGT_lower F hMax ht₀
        simpa [H] using h1.mul (h2.pow 3)
      have hlim2 : Tendsto (fun a ↦ ∫ s in Ioi a, H' s) (𝓝[>] t₀) (𝓝 0) := by
        refine (by simpa using hH_bot.neg : Tendsto (fun a ↦ -H a) (𝓝[>] t₀) (𝓝 0)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a ha
        have ha_act : a ∈ activeSet F := by
          change lowerMatchingLimit F.quantileFn < (a : EReal)
          rw [ht₀, EReal.coe_lt_coe_iff]; exact ha
        exact (hftc_Ioi a ha_act).symm
      rw [← hIoi_eq]
      exact tendsto_nhds_unique hlim1 hlim2
  have h3J_eq_Ns : 3 * (∫ s : ℝ, weightW F 0 s * (xOfT F s) ^ 2 * xDeriv F s) =
      ∫ s : ℝ, (xOfT F s * (2 + xOfT F s)) * weightW F 0 s * (xOfT F s) ^ 3 := by
    have hsub : ∫ s : ℝ, H' s =
        3 * (∫ s : ℝ, weightW F 0 s * (xOfT F s) ^ 2 * xDeriv F s) -
        ∫ s : ℝ, (xOfT F s * (2 + xOfT F s)) * weightW F 0 s * (xOfT F s) ^ 3 := by
      dsimp only [H']
      rw [integral_sub (hint_J.const_mul 3) hint_Ns, integral_const_mul]
    linarith
  -- Change of variables z = zMap F s on activeSet F
  have hchg := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (isOpen_activeSet F).measurableSet
    (fun s hs ↦ (hasDerivAt_zMap F hMax hs).hasDerivWithinAt)
    (strictMonoOn_zMap F hMax).monotoneOn
    (fun z ↦ Real.exp (-z) * (VOfZ F z) ^ 3)
  rw [zMap_image_activeSet F hMax] at hchg
  have hact_eq : ∫ s in activeSet F,
        (xOfT F s * (2 + xOfT F s)) • (Real.exp (-zMap F s) * (VOfZ F (zMap F s)) ^ 3) =
      ∫ s : ℝ, (xOfT F s * (2 + xOfT F s)) * weightW F 0 s * (xOfT F s) ^ 3 := by
    rw [← integral_indicator (isOpen_activeSet F).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ activeSet F
    · rw [indicator_of_mem hs, smul_eq_mul, exp_neg_zMap F hMax s, VOfZ_zMap F hMax hs]
      ring
    · rw [indicator_of_notMem hs]
      dsimp only
      rw [xOfT_of_notMem hs]
      ring
  rw [h3J_eq_Ns, ← hact_eq, ← hchg]

private lemma integrableOn_L_integrand (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    IntegrableOn (fun s : ℝ ↦ (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s)
      (activeSet F) volume := by
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hm_x := (monotone_xOfT F hMax).measurable
  have hW_meas := (continuous_weightW F hMax 0).measurable
  have hP_meas := (continuous_peaceTailP F hMax 0).measurable
  have hrate := (integrable_rate_mul_weightW F hMax 0).1.integrableOn (s := activeSet F)
  refine (hrate.const_mul ((2 + B) / 2 * B ^ 3)).mono'
    (((hW_meas.pow_const 2).mul (hm_x.pow_const 4)).div hP_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (isOpen_activeSet F).measurableSet] with s hs
  have hW := weightW_pos F hMax 0 s
  have hP := peaceTailP_pos F hMax 0 s
  have hx := xOfT_nonneg F hMax s
  rw [Real.norm_of_nonneg (by positivity)]
  have hP_ge : 2 / (2 + B) * weightW F 0 s ≤ peaceTailP F 0 s := by
    rw [peaceTailP_eq_two_mul_exp_mul_ROfZ F hMax hs]
    have hR := ROfZ_ge F hMax (zMap F s)
    calc 2 / (2 + B) * weightW F 0 s
        = 2 * weightW F 0 s * (1 / (2 + B)) := by ring
      _ ≤ 2 * weightW F 0 s * ROfZ F (zMap F s) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
  have hdiv : (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s ≤
      (2 + B) / 2 * weightW F 0 s * (xOfT F s) ^ 4 := by
    rw [div_le_iff₀ hP]
    calc (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4
        = ((2 + B) / 2 * weightW F 0 s * (xOfT F s) ^ 4) * (2 / (2 + B) * weightW F 0 s) := by
          field_simp [(show 2 + B ≠ 0 by linarith)]
      _ ≤ ((2 + B) / 2 * weightW F 0 s * (xOfT F s) ^ 4) * peaceTailP F 0 s :=
          mul_le_mul_of_nonneg_left hP_ge (by positivity)
  have hpow : (xOfT F s) ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ hx (xOfT_le_θMax F hMax s) 3
  have hx_le_rate : xOfT F s ≤ xOfT F (s - 0) + xOfT F s := by rw [sub_zero]; linarith
  calc (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s
      ≤ (2 + B) / 2 * weightW F 0 s * (xOfT F s) ^ 4 := hdiv
    _ = ((2 + B) / 2 * (xOfT F s) ^ 3) * (xOfT F s * weightW F 0 s) := by ring
    _ ≤ ((2 + B) / 2 * B ^ 3) * ((xOfT F (s - 0) + xOfT F s) * weightW F 0 s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
          (mul_le_mul_of_nonneg_right hx_le_rate hW.le) (by positivity) (by positivity)

private lemma L_eq_z_integral (F : RegularValueDist) (hMax : F.θMax < ⊤) :
    ∫ s in activeSet F, (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s =
      (1 / 2) * ∫ z in Ioi (0 : ℝ),
        Real.exp (-z) * (VOfZ F z) ^ 3 / ((2 + VOfZ F z) * ROfZ F z) := by
  have hchg := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (isOpen_activeSet F).measurableSet
    (fun s hs ↦ (hasDerivAt_zMap F hMax hs).hasDerivWithinAt)
    (strictMonoOn_zMap F hMax).monotoneOn
    (fun z ↦ (1 / 2) * (Real.exp (-z) * (VOfZ F z) ^ 3 / ((2 + VOfZ F z) * ROfZ F z)))
  rw [zMap_image_activeSet F hMax, integral_const_mul] at hchg
  rw [hchg]
  refine setIntegral_congr_fun (isOpen_activeSet F).measurableSet fun s hs ↦ ?_
  rw [smul_eq_mul, exp_neg_zMap F hMax s, VOfZ_zMap F hMax hs,
    peaceTailP_eq_two_mul_exp_mul_ROfZ F hMax hs]
  have h1 : 2 + xOfT F s ≠ 0 := by linarith [xOfT_nonneg F hMax s]
  have h2 : weightW F 0 s ≠ 0 := (weightW_pos F hMax 0 s).ne'
  have h3 : ROfZ F (zMap F s) ≠ 0 := (ROfZ_pos F hMax _).ne'
  field_simp [h1, h2, h3]

private lemma sharp_L_lt_two_mul_J (F : RegularValueDist) (hMax : F.θMax < ⊤)
    (hℓ : F.θMin = 0) :
    0 < (∫ s : ℝ, weightW F 0 s * (xOfT F s) ^ 2 * xDeriv F s) ∧
    0 < (∫ s in activeSet F, (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s) ∧
    (∫ s in activeSet F, (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s) <
      2 * (∫ s : ℝ, weightW F 0 s * (xOfT F s) ^ 2 * xDeriv F s) := by
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  set J := ∫ s : ℝ, weightW F 0 s * (xOfT F s) ^ 2 * xDeriv F s
  set L := ∫ s in activeSet F, (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s
  set N := ∫ z in Ioi (0 : ℝ), Real.exp (-z) * (VOfZ F z) ^ 3
  have h3J : 3 * J = N := three_mul_J_eq_N_of_θMin_zero F hMax hℓ
  have hm_V := (monotone_VOfZ F hMax).measurable
  have hm_R := (antitone_ROfZ F hMax).measurable
  have hint_N : IntegrableOn (fun z : ℝ ↦ Real.exp (-z) * (VOfZ F z) ^ 3) (Ioi (0 : ℝ)) volume := by
    refine ((integrableOn_exp_neg_mul_Ioi one_pos 0).const_mul (B ^ 3)).mono'
      ((Real.continuous_exp.measurable.comp measurable_neg).mul
        (hm_V.pow_const 3)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (VOfZ_nonneg F hMax z) 3)),
      neg_one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (VOfZ_nonneg F hMax z) (VOfZ_le_θMax F hMax z) 3) (Real.exp_pos _).le
  -- Positivity of c₀ = ∫_{Ioc 0 1} exp(-z) V(z)^3 dz, hence N > 0, J > 0, L > 0
  set c₀ := ∫ z in Ioc (0 : ℝ) 1, Real.exp (-z) * (VOfZ F z) ^ 3
  have hc₀_pos : 0 < c₀ := by
    have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Ioc (0 : ℝ) 1 := fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩
    have hconst_pos : 0 < Real.exp (-1) * (VOfZ F (1 / 2)) ^ 3 :=
      mul_pos (Real.exp_pos _) (pow_pos (VOfZ_pos F hMax (by norm_num)) 3)
    have hlow : (1 / 2 : ℝ) * (Real.exp (-1) * (VOfZ F (1 / 2)) ^ 3) ≤
        ∫ z in Ioc (1 / 2 : ℝ) 1, Real.exp (-z) * (VOfZ F z) ^ 3 := by
      have h1 : ∫ _ in Ioc (1 / 2 : ℝ) 1, Real.exp (-1) * (VOfZ F (1 / 2)) ^ 3 =
          (1 / 2 : ℝ) * (Real.exp (-1) * (VOfZ F (1 / 2)) ^ 3) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc]
        norm_num
      rw [← h1]
      refine setIntegral_mono_on
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        (hint_N.mono_set (fun z hz ↦ show (0 : ℝ) < z by linarith [hz.1]))
        measurableSet_Ioc fun z hz ↦ ?_
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hz.2]))
        (pow_le_pow_left₀ (VOfZ_nonneg F hMax _) (monotone_VOfZ F hMax hz.1.le) 3)
        (pow_nonneg (VOfZ_nonneg F hMax _) 3) (Real.exp_pos _).le
    have hmono : ∫ z in Ioc (1 / 2 : ℝ) 1, Real.exp (-z) * (VOfZ F z) ^ 3 ≤ c₀ :=
      setIntegral_mono_set (hint_N.mono_set Ioc_subset_Ioi_self)
        (Eventually.of_forall fun z ↦ mul_nonneg (Real.exp_pos _).le
          (pow_nonneg (VOfZ_nonneg F hMax z) 3))
        hsub.eventuallyLE
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hconst_pos]
  have hN_pos : 0 < N := by
    have hle : c₀ ≤ N := setIntegral_mono_set hint_N
      (Eventually.of_forall fun z ↦ mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (VOfZ_nonneg F hMax z) 3))
      Ioc_subset_Ioi_self.eventuallyLE
    linarith
  have hJ_pos : 0 < J := by linarith
  -- Integrability and positivity of g_L(z) = exp(-z) V(z)^3 / ((2 + V(z)) R(z))
  let gL : ℝ → ℝ := fun z ↦ Real.exp (-z) * (VOfZ F z) ^ 3 / ((2 + VOfZ F z) * ROfZ F z)
  have hint_gL : IntegrableOn gL (Ioi (0 : ℝ)) volume := by
    refine ((integrableOn_exp_neg_mul_Ioi one_pos 0).const_mul ((2 + B) * B ^ 3 / 2)).mono'
      (((Real.continuous_exp.measurable.comp measurable_neg).mul (hm_V.pow_const 3)).div
        ((measurable_const.add hm_V).mul hm_R)).aestronglyMeasurable ?_
    filter_upwards with z
    have hden_ge : 2 / (2 + B) ≤ (2 + VOfZ F z) * ROfZ F z := by
      have h1 : (2 : ℝ) ≤ 2 + VOfZ F z := by linarith [VOfZ_nonneg F hMax z]
      have h2 := ROfZ_ge F hMax z
      calc 2 / (2 + B) = 2 * (1 / (2 + B)) := by ring
        _ ≤ (2 + VOfZ F z) * ROfZ F z := mul_le_mul h1 h2 (by positivity) (by linarith)
    have hden_pos : 0 < (2 + VOfZ F z) * ROfZ F z := lt_of_lt_of_le (by positivity) hden_ge
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (VOfZ_nonneg F hMax z) 3)) hden_pos.le), neg_one_mul]
    have hnum_le : Real.exp (-z) * (VOfZ F z) ^ 3 ≤ Real.exp (-z) * B ^ 3 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (VOfZ_nonneg F hMax z) (VOfZ_le_θMax F hMax z) 3) (Real.exp_pos _).le
    calc Real.exp (-z) * (VOfZ F z) ^ 3 / ((2 + VOfZ F z) * ROfZ F z)
        ≤ Real.exp (-z) * B ^ 3 / (2 / (2 + B)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (2 + B) * B ^ 3 / 2 * Real.exp (-z) := by
          field_simp [(show 2 + B ≠ 0 by linarith)]
  have hL_pos : 0 < L := by
    rw [show L = (1 / 2) * ∫ z in Ioi (0 : ℝ), gL z from L_eq_z_integral F hMax]
    have hlow : (1 / ((2 + B) * (1 / 2))) * c₀ ≤ ∫ z in Ioi (0 : ℝ), gL z := by
      calc (1 / ((2 + B) * (1 / 2))) * c₀
          = ∫ z in Ioc (0 : ℝ) 1, (1 / ((2 + B) * (1 / 2))) * (Real.exp (-z) * (VOfZ F z) ^ 3) :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ z in Ioc (0 : ℝ) 1, gL z := by
            refine setIntegral_mono_on ((hint_N.mono_set Ioc_subset_Ioi_self).const_mul _)
              (hint_gL.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun z _ ↦ ?_
            dsimp only [gL]
            have hden : (2 + VOfZ F z) * ROfZ F z ≤ (2 + B) * (1 / 2) :=
              mul_le_mul (by linarith [VOfZ_le_θMax F hMax z]) (ROfZ_le_half F hMax z)
                (ROfZ_pos F hMax z).le (by linarith)
            have hden_pos : 0 < (2 + VOfZ F z) * ROfZ F z :=
              mul_pos (by linarith [VOfZ_nonneg F hMax z]) (ROfZ_pos F hMax z)
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left
              (mul_nonneg (Real.exp_pos _).le (pow_nonneg (VOfZ_nonneg F hMax z) 3)) hden_pos hden
        _ ≤ ∫ z in Ioi (0 : ℝ), gL z :=
            setIntegral_mono_set hint_gL
              (Eventually.of_forall fun z ↦ div_nonneg
                (mul_nonneg (Real.exp_pos _).le (pow_nonneg (VOfZ_nonneg F hMax z) 3))
                (mul_pos (by linarith [VOfZ_nonneg F hMax z]) (ROfZ_pos F hMax z)).le)
              Ioc_subset_Ioi_self.eventuallyLE
    have hc_pos : 0 < 1 / ((2 + B) * (1 / 2)) * c₀ := mul_pos (by positivity) hc₀_pos
    linarith
  -- Step 1: Cauchy-Schwarz lower bound for ROfZ F z and monotonicity bound for gL z
  have hCS_gL : ∀ z ∈ Ioi (0 : ℝ), gL z ≤
      (16 / 9) * ∫ r in Ioi (0 : ℝ),
        Real.exp (-(5 / 3) * r) * Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r) := by
    intro z hz
    have hV_pos : 0 < VOfZ F z := VOfZ_pos F hMax hz
    let A : ℝ → ℝ := fun r ↦ Real.exp (-r / 2) / Real.sqrt (2 + VOfZ F (z + r))
    let C : ℝ → ℝ := fun r ↦ Real.exp (-(5 / 6) * r) * Real.sqrt (2 + VOfZ F (z + r))
    have hA2_eq : ∀ r, A r ^ 2 = Real.exp (-r) / (2 + VOfZ F (z + r)) := fun r ↦ by
      dsimp only [A]
      rw [div_pow, ← Real.exp_nat_mul, Real.sq_sqrt (by linarith [VOfZ_nonneg F hMax (z + r)])]
      congr 2; ring
    have hC2_eq : ∀ r, C r ^ 2 = Real.exp (-(5 / 3) * r) * (2 + VOfZ F (z + r)) := fun r ↦ by
      dsimp only [C]
      rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (by linarith [VOfZ_nonneg F hMax (z + r)])]
      congr 2; ring
    have hAC_eq : ∀ r, A r * C r = Real.exp (-(4 / 3) * r) := fun r ↦ by
      dsimp only [A, C]
      have hsq_pos : 0 < Real.sqrt (2 + VOfZ F (z + r)) :=
        Real.sqrt_pos.mpr (by linarith [VOfZ_nonneg F hMax (z + r)])
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hsq_pos.ne', ← Real.exp_add]
      congr 1; ring
    have hA2_int : IntegrableOn (fun r ↦ A r ^ 2) (Ioi (0 : ℝ)) volume := by
      simp_rw [hA2_eq]; exact integrableOn_ROfZ_integrand F hMax z
    have hC2_int : IntegrableOn (fun r ↦ C r ^ 2) (Ioi (0 : ℝ)) volume := by
      simp_rw [hC2_eq]
      refine ((integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 5 / 3) 0).const_mul
          (2 + B)).mono'
        ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
          (measurable_const.add
            (hm_V.comp (measurable_const.add measurable_id)))).aestronglyMeasurable ?_
      filter_upwards with r
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (by linarith [VOfZ_nonneg F hMax (z + r)])), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [VOfZ_le_θMax F hMax (z + r)])
        (Real.exp_pos _).le
    have hAC_int : IntegrableOn (fun r ↦ A r * C r) (Ioi (0 : ℝ)) volume := by
      simp_rw [hAC_eq]; exact integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 4 / 3) 0
    have hcs := sq_integral_mul_le_mul_sq hA2_int hC2_int hAC_int
    simp_rw [hAC_eq, hA2_eq, hC2_eq] at hcs
    rw [integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 4 / 3) 0] at hcs
    have h916 : (9 / 16 : ℝ) ≤ ROfZ F z *
        ∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3) * r) * (2 + VOfZ F (z + r)) := by
      have hval : (Real.exp (-(4 / 3 : ℝ) * 0) / (4 / 3)) ^ 2 = 9 / 16 := by norm_num
      rwa [hval] at hcs
    have hR_inv : 1 / ROfZ F z ≤ (16 / 9) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3) * r) * (2 + VOfZ F (z + r)) := by
      rw [div_le_iff₀ (ROfZ_pos F hMax z)]
      linarith
    have hfac_nn : 0 ≤ Real.exp (-z) * (VOfZ F z) ^ 3 / (2 + VOfZ F z) := by positivity
    have hstep1 : gL z ≤ (16 / 9) *
        ∫ r in Ioi (0 : ℝ), (Real.exp (-z) * (VOfZ F z) ^ 3 / (2 + VOfZ F z)) *
          (Real.exp (-(5 / 3) * r) * (2 + VOfZ F (z + r))) := by
      rw [integral_const_mul]
      calc gL z = (Real.exp (-z) * (VOfZ F z) ^ 3 / (2 + VOfZ F z)) * (1 / ROfZ F z) := by
            dsimp only [gL]
            field_simp [(show 2 + VOfZ F z ≠ 0 by linarith), (ROfZ_pos F hMax z).ne']
        _ ≤ (Real.exp (-z) * (VOfZ F z) ^ 3 / (2 + VOfZ F z)) * ((16 / 9) *
            ∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3) * r) * (2 + VOfZ F (z + r))) :=
            mul_le_mul_of_nonneg_left hR_inv hfac_nn
        _ = (16 / 9) * ((Real.exp (-z) * (VOfZ F z) ^ 3 / (2 + VOfZ F z)) *
            ∫ r in Ioi (0 : ℝ), Real.exp (-(5 / 3) * r) * (2 + VOfZ F (z + r))) := by ring
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hint_rhs : IntegrableOn
        (fun r ↦ Real.exp (-(5 / 3) * r) * Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r))
        (Ioi (0 : ℝ)) volume := by
      refine ((integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 5 / 3) 0).const_mul
          (Real.exp (-z) * (VOfZ F z) ^ 2 * B)).mono'
        ((((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
          measurable_const).mul measurable_const).mul
          (hm_V.comp (measurable_const.add measurable_id))).aestronglyMeasurable ?_
      filter_upwards with r
      have hV_nn := VOfZ_nonneg F hMax (z + r)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := VOfZ_le_θMax F hMax (z + r)
      have h2 : 0 ≤ Real.exp (-(5 / 3) * r) * Real.exp (-z) * (VOfZ F z) ^ 2 := by positivity
      calc Real.exp (-(5 / 3) * r) * Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r)
          ≤ Real.exp (-(5 / 3) * r) * Real.exp (-z) * (VOfZ F z) ^ 2 * B :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = Real.exp (-z) * (VOfZ F z) ^ 2 * B * Real.exp (-(5 / 3) * r) := by ring
    have hC2_int' : IntegrableOn (fun r ↦ Real.exp (-(5 / 3) * r) * (2 + VOfZ F (z + r)))
        (Ioi (0 : ℝ)) volume := by simpa [hC2_eq] using hC2_int
    refine setIntegral_mono_on (hC2_int'.const_mul _) hint_rhs
      measurableSet_Ioi fun r hr ↦ ?_
    have hV_le : VOfZ F z ≤ VOfZ F (z + r) := monotone_VOfZ F hMax (by linarith [mem_Ioi.mp hr])
    have hmono_alg : (VOfZ F z) ^ 3 * (2 + VOfZ F (z + r)) / (2 + VOfZ F z) ≤
        (VOfZ F z) ^ 2 * VOfZ F (z + r) := by
      rw [div_le_iff₀ (by linarith : 0 < 2 + VOfZ F z)]
      nlinarith [sq_nonneg (VOfZ F z)]
    calc (Real.exp (-z) * (VOfZ F z) ^ 3 / (2 + VOfZ F z)) *
          (Real.exp (-(5 / 3) * r) * (2 + VOfZ F (z + r)))
        = Real.exp (-(5 / 3) * r) * Real.exp (-z) *
            ((VOfZ F z) ^ 3 * (2 + VOfZ F (z + r)) / (2 + VOfZ F z)) := by ring
      _ ≤ Real.exp (-(5 / 3) * r) * Real.exp (-z) * ((VOfZ F z) ^ 2 * VOfZ F (z + r)) :=
          mul_le_mul_of_nonneg_left hmono_alg (by positivity)
      _ = Real.exp (-(5 / 3) * r) * Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r) := by ring
  -- Step 2: Tonelli / Fubini swap on Ioi 0 × Ioi 0
  let K : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-(5 / 3) * p.2) * Real.exp (-p.1) * (VOfZ F p.1) ^ 2 * VOfZ F (p.1 + p.2)
  have hK_int : Integrable K
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hprod_dom : Integrable (fun p : ℝ × ℝ ↦ (B ^ 3 * Real.exp (-1 * p.1)) *
        Real.exp (-(5 / 3) * p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      ((integrableOn_exp_neg_mul_Ioi one_pos 0).const_mul (B ^ 3)).mul_prod
        (integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 5 / 3) 0)
    have hK_meas : Measurable K :=
      (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
        (Real.continuous_exp.measurable.comp measurable_fst.neg)).mul
        ((hm_V.comp measurable_fst).pow_const 2)).mul
          (hm_V.comp (measurable_fst.add measurable_snd))
    refine hprod_dom.mono' hK_meas.aestronglyMeasurable ?_
    filter_upwards with p
    have hV_nn := VOfZ_nonneg F hMax (p.1 + p.2)
    rw [Real.norm_of_nonneg (by dsimp [K]; positivity), neg_one_mul]
    have h1 : (VOfZ F p.1) ^ 2 * VOfZ F (p.1 + p.2) ≤ B ^ 3 := by
      have ha : (VOfZ F p.1) ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (VOfZ_nonneg F hMax _) (VOfZ_le_θMax F hMax _) 2
      have hb : VOfZ F (p.1 + p.2) ≤ B := VOfZ_le_θMax F hMax _
      nlinarith [VOfZ_nonneg F hMax (p.1 + p.2), sq_nonneg (VOfZ F p.1)]
    dsimp only [K]
    calc Real.exp (-(5 / 3) * p.2) * Real.exp (-p.1) * (VOfZ F p.1) ^ 2 * VOfZ F (p.1 + p.2)
        = (Real.exp (-p.1) * Real.exp (-(5 / 3) * p.2)) *
            ((VOfZ F p.1) ^ 2 * VOfZ F (p.1 + p.2)) := by ring
      _ ≤ (Real.exp (-p.1) * Real.exp (-(5 / 3) * p.2)) * B ^ 3 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B ^ 3 * Real.exp (-p.1) * Real.exp (-(5 / 3) * p.2) := by ring
  -- Step 3: Elementary cubic Young bound for each r > 0
  have hyoung : ∀ r ∈ Ioi (0 : ℝ),
      ∫ z in Ioi (0 : ℝ), K (z, r) ≤
        Real.exp (-(4 / 3) * r) * (N - (1 / 3) * ∫ y in Ioc (0 : ℝ) r,
          Real.exp (-y) * (VOfZ F y) ^ 3) := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hint_inner : IntegrableOn (fun z : ℝ ↦ Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r))
        (Ioi (0 : ℝ)) volume := by
      refine ((integrableOn_exp_neg_mul_Ioi one_pos 0).const_mul (B ^ 3)).mono'
        (((Real.continuous_exp.measurable.comp measurable_neg).mul (hm_V.pow_const 2)).mul
          (hm_V.comp (measurable_id.add measurable_const))).aestronglyMeasurable ?_
      filter_upwards with z
      have hV_nn := VOfZ_nonneg F hMax (z + r)
      rw [Real.norm_of_nonneg (by positivity), neg_one_mul]
      have h1 : (VOfZ F z) ^ 2 * VOfZ F (z + r) ≤ B ^ 3 := by
        have ha : (VOfZ F z) ^ 2 ≤ B ^ 2 :=
          pow_le_pow_left₀ (VOfZ_nonneg F hMax _) (VOfZ_le_θMax F hMax _) 2
        have hb : VOfZ F (z + r) ≤ B := VOfZ_le_θMax F hMax _
        nlinarith [VOfZ_nonneg F hMax (z + r), sq_nonneg (VOfZ F z)]
      calc Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r)
          = Real.exp (-z) * ((VOfZ F z) ^ 2 * VOfZ F (z + r)) := by ring
        _ ≤ Real.exp (-z) * B ^ 3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = B ^ 3 * Real.exp (-z) := mul_comm _ _
    have hint_shift : IntegrableOn (fun z : ℝ ↦ Real.exp (-(z + r)) * (VOfZ F (z + r)) ^ 3)
        (Ioi (0 : ℝ)) volume := by
      have h := integrableOn_Ioi_add_left
        (f := fun y ↦ Real.exp (-y) * (VOfZ F y) ^ 3) (z := r)
        (hint_N.mono_set (Ioi_subset_Ioi hr_pos.le))
      refine h.congr_fun (fun z _ ↦ by rw [add_comm z r]) measurableSet_Ioi
    have hshift_eq : ∫ z in Ioi (0 : ℝ), Real.exp (-(z + r)) * (VOfZ F (z + r)) ^ 3 =
        N - ∫ y in Ioc (0 : ℝ) r, Real.exp (-y) * (VOfZ F y) ^ 3 := by
      have h1 : ∫ z in Ioi (0 : ℝ), Real.exp (-(z + r)) * (VOfZ F (z + r)) ^ 3 =
          ∫ y in Ioi r, Real.exp (-y) * (VOfZ F y) ^ 3 := by
        rw [← integral_Ioi_add_left (fun y ↦ Real.exp (-y) * (VOfZ F y) ^ 3) r]
        exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [add_comm r z]
      have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) r ∪ Ioi r := (Ioc_union_Ioi_eq_Ioi hr_pos.le).symm
      have hsplit : N = (∫ y in Ioc (0 : ℝ) r, Real.exp (-y) * (VOfZ F y) ^ 3) +
          ∫ y in Ioi r, Real.exp (-y) * (VOfZ F y) ^ 3 := by
        dsimp only [N]
        rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint_N.mono_set Ioc_subset_Ioi_self) (hint_N.mono_set (Ioi_subset_Ioi hr_pos.le))]
      linarith
    have hpt_young : ∀ z ∈ Ioi (0 : ℝ),
        Real.exp (-r / 3) * (Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r)) ≤
          (1 / 3) * (Real.exp (-(z + r)) * (VOfZ F (z + r)) ^ 3) +
          (2 / 3) * (Real.exp (-z) * (VOfZ F z) ^ 3) := fun z _ ↦ by
      let a := Real.exp (-r / 3) * VOfZ F (z + r)
      let b := VOfZ F z
      have ha : 0 ≤ a := mul_nonneg (Real.exp_pos _).le (VOfZ_nonneg F hMax _)
      have hb : 0 ≤ b := VOfZ_nonneg F hMax _
      have halg : 3 * a * b ^ 2 ≤ a ^ 3 + 2 * b ^ 3 := by
        have hfact : a ^ 3 + 2 * b ^ 3 - 3 * a * b ^ 2 = (a - b) ^ 2 * (a + 2 * b) := by ring
        nlinarith [sq_nonneg (a - b)]
      have ha3 : a ^ 3 = Real.exp (-r) * (VOfZ F (z + r)) ^ 3 := by
        dsimp only [a]
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      have hexp_sum : Real.exp (-z) * Real.exp (-r) = Real.exp (-(z + r)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left halg (Real.exp_pos (-z)).le
      have hL : Real.exp (-z) * (3 * a * b ^ 2) =
          3 * (Real.exp (-r / 3) * (Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r))) := by
        dsimp only [a, b]; ring
      have hR : Real.exp (-z) * (a ^ 3 + 2 * b ^ 3) =
          Real.exp (-(z + r)) * (VOfZ F (z + r)) ^ 3 + 2 * (Real.exp (-z) * (VOfZ F z) ^ 3) := by
        rw [ha3, mul_add, ← mul_assoc, hexp_sum]; dsimp only [b]; ring
      linarith
    have hint_young : Real.exp (-r / 3) *
          ∫ z in Ioi (0 : ℝ), Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r) ≤
        N - (1 / 3) * ∫ y in Ioc (0 : ℝ) r, Real.exp (-y) * (VOfZ F y) ^ 3 := by
      have hint_rhs_y : IntegrableOn (fun z : ℝ ↦
          (1 / 3) * (Real.exp (-(z + r)) * (VOfZ F (z + r)) ^ 3) +
            (2 / 3) * (Real.exp (-z) * (VOfZ F z) ^ 3)) (Ioi (0 : ℝ)) volume :=
        (hint_shift.const_mul (1 / 3)).add (hint_N.const_mul (2 / 3))
      rw [← integral_const_mul]
      calc ∫ z in Ioi (0 : ℝ),
              Real.exp (-r / 3) * (Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r))
          ≤ ∫ z in Ioi (0 : ℝ),
              ((1 / 3) * (Real.exp (-(z + r)) * (VOfZ F (z + r)) ^ 3) +
                (2 / 3) * (Real.exp (-z) * (VOfZ F z) ^ 3)) :=
            setIntegral_mono_on (hint_inner.const_mul _) hint_rhs_y
              measurableSet_Ioi hpt_young
        _ = (1 / 3) * (∫ z in Ioi (0 : ℝ), Real.exp (-(z + r)) * (VOfZ F (z + r)) ^ 3) +
              (2 / 3) * N := by
            rw [integral_add (hint_shift.const_mul _) (hint_N.const_mul _),
              integral_const_mul, integral_const_mul]
        _ = N - (1 / 3) * ∫ y in Ioc (0 : ℝ) r, Real.exp (-y) * (VOfZ F y) ^ 3 := by
            rw [hshift_eq]; ring
    have hK_fac : ∫ z in Ioi (0 : ℝ), K (z, r) =
        Real.exp (-(4 / 3) * r) * (Real.exp (-r / 3) *
          ∫ z in Ioi (0 : ℝ), Real.exp (-z) * (VOfZ F z) ^ 2 * VOfZ F (z + r)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      dsimp only [K]
      have hexp : Real.exp (-(4 / 3) * r) * Real.exp (-r / 3) = Real.exp (-(5 / 3) * r) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← mul_assoc, ← mul_assoc, hexp]; ring
    rw [hK_fac]
    exact mul_le_mul_of_nonneg_left hint_young (Real.exp_pos _).le
  -- Step 4: Integrate over r ∈ Ioi 0 = Ioc 0 1 ∪ Ioi 1 and conclude L < 2 * J
  have hK_int_r : IntegrableOn (fun r ↦ ∫ z in Ioi (0 : ℝ), K (z, r)) (Ioi (0 : ℝ)) volume :=
    hK_int.integral_prod_right
  have hK_int_z : IntegrableOn (fun z ↦ ∫ r in Ioi (0 : ℝ), K (z, r)) (Ioi (0 : ℝ)) volume :=
    hK_int.integral_prod_left
  have hswap : ∫ z in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), K (z, r) =
      ∫ r in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), K (z, r) :=
    integral_integral_swap hK_int
  have hsplit_r : ∫ r in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), K (z, r) =
      (∫ r in Ioc (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ), K (z, r)) +
      ∫ r in Ioi (1 : ℝ), ∫ z in Ioi (0 : ℝ), K (z, r) := by
    let g_r : ℝ → ℝ := fun r ↦ ∫ z in Ioi (0 : ℝ), K (z, r)
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    change ∫ r in Ioi (0 : ℝ), g_r r = (∫ r in Ioc (0 : ℝ) 1, g_r r) + ∫ r in Ioi (1 : ℝ), g_r r
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hK_int_r.mono_set Ioc_subset_Ioi_self) (hK_int_r.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hI1 : ∫ r in Ioc (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ), K (z, r) ≤
      N * ∫ r in Ioc (0 : ℝ) 1, Real.exp (-(4 / 3) * r) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hK_int_r.mono_set Ioc_subset_Ioi_self)
      (((integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 4 / 3) 0).mono_set
        Ioc_subset_Ioi_self).const_mul N) measurableSet_Ioc fun r hr ↦ ?_
    have hy := hyoung r hr.1
    have hnn : 0 ≤ ∫ y in Ioc (0 : ℝ) r, Real.exp (-y) * (VOfZ F y) ^ 3 :=
      integral_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (VOfZ_nonneg F hMax y) 3)
    calc ∫ z in Ioi (0 : ℝ), K (z, r)
        ≤ Real.exp (-(4 / 3) * r) *
            (N - (1 / 3) * ∫ y in Ioc (0 : ℝ) r, Real.exp (-y) * (VOfZ F y) ^ 3) := hy
      _ ≤ Real.exp (-(4 / 3) * r) * N :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = N * Real.exp (-(4 / 3) * r) := mul_comm _ _
  have hI2 : ∫ r in Ioi (1 : ℝ), ∫ z in Ioi (0 : ℝ), K (z, r) ≤
      (N - c₀ / 3) * ∫ r in Ioi (1 : ℝ), Real.exp (-(4 / 3) * r) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hK_int_r.mono_set (Ioi_subset_Ioi zero_le_one))
      ((integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 4 / 3) 1).const_mul (N - c₀ / 3))
      measurableSet_Ioi fun r hr ↦ ?_
    have hr1 : (1 : ℝ) < r := hr
    have hy := hyoung r (zero_lt_one.trans hr1)
    have hc_le : c₀ ≤ ∫ y in Ioc (0 : ℝ) r, Real.exp (-y) * (VOfZ F y) ^ 3 :=
      setIntegral_mono_set (hint_N.mono_set Ioc_subset_Ioi_self)
        (Eventually.of_forall fun y ↦ mul_nonneg (Real.exp_pos _).le
          (pow_nonneg (VOfZ_nonneg F hMax y) 3))
        (Ioc_subset_Ioc_right hr1.le).eventuallyLE
    calc ∫ z in Ioi (0 : ℝ), K (z, r)
        ≤ Real.exp (-(4 / 3) * r) *
            (N - (1 / 3) * ∫ y in Ioc (0 : ℝ) r, Real.exp (-y) * (VOfZ F y) ^ 3) := hy
      _ ≤ Real.exp (-(4 / 3) * r) * (N - c₀ / 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = (N - c₀ / 3) * Real.exp (-(4 / 3) * r) := mul_comm _ _
  have hexp_sum : (∫ r in Ioc (0 : ℝ) 1, Real.exp (-(4 / 3) * r)) +
      (∫ r in Ioi (1 : ℝ), Real.exp (-(4 / 3) * r)) = 3 / 4 := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have h43 := integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 4 / 3) 0
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h43.mono_set Ioc_subset_Ioi_self) (h43.mono_set (Ioi_subset_Ioi zero_le_one)),
      ← hunion, integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 4 / 3) 0]
    norm_num
  have hexp_tail_pos : 0 < ∫ r in Ioi (1 : ℝ), Real.exp (-(4 / 3) * r) := by
    rw [integral_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 4 / 3) 1]
    positivity
  have hK_lt : ∫ r in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), K (z, r) < (3 / 4) * N := by
    have hgap : 0 < (c₀ / 3) * ∫ r in Ioi (1 : ℝ), Real.exp (-(4 / 3) * r) :=
      mul_pos (by linarith) hexp_tail_pos
    nlinarith [hsplit_r, hI1, hI2, hexp_sum]
  have hL_lt : L < 2 * J := by
    have hL_le : L ≤ (8 / 9) * ∫ r in Ioi (0 : ℝ), ∫ z in Ioi (0 : ℝ), K (z, r) := by
      rw [show L = (1 / 2) * ∫ z in Ioi (0 : ℝ), gL z from L_eq_z_integral F hMax, ← hswap]
      have hle : ∫ z in Ioi (0 : ℝ), gL z ≤
          (16 / 9) * ∫ z in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), K (z, r) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hint_gL (hK_int_z.const_mul _) measurableSet_Ioi hCS_gL
      linarith
    linarith
  exact ⟨hJ_pos, hL_pos, hL_lt⟩

/-! ### Case 2 (continued): Positivity of `g'(k)` for Small `k > 0` when `F.θMin = 0` -/

private lemma exists_pos_gDeriv_of_θMin_zero (F : RegularValueDist) (hMax : F.θMax < ⊤)
    (hℓ : F.θMin = 0) :
    ∃ δ > 0, ∀ k ∈ Ioo (0 : ℝ) δ, 0 < gDeriv F k := by
  let B := F.θMax.toReal
  have hB : 0 < B := toReal_θMax_pos F hMax
  have hx'_int := (integrable_xDeriv F hMax).1
  have hx'_meas := measurable_xDeriv F hMax
  have hm_x := (monotone_xOfT F hMax).measurable
  have hW0_meas := (continuous_weightW F hMax 0).measurable
  let fJ : ℝ → ℝ := fun s ↦ weightW F 0 s * (xOfT F s) ^ 2 * xDeriv F s
  have hint_J : Integrable fJ volume := by
    refine (hx'_int.const_mul (B ^ 2)).mono'
      ((hW0_meas.mul (hm_x.pow_const 2)).mul hx'_meas).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (weightW_pos F hMax 0 s).le (sq_nonneg _))
      (xDeriv_nonneg F hMax s))]
    have hsq : weightW F 0 s * (xOfT F s) ^ 2 ≤ B ^ 2 := by
      have h1 : (xOfT F s) ^ 2 ≤ B ^ 2 :=
        sq_le_sq' (by linarith [xOfT_nonneg F hMax s]) (xOfT_le_θMax F hMax s)
      nlinarith [weightW_le_one F hMax 0 s, weightW_pos F hMax 0 s, sq_nonneg (xOfT F s)]
    exact mul_le_mul_of_nonneg_right hsq (xDeriv_nonneg F hMax s)
  set J := ∫ s : ℝ, fJ s
  set L := ∫ s in activeSet F, (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s
  obtain ⟨hJ_pos, hL_pos, hL_lt⟩ := sharp_L_lt_two_mul_J F hMax hℓ
  have hgap : J / 2 < J ^ 2 / L := by
    rw [lt_div_iff₀ hL_pos]
    nlinarith
  let ε := (J ^ 2 / L - J / 2) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  -- Step 1: Pick compact [a, b] ⊂ activeSet F with (∫_{Ioc a b} fJ)^2 / L > J / 2 + 2 * ε
  have hex_ab : ∃ a b : ℝ, a < b ∧ a ∈ activeSet F ∧
      J / 2 + 2 * ε < (∫ s in Ioc a b, fJ s) ^ 2 / L := by
    have hseq : ∃ (aSeq bSeq : ℕ → ℝ),
        (∀ n, aSeq n < bSeq n) ∧
        (∀ n, aSeq n ∈ activeSet F) ∧
        Tendsto (fun n ↦ ∫ s in Ioc (aSeq n) (bSeq n), fJ s) atTop (𝓝 J) := by
      by_cases hbot : lowerMatchingLimit F.quantileFn = ⊥
      · refine ⟨fun n ↦ -((n : ℝ) + 1), fun n ↦ (n : ℝ) + 1,
          fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n], fun n ↦ ?_, ?_⟩
        · change lowerMatchingLimit F.quantileFn < ((-((n : ℝ) + 1) : ℝ) : EReal)
          rw [hbot]; exact EReal.bot_lt_coe _
        · have hunion : (⋃ n : ℕ, Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) = univ := by
            ext x; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
            obtain ⟨n, hn⟩ := exists_nat_gt |x|
            refine ⟨n, ?_, ?_⟩
            · linarith [(abs_lt.mp hn).1]
            · linarith [(abs_lt.mp hn).2]
          have hlim := tendsto_setIntegral_of_monotone (f := fJ) (μ := volume)
            (s := fun n : ℕ ↦ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
            (fun _ ↦ measurableSet_Ioc)
            (fun m n hmn ↦ Ioc_subset_Ioc (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)
              (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith))
            (by rw [hunion]; exact hint_J.integrableOn)
          rwa [hunion, setIntegral_univ] at hlim
      · have htop := lowerMatchingLimit_ne_top F
        set t₀ := (lowerMatchingLimit F.quantileFn).toReal
        have ht₀ : lowerMatchingLimit F.quantileFn = (t₀ : EReal) :=
          (EReal.coe_toReal htop hbot).symm
        let aSeq : ℕ → ℝ := fun n ↦ t₀ + 1 / ((n : ℝ) + 1)
        let bSeq : ℕ → ℝ := fun n ↦ t₀ + (n : ℝ) + 2
        refine ⟨aSeq, bSeq, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
        · dsimp only [aSeq, bSeq]
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        · change lowerMatchingLimit F.quantileFn < ((aSeq n : ℝ) : EReal)
          rw [ht₀, EReal.coe_lt_coe_iff]
          dsimp only [aSeq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        · have hunion : (⋃ n : ℕ, Ioc (aSeq n) (bSeq n)) = Ioi t₀ := by
            ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
            constructor
            · rintro ⟨n, h1, _⟩
              dsimp only [aSeq] at h1
              linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
            · intro hx
              obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / (x - t₀))
              obtain ⟨n₂, hn₂⟩ := exists_nat_gt (x - t₀)
              let n := max n₁ n₂
              refine ⟨n, ?_, ?_⟩
              · dsimp only [aSeq]
                have hgt : 1 / (x - t₀) < (n : ℝ) + 1 := by
                  have hle : (n₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_left _ _)
                  linarith
                have hlt : 1 / ((n : ℝ) + 1) < x - t₀ := by
                  rw [div_lt_iff₀ (by positivity)]
                  have h1 := (div_lt_iff₀ (sub_pos.mpr hx)).mp hgt
                  linarith
                linarith
              · dsimp only [bSeq]
                have hle : (n₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right _ _)
                linarith
          have hmono : Monotone (fun n : ℕ ↦ Ioc (aSeq n) (bSeq n)) := fun m n hmn ↦ by
            have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
            refine Ioc_subset_Ioc ?_ ?_
            · dsimp only [aSeq]
              have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity) (by linarith)
              linarith
            · dsimp only [bSeq]; linarith
          have hIoi_eq : ∫ s in Ioi t₀, fJ s = J := by
            dsimp only [J]
            rw [← integral_indicator measurableSet_Ioi]
            refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
            by_cases hs : s ∈ Ioi t₀
            · rw [indicator_of_mem hs]
            · rw [indicator_of_notMem hs]
              have hnot : s ∉ activeSet F := by
                change ¬ lowerMatchingLimit F.quantileFn < (s : EReal)
                rw [ht₀, EReal.coe_lt_coe_iff]; exact hs
              dsimp only [fJ]; rw [xDeriv_of_notMem hnot, mul_zero]
          have hlim := tendsto_setIntegral_of_monotone (f := fJ) (μ := volume)
            (s := fun n : ℕ ↦ Ioc (aSeq n) (bSeq n))
            (fun _ ↦ measurableSet_Ioc) hmono (by rw [hunion]; exact hint_J.integrableOn)
          rwa [hunion, hIoi_eq] at hlim
    obtain ⟨aSeq, bSeq, hlt, hact, hlim⟩ := hseq
    have hlim_sq : Tendsto (fun n ↦ (∫ s in Ioc (aSeq n) (bSeq n), fJ s) ^ 2 / L)
        atTop (𝓝 (J ^ 2 / L)) := (hlim.pow 2).div_const L
    have hev := hlim_sq.eventually
      (Ioi_mem_nhds (show J / 2 + 2 * ε < J ^ 2 / L by dsimp [ε]; linarith))
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨aSeq n, bSeq n, hlt n, hact n, hn⟩
  obtain ⟨a, b, hab, ha_act, hJab_gt⟩ := hex_ab
  have hab_sub : Icc a b ⊆ activeSet F := fun s hs ↦ activeSet_upward ha_act hs.1
  have hab1_sub : Icc a (b + 1) ⊆ activeSet F := fun s hs ↦ activeSet_upward ha_act hs.1
  -- Step 2: Cauchy-Schwarz on Ioc a b gives ∫_{Ioc a b} P_0 (x')^2 > J / 2 + 2 * ε
  have hCS_ab : J / 2 + 2 * ε < ∫ s in Ioc a b, peaceTailP F 0 s * (xDeriv F s) ^ 2 := by
    let A : ℝ → ℝ := fun s ↦ Real.sqrt (peaceTailP F 0 s) * xDeriv F s
    let C : ℝ → ℝ := fun s ↦ weightW F 0 s * (xOfT F s) ^ 2 / Real.sqrt (peaceTailP F 0 s)
    have hA2_eq : ∀ s, A s ^ 2 = peaceTailP F 0 s * (xDeriv F s) ^ 2 := fun s ↦ by
      dsimp only [A]; rw [mul_pow, Real.sq_sqrt (peaceTailP_nonneg F hMax 0 s)]
    have hC2_eq : ∀ s, C s ^ 2 = (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s :=
      fun s ↦ by
        dsimp only [C]
        rw [div_pow, mul_pow, Real.sq_sqrt (peaceTailP_nonneg F hMax 0 s)]
        ring
    have hAC_eq : ∀ s, A s * C s = fJ s := fun s ↦ by
      dsimp only [A, C, fJ]
      have hsq_pos : 0 < Real.sqrt (peaceTailP F 0 s) :=
        Real.sqrt_pos.mpr (peaceTailP_pos F hMax 0 s)
      field_simp [hsq_pos.ne']
    have hA2_int : IntegrableOn (fun s ↦ A s ^ 2) (Ioc a b) volume := by
      simp_rw [hA2_eq]
      have hc : ContinuousOn (fun s ↦ peaceTailP F 0 s * (xDeriv F s) ^ 2) (Icc a b) :=
        (continuous_peaceTailP F hMax 0).continuousOn.mul
          (((continuousOn_xDeriv_activeSet F hMax).mono hab_sub).pow 2)
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hC2_int : IntegrableOn (fun s ↦ C s ^ 2) (Ioc a b) volume := by
      simp_rw [hC2_eq]
      exact (integrableOn_L_integrand F hMax).mono_set (Ioc_subset_Icc_self.trans hab_sub)
    have hAC_int : IntegrableOn (fun s ↦ A s * C s) (Ioc a b) volume := by
      simp_rw [hAC_eq]; exact hint_J.integrableOn
    have hcs := sq_integral_mul_le_mul_sq hA2_int hC2_int hAC_int
    simp_rw [hAC_eq, hA2_eq, hC2_eq] at hcs
    have hL_ge : ∫ s in Ioc a b, (weightW F 0 s) ^ 2 * (xOfT F s) ^ 4 / peaceTailP F 0 s ≤ L :=
      setIntegral_mono_set (integrableOn_L_integrand F hMax)
        (Eventually.of_forall fun s ↦ div_nonneg
          (mul_nonneg (sq_nonneg _) (pow_nonneg (xOfT_nonneg F hMax s) 4))
          (peaceTailP_pos F hMax 0 s).le)
        (Ioc_subset_Icc_self.trans hab_sub).eventuallyLE
    have hA2_nn : 0 ≤ ∫ s in Ioc a b, peaceTailP F 0 s * (xDeriv F s) ^ 2 :=
      integral_nonneg fun s ↦ mul_nonneg (peaceTailP_nonneg F hMax 0 s) (sq_nonneg _)
    have hle : (∫ s in Ioc a b, fJ s) ^ 2 ≤
        (∫ s in Ioc a b, peaceTailP F 0 s * (xDeriv F s) ^ 2) * L :=
      hcs.trans (mul_le_mul_of_nonneg_left hL_ge hA2_nn)
    have hdiv : (∫ s in Ioc a b, fJ s) ^ 2 / L ≤
        ∫ s in Ioc a b, peaceTailP F 0 s * (xDeriv F s) ^ 2 :=
      (div_le_iff₀ hL_pos).mpr hle
    exact hJab_gt.trans_le hdiv
  -- Step 3: Limit of the truncated first term on Ioc a b via DCT
  obtain ⟨D0, hD0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_xDeriv_activeSet F hMax).mono hab1_sub)
  let D := max D0 0
  have hD_nn : 0 ≤ D := le_max_right _ _
  have hD_bdd : ∀ r ∈ Icc a (b + 1), xDeriv F r ≤ D := fun r hr ↦ by
    have h1 := hD0 r hr
    rw [Real.norm_of_nonneg (xDeriv_nonneg F hMax r)] at h1
    exact h1.trans (le_max_left _ _)
  have hT1_ab_lim : Tendsto (fun k : ℝ ↦ ∫ s in Ioc a b,
        ((xOfT F (s + k) - xOfT F s) / k) * peaceTailP F k (s + k) * xDeriv F s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioc a b, peaceTailP F 0 s * (xDeriv F s) ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ D ^ 2) ?_ ?_
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k _
      have hPk_meas := (continuous_peaceTailP F hMax k).measurable
      exact (((((hm_x.comp (measurable_id.add measurable_const)).sub hm_x).div_const k).mul
        (hPk_meas.comp (measurable_id.add measurable_const))).mul hx'_meas).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk
      have hk_pos : 0 < k := hk.1
      have hk_lt : k < 1 := hk.2
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_act : s ∈ activeSet F := activeSet_upward ha_act hs.1.le
      have hdx_nn : 0 ≤ (xOfT F (s + k) - xOfT F s) / k :=
        div_nonneg (sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))) hk_pos.le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hdx_nn (peaceTailP_nonneg F hMax k _))
        (xDeriv_nonneg F hMax s))]
      have hdiff_le : xOfT F (s + k) - xOfT F s ≤ D * k := by
        rw [← integral_xDeriv_eq_sub_of_mem F hMax hs_act (by linarith : s ≤ s + k)]
        calc ∫ r in s..(s + k), xDeriv F r
            ≤ ∫ r in s..(s + k), D := by
              refine intervalIntegral.integral_mono_on (by linarith) hx'_int.intervalIntegrable
                intervalIntegrable_const fun r hr ↦ hD_bdd r ⟨by linarith [hs.1, hr.1],
                  by linarith [hs.2, hr.2]⟩
          _ = D * k := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hq_le : (xOfT F (s + k) - xOfT F s) / k ≤ D :=
        (div_le_iff₀ hk_pos).mpr hdiff_le
      have hP_le : peaceTailP F k (s + k) ≤ 1 :=
        (peaceTailP_le_weightW F hMax k (s + k)).trans (weightW_le_one F hMax k (s + k))
      have hx'_le : xDeriv F s ≤ D := hD_bdd s ⟨hs.1.le, by linarith [hs.2]⟩
      have h1 : (xOfT F (s + k) - xOfT F s) / k * peaceTailP F k (s + k) ≤ D := by
        calc (xOfT F (s + k) - xOfT F s) / k * peaceTailP F k (s + k)
            ≤ D * 1 := mul_le_mul hq_le hP_le (peaceTailP_nonneg F hMax k _) hD_nn
          _ = D := mul_one D
      calc (xOfT F (s + k) - xOfT F s) / k * peaceTailP F k (s + k) * xDeriv F s
          ≤ D * D := mul_le_mul h1 hx'_le (xDeriv_nonneg F hMax s) hD_nn
        _ = D ^ 2 := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_act : s ∈ activeSet F := activeSet_upward ha_act hs.1.le
      have hslope : Tendsto (fun k : ℝ ↦ (xOfT F (s + k) - xOfT F s) / k)
          (𝓝[>] (0 : ℝ)) (𝓝 (xDeriv F s)) := by
        have h := (hasDerivAt_xOfT F hMax hs_act).tendsto_slope_zero_right
        simpa [smul_eq_mul, inv_mul_eq_div] using h
      have hP_lim : Tendsto (fun k : ℝ ↦ peaceTailP F k (s + k))
          (𝓝[>] (0 : ℝ)) (𝓝 (peaceTailP F 0 s)) :=
        (tendsto_peaceTailP_shift F hMax s).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hprod := (hslope.mul hP_lim).mul_const (xDeriv F s)
      rwa [show xDeriv F s * peaceTailP F 0 s * xDeriv F s =
          peaceTailP F 0 s * (xDeriv F s) ^ 2 by ring] at hprod
  -- Extract δ₁ > 0 for the first term
  have hT1_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ), J / 2 + ε <
      ∫ s in Ioc a b, ((xOfT F (s + k) - xOfT F s) / k) * peaceTailP F k (s + k) * xDeriv F s :=
    hT1_ab_lim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hT1_ev
  -- Step 4: Limit of the second term (1/2) * (1/k) * ∫ (x(s+k)-x(s)) x(s)^2 W_k(s+k) → J / 2
  let φ : ℝ → ℝ := fun s ↦ (xOfT F s) ^ 2 * weightW F 0 s
  have hφ_cont : Continuous φ :=
    ((continuous_xOfT_of_θMin_zero F hMax hℓ).pow 2).mul (continuous_weightW F hMax 0)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hφ_bdd : ∀ s, |φ s| ≤ B ^ 2 := fun s ↦ by
    dsimp only [φ]
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (weightW_pos F hMax 0 s).le)]
    have h1 : (xOfT F s) ^ 2 ≤ B ^ 2 :=
      sq_le_sq' (by linarith [xOfT_nonneg F hMax s]) (xOfT_le_θMax F hMax s)
    nlinarith [weightW_le_one F hMax 0 s, weightW_pos F hMax 0 s, sq_nonneg (xOfT F s)]
  have hT20_lim : Tendsto (fun k : ℝ ↦ (1 / k) * ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * φ s)
      (𝓝[>] (0 : ℝ)) (𝓝 J) := by
    have havg_lim : Tendsto (fun k : ℝ ↦ ∫ r : ℝ, xDeriv F r *
        ((1 / k) * ∫ u in Ioo (0 : ℝ) k, φ (r - u))) (𝓝[>] (0 : ℝ)) (𝓝 J) := by
      have hJ_eq : ∫ r : ℝ, xDeriv F r * φ r = J :=
        integral_congr_ae (Eventually.of_forall fun r ↦ by dsimp [φ, fJ]; ring)
      rw [← hJ_eq]
      refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ B ^ 2 * xDeriv F r)
        ?_ ?_ (hx'_int.const_mul (B ^ 2)) ?_
      · filter_upwards [self_mem_nhdsWithin] with k _
        have hm_inner : StronglyMeasurable (fun r : ℝ ↦ ∫ u in Ioo (0 : ℝ) k, φ (r - u)) :=
          StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ ↦ φ (p.1 - p.2))
            (hφ_meas.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
        exact (hx'_meas.stronglyMeasurable.mul
          (stronglyMeasurable_const.mul hm_inner)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with k hk
        have hkk : 0 < k := hk
        refine Eventually.of_forall fun r ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (xDeriv_nonneg F hMax r), abs_mul,
          abs_of_pos (one_div_pos.mpr hkk)]
        have hnorm : |∫ u in Ioo (0 : ℝ) k, φ (r - u)| ≤ B ^ 2 * k := by
          rw [← Real.norm_eq_abs]
          have hle := norm_setIntegral_le_of_norm_le_const (s := Ioo (0 : ℝ) k)
            (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
            (C := B ^ 2) (f := fun u ↦ φ (r - u))
            (fun u _ ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd _)
          rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hkk.le] at hle
          exact hle
        have h1 : (1 / k) * |∫ u in Ioo (0 : ℝ) k, φ (r - u)| ≤ B ^ 2 := by
          calc (1 / k) * |∫ u in Ioo (0 : ℝ) k, φ (r - u)|
              ≤ (1 / k) * (B ^ 2 * k) := mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hkk).le
            _ = B ^ 2 := by field_simp [hkk.ne']
        calc xDeriv F r * ((1 / k) * |∫ u in Ioo (0 : ℝ) k, φ (r - u)|)
            ≤ xDeriv F r * B ^ 2 := mul_le_mul_of_nonneg_left h1 (xDeriv_nonneg F hMax r)
          _ = B ^ 2 * xDeriv F r := mul_comm _ _
      · refine Eventually.of_forall fun r ↦ ?_
        exact (tendsto_avg_sub_right hφ_meas hφ_bdd hφ_cont.continuousAt).const_mul _
    refine havg_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hkk : 0 < k := hk
    have hpt : ∀ s : ℝ, xOfT F (s + k) - xOfT F s = ∫ r in (s - 0)..(s - 0 + k), xDeriv F r :=
      fun s ↦ by
        rw [sub_zero]
        exact xOfT_sub_eq_integral_of_θMin_zero F hMax hℓ (by linarith)
    symm
    simp_rw [hpt]
    rw [fubini_interval_integral_add hx'_meas hx'_int hφ_meas hφ_bdd 0 hkk, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun r ↦ by simp only [add_zero]; ring)
  have hT2_err_lim : Tendsto (fun k : ℝ ↦ (1 / k) * ∫ s : ℝ,
        (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * (weightW F k (s + k) - weightW F 0 s))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbound : ∀ k > (0 : ℝ),
        |(1 / k) * ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 *
            (weightW F k (s + k) - weightW F 0 s)| ≤
          B ^ 4 * (1 + B) * k := fun k hk_pos ↦ by
      obtain ⟨hx_int, hx_val⟩ := integral_abs_sub_translate_of_monotone hB.le
        (monotone_xOfT F hMax) (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax)
        (tendsto_xOfT_atBot F hMax) (tendsto_xOfT_atTop F hMax) 0 (-k)
      have hWk_meas := (continuous_weightW F hMax k).measurable
      have hint_err : Integrable (fun s ↦ (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 *
          (weightW F k (s + k) - weightW F 0 s)) volume := by
        refine (hx_int.abs.const_mul (B ^ 2 * ((1 + B) * B * k))).mono'
          ((((hm_x.comp (measurable_id.add measurable_const)).sub hm_x).mul
            (hm_x.pow_const 2)).mul
            ((hWk_meas.comp
              (measurable_id.add measurable_const)).sub hW0_meas)).aestronglyMeasurable
          ?_
        filter_upwards with s
        have hdx : 0 ≤ xOfT F (s + k) - xOfT F s :=
          sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))
        have hdx_eq : xOfT F (s + k) - xOfT F s = |xOfT F (s - (-k)) - xOfT F (s - 0)| := by
          rw [sub_neg_eq_add, sub_zero, abs_of_nonneg hdx]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hdx, abs_of_nonneg (sq_nonneg _),
          hdx_eq]
        have hsq : (xOfT F s) ^ 2 ≤ B ^ 2 :=
          sq_le_sq' (by linarith [xOfT_nonneg F hMax s]) (xOfT_le_θMax F hMax s)
        have hWdiff := abs_weightW_shift_sub_zero_le F hMax hk_pos.le s
        have hprod : (xOfT F s) ^ 2 * |weightW F k (s + k) - weightW F 0 s| ≤
            B ^ 2 * ((1 + B) * B * k) :=
          mul_le_mul hsq hWdiff (abs_nonneg _) (sq_nonneg B)
        calc |xOfT F (s - (-k)) - xOfT F (s - 0)| * (xOfT F s) ^ 2 *
              |weightW F k (s + k) - weightW F 0 s|
            = |xOfT F (s - (-k)) - xOfT F (s - 0)| *
                ((xOfT F s) ^ 2 * |weightW F k (s + k) - weightW F 0 s|) := by ring
          _ ≤ |xOfT F (s - (-k)) - xOfT F (s - 0)| * (B ^ 2 * ((1 + B) * B * k)) :=
              mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
          _ = B ^ 2 * ((1 + B) * B * k) * |xOfT F (s - (-k)) - xOfT F (s - 0)| := mul_comm _ _
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hk_pos), ← Real.norm_eq_abs]
      have hnorm : ‖∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 *
            (weightW F k (s + k) - weightW F 0 s)‖ ≤
          B ^ 2 * ((1 + B) * B * k) * (B * k) := by
        calc ‖∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 *
                (weightW F k (s + k) - weightW F 0 s)‖
            ≤ ∫ s : ℝ, ‖(xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 *
                (weightW F k (s + k) - weightW F 0 s)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ s : ℝ, B ^ 2 * ((1 + B) * B * k) * |xOfT F (s - (-k)) - xOfT F (s - 0)| := by
              refine integral_mono hint_err.norm (hx_int.abs.const_mul _) fun s ↦ ?_
              have hdx : 0 ≤ xOfT F (s + k) - xOfT F s :=
                sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))
              have hdx_eq : xOfT F (s + k) - xOfT F s = |xOfT F (s - (-k)) - xOfT F (s - 0)| := by
                rw [sub_neg_eq_add, sub_zero, abs_of_nonneg hdx]
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hdx,
                abs_of_nonneg (sq_nonneg _), hdx_eq]
              have hsq : (xOfT F s) ^ 2 ≤ B ^ 2 :=
                sq_le_sq' (by linarith [xOfT_nonneg F hMax s]) (xOfT_le_θMax F hMax s)
              have hWdiff := abs_weightW_shift_sub_zero_le F hMax hk_pos.le s
              have hprod : (xOfT F s) ^ 2 * |weightW F k (s + k) - weightW F 0 s| ≤
                  B ^ 2 * ((1 + B) * B * k) :=
                mul_le_mul hsq hWdiff (abs_nonneg _) (sq_nonneg B)
              calc |xOfT F (s - (-k)) - xOfT F (s - 0)| * (xOfT F s) ^ 2 *
                    |weightW F k (s + k) - weightW F 0 s|
                  = |xOfT F (s - (-k)) - xOfT F (s - 0)| *
                      ((xOfT F s) ^ 2 * |weightW F k (s + k) - weightW F 0 s|) := by ring
                _ ≤ |xOfT F (s - (-k)) - xOfT F (s - 0)| * (B ^ 2 * ((1 + B) * B * k)) :=
                    mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
                _ = B ^ 2 * ((1 + B) * B * k) * |xOfT F (s - (-k)) - xOfT F (s - 0)| :=
                    mul_comm _ _
          _ = B ^ 2 * ((1 + B) * B * k) * ∫ s : ℝ, |xOfT F (s - (-k)) - xOfT F (s - 0)| :=
              integral_const_mul _ _
          _ = B ^ 2 * ((1 + B) * B * k) * (B * k) := by
              rw [hx_val, sub_neg_eq_add, zero_add, abs_of_pos hk_pos]
      calc (1 / k) * ‖∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 *
              (weightW F k (s + k) - weightW F 0 s)‖
          ≤ (1 / k) * (B ^ 2 * ((1 + B) * B * k) * (B * k)) :=
            mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hk_pos).le
        _ = B ^ 4 * (1 + B) * k := by field_simp [hk_pos.ne']
    have hzero : Tendsto (fun k : ℝ ↦ B ^ 4 * (1 + B) * k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun k : ℝ ↦ B ^ 4 * (1 + B) * k) (𝓝[>] (0 : ℝ)) (𝓝 (B ^ 4 * (1 + B) * 0)))
    exact squeeze_zero_norm' (by
      filter_upwards [self_mem_nhdsWithin] with k hk
      rw [Real.norm_eq_abs]; exact hbound k hk) hzero
  have hT2_lim : Tendsto (fun k : ℝ ↦ (1 / 2) * ((1 / k) * ∫ s : ℝ,
        (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)))
      (𝓝[>] (0 : ℝ)) (𝓝 (J / 2)) := by
    have hsum := (hT20_lim.add hT2_err_lim).const_mul (1 / 2)
    have hrhs : (1 / 2) * (J + 0) = J / 2 := by ring
    rw [hrhs] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk_pos : 0 < k := hk
    obtain ⟨hx_int, _⟩ := integral_abs_sub_translate_of_monotone hB.le
      (monotone_xOfT F hMax) (xOfT_nonneg F hMax) (xOfT_le_θMax F hMax)
      (tendsto_xOfT_atBot F hMax) (tendsto_xOfT_atTop F hMax) 0 (-k)
    have hWk_meas := (continuous_weightW F hMax k).measurable
    have hint_φ : Integrable (fun s ↦ (xOfT F (s + k) - xOfT F s) * φ s) volume := by
      refine (hx_int.abs.const_mul (B ^ 2)).mono'
        (((hm_x.comp
          (measurable_id.add measurable_const)).sub hm_x).mul hφ_meas).aestronglyMeasurable
        ?_
      filter_upwards with s
      have hdx : 0 ≤ xOfT F (s + k) - xOfT F s :=
        sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdx,
        show xOfT F (s + k) - xOfT F s = |xOfT F (s - (-k)) - xOfT F (s - 0)| by
          rw [sub_neg_eq_add, sub_zero, abs_of_nonneg hdx], mul_comm]
      exact mul_le_mul_of_nonneg_right (hφ_bdd s) (abs_nonneg _)
    have hint_err : Integrable (fun s ↦ (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 *
        (weightW F k (s + k) - weightW F 0 s)) volume := by
      refine (hx_int.abs.const_mul (B ^ 2 * 2)).mono'
        ((((hm_x.comp (measurable_id.add measurable_const)).sub hm_x).mul
          (hm_x.pow_const 2)).mul
          ((hWk_meas.comp (measurable_id.add measurable_const)).sub hW0_meas)).aestronglyMeasurable
        ?_
      filter_upwards with s
      have hdx : 0 ≤ xOfT F (s + k) - xOfT F s :=
        sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))
      have hsq : (xOfT F s) ^ 2 ≤ B ^ 2 :=
        sq_le_sq' (by linarith [xOfT_nonneg F hMax s]) (xOfT_le_θMax F hMax s)
      have hW2 : |weightW F k (s + k) - weightW F 0 s| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [weightW_pos F hMax k (s + k), weightW_le_one F hMax k (s + k),
          weightW_pos F hMax 0 s, weightW_le_one F hMax 0 s]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hdx, abs_of_nonneg (sq_nonneg _),
        show xOfT F (s + k) - xOfT F s = |xOfT F (s - (-k)) - xOfT F (s - 0)| by
          rw [sub_neg_eq_add, sub_zero, abs_of_nonneg hdx]]
      have hprod : (xOfT F s) ^ 2 * |weightW F k (s + k) - weightW F 0 s| ≤ B ^ 2 * 2 :=
        mul_le_mul hsq hW2 (abs_nonneg _) (sq_nonneg B)
      calc |xOfT F (s - (-k)) - xOfT F (s - 0)| * (xOfT F s) ^ 2 *
            |weightW F k (s + k) - weightW F 0 s|
          = |xOfT F (s - (-k)) - xOfT F (s - 0)| *
              ((xOfT F s) ^ 2 * |weightW F k (s + k) - weightW F 0 s|) := by ring
        _ ≤ |xOfT F (s - (-k)) - xOfT F (s - 0)| * (B ^ 2 * 2) :=
            mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
        _ = B ^ 2 * 2 * |xOfT F (s - (-k)) - xOfT F (s - 0)| := mul_comm _ _
    have hadd_eq : (∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * φ s) +
        (∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 *
          (weightW F k (s + k) - weightW F 0 s)) =
        ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k) := by
      rw [← integral_add hint_φ hint_err]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp [φ]; ring)
    rw [← mul_add, hadd_eq]
  have hT2_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ), (1 / 2) * ((1 / k) * ∫ s : ℝ,
      (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)) < J / 2 + ε :=
    hT2_lim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hT2_ev
  -- Step 5: Combine to prove 0 < gDeriv F k on Ioo 0 (min δ₁ δ₂)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := hk.1
  have hk1 : k ∈ Ioo (0 : ℝ) δ₁ := ⟨hk.1, hk.2.trans_le (min_le_left _ _)⟩
  have hk2 : k ∈ Ioo (0 : ℝ) δ₂ := ⟨hk.1, hk.2.trans_le (min_le_right _ _)⟩
  have h1_gt : J / 2 + ε < (1 / k) * ∫ s : ℝ,
      (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s := by
    have hPk_meas := (continuous_peaceTailP F hMax k).measurable
    have hint_t1 : Integrable
        (fun s ↦ (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s) volume := by
      refine (hx'_int.const_mul B).mono'
        ((((hm_x.comp (measurable_id.add measurable_const)).sub hm_x).mul
          (hPk_meas.comp (measurable_id.add measurable_const))).mul hx'_meas).aestronglyMeasurable
        ?_
      filter_upwards with s
      have hdx : 0 ≤ xOfT F (s + k) - xOfT F s :=
        sub_nonneg.mpr (monotone_xOfT F hMax (by linarith))
      have hP_le : peaceTailP F k (s + k) ≤ 1 :=
        (peaceTailP_le_weightW F hMax k (s + k)).trans (weightW_le_one F hMax k (s + k))
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hdx (peaceTailP_nonneg F hMax k _))
        (xDeriv_nonneg F hMax s))]
      have h1 : (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) ≤ B := by
        calc (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k)
            ≤ (xOfT F (s + k) - xOfT F s) * 1 := mul_le_mul_of_nonneg_left hP_le hdx
          _ ≤ B := by linarith [xOfT_le_θMax F hMax (s + k), xOfT_nonneg F hMax s]
      exact mul_le_mul_of_nonneg_right h1 (xDeriv_nonneg F hMax s)
    have hmono : ∫ s in Ioc a b,
          ((xOfT F (s + k) - xOfT F s) / k) * peaceTailP F k (s + k) * xDeriv F s ≤
        (1 / k) * ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s := by
      have hpull : ∫ s in Ioc a b,
            ((xOfT F (s + k) - xOfT F s) / k) * peaceTailP F k (s + k) * xDeriv F s =
          (1 / k) * ∫ s in Ioc a b,
            (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
      rw [hpull]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hk_pos).le
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set hint_t1.integrableOn
        (Eventually.of_forall fun s ↦ mul_nonneg
          (mul_nonneg (sub_nonneg.mpr (monotone_xOfT F hMax (by linarith)))
            (peaceTailP_nonneg F hMax k _))
          (xDeriv_nonneg F hMax s))
        (subset_univ _).eventuallyLE
    exact (hδ₁ hk1).trans_le hmono
  have h2_lt : (1 / 2) * ((1 / k) * ∫ s : ℝ,
      (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)) < J / 2 + ε := hδ₂ hk2
  have hg_eq : gDeriv F k =
      (∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * peaceTailP F k (s + k) * xDeriv F s) -
      (1 / 2) * ∫ s : ℝ, (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k) := by
    rw [gDeriv_eq_ibp F hMax hk_pos]
    have hif : (if lowerMatchingLimit F.quantileFn = ⊥ then (0 : ℝ)
        else F.θMin * (xOfT F ((lowerMatchingLimit F.quantileFn).toReal + k) - F.θMin / 2) *
          peaceTailP F k ((lowerMatchingLimit F.quantileFn).toReal + k)) = 0 := by
      split_ifs <;> simp [hℓ]
    rw [hif, zero_add]
  have hdiv_pos : 0 < (1 / k) * gDeriv F k := by
    rw [hg_eq, mul_sub]
    have hr : (1 / k) * ((1 / 2) * ∫ s : ℝ,
          (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)) =
        (1 / 2) * ((1 / k) * ∫ s : ℝ,
          (xOfT F (s + k) - xOfT F s) * (xOfT F s) ^ 2 * weightW F k (s + k)) := by ring
    rw [hr]
    linarith
  exact (mul_pos_iff_of_pos_left (one_div_pos.mpr hk_pos)).mp hdiv_pos

/-! ### Local Strict Minimum at `k = 0` -/

private theorem exists_local_peaceProb_lt_shiftedPeaceProb (F : RegularValueDist)
    (hMax : F.θMax < ⊤) :
    ∃ δ > 0, ∀ k : ℝ, k ≠ 0 → |k| < δ →
      ∀ G : EscalationTech, peaceProb G F < shiftedPeaceProb G F F k := by
  have hpos_deriv : ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, 0 < gDeriv F s := by
    rcases lt_or_eq_of_le F.θMin_nonneg with hℓ | hℓ
    · exact exists_pos_gDeriv_of_θMin_pos F hMax hℓ
    · exact exists_pos_gDeriv_of_θMin_zero F hMax hℓ.symm
  obtain ⟨δ, hδ_pos, hδ⟩ := hpos_deriv
  refine ⟨δ, hδ_pos, fun k hk_ne hk_abs G ↦ ?_⟩
  have hpos_abs : 0 < |k| := abs_pos.mpr hk_ne
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope (peaceShiftG F) (gDeriv F) hpos_abs
    ((continuousOn_peaceShiftG_Ici F hMax).mono fun x hx ↦ hx.1)
    (fun x hx ↦ hasDerivAt_peaceShiftG_pos F hMax hx.1)
  have hc_pos : 0 < gDeriv F c := hδ c ⟨hc_mem.1, hc_mem.2.trans hk_abs⟩
  have hlt_abs : peaceShiftG F 0 < peaceShiftG F |k| := by
    rw [hc_slope, sub_zero, div_pos_iff_of_pos_right hpos_abs] at hc_pos
    linarith
  have hsym : peaceShiftG F |k| = peaceShiftG F k := by
    rcases le_total (0 : ℝ) k with hk_nn | hk_np
    · rw [abs_of_nonneg hk_nn]
    · rw [abs_of_nonpos hk_np]
      exact shiftedPeaceProb_symm_even expTech F k
  rw [hsym] at hlt_abs
  have hadm0 := isAdmissibleShift_self_of_θMax_lt_top F hMax 0
  have hadmk := isAdmissibleShift_self_of_θMax_lt_top F hMax k
  have h0_eq : peaceProb G F = peaceShiftG F 0 := by
    unfold peaceShiftG
    rw [← (lemmaDisasterFormula F F 0 hadm0 G expTech).2.2.1,
      ((lemmaDisasterFormula F F 0 hadm0 G G).2.2.2.2 (fun _ _ ↦ rfl) rfl).1]
  have hk_eq : shiftedPeaceProb G F F k = peaceShiftG F k :=
    (lemmaDisasterFormula F F k hadmk G expTech).2.2.1
  rw [h0_eq, hk_eq]
  exact hlt_abs

/-! ## 6. Main Theorem: Proposition 1 (`propSymmetricMinimumSpec`) -/

/-- **Proposition 1 (`\ref{prop:symmetric-minimum}`, `propSymmetricMinimumSpec`)**:
Under symmetry ($F_1 = F_2 = F$ with finite upper support endpoint $\bar\theta < \infty$), every
finite shift $k \in \mathbb R$ is admissible and induces an unperturbed equilibrium $E_k$ on
`F.interiorInterval`, $E_0$ achieves the symmetric peace probability $q_G[F]$, and every
sufficiently small nonzero shift $k \ne 0$ (and every nonzero shift $k \ne 0$ under Assumption 2,
`HasConvexBaselineExposure F`) strictly increases the probability of peace uniformly across
escalation technologies $G$. -/
theorem propSymmetricMinimum : propSymmetricMinimumSpec := by
  intro F hMax
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isAdmissibleShift_self_of_θMax_lt_top F hMax
  · exact shiftedEquilibrium_self_optimality F hMax
  · intro G
    exact ((lemmaDisasterFormula F F 0 (isAdmissibleShift_self_of_θMax_lt_top F hMax 0) G G).2.2.2.2
      (fun _ _ ↦ rfl) rfl).1
  · exact exists_local_peaceProb_lt_shiftedPeaceProb F hMax
  · exact fun hshape k hk G ↦ peaceProb_lt_shiftedPeaceProb_of_convexBaseline F hMax hshape hk G

end

end Escalation
