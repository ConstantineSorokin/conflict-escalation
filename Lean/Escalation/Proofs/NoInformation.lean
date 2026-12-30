/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Proofs.GlobalPeace
import Escalation.Proofs.AsymPeaceFormula

/-!
# The no-information benchmark with unequal means (Proposition OE.2)

We use party 1's rank on the escalating interval in place of the common index.
The initial inequality includes the mass of immediate concessions. A strict
decrease before any interior rank suffices, even when values are unbounded.
-/

namespace Escalation.MixedBenchmark

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-- Mean value among the remaining types. -/
def tail (F : RegularValueDist) (u : ℝ) : ℝ := (F.mean - truncatedMean F u) / (1 - u)

/-- Disaster probability at the two remaining means. -/
def loss (a b : ℝ) : ℝ := 1 / (1 + 1 / a + 1 / b)

theorem tail_pos (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 < tail F u := by
  apply div_pos _ (sub_pos.mpr hu.2)
  rw [sub_pos, ← truncatedMean_one F]
  exact strictMonoOn_truncatedMean F ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu.2

theorem quantile_lt_tail (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    F.quantileFn u < tail F u := by
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope (truncatedMean F) F.quantileFn hu.2
    ((continuousOn_truncatedMean F).mono (Icc_subset_Icc_left hu.1.le))
    (fun _ hw ↦ hasDerivAt_truncatedMean F ⟨hu.1.trans hw.1, hw.2⟩)
  rw [truncatedMean_one] at heq
  exact (F.strictMonoOn_quantileFn ⟨hu.1.le, hu.2⟩ ⟨hu.1.le.trans hz.1.le, hz.2⟩
    hz.1).trans_eq heq

theorem continuousOn_tail (F : RegularValueDist) : ContinuousOn (tail F) (Ico (0 : ℝ) 1) := by
  exact (continuousOn_const.sub ((continuousOn_truncatedMean F).mono Ico_subset_Icc_self)).div
    (continuousOn_const.sub continuousOn_id) (fun _ hu ↦ (sub_pos.mpr hu.2).ne')

theorem hasDerivAt_tail (F : RegularValueDist) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (tail F) ((tail F u - F.quantileFn u) / (1 - u)) u := by
  have h := (sub_pos.mpr hu.2).ne'
  refine (((hasDerivAt_truncatedMean F hu).const_sub F.mean).div
    ((hasDerivAt_id' u).const_sub 1) h).congr_deriv ?_
  unfold tail
  field_simp
  ring

private theorem div_mean_le (F : RegularValueDist) {u w : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hw : w ≤ 1 - u) : w / F.mean ≤ 1 / tail F u := by
  rw [div_le_div_iff₀ F.mean_pos (tail_pos F hu), one_mul]
  refine (mul_le_mul_of_nonneg_right hw (tail_pos F hu).le).trans ?_
  rw [tail, mul_div_cancel₀ _ (sub_pos.mpr hu.2).ne']
  exact sub_le_self _ (truncatedMean_nonneg F ⟨hu.1, hu.2.le⟩)

theorem initial_le (F H : RegularValueDist) {u v : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1) :
    (1 - u) * (1 - v) * loss (tail F u) (tail H v) ≤ loss F.mean H.mean := by
  have hu' : (1 - u) * (1 - v) ≤ 1 - u :=
    mul_le_of_le_one_right (sub_pos.mpr hu.2).le (sub_le_self _ hv.1)
  have hv' : (1 - u) * (1 - v) ≤ 1 - v :=
    mul_le_of_le_one_left (sub_pos.mpr hv.2).le (sub_le_self _ hu.1)
  have hF := tail_pos F hu
  have hH := tail_pos H hv
  have hmF := F.mean_pos
  have hmH := H.mean_pos
  unfold loss
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_add, mul_add, mul_one, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one]
  exact add_le_add (add_le_add (hu'.trans (sub_le_self _ hu.1)) (div_mean_le F hu hu'))
    (div_mean_le H hv hv')

private lemma budget_gap {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxa : x < a) (hyb : y < b) :
    0 < x + y + x * y - loss a b * (x / a * (1 - x / a) + y / b * (1 - y / b)) -
      x * y / loss a b := by
  have ha := hx.trans hxa
  have hb := hy.trans hyb
  have hD : 0 < loss a b := by unfold loss; positivity
  have hi : 1 / loss a b = 1 + 1 / a + 1 / b := by rw [loss, one_div_one_div]
  have hDa : loss a b < a := by
    rw [← one_div_lt_one_div ha hD, hi]
    linarith [one_div_pos.mpr hb]
  have hDb : loss a b < b := by
    rw [← one_div_lt_one_div hb hD, hi]
    linarith [one_div_pos.mpr ha]
  have h₁ := sub_pos.mpr ((div_lt_one ha).mpr hxa)
  have h₂ := sub_pos.mpr ((div_lt_one hb).mpr hyb)
  have h₃ := sub_pos.mpr hDa
  have h₄ := sub_pos.mpr hDb
  calc
    0 < loss a b * (x / a - y / b) ^ 2 +
        (a - loss a b) * (x / a) * (1 - y / b) +
        (b - loss a b) * (y / b) * (1 - x / a) := by positivity
    _ = _ := by
      rw [div_eq_mul_one_div (x * y), hi]
      field_simp
      ring

private lemma loss_deriv {u p q : ℝ} {a b : ℝ → ℝ}
    (ha : HasDerivAt a p u) (hb : HasDerivAt b q u) (ha₀ : 0 < a u) (hb₀ : 0 < b u) :
    HasDerivAt (fun t ↦ loss (a t) (b t))
      (loss (a u) (b u) ^ 2 * (p / a u ^ 2 + q / b u ^ 2)) u := by
  have hi := ((ha.inv ha₀.ne').const_add 1).add (hb.inv hb₀.ne')
  have h : 0 < 1 + (a u)⁻¹ + (b u)⁻¹ := by positivity
  simp only [loss, one_div]
  refine (hi.inv h.ne').congr_deriv ?_
  simp only [Pi.add_apply, Pi.inv_apply, div_eq_mul_inv, ← inv_pow]
  ring

private lemma budget_sign {s t e x y a b : ℝ}
    (hs : 0 < s) (ht : 0 < t) (he : 0 < e)
    (hx : 0 < x) (hy : 0 < y) (hxa : x < a) (hyb : y < b) :
    ((-1 * t + s * -(y * t / (x * s))) * e + s * t * (e * -(y / s))) * loss a b +
      s * t * e * (loss a b ^ 2 *
        ((a - x) / s / a ^ 2 + ((b - y) / t * (y * t / (x * s))) / b ^ 2)) +
      t * y * e < 0 := by
  have ha := hx.trans hxa
  have hb := hy.trans hyb
  have hD : 0 < loss a b := by unfold loss; positivity
  calc
    _ = -(t * e * loss a b / x) *
        (x + y + x * y - loss a b * (x / a * (1 - x / a) + y / b * (1 - y / b)) -
          x * y / loss a b) := by
      field_simp
      ring
    _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (budget_gap hx hy hxa hyb)

theorem budget_deriv {u x y : ℝ} {v z a b : ℝ → ℝ}
    (hu : u < 1) (hw : v u < 1)
    (hx : 0 < x) (hy : 0 < y) (hxa : x < a u) (hyb : y < b u)
    (hv : HasDerivAt v (y * (1 - v u) / (x * (1 - u))) u)
    (hz : HasDerivAt z (y / (1 - u)) u)
    (ha : HasDerivAt a ((a u - x) / (1 - u)) u)
    (hb : HasDerivAt b (((b u - y) / (1 - v u)) * (y * (1 - v u) / (x * (1 - u)))) u) :
    ∃ d : ℝ, HasDerivAt (fun t ↦
      (1 - t) * (1 - v t) * Real.exp (-z t) * loss (a t) (b t)) d u ∧
      d + (1 - v u) * y * Real.exp (-z u) < 0 := by
  have hW := (((hasDerivAt_id' u).const_sub 1).mul (hv.const_sub 1)).mul hz.neg.exp
  have hD := loss_deriv ha hb (hx.trans hxa) (hy.trans hyb)
  refine ⟨_, hW.mul hD, ?_⟩
  exact budget_sign (sub_pos.mpr hu) (sub_pos.mpr hw) (Real.exp_pos (-z u)) hx hy hxa hyb

theorem integral_lt_initial {a : ℝ} (ha : a < 1) {f g : ℝ → ℝ}
    (hfi : IntervalIntegrable f volume a 1) (hfc : ContinuousOn f (Ioo a 1))
    (hgc : ContinuousOn g (Ico a 1)) (hgn : ∀ u ∈ Ico a 1, 0 ≤ g u)
    (hder : ∀ u ∈ Ioo a 1, ∃ d : ℝ, HasDerivAt g d u ∧ d + f u < 0) :
    (∫ u in a..1, f u) < g a := by
  let P (u : ℝ) := ∫ t in a..u, f t
  have hc : ContinuousOn P (Icc a 1) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hfi left_mem_uIcc
    rwa [uIcc_of_le ha.le] at hp
  have hanti : StrictAntiOn (fun u ↦ g u + P u) (Ico a 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico a 1) (hgc.add (hc.mono Ico_subset_Icc_self)) ?_
    rw [interior_Ico]
    intro u hu
    obtain ⟨d, hd, hdneg⟩ := hder u hu
    have hi : IntervalIntegrable f volume a u := by
      apply hfi.mono_set
      rw [uIcc_of_le hu.1.le, uIcc_of_le ha.le]
      exact Icc_subset_Icc_right hu.2.le
    have hp : HasDerivAt P (f u) u := intervalIntegral.integral_hasDerivAt_right hi
      (hfc.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hfc.continuousAt (isOpen_Ioo.mem_nhds hu))
    exact (hd.add hp).deriv.trans_lt hdneg
  obtain ⟨m, ham, hm⟩ := exists_between ha
  have hm' : m ∈ Ico a 1 := ⟨ham.le, hm⟩
  have hstrict : g m + P m < g a := by
    simpa [P] using hanti ⟨le_rfl, ha⟩ hm' ham
  have ht : Tendsto P (𝓝[<] 1) (𝓝 (P 1)) :=
    (hc 1 ⟨ha.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT ha) Ioo_subset_Icc_self)
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) hstrict
  filter_upwards [Ioo_mem_nhdsLT hm] with u hu
  have hu' : u ∈ Ico a 1 := ⟨(ham.trans hu.1).le, hu.2⟩
  exact (le_add_of_nonneg_left (hgn u hu')).trans (hanti hm' hu' hu.1).le

/-- On the escalating ranks, the cumulative disaster probability plus the
survival-weighted benchmark is strictly decreasing. The initial comparison
also accounts for the types conceding immediately. -/
theorem integral_lt_loss {F H : RegularValueDist} {u₀ w₀ : ℝ} {v z z₂ : ℝ → ℝ}
    (hm : IsRankMatchedPair F H u₀ w₀ v z z₂) :
    (∫ u in u₀..1, (1 - v u) * H.quantileFn (v u) * Real.exp (-z u)) <
      loss F.mean H.mean := by
  have hu := hm.u₀_mem
  have hw := hm.v₀_mem
  have hsub : Ico u₀ 1 ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_left hu.1
  have hvc := hm.continuousOn_match.mono Ico_subset_Icc_self
  have hzc := hm.continuousOn_b₁.mono hsub
  have hv : MapsTo v (Ico u₀ 1) (Ico 0 1) := by
    intro u h
    have hm₁ := hm.strictMonoOn_match.monotoneOn
      (left_mem_Icc.mpr hu.2.le) (Ico_subset_Icc_self h) h.1
    have hm₂ := hm.strictMonoOn_match
      (Ico_subset_Icc_self h) (right_mem_Icc.mpr hu.2.le) h.2
    rw [hm.match_lowest] at hm₁
    rw [hm.match_one] at hm₂
    exact ⟨hw.1.trans hm₁, hm₂⟩
  have hvi : MapsTo v (Ioo u₀ 1) (Ioo 0 1) := by
    intro u h
    have hm₁ := hm.strictMonoOn_match
      (left_mem_Icc.mpr hu.2.le) (Ioo_subset_Icc_self h) h.1
    rw [hm.match_lowest] at hm₁
    exact ⟨hw.1.trans_lt hm₁, (hv (Ioo_subset_Ico_self h)).2⟩
  have hz₀ := hm.b₁_eq_zero u₀ ⟨hu.1, le_rfl⟩
  let f := fun u ↦ (1 - v u) * H.quantileFn (v u) * Real.exp (-z u)
  let g := fun u ↦ (1 - u) * (1 - v u) * Real.exp (-z u) * loss (tail F u) (tail H (v u))
  have hfc : ContinuousOn f (Ioo u₀ 1) :=
    (((continuousOn_const.sub hvc).mul (H.continuousOn_quantileFn.comp hvc hv)).mul
      (Real.continuous_exp.comp_continuousOn hzc.neg)).mono Ioo_subset_Ico_self
  have hfi : IntervalIntegrable f volume u₀ 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.2.le).mpr
    have hconst : IntegrableOn (fun _ ↦ H.mean) (Ioo u₀ 1) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    refine hconst.mono' (hfc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u h
    have hw' := hvi h
    have hz : 0 ≤ z u := hz₀.symm.le.trans (hm.strictMonoOn_b₁.monotoneOn
      ⟨le_rfl, hu.2⟩ (Ioo_subset_Ico_self h) h.1.le)
    have hx := H.θMin_nonneg.trans_lt (H.quantileFn_mem_interiorInterval hw').1
    have hpos := mul_pos (sub_pos.mpr hw'.2) hx
    have hlt := (lt_div_iff₀ (sub_pos.mpr hw'.2)).mp (quantile_lt_tail H hw')
    dsimp only [f]
    rw [Real.norm_of_nonneg (mul_pos hpos (Real.exp_pos _)).le]
    refine (mul_le_of_le_one_right hpos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))).trans ?_
    rw [mul_comm]
    exact hlt.le.trans (sub_le_self _ (truncatedMean_nonneg H ⟨hw'.1.le, hw'.2.le⟩))
  have hgc : ContinuousOn g (Ico u₀ 1) := by
    have hc : ContinuousOn (fun u ↦ 1 + 1 / tail F u + 1 / tail H (v u)) (Ico u₀ 1) :=
      (continuousOn_const.add (continuousOn_const.div ((continuousOn_tail F).mono hsub)
        (fun _ h ↦ (tail_pos F (hsub h)).ne'))).add
        (continuousOn_const.div ((continuousOn_tail H).comp hvc hv)
          (fun _ h ↦ (tail_pos H (hv h)).ne'))
    refine (((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.sub hvc)).mul
      (Real.continuous_exp.comp_continuousOn hzc.neg)).mul (continuousOn_const.div hc ?_)
    intro u h
    have h₁ := tail_pos F (hsub h)
    have h₂ := tail_pos H (hv h)
    exact ne_of_gt (by positivity)
  have hgn : ∀ u ∈ Ico u₀ 1, 0 ≤ g u := by
    intro u h
    have h₁ := tail_pos F (hsub h)
    have h₂ := tail_pos H (hv h)
    have h₃ := sub_pos.mpr h.2
    have h₄ := sub_pos.mpr (hv h).2
    unfold g loss
    positivity
  have hg₀ : g u₀ ≤ loss F.mean H.mean := by
    simpa only [g, hm.match_lowest, hz₀, neg_zero, Real.exp_zero, mul_one] using
      initial_le F H hu hw
  refine lt_of_lt_of_le (integral_lt_initial hu.2 hfi hfc hgc hgn ?_) hg₀
  intro u h
  have hs : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans_lt h.1, h.2⟩
  have ht := hvi h
  exact budget_deriv (v := v) (z := z) (a := tail F) (b := fun t ↦ tail H (v t))
    hs.2 ht.2 (F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval hs).1)
    (H.θMin_nonneg.trans_lt (H.quantileFn_mem_interiorInterval ht).1)
    (quantile_lt_tail F hs) (quantile_lt_tail H ht) (hm.hasDerivAt_match u h)
    (hm.match_exposure_and_deriv u h).2 (hasDerivAt_tail F hs)
    ((hasDerivAt_tail H ht).comp u (hm.hasDerivAt_match u h))

/-- The harmonic-mean bound of OE.2 holds at every admissible finite shift. -/
theorem shifted_bound (G : EscalationTech) (F H : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F.quantileFn H.quantileFn k) :
    2 / (2 + 2 * F.mean * H.mean / (F.mean + H.mean)) < shiftedPeaceProb G F H k := by
  have hm := admissibleShift_isRankMatchedPair F H hk
  have hq : 1 - shiftedPeaceProb G F H k < loss F.mean H.mean := by
    rw [(lemmaDisasterFormula F H k hk G G).2.1]
    refine lt_of_eq_of_lt ?_ (integral_lt_loss hm)
    rw [intervalIntegral.integral_of_le hm.u₀_mem.2.le,
      intervalIntegral.integral_of_le hm.u₀_mem.2.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u h
    simp only [clampedRankMatch, if_neg (not_le_of_gt h.1), if_neg (not_le_of_gt h.2)]
  have ha := F.mean_pos
  have hb := H.mean_pos
  have hid : 2 / (2 + 2 * F.mean * H.mean / (F.mean + H.mean)) =
      1 - loss F.mean H.mean := by
    unfold loss
    field_simp
    ring
  rw [hid]
  linarith

end

end Escalation.MixedBenchmark
