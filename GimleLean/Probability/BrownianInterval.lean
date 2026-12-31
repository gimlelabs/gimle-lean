/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianStep
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Covariance of elementary Itô integrals

The starting times of two positions can differ. The later weight may depend
on the earlier increment up to that time. Split off that earlier part before
using independence of the shifted Brownian motion.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A square-integrable position held over one deterministic time interval. -/
structure ItoInterval (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) where
  /-- Left endpoint, when the weight is known. -/
  start : ℝ≥0
  /-- Right endpoint, possibly equal to the left endpoint. -/
  stop : ℝ≥0
  /-- Time ordering. -/
  le : start ≤ stop
  /-- The random coefficient on the interval. -/
  weight : Ω → ℝ
  /-- The weight uses only observations up to the left endpoint. -/
  past : Measurable[brownianPast B start] weight
  /-- The second moment is finite. -/
  square : MemLp weight 2 P

namespace ItoInterval

variable {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (I J : ItoInterval B P)

/-- The time-dependent L²(P) weight, extended by zero off the interval. -/
noncomputable def step : Lp (Lp ℝ 2 P) 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (I.start : ℝ)) (b := (I.stop : ℝ)))
    (by simp [Real.volume_Ioc]) (I.square.toLp _)

/-- The weighted Brownian increment as an element of L²(P). -/
noncomputable def increment (hB : IsPreBrownianReal B P) : Lp ℝ 2 P :=
  (weighted_increment_sq hB I.le I.past I.square).1.toLp _

private theorem early (hB : IsPreBrownianReal B P) {u : ℝ≥0}
    (hu : I.start ≤ u) (hv : u ≤ J.start) :
    (∫ ω, (I.weight ω * (B u ω - B I.start ω)) *
      (J.weight ω * (B J.stop ω - B J.start ω)) ∂P) = 0 := by
  have hm : Measurable[brownianPast B J.start] (I.weight * (B u - B I.start)) :=
    (I.past.mono (brownianPast_mono B (hu.trans hv)) le_rfl).mul
      ((brownianPast_eval B hv).sub (brownianPast_eval B (hu.trans hv)))
  have hi := (weighted_increment_sq hB hu I.past I.square).1
  simp only [← mul_assoc]
  exact weighted_increment_mean hB J.le (hm.mul J.past) (hi.integrable_mul J.square)

private theorem common_start (hB : IsPreBrownianReal B P) (hs : I.start ≤ J.start)
    (hu : J.start ≤ I.stop) :
    (∫ ω, (I.weight ω * (B I.stop ω - B J.start ω)) *
      (J.weight ω * (B J.stop ω - B J.start ω)) ∂P) =
      (min (I.stop : ℝ) J.stop - J.start) * ∫ ω, I.weight ω * J.weight ω ∂P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let W := fun (t : ℝ≥0) (ω : Ω) => B (J.start + t) ω - B J.start ω
  let a := I.stop - J.start
  let b := J.stop - J.start
  have hw : IsPreBrownianReal W P := hB.shift J.start
  have ha := (hw.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
  have hb := (hw.isGaussianProcess.hasGaussianLaw_eval b).memLp_two
  have hc := hw.covariance_eval a b
  rw [covariance_eq_sub ha hb, hw.integral_eval, zero_mul, sub_zero] at hc
  have hm : Measurable[brownianPast B J.start] (I.weight * J.weight) :=
    (I.past.mono (brownianPast_mono B hs) le_rfl).mul J.past
  have hind : IndepFun (I.weight * J.weight) (W a * W b) P :=
    indep_of_indep_of_le_left ((hB.indepFun_shift J.start).symm.comp measurable_id
      ((measurable_pi_apply a).mul (measurable_pi_apply b))) hm.comap_le
  have h := hind.integral_fun_mul_eq_mul_integral
    (I.square.integrable_mul J.square).aestronglyMeasurable (ha.integrable_mul hb).aestronglyMeasurable
  rw [hc, NNReal.coe_min] at h
  simp only [W, a, b, Pi.mul_apply, add_tsub_cancel_of_le hu, add_tsub_cancel_of_le J.le,
    NNReal.coe_sub hu, NNReal.coe_sub J.le, min_sub_sub_right] at h
  refine Eq.trans ?_ (h.trans (mul_comm _ _))
  exact integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)

private theorem inner_ordered (hB : IsPreBrownianReal B P) (hs : I.start ≤ J.start) :
    inner ℝ (I.increment hB) (J.increment hB) =
      max (min (I.stop : ℝ) J.stop - max (I.start : ℝ) J.start) 0 *
        ∫ ω, I.weight ω * J.weight ω ∂P := by
  rw [max_eq_right (NNReal.coe_le_coe.mpr hs), L2.inner_def]
  have hi := (weighted_increment_sq hB I.le I.past I.square).1
  have hj := (weighted_increment_sq hB J.le J.past J.square).1
  trans ∫ ω, (I.weight ω * (B I.stop ω - B I.start ω)) *
      (J.weight ω * (B J.stop ω - B J.start ω)) ∂P
  · apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp, hj.coeFn_toLp] with ω h₁ h₂
    unfold increment
    rw [Real.inner_apply, h₁, h₂]
    rfl
  rcases le_total I.stop J.start with hu | hu
  · have hle := (min_le_left (I.stop : ℝ) (J.stop : ℝ)).trans (NNReal.coe_le_coe.mpr hu)
    rw [max_eq_right (sub_nonpos.mpr hle), zero_mul]
    exact I.early J hB I.le hu
  have hle := le_min (NNReal.coe_le_coe.mpr hu) (NNReal.coe_le_coe.mpr J.le)
  rw [max_eq_left (sub_nonneg.mpr hle)]
  have he := (weighted_increment_sq hB hs I.past I.square).1
  have hl := (weighted_increment_sq hB hu
    (I.past.mono (brownianPast_mono B hs) le_rfl) I.square).1
  have split (ω : Ω) : (I.weight ω * (B I.stop ω - B I.start ω)) *
      (J.weight ω * (B J.stop ω - B J.start ω)) =
      (I.weight ω * (B J.start ω - B I.start ω)) * (J.weight ω * (B J.stop ω - B J.start ω)) +
      (I.weight ω * (B I.stop ω - B J.start ω)) * (J.weight ω * (B J.stop ω - B J.start ω)) := by
    ring
  simp_rw [split]
  rw [integral_add, I.early J hB hs le_rfl, zero_add]
  · exact I.common_start J hB hs hu
  · exact he.integrable_mul hj
  · exact hl.integrable_mul hj

/-- Only the length of the overlap contributes to the covariance. -/
theorem inner_increment (hB : IsPreBrownianReal B P) :
    inner ℝ (I.increment hB) (J.increment hB) =
      max (min (I.stop : ℝ) J.stop - max (I.start : ℝ) J.start) 0 *
        ∫ ω, I.weight ω * J.weight ω ∂P := by
  rcases le_total I.start J.start with hs | hs
  · exact I.inner_ordered J hB hs
  rw [real_inner_comm, J.inner_ordered I hB hs, min_comm, max_comm (J.start : ℝ)]
  simp_rw [mul_comm (J.weight _) (I.weight _)]

/-- The Brownian increment map preserves all pairwise inner products, even
for intervals with different endpoints and different random weights. -/
theorem inner_increment_eq_step (hB : IsPreBrownianReal B P) :
    inner ℝ (I.increment hB) (J.increment hB) = inner ℝ I.step J.step := by
  rw [I.inner_increment J hB]
  unfold step
  rw [@L2.inner_indicatorConstLp_indicatorConstLp, Set.Ioc_inter_Ioc, Real.volume_real_Ioc,
    smul_eq_mul, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [I.square.coeFn_toLp, J.square.coeFn_toLp] with ω hi hj
  rw [Real.inner_apply, hi, hj]

end ItoInterval
end GimleLean.Probability
