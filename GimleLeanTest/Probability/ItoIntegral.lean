module

public import GimleLean.Probability.ItoIntegral

/-! The L² extension agrees with elementary integrals. -/

@[expose] public section

namespace GimleLeanTest.Probability.ItoIntegral

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

example (hB : IsPreBrownianReal B P) (I : ItoInterval B P) :
    itoIntegral hB I.integrand = I.increment hB :=
  itoIntegral_interval hB I

example (hB : IsPreBrownianReal B P) (I J : ItoInterval B P) (h : I.stop ≤ J.start) :
    inner ℝ (I.increment hB) (J.increment hB) = 0 := by
  rw [ItoInterval.inner_increment]
  have hle : (min (I.stop : ℝ) J.stop) ≤ max (I.start : ℝ) J.start :=
    (min_le_left _ _).trans ((NNReal.coe_le_coe.mpr h).trans (le_max_right _ _))
  rw [max_eq_right (sub_nonpos.mpr hle), zero_mul]

/-- The shared unit of time contributes even though the endpoints differ. -/
example [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P) :
    let I : ItoInterval B P := ⟨0, 2, by norm_num, fun _ => -2, measurable_const, memLp_const _⟩
    let J : ItoInterval B P := ⟨1, 4, by norm_num, fun _ => 3, measurable_const, memLp_const _⟩
    inner ℝ (itoIntegral hB I.integrand) (itoIntegral hB J.integrand) = -6 := by
  intro I J
  rw [itoIntegral_interval, itoIntegral_interval, ItoInterval.inner_increment]
  norm_num [I, J]

/-- The later weight sees the path during the earlier interval. On (1,3]
and (2,4] the overlap and the expected product of the weights are both one. -/
example (hB : IsPreBrownianReal B P) :
    let I : ItoInterval B P := ⟨1, 3, by norm_num, B 1, brownianPast_eval B le_rfl,
      (hB.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two⟩
    let J : ItoInterval B P := ⟨2, 4, by norm_num, B 2, brownianPast_eval B le_rfl,
      (hB.isGaussianProcess.hasGaussianLaw_eval 2).memLp_two⟩
    inner ℝ (I.increment hB) (J.increment hB) = 1 := by
  intro I J
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have he := hB.covariance_eval 1 2
  rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two, hB.integral_eval,
    zero_mul, sub_zero, NNReal.coe_min] at he
  rw [ItoInterval.inner_increment]
  norm_num [I, J, Pi.mul_apply] at he ⊢
  exact he

/-- A zero-length interval has zero integral. -/
example (hB : IsPreBrownianReal B P) (I : ItoInterval B P) (h : I.stop = I.start) :
    itoIntegral hB I.integrand = 0 := by
  rw [itoIntegral_interval]
  apply Lp.ext
  filter_upwards [(weighted_increment_sq hB I.le I.past I.square).1.coeFn_toLp,
    Lp.coeFn_zero ℝ 2 P] with ω hw hz
  unfold ItoInterval.increment
  rw [hw, hz]
  simp [h]

/--
info: 'GimleLean.Probability.weighted_increment_mean'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms weighted_increment_mean

/--
info: 'GimleLean.Probability.weighted_increment_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms weighted_increment_sq

/--
info: 'GimleLean.Probability.ItoInterval.inner_increment'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ItoInterval.inner_increment

/--
info: 'GimleLean.Probability.ItoInterval.inner_increment_eq_step'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ItoInterval.inner_increment_eq_step

/--
info: 'GimleLean.Probability.denseRange_itoIntervals'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms denseRange_itoIntervals

/--
info: 'GimleLean.Probability.norm_sum_itoIncrements'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_sum_itoIncrements

/--
info: 'GimleLean.Probability.itoIntegral_interval'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoIntegral_interval

/--
info: 'GimleLean.Probability.itoIntegral_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoIntegral_unique

/--
info: 'GimleLean.Probability.tendsto_itoIntegral'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_itoIntegral

/--
info: 'GimleLean.Probability.integral_itoIntegral'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_itoIntegral

/--
info: 'GimleLean.Probability.itoIntegral_grid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoIntegral_grid

/--
info: 'GimleLean.Probability.itoIntegral_limit_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoIntegral_limit_eq

/--
info: 'GimleLean.Probability.exists_itoIntegral_limit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_itoIntegral_limit

/--
info: 'GimleLean.Probability.itoIntegral_isometry'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoIntegral_isometry

end GimleLeanTest.Probability.ItoIntegral
