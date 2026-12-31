module

public import GimleLean.Probability.CubicFactor
public import GimleLean.Probability.CubicSplit
public import GimleLean.Probability.DampedEuler
public import GimleLean.Probability.FeedbackBarrier
public import GimleLean.Probability.GeometricEuler

/-! Exact checks for multiplicative steps and their local error estimates. -/

@[expose] public section

namespace GimleLeanTest.Probability.EulerSchemes

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped NNReal

/-- A large negative input can reverse the sign of a geometric Euler step. -/
example : Stepped.run (fun x d : ℝ => x + (1 / 2) * x * d) 1 (fun _ => -4) 1 = -1 := by
  norm_num [Stepped.run]

/-- Each cubic step precedes multiplication by two. -/
example : Stepped.run (cubicSplit (1 / 4)) 1 (fun _ => 2) 2 = 21 / 16 := by
  norm_num [Stepped.run, cubicSplit]

/-- The second coordinate cannot cross a positive threshold on the first step. -/
example {law : Measure ℝ} {v r : ℝ} (hlaw : Stepped.TwoMomentLaw law v) (hr : 0 < r) :
    Stepped.BreachWithin (fun p : ℝ × ℝ => fun z : ℝ => (p.1 + z, p.2 + 2 * p.1 * z))
      (0, 0) law 1 (fun p => |p.2| < r) 0 := by
  simpa using feedback_breach_choose hlaw hr 1

/-- Positive time steps introduce a nonzero bias. -/
example {h : ℝ≥0} (hh : 0 < h) :
    0 < ∫ d, dampedDefect h d ∂gaussianReal 0 h := by
  rw [(dampedDefect_exact h).2.2.1, sub_pos]
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (NNReal.coe_pos.mpr hh).ne')]

/-- At the stability boundary, the next state is exactly x times the shock. -/
example (n : ℕ) :
    Stepped.BreachWithin (fun x d : ℝ => x * d) 1 (gaussianReal 0 1) n
      (fun x => |x| < 4) (1 / 16) := by
  have h := damped_breach (Stepped.gaussian_twoMoment 1) (by simp)
    (by norm_num : (0 : ℝ) < 4) n
  norm_num at h
  exact h

/--
info: 'GimleLean.Probability.cubic_step_nonexpanding'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_step_nonexpanding

/--
info: 'GimleLean.Probability.cubicFactor_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicFactor_zero

/--
info: 'GimleLean.Probability.cubicFactor_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicFactor_pos

/--
info: 'GimleLean.Probability.cubicFactor_le_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicFactor_le_one

/--
info: 'GimleLean.Probability.cubicFactor_hasDerivWithinAt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicFactor_hasDerivWithinAt

/--
info: 'GimleLean.Probability.cubicFactor_continuous'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicFactor_continuous

/--
info: 'GimleLean.Probability.cubicFactor_integral'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicFactor_integral

/--
info: 'GimleLean.Probability.cubicFactor_adapted'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicFactor_adapted

/--
info: 'GimleLean.Probability.cubic_split_approx'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_split_approx

/--
info: 'GimleLean.Probability.damped_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_breach

/--
info: 'GimleLean.Probability.damped_pair_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_pair_breach

/--
info: 'GimleLean.Probability.damped_pair_exact'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_pair_exact

/--
info: 'GimleLean.Probability.damped_grid_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_grid_error

/--
info: 'GimleLean.Probability.damped_sum_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_sum_error

/--
info: 'GimleLean.Probability.dampedFactor_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dampedFactor_moments

/--
info: 'GimleLean.Probability.dampedDefect_exact'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dampedDefect_exact

/--
info: 'GimleLean.Probability.dampedDefect_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dampedDefect_moments

/--
info: 'GimleLean.Probability.Stepped.meas_breachSet_le_of_two_drifts'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.meas_breachSet_le_of_two_drifts

/--
info: 'GimleLean.Probability.Stepped.TwoMomentLaw.lintegral_affine_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.TwoMomentLaw.lintegral_affine_sq

/--
info: 'GimleLean.Probability.feedback_breach_choose'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms feedback_breach_choose

/--
info: 'GimleLean.Probability.feedback_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms feedback_breach

/--
info: 'GimleLean.Probability.geometric_pair_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_pair_breach

/--
info: 'GimleLean.Probability.multiplicative_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms multiplicative_breach

/--
info: 'GimleLean.Probability.geometric_grid_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_grid_breach

/--
info: 'GimleLean.Probability.geometric_pair_exact'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_pair_exact

/--
info: 'GimleLean.Probability.geometric_grid_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_grid_error

/--
info: 'GimleLean.Probability.geometric_sum_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_sum_error

/--
info: 'GimleLean.Probability.geometricFactor_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometricFactor_moments

/--
info: 'GimleLean.Probability.geometricDefect_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometricDefect_moments

/--
info: 'GimleLean.Probability.geometricDefect_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometricDefect_bound

/--
info: 'GimleLean.Probability.Stepped.error_breach_of_sq_drift'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.error_breach_of_sq_drift

/--
info: 'GimleLean.Probability.Stepped.error_breach_of_centered'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.error_breach_of_centered

/--
info: 'GimleLean.Probability.Stepped.sq_drift_cost_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.sq_drift_cost_le

/--
info: 'GimleLean.Probability.frequently_add_error_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms frequently_add_error_le

/--
info: 'GimleLean.Probability.grid_transfer_of_stochastic_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grid_transfer_of_stochastic_error

end GimleLeanTest.Probability.EulerSchemes
