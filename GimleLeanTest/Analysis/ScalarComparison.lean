module

public import GimleLean.Analysis.ScalarComparison
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Comparison regressions: a zero rate at zero, a negative rate away from zero,
a one-point interval, a cubic showing that a rate checked only at zero does not
keep a function nonnegative, and an upper function. The last section asserts the
axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Analysis.ScalarComparison
open GimleLean.Analysis.ScalarComparison

/-- A zero derivative at zero is allowed; a strict boundary rate is not required. -/
theorem stationary_zero (T : ℝ) : ∀ t ∈ Set.Icc 0 T, (0 : ℝ) ≤ 0 := by
  exact nonnegative_of_derivative (fun _ => 0) (fun _ => 0) 0 T
    (fun t _ => (hasDerivAt_const t 0).hasDerivWithinAt) le_rfl
    (fun _ _ _ => le_rfl)

/-- Rates may be negative where the value is positive: `1 - t` reaches zero only
at the closed right endpoint. -/
theorem negative_rate_above_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - t := by
  apply nonnegative_of_derivative (fun t : ℝ => 1 - t) (fun _ => -1) 0 1
  · intro t _
    simpa using ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
  · norm_num
  · intro t ht h
    linarith [ht.2]

/-- Checking only a weak rate at zero would allow a negative cubic to escape. -/
theorem boundary_only_can_escape :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => -s^3) (-3*t^2) (Set.Icc (0 : ℝ) 1) t) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, -t^3 = 0 → 0 ≤ -3*t^2) ∧
    ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ -t^3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    convert! ((hasDerivAt_id t).pow 3).neg.hasDerivWithinAt using 1
    simp only [id_eq]
    ring
  · intro t _ ht
    have hz : t = 0 := eq_zero_of_pow_eq_zero (neg_eq_zero.mp ht)
    simp [hz]
  · intro h
    have := h 1 (by norm_num)
    norm_num at this

/-- A zero-length time interval needs no strict boundary inequality. -/
theorem singleton_interval : ∀ t ∈ Set.Icc (0 : ℝ) 0, (0 : ℝ) ≤ 0 := by
  exact stationary_zero 0

/-- A unit rate stays below the upper function `2 t`, whose slope is `2`. -/
theorem linear_upper_function : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ 2 * t := by
  apply le_of_derivative_le (fun t : ℝ => t) (fun _ => 1) (fun t => 2 * t) (fun _ => 2) 0 1
  · intro t _
    exact (hasDerivAt_id t).hasDerivWithinAt
  · intro t _
    simpa using ((hasDerivAt_id t).const_mul 2).hasDerivWithinAt
  · norm_num
  · intro t _
    norm_num

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Analysis.ScalarComparison.nonnegative_of_derivative'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms nonnegative_of_derivative

/--
info: 'GimleLean.Analysis.ScalarComparison.le_of_derivative_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms le_of_derivative_le

/--
info: 'GimleLeanTest.Analysis.ScalarComparison.stationary_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stationary_zero

/--
info: 'GimleLeanTest.Analysis.ScalarComparison.negative_rate_above_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms negative_rate_above_zero

/--
info: 'GimleLeanTest.Analysis.ScalarComparison.boundary_only_can_escape'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms boundary_only_can_escape

/--
info: 'GimleLeanTest.Analysis.ScalarComparison.singleton_interval'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms singleton_interval

/--
info: 'GimleLeanTest.Analysis.ScalarComparison.linear_upper_function'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms linear_upper_function

end GimleLeanTest.Analysis.ScalarComparison
