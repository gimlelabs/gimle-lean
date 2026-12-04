module

public import GimleLean.Analysis.ScalarBarrier
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Barrier regressions: a start on the boundary, a one-point interval, a
positive rate below the bound, and a
cubic showing that a nonstrict boundary rate does not keep the sublevel. The
last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Analysis.ScalarBarrier
open GimleLean.Analysis.ScalarBarrier

/-- Starting exactly on the boundary is allowed; both interval endpoints are kept. -/
theorem boundary_start : ∀ t ∈ Set.Icc (0 : ℝ) 1, -t ≤ 0 := by
  apply sublevel_of_boundary_derivative (fun t : ℝ => -t) (fun _ => -1) 0 1 0
  · intro t _
    exact (hasDerivAt_id t).neg.hasDerivWithinAt
  · norm_num
  · intro t _ _
    norm_num

/-- No positive-width assumption is needed. -/
theorem singleton_interval : ∀ t ∈ Set.Icc (2 : ℝ) 2, (7 : ℝ) ≤ 7 := by
  apply sublevel_of_boundary_derivative (fun _ : ℝ => 7) (fun _ => 0) 2 2 7
  · intro t _
    exact (hasDerivAt_const t (7 : ℝ)).hasDerivWithinAt
  · norm_num
  · intro t ht _
    exact False.elim (not_lt_of_ge ht.1 ht.2)

/-- No sign of the rate is asked below the bound: a positive rate is allowed
while the value stays under it. -/
theorem positive_rate_below_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, t / 2 ≤ 1 := by
  apply sublevel_of_boundary_derivative (fun t : ℝ => t / 2) (fun _ => 1 / 2) 0 1 1
  · intro t _
    exact ((hasDerivAt_id' t).div_const 2).hasDerivWithinAt
  · norm_num
  · intro t ht h
    have h' : t / 2 = 1 := h
    linarith [ht.2]

/-- Replacing the strict boundary rate by a nonpositive one would be unsound:
`t^3` starts on the boundary with derivative zero but immediately leaves it. -/
theorem nonstrict_boundary_can_escape :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun z : ℝ => z^3) (3*t^2) (Set.Icc (0 : ℝ) 1) t) ∧
    (0 : ℝ)^3 ≤ 0 ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, t^3 = 0 → 3*t^2 ≤ 0) ∧
    ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, t^3 ≤ 0) := by
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro t _
    simpa using! ((hasDerivAt_id t).pow 3).hasDerivWithinAt
  · intro t _ ht
    have hz : t = 0 := eq_zero_of_pow_eq_zero ht
    simp [hz]
  · intro h
    have := h 1 (by norm_num)
    norm_num at this

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Analysis.ScalarBarrier.sublevel_of_boundary_derivative'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sublevel_of_boundary_derivative

/--
info: 'GimleLeanTest.Analysis.ScalarBarrier.boundary_start'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms boundary_start

/--
info: 'GimleLeanTest.Analysis.ScalarBarrier.singleton_interval'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms singleton_interval

/--
info: 'GimleLeanTest.Analysis.ScalarBarrier.positive_rate_below_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms positive_rate_below_bound

/--
info: 'GimleLeanTest.Analysis.ScalarBarrier.nonstrict_boundary_can_escape'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms nonstrict_boundary_can_escape

end GimleLeanTest.Analysis.ScalarBarrier
