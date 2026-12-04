module

public import GimleLean.Analysis.ForwardSublevel

/-! Forward sublevel regressions. The decay rule is checked on `3 e^{−2(t−1)}`,
where it is an equality, and the sublevel rule on `1 − e^{−t}`, which rises to
its bound without reaching it. The orbital derivative of `y ↦ y²` in direction
`v` is read off its derivative along a line. The last section asserts the axiom
policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Analysis.ForwardSublevel
open GimleLean.Analysis.ForwardSublevel Set

theorem decay_example (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) :
    3 * Real.exp (-2 * (t - 1)) ≤ 3 * Real.exp (-2 * (1 - 1)) * Real.exp (-2 * (t - 1)) := by
  refine decay 1 (fun t => 3 * Real.exp (-2 * (t - 1)))
    (fun t => -2 * (3 * Real.exp (-2 * (t - 1)))) 2 (fun t _ => ?_) (fun t _ => le_rfl) t ht
  have h := ((((hasDerivAt_id' t).sub_const 1).const_mul (-2)).exp).const_mul 3
  convert h.hasDerivWithinAt using 1
  ring

theorem sublevel_example (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : 1 - Real.exp (-t) ≤ 1 := by
  refine sublevel 0 (fun t => 1 - Real.exp (-t)) (fun t => Real.exp (-t)) 1 1
    (fun t _ => ?_) (fun t _ => le_of_eq (by ring)) (by simp) t ht
  have h := ((hasDerivAt_neg t).exp).const_sub 1
  convert h.hasDerivWithinAt using 1
  ring

theorem square_fderiv (y v : ℝ) : fderiv ℝ (fun x : ℝ => x ^ 2) y v = 2 * y * v := by
  apply fderiv_apply_eq_of_hasDerivAt (by fun_prop)
  have line : HasDerivAt (fun t : ℝ => y + t * v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add y
  convert line.mul line using 1
  · funext t
    simp only [smul_eq_mul, Pi.mul_apply]
    ring
  · simp only [zero_mul, add_zero]
    ring

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Analysis.ForwardSublevel.decay'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms decay

/--
info: 'GimleLean.Analysis.ForwardSublevel.sublevel'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sublevel

/--
info: 'GimleLean.Analysis.ForwardSublevel.fderiv_apply_eq_of_chain'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fderiv_apply_eq_of_chain

/--
info: 'GimleLean.Analysis.ForwardSublevel.fderiv_apply_eq_of_hasDerivAt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fderiv_apply_eq_of_hasDerivAt

/--
info: 'GimleLean.Analysis.ForwardSublevel.unique_of_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms unique_of_mem

/--
info: 'GimleLean.Analysis.ForwardSublevel.invariant'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms invariant

/--
info: 'GimleLean.Analysis.ForwardSublevel.exists_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_solution

/--
info: 'GimleLean.Analysis.ForwardSublevel.unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms unique

/--
info: 'GimleLeanTest.Analysis.ForwardSublevel.sublevel_example'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sublevel_example

/--
info: 'GimleLeanTest.Analysis.ForwardSublevel.square_fderiv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms square_fderiv

end GimleLeanTest.Analysis.ForwardSublevel
