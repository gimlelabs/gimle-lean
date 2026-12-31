module

public import GimleLean.Probability.SplitEuler

/-! The crossing mark is retained even if the free chain returns immediately. -/

@[expose] public section

open MeasureTheory ProbabilityTheory GimleLean.Probability
open GimleLean.Probability.Stepped
open scoped NNReal

namespace GimleLeanTest.Probability.StoppedTransfer

/-- At the first tick the reference jumps from one to five. The free
reference returns to zero on the second tick. The entire stopped pair,
including the numerical coordinate, stays at its first exit. -/
example :
    let f := fun (_ : ℝ) (d : ℝ) => d
    let g := fun (x : ℝ) (_ : ℝ) => x + 1
    let d := fun k : ℕ => if k = 0 then (5 : ℝ) else 0
    run f 1 d 2 = 0 ∧ run g 1 d 2 = 3 ∧ run (stoppedPair 4 f g) (1, 1) d 2 = (5, 2) := by
  norm_num [stoppedPair, Stepped.run, Stepped.stopped, ENNReal.ofReal_le_ofReal_iff]

/-- At time zero a boundary value freezes without taking even one step. -/
example (f g : ℝ → ℝ → ℝ) (a : ℝ) : stoppedPair 4 f g (1, -4) a = (1, -4) := by
  unfold stoppedPair
  apply stopped_of_le
  norm_num

/--
info: 'GimleLean.Probability.Stepped.stopped_pair_agrees'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.stopped_pair_agrees

/--
info: 'GimleLean.Probability.Stepped.stopped_pair_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.stopped_pair_error

/--
info: 'GimleLean.Probability.stopped_grid_transfer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stopped_grid_transfer

/--
info: 'GimleLean.Probability.split_defect_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms split_defect_moments

/--
info: 'GimleLean.Probability.split_euler_moment'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms split_euler_moment

/--
info: 'GimleLean.Probability.drift_euler_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms drift_euler_breach

/--
info: 'GimleLean.Probability.Stepped.BreachWithin.of_eq_on_safe'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.BreachWithin.of_eq_on_safe

/--
info: 'GimleLean.Probability.split_euler_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms split_euler_safety

end GimleLeanTest.Probability.StoppedTransfer
