module

public import GimleLean.Probability.CubicSafety

/-! A nonlinear diffusion with a given Brownian driver and regressions for the finite certificate. -/

@[expose] public section

namespace GimleLeanTest.Probability.CubicSafety

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped NNReal

/-- For any supplied Brownian driver, construct a solution and bound the
probability of reaching either barrier by time one. -/
theorem cubic_unit_horizon {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      (∀ᵐ ω ∂μ, SolvesCubic (fun t => W t ω) (fun t => X t ω)) ∧
      μ {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ 2 ≤ |X t ω|} ≤ ENNReal.ofReal (1 / 4) := by
  obtain ⟨X, hX⟩ := exists_cubic_process hW
  refine ⟨X, hX, ?_⟩
  have h := (cubic_safety hW hX 1 (by norm_num : (0 : ℝ) < 2)).2
  norm_num at h ⊢
  exact h

/-- The scheme expands some states. A global shrinkage premise would fail. -/
example : |(3 : ℝ)| < |(3 : ℝ) - (1 / 2) * 3 ^ 3| := by norm_num

/-- Yet the mesh h = 1/2 satisfies the local condition at radius 2 with equality. -/
example : Stepped.BreachWithin (fun x d : ℝ => x - (1 / 2) * x ^ 3 + d) 0
    (gaussianReal 0 (1 / 2)) 2 (fun x => |x| < 2) (1 / 4) := by
  have h := cubic_euler_breach (h := 1 / 2) (r := 2) (by norm_num) (by norm_num) 2
  norm_num at h ⊢
  exact h

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B X : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    (hs : ∀ᵐ ω ∂P, SolvesCubic (fun t => B t ω) (fun t => X t ω)) :
    P {ω | ∃ t : ℝ≥0, t ≤ 0 ∧ 2 ≤ |X t ω|} = 0 := by
  simpa using (cubic_safety hB hs 0 (by norm_num : (0 : ℝ) < 2)).2

/--
info: 'GimleLeanTest.Probability.CubicSafety.cubic_unit_horizon'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_unit_horizon

/--
info: 'GimleLean.Probability.exists_solvesCubic'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_solvesCubic

/--
info: 'GimleLean.Probability.cubic_euler_approx'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_euler_approx

/--
info: 'GimleLean.Probability.cubic_euler_limit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_euler_limit

/--
info: 'GimleLean.Probability.existsUnique_solvesCubic'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms existsUnique_solvesCubic

/--
info: 'GimleLean.Probability.cubic_euler_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_euler_breach

/--
info: 'GimleLean.Probability.cubic_grid_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_grid_breach

/--
info: 'GimleLean.Probability.exists_cubic_process'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_cubic_process

/--
info: 'GimleLean.Probability.cubic_aemeasurable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_aemeasurable

/--
info: 'GimleLean.Probability.cubic_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_safety

end GimleLeanTest.Probability.CubicSafety
