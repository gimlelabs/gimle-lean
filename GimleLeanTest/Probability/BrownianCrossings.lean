module

public import GimleLean.Probability.FeedbackEuler
public import GimleLean.Probability.GeometricCrossing

/-! Crossing probabilities and the maximal error on a finite grid. -/

@[expose] public section

namespace GimleLeanTest.Probability.BrownianCrossings

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The fourth moment scales quadratically in the variance. -/
example : (∫ x, x ^ 4 ∂gaussianReal 0 2) = 12 := by
  rw [Stepped.gaussian_fourth_moment]
  norm_num

/-- The signed weight 1 − 2e is bounded by three for |e| < 1 and
unbounded on the whole line. Only the local estimate is needed. -/
example (h : ℝ≥0) (n : ℕ) :
    Stepped.BreachWithin (fun e d : ℝ => e + (1 - 2 * e) * (d ^ 2 - (h : ℝ)))
      0 (gaussianReal 0 h) n (fun e => |e| < 1) (18 * (h : ℝ) ^ 2 * n) := by
  have hw (e : ℝ) (he : |e| < 1) : |1 - 2 * e| ≤ 3 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp he
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he := Stepped.weighted_square_error (h := h) (M := 3) (x₀ := 0)
    (f := fun e d : ℝ => e + (1 - 2 * e) * (d ^ 2 - (h : ℝ))) (err := id)
    (by fun_prop) measurable_id rfl zero_lt_one (fun e => 1 - 2 * e)
    (fun e h₀ => ⟨hw e h₀, fun _ => rfl⟩) n
  norm_num at he
  exact he

example (hB : IsBrownianReal B P) :
    P {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ 4 ≤ |B t ω ^ 2 - (t : ℝ)|} ≤ ENNReal.ofReal (1 / 8) := by
  have h := feedback_safety hB 1 (by norm_num : (0 : ℝ) < 4)
  norm_num at h ⊢
  exact h

/-- On 200 steps through time one, the bound is 1/100 for a unit error
at any mark, including the last one. -/
example (hB : IsBrownianReal B P) :
    let h : ℝ≥0 := 1 / 200
    P {ω | ∃ k ≤ 200, 1 ≤ |B (k • h) ω ^ 2 - ((k • h : ℝ≥0) : ℝ) -
      feedbackEuler B h ω k|} ≤ ENNReal.ofReal (1 / 100) := by
  have h := feedback_grid_error hB 1 zero_lt_one 200 (by decide)
  norm_num at h ⊢
  exact h

/-- The exponential starts on the unit barrier even when volatility is zero. -/
example (hB : IsBrownianReal B P) :
    P {ω | ∃ t : ℝ≥0, t ≤ 0 ∧ 1 ≤ |geometricPath 0 B t ω|} = 1 := by
  have := (hB.hasLaw_sub 1 0).isProbabilityMeasure
  have he : {ω | ∃ t : ℝ≥0, t ≤ 0 ∧ 1 ≤ |geometricPath 0 B t ω|} = Set.univ := by
    ext ω
    simp [geometricPath, geometricFactor]
  rw [he, measure_univ]

example (hB : IsBrownianReal B P) :
    P {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ 3 ≤ |geometricPath (-1) B t ω|} ≤
      ENNReal.ofReal (Real.exp 1 / 9) := by
  have h := geometric_safety hB (-1) 1 (by norm_num : (0 : ℝ) < 3)
  norm_num at h ⊢
  exact h

/--
info: 'GimleLean.Probability.Stepped.gaussian_fourth_moment'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.gaussian_fourth_moment

/--
info: 'GimleLean.Probability.Stepped.weighted_square_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.weighted_square_error

/--
info: 'GimleLean.Probability.feedback_error_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms feedback_error_eq

/--
info: 'GimleLean.Probability.feedback_grid_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms feedback_grid_breach

/--
info: 'GimleLean.Probability.feedback_grid_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms feedback_grid_error

/--
info: 'GimleLean.Probability.square_hit_nullMeasurable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms square_hit_nullMeasurable

/--
info: 'GimleLean.Probability.feedback_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms feedback_safety

/--
info: 'GimleLean.Probability.geometric_continuous'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_continuous

/--
info: 'GimleLean.Probability.geometric_energy'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_energy

/--
info: 'GimleLean.Probability.geometric_hit_nullMeasurable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_hit_nullMeasurable

/--
info: 'GimleLean.Probability.geometric_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_safety

end GimleLeanTest.Probability.BrownianCrossings
