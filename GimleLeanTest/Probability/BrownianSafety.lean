module

public import GimleLean.Probability.BrownianIncrements
public import GimleLean.Probability.SteppedTransfer

/-! The transfer theorem also covers standard Brownian motion, with multiplier one. -/

@[expose] public section

namespace GimleLeanTest.Probability.BrownianSafety

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/--
info: 'GimleLean.Probability.brownian_increment_law'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_increment_law

/-- Standard Brownian motion reaches either barrier by time T with probability at most T/b². -/
theorem brownian_barrier (hB : IsBrownianReal B P) (T : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    P {ω | ∃ t ≤ T, b ≤ |B t ω|} ≤ ENNReal.ofReal (T / b ^ 2) := by
  simpa using contraction_safety (X := B) (rate := 1) hB.cont hB.eval_zero_ae_eq_zero
    (fun _ => 1) (gaussianReal 0) (by simp)
    (fun h => by simpa only [one_mul] using brownian_increment_law hB h)
    (fun h => ⟨h, Stepped.gaussian_twoMoment h, by simp⟩) T hb

/--
info: 'GimleLeanTest.Probability.BrownianSafety.brownian_barrier'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_barrier

end GimleLeanTest.Probability.BrownianSafety
