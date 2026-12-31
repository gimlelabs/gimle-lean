module

public import GimleLean.Probability.BrownianIto

/-! Itô correction for a cubic polynomial. -/

@[expose] public section

namespace GimleLeanTest.Probability.BrownianIto

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The cubic recovers a random finite variation correction. -/
example (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun k => dyadicLeftSum T (fun s => 3 * B s ω ^ 2)
      (fun s => B s ω) k) atTop
      (𝓝 (B T ω ^ 3 - (∫ s in (0 : ℝ)..(T : ℝ), 6 * B s.toNNReal ω) / 2)) := by
  filter_upwards [brownian_ito_polynomial hB T] with ω h
  have he := h (Polynomial.X ^ 3)
  norm_num [Polynomial.derivative_pow, Polynomial.derivative_mul] at he
  rw [intervalIntegral.integral_const_mul]
  rw [← mul_assoc, show (3 : ℝ) * 2 = 6 by norm_num] at he
  exact he

/--
info: 'GimleLean.Probability.HasWeightedVariation.ito'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms HasWeightedVariation.ito

/--
info: 'GimleLean.Probability.brownian_ito'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_ito

/--
info: 'GimleLean.Probability.brownian_ito_polynomial'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_ito_polynomial

/--
info: 'GimleLean.Probability.HasWeightedVariation.leftSum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms HasWeightedVariation.leftSum

end GimleLeanTest.Probability.BrownianIto
