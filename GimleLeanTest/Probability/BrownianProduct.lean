module

public import GimleLean.Probability.BrownianProduct

/-! Integration by parts for Brownian motion and its square. -/

@[expose] public section

namespace GimleLeanTest.Probability.BrownianProduct

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Both integrals exist and the bracket is twice the time integral of B. -/
example (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ I J : ℝ,
      Tendsto (dyadicLeftSum T (fun s => B s ω) (fun s => B s ω ^ 2)) atTop (𝓝 I) ∧
      Tendsto (dyadicLeftSum T (fun s => B s ω ^ 2) (fun s => B s ω)) atTop (𝓝 J) ∧
      B T ω ^ 3 = I + J + 2 * ∫ s in (0 : ℝ)..(T : ℝ), B s.toNNReal ω := by
  filter_upwards [brownian_product hB T] with ω h
  have he := h id (fun z => z ^ 2) contDiff_id (by fun_prop)
  have hs : deriv (fun z : ℝ => z ^ 2) = fun z => 2 * z := by
    funext z
    simp [sq, two_mul]
  rw [hs] at he
  simpa [intervalIntegral.integral_const_mul, pow_succ', mul_assoc] using he

/--
info: 'GimleLean.Probability.HasWeightedVariation.covariation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms HasWeightedVariation.covariation

/--
info: 'GimleLean.Probability.brownian_covariation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_covariation

/--
info: 'GimleLean.Probability.dyadic_product'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadic_product

/--
info: 'GimleLean.Probability.brownian_product'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_product

end GimleLeanTest.Probability.BrownianProduct
