module

public import GimleLean.Probability.ExponentialIto

/-! Tests for multiplicative diffusions. -/

@[expose] public section

namespace GimleLeanTest.Probability.ExponentialIto

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Negative volatility reverses the sign of the stochastic integrand. -/
example (hB : IsBrownianReal B P) (hBm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2)
    (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P]
      onHorizon T (fun t ω => -geometricPath (-1) B t ω) s) ∧
      ∀ᵐ ω ∂P, geometricPath (-1) B T ω = 1 + itoIntegral hB.toIsPreBrownianReal X ω := by
  simpa only [neg_one_mul] using geometric_ito hB hBm (-1) T

/-- A negative initial state reverses the drift and noise. -/
example (hB : IsBrownianReal B P) (hBm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2)
    (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P]
      onHorizon T (fun t ω => -dampedPath B t ω) s) ∧
      ∀ᵐ ω ∂P, -dampedPath B T ω =
        -1 + (∫ u in Set.Ioc (0 : ℝ) T, dampedPath B u.toNNReal ω) +
          itoIntegral hB.toIsPreBrownianReal X ω := by
  simpa only [neg_one_mul, neg_neg] using damped_solution hB hBm (-1) T

/-- Zero volatility gives a zero stochastic integral at any initial value. -/
example (hB : IsBrownianReal B P) (hBm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2)
    (x : ℝ) (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T (fun _ _ => 0) s) ∧
      ∀ᵐ ω ∂P, itoIntegral hB.toIsPreBrownianReal X ω = 0 := by
  obtain ⟨X, hx, he⟩ := geometric_solution hB hBm 0 x T
  refine ⟨X, by simpa only [zero_mul] using hx, ?_⟩
  filter_upwards [he] with ω hw
  simpa [geometricPath, geometricFactor, eq_comm] using hw

/-- A non-unit initial value scales both the path and its negative volatility. -/
example (hB : IsBrownianReal B P) (hBm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2)
    (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P]
      onHorizon T (fun t ω => -6 * geometricPath (-2) B t ω) s) ∧
      ∀ᵐ ω ∂P, 3 * geometricPath (-2) B T ω = 3 + itoIntegral hB.toIsPreBrownianReal X ω := by
  have he (y : ℝ) : -2 * (3 * y) = -6 * y := by ring
  simpa only [he] using geometric_solution hB hBm (-2) 3 T

/--
info: 'GimleLean.Probability.damped_energy'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_energy

/--
info: 'GimleLean.Probability.geometric_product_ito'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_product_ito

/--
info: 'GimleLean.Probability.geometric_ito'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_ito

/--
info: 'GimleLean.Probability.damped_ito'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_ito

/--
info: 'GimleLean.Probability.ito_scale'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ito_scale

/--
info: 'GimleLean.Probability.geometric_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms geometric_solution

/--
info: 'GimleLean.Probability.damped_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_solution

/--
info: 'GimleLean.Probability.HasWeightedVariation.ito_time_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms HasWeightedVariation.ito_time_mul

/--
info: 'GimleLean.Probability.dyadic_tagged_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadic_tagged_sum

end GimleLeanTest.Probability.ExponentialIto
