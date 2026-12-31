module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import GimleLean.Probability.BrownianItoL2

/-! An L² integral of a nonlinear Brownian integrand. -/

@[expose] public section

namespace GimleLeanTest.Probability.BrownianItoL2

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The limit really is the cosine process, extended by zero. -/
example (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∃ H : itoSpace B P, ∀ᵐ s : ℝ, ⇑(H.val s) =ᵐ[P]
      (Set.Ioc (0 : ℝ) T).indicator (fun t => Real.cos ∘ B t.toNNReal) s := by
  obtain ⟨H, hH, _⟩ :=
    dyadicIntegrand_limit hB.toIsPreBrownianReal T Real.lipschitzWith_cos
  exact ⟨H, dyadicIntegrand_limit_ae hB T Real.lipschitzWith_cos hH⟩

/-- The cosine integrand has an L² limit with the sine correction. -/
example (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∃ H : itoSpace B P,
      Tendsto (dyadicIntegrand hB.toIsPreBrownianReal T Real.lipschitzWith_cos) atTop (𝓝 H) ∧
      ∀ᵐ ω ∂P, itoIntegral hB.toIsPreBrownianReal H ω =
        Real.sin (B T ω) + (∫ s in (0 : ℝ)..(T : ℝ), Real.sin (B s.toNNReal ω)) / 2 := by
  have hc : ContDiff ℝ 2 Real.sin := by fun_prop
  have hd : LipschitzWith 1 (deriv Real.sin) := by
    rw [Real.deriv_sin]
    exact Real.lipschitzWith_cos
  obtain ⟨H, hH, he⟩ := brownian_ito_lipschitz hB T hc hd
  refine ⟨H, ?_, ?_⟩
  · generalize hg : deriv Real.sin = g at hd hH
    rw [Real.deriv_sin] at hg
    subst g
    exact hH
  · simpa only [Real.deriv_sin, Real.deriv_cos, Real.sin_zero, sub_zero, Pi.neg_apply,
      intervalIntegral.integral_neg, neg_div, sub_neg_eq_add] using he

/--
info: 'GimleLean.Probability.brownian_lipschitz_memLp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_lipschitz_memLp

/--
info: 'GimleLean.Probability.dyadicIntegrand_dist_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicIntegrand_dist_sq

/--
info: 'GimleLean.Probability.dyadicIntegrand_limit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicIntegrand_limit

/--
info: 'GimleLean.Probability.brownian_ito_lipschitz'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_ito_lipschitz

/--
info: 'GimleLean.Probability.dyadicIntegrand_limit_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicIntegrand_limit_ae

end GimleLeanTest.Probability.BrownianItoL2
