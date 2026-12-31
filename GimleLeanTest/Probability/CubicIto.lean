module

public import GimleLean.Probability.CubicIto

/-! The nonlinear diffusion at fixed horizons. -/

@[expose] public section

namespace GimleLeanTest.Probability.CubicIto

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The compensator of the cubic process gives a centred terminal variable. -/
example (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0) :
    let R := fun ω => cubicNoise B T ω - 1 - (∫ u in Set.Ioc (0 : ℝ) T,
      -cubicNoise B u.toNNReal ω - cubicNoise B u.toNNReal ω ^ 3)
    MemLp R 2 P ∧ (∫ ω, R ω ∂P) = 0 ∧
      ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T (cubicNoise B) s) ∧
        R =ᵐ[P] ⇑(itoIntegral hB.toIsPreBrownianReal X) := by
  intro R
  obtain ⟨X, hx, he⟩ := cubic_noise_solution hB hm hc T
  have hr : R =ᵐ[P] ⇑(itoIntegral hB.toIsPreBrownianReal X) := by
    filter_upwards [he] with ω hw
    unfold R
    rw [hw]
    ring
  exact ⟨(Lp.memLp _).ae_eq hr.symm,
    (integral_congr_ae hr).trans (integral_itoIntegral hB.toIsPreBrownianReal X), X, hx, hr⟩

/-- At time zero the process is at its initial state almost surely. -/
example (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P, cubicNoise B 0 ω = 1 := by
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h
  simp [cubicNoise, dampedPath, dampedFactor, geometricFactor, h]

/--
info: 'GimleLean.Probability.damped_product_ito'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_product_ito

/--
info: 'GimleLean.Probability.cubic_noise_energy'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_noise_energy

/--
info: 'GimleLean.Probability.cubic_drift_energy'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_drift_energy

/--
info: 'GimleLean.Probability.cubic_noise_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_noise_solution

end GimleLeanTest.Probability.CubicIto
