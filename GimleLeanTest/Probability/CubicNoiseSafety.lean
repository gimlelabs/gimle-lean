module

public import GimleLean.Probability.CubicNoiseSafety

/-! A single event over the whole half-line, and a comparison at the mesh limit. -/

@[expose] public section

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped NNReal

namespace GimleLeanTest.Probability.CubicNoiseSafety

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The path starts at one and stays strictly inside (0,4) at all times
with probability at least 15/16. -/
example (hB : IsBrownianReal B P) :
    (∀ᵐ ω ∂P, cubicNoise B 0 ω = 1 ∧ Continuous (fun t => cubicNoise B t ω)) ∧
    ENNReal.ofReal (15 / 16) ≤ P {ω | ∀ t, 0 < cubicNoise B t ω ∧ cubicNoise B t ω < 4} := by
  constructor
  · filter_upwards [hB.eval_zero_ae_eq_zero, cubicNoise_continuous hB] with ω hw hcont
    exact ⟨by simp [cubicNoise, dampedPath, dampedFactor, geometricFactor, hw], hcont⟩
  · have hb := cubic_stays hB (by norm_num : (0 : ℝ) < 4)
    norm_num at hb ⊢
    exact hb

/-- At the initial level, strict safety is impossible. -/
example (hB : IsBrownianReal B P) :
    P {ω | ∀ t, 0 < cubicNoise B t ω ∧ cubicNoise B t ω < 1} = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hw
  intro hs
  simpa [cubicNoise, dampedPath, dampedFactor, geometricFactor, hw] using (hs 0).2

/-- The box of radius four permits h = 1/147 at the comparison boundary. -/
example :
    let h : ℝ≥0 := 1 / 147
    Stepped.LocalComparison (gaussianReal 0 h) (splitStep (fun x => x ^ 3) h)
      (driftEuler (fun x => x ^ 3) h) 4 3 32896 h := by
  intro h
  have he := split_euler_moment (h := h) (cubic_slopes 4) cubic_bound
    (div_le_self zero_le_one (by norm_num)) (by norm_num [h])
  norm_num at he
  exact he

/--
info: 'GimleLean.Probability.damped_continuous'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_continuous

/--
info: 'GimleLean.Probability.eventually_small_grid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eventually_small_grid

/--
info: 'GimleLean.Probability.damped_hit_nullMeasurable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_hit_nullMeasurable

/--
info: 'GimleLean.Probability.damped_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms damped_safety

/--
info: 'GimleLean.Probability.hit_ever_of_uniform_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hit_ever_of_uniform_bound

/--
info: 'GimleLean.Probability.cubicNoise_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicNoise_pos

/--
info: 'GimleLean.Probability.cubicNoise_continuous'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicNoise_continuous

/--
info: 'GimleLean.Probability.cubic_noise_approx'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_noise_approx

/--
info: 'GimleLean.Probability.cubicNoise_aemeasurable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubicNoise_aemeasurable

/--
info: 'GimleLean.Probability.cubic_slopes'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_slopes

/--
info: 'GimleLean.Probability.cubic_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_bound

/--
info: 'GimleLean.Probability.cubic_noise_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_noise_safety

/--
info: 'GimleLean.Probability.cubic_stays'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_stays

end GimleLeanTest.Probability.CubicNoiseSafety
