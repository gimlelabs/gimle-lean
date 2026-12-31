/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.GeometricEuler
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Continuous crossings of the exponential Brownian path

For the path exp(σ B(t) − σ²t/2), the Euler prefix and maximal error estimates
give a crossing probability at most exp(σ²T)/b² by time T at radius b > 0.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GimleLean.Probability

open Stepped

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- The exact process has a null-measurable crossing event. -/
theorem geometric_hit_nullMeasurable (hB : IsBrownianReal B P) (σ : ℝ) (T : ℝ≥0) (b : ℝ) :
    NullMeasurableSet {ω | ∃ t ≤ T, b ≤ |geometricPath σ B t ω|} P := by
  refine nullMeasurableSet_hit (Y := fun t ω => |geometricPath σ B t ω|)
    ((geometric_continuous hB σ).mono fun _ h => h.abs) ?_
  intro t
  have hm : Measurable (fun x => |geometricFactor σ t x|) := by
    unfold geometricFactor
    fun_prop
  exact hm.comp_aemeasurable (hB.toIsPreBrownianReal.aemeasurable t)

/-- Continuous monitoring, including a touch between grid marks. -/
theorem geometric_safety (hB : IsBrownianReal B P) (σ : ℝ) (T : ℝ≥0) (hb : 0 < b) :
    P {ω | ∃ t ≤ T, b ≤ |geometricPath σ B t ω|} ≤
      ENNReal.ofReal (Real.exp (σ ^ 2 * T) / b ^ 2) := by
  refine grid_transfer_of_stochastic_error (T := T)
    (q := fun r => Real.exp (σ ^ 2 * T) / r ^ 2) hb (geometric_continuous hB σ)
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hb.ne'))
    (fun _ _ _ => by positivity) (fun n ω k =>
      let h := T / (n : ℝ≥0)
      run (fun x d => x + σ * x * d) 1
        (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k) ?_ ?_
  · intro r hr _
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply (geometric_grid_breach σ T hr hn).measure_le (brownian_increment_law hB (T / n))
    exact ae_of_all _ fun _ ⟨k, hk, hhit⟩ => ⟨k, hk, not_lt.mpr hhit⟩
  · intro δ hδ
    exact ⟨_, tendsto_const_div_atTop_nhds_zero_nat (geometricCost σ T / δ ^ 2),
      geometric_grid_error hB σ T hδ⟩

end GimleLean.Probability
