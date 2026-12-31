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

/-- The exponential path is continuous almost surely. -/
theorem geometric_continuous (hB : IsBrownianReal B P) (σ : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t => geometricPath σ B t ω) := by
  filter_upwards [hB.cont] with ω hw
  unfold geometricPath geometricFactor
  fun_prop

/-- The multiplicative integrand has finite energy on each bounded time interval. -/
theorem geometric_energy (hB : IsPreBrownianReal B P) (σ : ℝ)
    (hm : Measurable fun p : ℝ≥0 × Ω => σ * geometricPath σ B p.1 p.2) (t : ℝ≥0) :
    (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖σ * geometricPath σ B u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hmoment (s : ℝ≥0) : (∫⁻ ω, ‖geometricPath σ B s ω‖ₑ ^ 2 ∂P) =
      ENNReal.ofReal (Real.exp (σ ^ 2 * s)) := by
    obtain ⟨_, hi, _, hv⟩ := geometricFactor_moments σ s
    have hm' : Measurable (fun d => ‖geometricFactor σ s d‖ₑ ^ 2) := by
      unfold geometricFactor
      fun_prop
    unfold geometricPath
    rw [(hB.hasLaw_eval s).lintegral_comp hm'.aemeasurable, ← hv,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hm' : Measurable (fun p : Ω × ℝ => ‖σ * geometricPath σ B p.2.toNNReal p.1‖ₑ ^ 2) :=
    (hm.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)).eNorm.pow_const 2
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  refine ne_top_of_le_ne_top (b := ∫⁻ _u in Set.Ioc (0 : ℝ) t,
    ‖σ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (σ ^ 2 * t))) ?_ ?_
  · rw [setLIntegral_const, Real.volume_Ioc]
    finiteness
  · apply setLIntegral_mono' measurableSet_Ioc
    intro u hu
    simp only [eNorm_mul, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness), hmoment]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hu.2))
        (sq_nonneg _)))) _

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
