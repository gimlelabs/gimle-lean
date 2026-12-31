/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Exponential Brownian paths and their Gaussian moments -/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The exponential multiplier for a Gaussian increment of variance h. -/
noncomputable def geometricFactor (σ : ℝ) (h : ℝ≥0) (d : ℝ) : ℝ :=
  Real.exp (σ * d - σ ^ 2 * (h : ℝ) / 2)

/-- An affine shift in the exponent multiplies the Gaussian moment-generating
function by a deterministic factor. -/
private theorem gaussian_exp_affine (h : ℝ≥0) (a b : ℝ) :
    Integrable (fun d => Real.exp (a * d - b)) (gaussianReal 0 h) ∧
      (∫ d, Real.exp (a * d - b) ∂gaussianReal 0 h) = Real.exp (h * a ^ 2 / 2 - b) := by
  simp only [sub_eq_add_neg, Real.exp_add]
  refine ⟨(integrable_exp_mul_gaussianReal a).mul_const _, ?_⟩
  rw [integral_mul_const]
  change mgf (fun x => x) (gaussianReal 0 h) a * _ = _
  rw [mgf_fun_id_gaussianReal]
  simp

/-- The normalized geometric multiplier has mean one and second moment
`exp (σ²h)`. -/
theorem geometricFactor_moments (σ : ℝ) (h : ℝ≥0) :
    Integrable (geometricFactor σ h) (gaussianReal 0 h) ∧
      Integrable (fun d => geometricFactor σ h d ^ 2) (gaussianReal 0 h) ∧
      (∫ d, geometricFactor σ h d ∂gaussianReal 0 h) = 1 ∧
      (∫ d, geometricFactor σ h d ^ 2 ∂gaussianReal 0 h) = Real.exp (σ ^ 2 * h) := by
  have he : (fun d => geometricFactor σ h d ^ 2) =
      fun d => Real.exp (2 * σ * d - σ ^ 2 * (h : ℝ)) := by
    funext d
    rw [geometricFactor, sq, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨hi, hm⟩ := gaussian_exp_affine h σ (σ ^ 2 * h / 2)
  obtain ⟨hi₂, hm₂⟩ := gaussian_exp_affine h (2 * σ) (σ ^ 2 * h)
  refine ⟨hi, he.symm ▸ hi₂, ?_, ?_⟩
  · rw [show (h : ℝ) * σ ^ 2 = σ ^ 2 * h from mul_comm _ _, sub_self, Real.exp_zero] at hm
    exact hm
  · rw [he, hm₂]
    congr 1
    ring

/-- The exact multiplier for a Gaussian increment of variance h. -/
noncomputable def dampedFactor (h : ℝ≥0) (d : ℝ) : ℝ :=
  Real.exp (-(h : ℝ)) * geometricFactor 1 h d

variable {Ω : Type*}

/-- The exponential Brownian path from one. -/
noncomputable def geometricPath (σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  geometricFactor σ t (B t ω)

/-- The exponential Brownian path from one. -/
noncomputable def dampedPath (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  dampedFactor t (B t ω)

variable [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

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

/-- The exact trajectory is almost surely continuous. -/
theorem damped_continuous (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (fun t => dampedPath B t ω) := by
  filter_upwards [hB.cont] with ω hw
  unfold dampedPath dampedFactor geometricFactor
  fun_prop

end GimleLean.Probability
