/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.Stepped

/-!
# Gaussian moments for a multiplicative diffusion

Over a time step of length h the exact multiplier uses a Gaussian increment
of variance h. The Euler approximation uses the same increment. Differentiating
the Gaussian moment-generating function gives the mixed moment needed to
compute their mean-square difference. The estimate includes h = 0.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GimleLean.Probability

/-- The exponential multiplier for a Gaussian increment of variance h. -/
noncomputable def geometricFactor (σ : ℝ) (h : ℝ≥0) (d : ℝ) : ℝ :=
  Real.exp (σ * d - σ ^ 2 * (h : ℝ) / 2)

/-- The difference between the exact multiplier and its left-point Euler step. -/
noncomputable def geometricDefect (σ : ℝ) (h : ℝ≥0) (d : ℝ) : ℝ :=
  geometricFactor σ h d - (1 + σ * d)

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

/-- The covariance of the exact multiplier and its driving increment follows
from the derivative of the Gaussian moment-generating function. -/
private theorem geometricFactor_mixed (σ : ℝ) (h : ℝ≥0) :
    Integrable (fun d => d * geometricFactor σ h d) (gaussianReal 0 h) ∧
      (∫ d, d * geometricFactor σ h d ∂gaussianReal 0 h) = σ * h := by
  have hσ : σ ∈ interior (integrableExpSet (fun d => d) (gaussianReal 0 h)) := by simp
  have hi := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hσ 1
  simp only [pow_one] at hi
  have hder := hasDerivAt_mgf hσ
  rw [mgf_fun_id_gaussianReal] at hder
  simp only [zero_mul, zero_add] at hder
  have hformula := ((((hasDerivAt_id' σ).pow 2).const_mul (h : ℝ)).div_const 2).exp
  have hval : (∫ d, d * Real.exp (σ * d) ∂gaussianReal 0 h) =
      Real.exp (σ ^ 2 * h / 2) * (σ * h) := by
    refine (hder.unique hformula).trans ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply]
    ring_nf
  simp only [geometricFactor, Real.exp_sub, ← mul_div_assoc]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, hval, mul_comm, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-- The Euler defect is centered. Its variance is the second moment of the
exact multiplier less that of the Euler multiplier driven by the same increment. -/
theorem geometricDefect_moments (σ : ℝ) (h : ℝ≥0) :
    Integrable (geometricDefect σ h) (gaussianReal 0 h) ∧
      Integrable (fun d => geometricDefect σ h d ^ 2) (gaussianReal 0 h) ∧
      (∫ d, geometricDefect σ h d ∂gaussianReal 0 h) = 0 ∧
      (∫ d, geometricDefect σ h d ^ 2 ∂gaussianReal 0 h) =
        Real.exp (σ ^ 2 * h) - 1 - σ ^ 2 * h := by
  obtain ⟨hi, hi₂, hm, hm₂⟩ := geometricFactor_moments σ h
  obtain ⟨hcross, hval⟩ := geometricFactor_mixed σ h
  have hz := Stepped.gaussian_twoMoment h
  have hlin (a : ℝ) : Integrable (fun d : ℝ => 1 + a * d) (gaussianReal 0 h) :=
    (integrable_const _).add (hz.integrable_id.const_mul _)
  have hlinmean (a : ℝ) : (∫ d, 1 + a * d ∂gaussianReal 0 h) = 1 := by
    rw [integral_add (integrable_const _) (hz.integrable_id.const_mul _),
      integral_const_mul, hz.mean]
    simp
  have he : (fun d => geometricDefect σ h d ^ 2) = fun d =>
      geometricFactor σ h d ^ 2 - 2 * geometricFactor σ h d -
        (2 * σ) * (d * geometricFactor σ h d) + (1 + (2 * σ) * d + σ ^ 2 * d ^ 2) := by
    funext d
    unfold geometricDefect
    ring
  have h1 : Integrable (fun d => geometricFactor σ h d ^ 2 -
      2 * geometricFactor σ h d) (gaussianReal 0 h) := hi₂.sub (hi.const_mul _)
  have h2 : Integrable (fun d => geometricFactor σ h d ^ 2 -
      2 * geometricFactor σ h d - (2 * σ) * (d * geometricFactor σ h d))
      (gaussianReal 0 h) := h1.sub (hcross.const_mul _)
  have h3 : Integrable (fun d : ℝ => 1 + (2 * σ) * d + σ ^ 2 * d ^ 2)
      (gaussianReal 0 h) := (hlin _).add (hz.integrable_sq.const_mul _)
  refine ⟨hi.sub (hlin σ), ?_, ?_, ?_⟩
  · rw [he]
    exact h2.add h3
  · unfold geometricDefect
    rw [integral_sub hi (hlin σ), hm, hlinmean, sub_self]
  · rw [he, integral_add h2 h3, integral_sub h1 (hcross.const_mul _),
      integral_sub hi₂ (hi.const_mul _), integral_add (hlin _) (hz.integrable_sq.const_mul _),
      hlinmean]
    simp only [integral_const_mul, hm, hm₂, hval, hz.second]
    ring

/-- Uniform quadratic bound for the mean-square defect on all steps of
length at most T. -/
theorem geometricDefect_bound (σ : ℝ) {h T : ℝ≥0} (hle : h ≤ T) :
    (∫ d, geometricDefect σ h d ^ 2 ∂gaussianReal 0 h) ≤
      (σ ^ 2) ^ 2 * Real.exp (σ ^ 2 * T) * (h : ℝ) ^ 2 := by
  rw [(geometricDefect_moments σ h).2.2.2]
  let x := σ ^ 2 * (h : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have h₁ : Real.exp x - 1 ≤ x * Real.exp x := by
    have hu := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hu
    linarith
  calc
    Real.exp x - 1 - x ≤ x * (Real.exp x - 1) := by linarith
    _ ≤ x * (x * Real.exp x) := mul_le_mul_of_nonneg_left h₁ hx
    _ ≤ x * (x * Real.exp (σ ^ 2 * T)) := by
      have hxt : x ≤ σ ^ 2 * T :=
        mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hle) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxt) hx) hx
    _ = _ := by unfold x; ring

end GimleLean.Probability
