/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.GeometricMoments

/-!
# Gaussian moments for a damped multiplicative diffusion

For dX = -X dt + X dB, both the first and second moments of the exact
multiplier are exp(-h). The Euler defect has a nonnegative mean. Its second
moment plus its mean equals h², giving bounds on both without a mesh restriction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GimleLean.Probability

/-- The exact multiplier for a Gaussian increment of variance h. -/
noncomputable def dampedFactor (h : ℝ≥0) (d : ℝ) : ℝ :=
  Real.exp (-(h : ℝ)) * geometricFactor 1 h d

/-- The exact multiplier minus the Euler multiplier driven by the same increment. -/
noncomputable def dampedDefect (h : ℝ≥0) (d : ℝ) : ℝ :=
  dampedFactor h d - (1 - (h : ℝ) + d)

/-- The damping cancels the growth of the geometric second moment. -/
theorem dampedFactor_moments (h : ℝ≥0) :
    Integrable (dampedFactor h) (gaussianReal 0 h) ∧
      Integrable (fun d => dampedFactor h d ^ 2) (gaussianReal 0 h) ∧
      (∫ d, dampedFactor h d ∂gaussianReal 0 h) = Real.exp (-(h : ℝ)) ∧
      (∫ d, dampedFactor h d ^ 2 ∂gaussianReal 0 h) = Real.exp (-(h : ℝ)) := by
  obtain ⟨hi, hi₂, hm, hm₂⟩ := geometricFactor_moments 1 h
  simp only [dampedFactor, mul_pow]
  refine ⟨hi.const_mul _, hi₂.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, hm, mul_one]
  · rw [integral_const_mul, hm₂, one_pow, one_mul, sq, mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]

/-- Expanding against the undamped defect accounts for the dependence
between the multiplier and the Euler increment. -/
theorem dampedDefect_exact (h : ℝ≥0) :
    Integrable (dampedDefect h) (gaussianReal 0 h) ∧
      Integrable (fun d => dampedDefect h d ^ 2) (gaussianReal 0 h) ∧
      (∫ d, dampedDefect h d ∂gaussianReal 0 h) = Real.exp (-(h : ℝ)) - (1 - h) ∧
      (∫ d, dampedDefect h d ^ 2 ∂gaussianReal 0 h) =
        (h : ℝ) ^ 2 - (Real.exp (-(h : ℝ)) - (1 - h)) := by
  obtain ⟨hi, hi₂, hm, hm₂⟩ := dampedFactor_moments h
  obtain ⟨_, hg, _, hg₂⟩ := geometricFactor_moments 1 h
  obtain ⟨_, hr, _, hr₂⟩ := geometricDefect_moments 1 h
  have hz := Stepped.gaussian_twoMoment h
  let a := Real.exp (-(h : ℝ))
  have he : (fun d => dampedDefect h d ^ 2) = fun d =>
      (dampedFactor h d ^ 2 + (2 * h) * dampedFactor h d) +
        a * (geometricDefect 1 h d ^ 2 - geometricFactor 1 h d ^ 2) +
        (((1 - h) ^ 2 - a) + (2 * (1 - h - a)) * d + (1 - a) * d ^ 2) := by
    funext d
    unfold dampedDefect dampedFactor geometricDefect a
    ring
  have hlin : Integrable (fun d : ℝ => 1 - (h : ℝ) + d) (gaussianReal 0 h) :=
    (integrable_const _).add hz.integrable_id
  have h₁ := hi₂.fun_add (hi.const_mul (2 * (h : ℝ)))
  have h₂ := (hr.sub' hg).const_mul a
  have h₃ := (integrable_const ((1 - (h : ℝ)) ^ 2 - a)).fun_add
    (hz.integrable_id.const_mul (2 * (1 - h - a)))
  have h₄ := hz.integrable_sq.const_mul (1 - a)
  refine ⟨hi.sub hlin, ?_, ?_, ?_⟩
  · rw [he]
    exact (h₁.fun_add h₂).fun_add (h₃.fun_add h₄)
  · unfold dampedDefect
    rw [integral_sub hi hlin, hm, integral_add (integrable_const _) hz.integrable_id, hz.mean]
    simp
  · rw [he, integral_add (h₁.fun_add h₂) (h₃.fun_add h₄), integral_add h₁ h₂, integral_add h₃ h₄,
      integral_add hi₂ (hi.const_mul _), integral_add (integrable_const _)
        (hz.integrable_id.const_mul _), integral_const_mul _ (fun d : ℝ => d), hz.mean]
    simp only [integral_const_mul, integral_sub hr hg, integral_const, probReal_univ, one_smul,
      hm, hm₂, hg₂, hr₂, hz.second, a]
    ring

/-- A step of length at most T has squared bias at most T h³ and second
moment at most h², including the degenerate step at zero. -/
theorem dampedDefect_moments {h T : ℝ≥0} (hle : h ≤ T) :
    Integrable (dampedDefect h) (gaussianReal 0 h) ∧
      Integrable (fun d => dampedDefect h d ^ 2) (gaussianReal 0 h) ∧
      (∫ d, dampedDefect h d ∂gaussianReal 0 h) ^ 2 ≤ (T : ℝ) * (h : ℝ) ^ 3 ∧
      (∫ d, dampedDefect h d ^ 2 ∂gaussianReal 0 h) ≤ (h : ℝ) ^ 2 := by
  obtain ⟨hi, hi₂, hm, hm₂⟩ := dampedDefect_exact h
  have hl := sub_nonneg.mpr (Real.one_sub_le_exp_neg (h : ℝ))
  have hu := integral_nonneg (μ := gaussianReal 0 h) (fun d => sq_nonneg (dampedDefect h d))
  rw [hm₂] at hu
  refine ⟨hi, hi₂, ?_, ?_⟩
  · rw [hm]
    refine (pow_le_pow_left₀ hl (sub_nonneg.mp hu) 2).trans ?_
    rw [show ((h : ℝ) ^ 2) ^ 2 = (h : ℝ) * (h : ℝ) ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle) (by positivity)
  · rw [hm₂]
    exact sub_le_self _ hl

end GimleLean.Probability
