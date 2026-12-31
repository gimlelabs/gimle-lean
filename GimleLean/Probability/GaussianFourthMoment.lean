/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic

/-! The fourth moment of a centred real Gaussian, including zero variance. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GimleLean.Probability.Stepped

/-- Differentiate the centred Gaussian moment-generating function at zero.
The variance parameter may vanish. -/
theorem gaussian_fourth_moment (h : ℝ≥0) :
    (∫ x, x ^ 4 ∂gaussianReal 0 h) = 3 * (h : ℝ) ^ 2 := by
  let v : ℝ := h
  let M := fun t : ℝ => Real.exp (v * t ^ 2 / 2)
  have hM (t : ℝ) : HasDerivAt M (v * t * M t) t := by
    have d := ((((hasDerivAt_id' t).pow 2).const_mul v).div_const 2).exp
    convert d using 1
    simp only [M, Pi.pow_apply]
    ring
  have d₁ : deriv M = fun t => v * t * M t := funext fun t => (hM t).deriv
  have d₂ : deriv (fun t => v * t * M t) = fun t => (v + v ^ 2 * t ^ 2) * M t := by
    funext t
    refine Eq.trans (((hasDerivAt_id' t).const_mul v).mul (hM t)).deriv ?_
    ring
  have d₃ : deriv (fun t => (v + v ^ 2 * t ^ 2) * M t) =
      fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * M t := by
    funext t
    refine Eq.trans (((((hasDerivAt_id' t).pow 2).const_mul (v ^ 2)).const_add v).mul
      (hM t)).deriv ?_
    simp only [Pi.pow_apply]
    ring
  have d₄ := ((((hasDerivAt_id' (0 : ℝ)).const_mul (3 * v ^ 2)).add
    (((hasDerivAt_id' (0 : ℝ)).pow 3).const_mul (v ^ 3))).mul (hM 0)).deriv
  calc
    _ = iteratedDeriv 4 (mgf (fun x ↦ x) (gaussianReal 0 h)) 0 := by
      rw [iteratedDeriv_mgf_zero] <;> simp
    _ = iteratedDeriv 4 M 0 := by rw [mgf_fun_id_gaussianReal]; simp [M, v]
    _ = _ := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_one, d₁, d₂, d₃]
      refine Eq.trans d₄ ?_
      simp [M, v]

end GimleLean.Probability.Stepped
