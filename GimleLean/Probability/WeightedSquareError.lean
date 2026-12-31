/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.StochasticError

/-!
# Maximal error from weighted squared Gaussian increments

A centred square of a Gaussian increment of variance h has variance 2h².
Its weight may depend on the state before the increment is drawn. Stopping
the error process means that a bound on the weights is required only before
the first breach of tolerance. The state may also store the numerical process.
-/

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

/-- The centred squared Gaussian increment is integrable, has mean zero and
has the indicated second moment. -/
private theorem centered_square_moments (h : ℝ≥0) :
    let Z := fun d : ℝ => d ^ 2 - (h : ℝ)
    Integrable Z (gaussianReal 0 h) ∧ Integrable (fun d => Z d ^ 2) (gaussianReal 0 h) ∧
      (∫ d, Z d ∂gaussianReal 0 h) = 0 ∧
      (∫ d, Z d ^ 2 ∂gaussianReal 0 h) = 2 * (h : ℝ) ^ 2 := by
  have hi := (gaussian_twoMoment h).integrable_sq
  have h₂ := (gaussian_twoMoment h).second
  have h₄ : Integrable (fun d : ℝ => d ^ 4) (gaussianReal 0 h) := by
    have hh := (memLp_id_gaussianReal (μ := 0) (v := h) 4).integrable_norm_pow (by norm_num)
    refine hh.congr (ae_of_all _ fun d => ?_)
    simp only [id_eq, Real.norm_eq_abs]
    norm_num [Even.pow_abs ⟨2, rfl⟩]
  have hi' : Integrable (fun d : ℝ => d ^ 4 - 2 * (h : ℝ) * d ^ 2)
      (gaussianReal 0 h) := h₄.sub (hi.const_mul (2 * (h : ℝ)))
  have he : (fun d : ℝ => (d ^ 2 - (h : ℝ)) ^ 2) =
      fun d => d ^ 4 - 2 * (h : ℝ) * d ^ 2 + (h : ℝ) ^ 2 := by
    funext d
    ring
  dsimp only
  rw [he]
  refine ⟨hi.sub (integrable_const _), hi'.add (integrable_const _), ?_, ?_⟩
  · rw [integral_sub hi (integrable_const _), h₂]
    simp
  · rw [integral_add hi' (integrable_const _), integral_sub h₄ (hi.const_mul _),
      integral_const_mul, gaussian_fourth_moment, h₂]
    simp
    ring

/-- A predictable weighted sum of centred squares has an explicit maximal
error probability. The bound covers all marks and allows any measurable
state update with the indicated error recursion up to the tolerance. -/
theorem weighted_square_error {S : Type*} [MeasurableSpace S] {f : S → ℝ → S}
    {err : S → ℝ} {M δ : ℝ} {h : ℝ≥0} {x₀ : S}
    (hf : Measurable (fun p : S × ℝ => f p.1 p.2)) (he : Measurable err)
    (h₀ : err x₀ = 0) (hδ : 0 < δ) (weight : S → ℝ)
    (hstep : ∀ x, |err x| < δ → |weight x| ≤ M ∧
      ∀ d, err (f x d) = err x + weight x * (d ^ 2 - (h : ℝ))) (n : ℕ) :
    BreachWithin f x₀ (gaussianReal 0 h) n (fun x => |err x| < δ)
      (2 * M ^ 2 * (h : ℝ) ^ 2 * n / δ ^ 2) := by
  obtain ⟨hi, hi₂, hm, hv⟩ := centered_square_moments h
  let noise := fun x (d : ℝ) => weight x * (d ^ 2 - (h : ℝ))
  have hs (x : S) (hx : |err x| < δ) :
      (∀ d, err (f x d) = err x + noise x d) ∧
      Integrable (noise x) (gaussianReal 0 h) ∧
      Integrable (fun d => noise x d ^ 2) (gaussianReal 0 h) ∧
      (∫ d, noise x d ∂gaussianReal 0 h) = 0 ∧
      err x ^ 2 + (∫ d, noise x d ^ 2 ∂gaussianReal 0 h) ≤
        1 * err x ^ 2 + 2 * M ^ 2 * (h : ℝ) ^ 2 := by
    obtain ⟨hw, hupdate⟩ := hstep x hx
    refine ⟨hupdate, hi.const_mul _, ?_, ?_, ?_⟩
    · simp only [noise, mul_pow]
      exact hi₂.const_mul _
    · unfold noise
      rw [integral_const_mul, hm, mul_zero]
    · rw [one_mul]
      apply add_le_add_right
      simp only [noise, mul_pow]
      rw [integral_const_mul, hv, ← mul_assoc, mul_comm _ (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hw.trans (le_abs_self M))) (by norm_num))
        (sq_nonneg _)
  simpa [h₀] using error_breach_of_centered hf he (le_refl 1)
    (by positivity : 0 ≤ 2 * M ^ 2 * (h : ℝ) ^ 2) hδ err noise hs x₀ n

end GimleLean.Probability.Stepped
