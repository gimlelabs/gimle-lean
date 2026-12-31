/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.StochasticError

/-!
# Maximal error with a state-dependent defect bound

When the one-step defect is controlled by C h² W, add C h W to the squared
error. The potential then admits a multiplicative drift estimate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace GimleLean.Probability.Stepped

private theorem factor_le {L h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) :
    Real.exp (L * h) + h ≤ Real.exp ((L + 1) * h) := by
  rw [add_mul, one_mul, Real.exp_add]
  have h₁ : 1 ≤ Real.exp (L * h) := Real.one_le_exp (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hh
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) (Real.exp_pos (L * h)).le]

/-- A nonnegative weight W may grow by a factor exp(Lh) in expectation.
An additive local cost C h² W then contributes only order h to the maximal
error probability on a fixed horizon from zero initial error. -/
theorem weighted_error_breach {S D : Type*} [MeasurableSpace S] [MeasurableSpace D]
    {law : Measure D} [IsProbabilityMeasure law] {f : S → D → S} {e W : S → ℝ}
    {L C h δ : ℝ} {x₀ : S} (hf : Measurable (fun p : S × D => f p.1 p.2))
    (he : Measurable e) (hw : Measurable W) (hw₀ : ∀ x, 0 ≤ W x) (h₀ : e x₀ = 0)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hh : 0 ≤ h) (hδ : 0 < δ)
    (hstep : ∀ x, |e x| < δ →
      (Integrable (fun d => e (f x d) ^ 2) law ∧
        (∫ d, e (f x d) ^ 2 ∂law) ≤ (1 + L * h) * e x ^ 2 + C * h ^ 2 * W x) ∧
      (Integrable (fun d => W (f x d)) law ∧
        (∫ d, W (f x d) ∂law) ≤ Real.exp (L * h) * W x)) (n : ℕ) :
    BreachWithin f x₀ law n (fun x => |e x| < δ)
      (Real.exp ((L + 1) * ((n : ℝ) * h)) * (C * h * W x₀) / δ ^ 2) := by
  let V := fun x => Real.sqrt (e x ^ 2 + C * h * W x)
  have hv (x : S) : V x ^ 2 = e x ^ 2 + C * h * W x :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hw₀ x)))
  have heV (x : S) : |e x| ≤ |V x| := by
    rw [← sq_le_sq, hv]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hw₀ x))
  have hρ := Real.one_le_exp (show 0 ≤ (L + 1) * h by positivity)
  have hV : Measurable V := by unfold V; fun_prop
  have hd (x : S) (hx : |V x| < δ) :
      Integrable (fun d => V (f x d) ^ 2) law ∧
        (∫ d, V (f x d) ^ 2 ∂law) ≤ Real.exp ((L + 1) * h) * V x ^ 2 + 0 := by
    obtain ⟨⟨hi, hsq⟩, hwi, hwt⟩ := hstep x ((heV x).trans_lt hx)
    simp only [hv, add_zero]
    refine ⟨hi.add (hwi.const_mul _), ?_⟩
    rw [integral_add hi (hwi.const_mul _), integral_const_mul]
    refine (add_le_add hsq (mul_le_mul_of_nonneg_left hwt (by positivity : 0 ≤ C * h))).trans ?_
    have h₁ : 1 + L * h ≤ Real.exp ((L + 1) * h) :=
      (by rw [add_comm]; exact Real.add_one_le_exp _ : 1 + L * h ≤ Real.exp (L * h)).trans
        ((le_add_of_nonneg_right hh).trans (factor_le hL hh))
    have hx₀ := hw₀ x
    linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (e x)),
      mul_le_mul_of_nonneg_right (factor_le hL hh) (by positivity : 0 ≤ C * h * W x)]
  have hb := error_breach_of_sq_drift hf hV hρ le_rfl hδ hd x₀ n
  rw [hv, h₀] at hb
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add, zero_mul, add_zero] at hb
  rw [show (L + 1) * ((n : ℝ) * h) = n * ((L + 1) * h) by ring, Real.exp_nat_mul]
  refine ⟨hb.1, hb.2.1, (measure_mono ?_).trans hb.2.2⟩
  rintro d ⟨k, hk, hhit⟩
  exact ⟨k, hk, fun hlt => hhit ((heV _).trans_lt hlt)⟩

end GimleLean.Probability.Stepped
