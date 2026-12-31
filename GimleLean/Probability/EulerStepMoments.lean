/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.GaussianMoments

/-!
# A local error calculation for Euler steps

With current error e, drift difference a, diffusion difference b and a shared
centred shock d of variance h, the next error is e + ah + bd + R(d).
The local defect R may be correlated with d. Its squared mean and second
moment may grow with the state. All bounds below concern one fixed state.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace GimleLean.Probability.Stepped

/-- Turn ordinary Lipschitz bounds on drift and diffusion into the coefficient
inequality for one step. A dissipative drift can give a smaller constant by
checking the inequality directly. -/
theorem euler_coefficients_of_lipschitz {e a b A B h T : ℝ} (hh : 0 ≤ h) (ht : h ≤ T)
    (ha : |a| ≤ A * |e|) (hb : |b| ≤ B * |e|) :
    2 * e * a + 3 * h * a ^ 2 + 3 * b ^ 2 ≤
      (2 * A + 3 * T * A ^ 2 + 3 * B ^ 2) * e ^ 2 := by
  have ha₂ : a ^ 2 ≤ A ^ 2 * e ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hb₂ : b ^ 2 ≤ B ^ 2 * e ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hea : e * a ≤ A * e ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ha (abs_nonneg e)).trans_eq ?_
    rw [← mul_assoc, mul_comm _ A, mul_assoc, ← sq, sq_abs]
  linarith [mul_le_mul_of_nonneg_left ha₂ hh,
    mul_le_mul_of_nonneg_right ht (show 0 ≤ A ^ 2 * e ^ 2 by positivity)]

private theorem bias_cross {m u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : m ^ 2 ≤ u * v) (e : ℝ) : 2 * e * m ≤ u * e ^ 2 + v := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith [sq_nonneg (u * e ^ 2 - v), mul_le_mul_of_nonneg_right hm (sq_nonneg e)]

/-- A coefficient test and two defect moments imply the one-step mean-square
bound. Use λ = D = 0 for a centred defect and λ = 1 for a squared bias
bounded by D h³ w. The input can contain an entire Brownian segment.
The defect may depend on more than the scalar shock read from it. -/
theorem TwoMomentLaw.euler_error_moment {Ω : Type*} [MeasurableSpace Ω] {law : Measure Ω}
    [IsProbabilityMeasure law] {shock : Ω → ℝ} {ν : Measure ℝ} {h : ℝ}
    (hlaw : TwoMomentLaw ν h) (hd : HasLaw shock ν law) {e a b w L C D lam : ℝ} (hw : 0 ≤ w)
    (hlam : 0 ≤ lam) (hD : 0 ≤ D)
    (hcoeff : 2 * e * a + 3 * h * a ^ 2 + 3 * b ^ 2 ≤ L * e ^ 2)
    {R : Ω → ℝ} (hi : Integrable R law) (hi₂ : Integrable (fun d => R d ^ 2) law)
    (hbias : (∫ d, R d ∂law) ^ 2 ≤ lam * h * (D * h ^ 2 * w))
    (hvar : (∫ d, R d ^ 2 ∂law) ≤ C * h ^ 2 * w) :
    Integrable (fun d => (e + a * h + b * shock d + R d) ^ 2) law ∧
      (∫ d, (e + a * h + b * shock d + R d) ^ 2 ∂law) ≤
        (1 + (L + lam) * h) * e ^ 2 + (3 * C + D) * h ^ 2 * w := by
  have hid : Integrable shock law := hd.integrable hlaw.integrable_id
  have hid₂ : Integrable (fun d => shock d ^ 2) law := hd.integrable_comp hlaw.integrable_sq
  have hm : (∫ d, shock d ∂law) = 0 :=
    (hd.integral_comp hlaw.integrable_id.aestronglyMeasurable).trans hlaw.mean
  have hs : (∫ d, shock d ^ 2 ∂law) = h :=
    (hd.integral_comp hlaw.integrable_sq.aestronglyMeasurable).trans hlaw.second
  have hh := hlaw.nonneg
  let c := e ^ 2 + 2 * e * a * h + 3 * (a * h) ^ 2
  let M := fun d : Ω => c + (2 * e * b * shock d + 3 * b ^ 2 * shock d ^ 2) +
    (2 * e * R d + 3 * R d ^ 2)
  have hc : Integrable (fun _ : Ω => c) law := integrable_const _
  have h₁ := hid.const_mul (2 * e * b)
  have h₂ := hid₂.const_mul (3 * b ^ 2)
  have h₃ := hi.const_mul (2 * e)
  have h₄ := hi₂.const_mul 3
  have h₁₂ : Integrable (fun d => 2 * e * b * shock d + 3 * b ^ 2 * shock d ^ 2) law := h₁.add h₂
  have h₃₄ : Integrable (fun d => 2 * e * R d + 3 * R d ^ 2) law := h₃.add h₄
  have hleft : Integrable (fun d => c + (2 * e * b * shock d + 3 * b ^ 2 * shock d ^ 2)) law :=
    hc.add h₁₂
  have hM : Integrable M law := hleft.add h₃₄
  have hle (d : Ω) : (e + a * h + b * shock d + R d) ^ 2 ≤ M d := by
    unfold M c
    linarith [sq_nonneg (a * h - b * shock d), sq_nonneg (a * h - R d),
      sq_nonneg (b * shock d - R d)]
  have hint : Integrable (fun d => (e + a * h + b * shock d + R d) ^ 2) law := by
    refine hM.mono' ?_ (ae_of_all _ fun d => ?_)
    · have hmeas := hi.aestronglyMeasurable
      have hdmeas := hid.aestronglyMeasurable
      fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle d
  refine ⟨hint, (integral_mono hint hM hle).trans ?_⟩
  unfold M
  rw [integral_add hleft h₃₄, integral_add hc h₁₂,
    integral_add h₁ h₂, integral_add h₃ h₄, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hm, hs]
  unfold c
  linarith [bias_cross (by positivity) (by positivity) hbias e,
    mul_le_mul_of_nonneg_left hcoeff hh]

end GimleLean.Probability.Stepped
