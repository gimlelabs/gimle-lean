/- Copyright (c) 2026 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.Probability.Stepped

/-! A finite-horizon barrier for scalar recursions with centred independent shocks.

The bound concerns every mark of the recursion, including the initial state.
Applying a bound between marks requires a separate path argument.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory

/-- Moving no further from zero leaves at most the shock variance as positive drift
of the squared state. -/
private theorem contraction_drift {x y v : ℝ} {law : Measure ℝ}
    (hlaw : Stepped.TwoMomentLaw law v) (hy : |y| ≤ |x|) :
    ∫⁻ d, ENNReal.ofReal ((y + d) ^ 2) ∂law ≤
      ENNReal.ofReal (x ^ 2) + ENNReal.ofReal v := by
  have := hlaw.prob
  have hexp : (fun d : ℝ => (y + d) ^ 2) =
      fun d => (y ^ 2 + 2 * y * d) + d ^ 2 := by
    funext d
    ring
  have h₀ : Integrable (fun _ : ℝ => y ^ 2) law := integrable_const _
  have h₁ := hlaw.integrable_id.const_mul (2 * y)
  have hsum : Integrable (fun d => y ^ 2 + 2 * y * d) law := h₀.add h₁
  have hint : Integrable (fun d => (y + d) ^ 2) law := by
    rw [hexp]
    exact hsum.add hlaw.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
    hexp, integral_add hsum hlaw.integrable_sq, integral_add h₀ h₁,
    integral_const, integral_const_mul, hlaw.mean, hlaw.second]
  simp only [probReal_univ, one_smul, mul_zero, add_zero]
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_le_ofReal (sq_le_sq.mpr hy)) le_rfl)

/-- A measurable scalar update followed by a centred shock has a finite
breach bound if it does not increase distance from zero *inside* the barrier.
The update can grow arbitrarily fast outside the safe interval. -/
theorem nonexpanding_breach {g : ℝ → ℝ} {v r : ℝ} {law : Measure ℝ}
    (hlaw : Stepped.TwoMomentLaw law v) (hg : Measurable g)
    (hlocal : ∀ x, |x| < r → |g x| ≤ |x|) (hr : 0 < r) (n : ℕ) (x₀ : ℝ) :
    Stepped.BreachWithin (fun x d => g x + d) x₀ law n (fun x => |x| < r)
      ((x₀ ^ 2 + n * v) / r ^ 2) := by
  have := hlaw.prob
  have hv := hlaw.nonneg
  have hr₂ : 0 < r ^ 2 := by positivity
  refine Stepped.breachWithin_of_drift (V := fun x : ℝ => ENNReal.ofReal (x ^ 2))
    (c := ENNReal.ofReal (r ^ 2)) (β := ENNReal.ofReal v) law (by fun_prop)
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
    (ENNReal.ofReal_pos.mpr hr₂).ne' ENNReal.ofReal_ne_top
    (fun x hx => contraction_drift hlaw (hlocal x ?_)) (fun x hx => ?_) (by positivity) ?_
  · have h := (ENNReal.ofReal_lt_ofReal_iff hr₂).mp hx
    rwa [sq_lt_sq, abs_of_pos hr] at h
  · apply ENNReal.ofReal_le_ofReal
    rw [sq_le_sq, abs_of_pos hr]
    exact le_of_not_gt hx
  · rw [ENNReal.ofReal_div_of_pos hr₂, ENNReal.ofReal_add (sq_nonneg x₀) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- For the scalar recursion with multiplier of absolute value at most one, bound
the probability of reaching or exceeding radius `r` by mark `n`. -/
theorem contraction_breach {a v r : ℝ} {law : Measure ℝ}
    (hlaw : Stepped.TwoMomentLaw law v) (ha : |a| ≤ 1) (hr : 0 < r) (n : ℕ) (x₀ : ℝ) :
    Stepped.BreachWithin (fun x d => a * x + d) x₀ law n (fun x => |x| < r)
      ((x₀ ^ 2 + n * v) / r ^ 2) := by
  apply nonexpanding_breach (g := fun x => a * x) hlaw (by fun_prop) _ hr
  intro x _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg x) ha

end GimleLean.Probability
