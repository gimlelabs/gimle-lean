/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.Stepped

/-!
# A barrier for state-dependent noise

Suppose a nonnegative function U has expected increase at most β per step,
and another nonnegative function V has expected increase at most γU.
Stop both at the first time V reaches a threshold. From zero initial values,
the expected stopped V at mark n is at most `choose n 2 * β * γ`.

For the two-coordinate update `(x,y) ↦ (x + z, y + 2xz)`, take U and V to
be the two squared coordinates. Both coordinates use the same shock.
Only its mean and second moment enter the bound.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GimleLean.Probability

namespace Stepped

/-- Two successive bounds on expected increases give a quadratic bound on
the probability of reaching level `c` by mark `n`. The hypotheses on both
functions are needed only before the first crossing of `V`. -/
theorem meas_breachSet_le_of_two_drifts {S D : Type*} [MeasurableSpace S] [MeasurableSpace D]
    (law : Measure D) [IsProbabilityMeasure law]
    {f : S → D → S} (hf : Measurable (fun p : S × D => f p.1 p.2))
    {U V : S → ℝ≥0∞} (hU : Measurable U) (hV : Measurable V)
    {c β γ : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (hu : ∀ x, V x < c → ∫⁻ d, U (f x d) ∂law ≤ U x + β)
    (hv : ∀ x, V x < c → ∫⁻ d, V (f x d) ∂law ≤ V x + γ * U x)
    {x₀ : S} (hu₀ : U x₀ = 0) (hv₀ : V x₀ = 0) (n : ℕ) :
    pathMeasure law (breachSet f V c x₀ n) ≤ n.choose 2 * β * γ / c := by
  let g := stopped f V c
  have hg : Measurable (fun p : S × D => g p.1 p.2) := measurable_stopped hf hV c
  have hu' (x : S) : ∫⁻ d, U (g x d) ∂law ≤ 1 * U x + β := by
    rw [one_mul]
    by_cases h : c ≤ V x
    · simp [g, stopped_of_le h]
    · simpa only [g, stopped_of_not_le h] using hu x (lt_of_not_ge h)
  have hv' (x : S) : ∫⁻ d, V (g x d) ∂law ≤ V x + γ * U x := by
    by_cases h : c ≤ V x
    · simp [g, stopped_of_le h]
    · simpa only [g, stopped_of_not_le h] using hv x (lt_of_not_ge h)
  have hux (k : ℕ) : ∫⁻ ω, U (run g x₀ ω k) ∂pathMeasure law ≤ k * β := by
    simpa [hu₀, mul_comm] using lintegral_run_le_geom law hg hU hu' x₀ k
  have hvx (k : ℕ) : ∫⁻ ω, V (run g x₀ ω k) ∂pathMeasure law ≤ k.choose 2 * β * γ := by
    induction k with
    | zero => simp [hv₀]
    | succ k ih =>
      rw [lintegral_run_succ law hg x₀ hV k]
      calc
        _ ≤ ∫⁻ ω, V (run g x₀ ω k) + γ * U (run g x₀ ω k) ∂pathMeasure law :=
          lintegral_mono fun _ => hv' _
        _ = (∫⁻ ω, V (run g x₀ ω k) ∂pathMeasure law) +
              γ * ∫⁻ ω, U (run g x₀ ω k) ∂pathMeasure law := by
          have hVk : Measurable (fun ω : ℕ → D => V (run g x₀ ω k)) :=
            hV.comp (measurable_run hg x₀ k)
          have hUk : Measurable (fun ω : ℕ → D => U (run g x₀ ω k)) :=
            hU.comp (measurable_run hg x₀ k)
          rw [lintegral_add_left hVk, lintegral_const_mul _ hUk]
        _ ≤ k.choose 2 * β * γ + γ * (k * β) :=
          add_le_add ih (mul_le_mul_right (hux k) γ)
        _ = k.succ.choose 2 * β * γ := by
          rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.cast_add]
          ring
  rw [breachSet_eq]
  exact (meas_ge_le_lintegral_div (hV.comp (measurable_run hg x₀ n)).aemeasurable hc hc').trans
    (ENNReal.div_le_div_right (hvx n) c)

/-- A centred shock `z` of second moment `v` gives `E[(x + az)²] = x² + a²v`. -/
theorem TwoMomentLaw.lintegral_affine_sq {law : Measure ℝ} {v : ℝ} (h : TwoMomentLaw law v)
    (x a : ℝ) :
    ∫⁻ z, ENNReal.ofReal ((x + a * z) ^ 2) ∂law =
      ENNReal.ofReal (x ^ 2) + ENNReal.ofReal (a ^ 2 * v) := by
  have := h.prob
  have hexp : (fun z : ℝ => (x + a * z) ^ 2) =
      fun z => (x ^ 2 + 2 * x * a * z) + a ^ 2 * z ^ 2 := by
    funext z
    ring
  have h₀ : Integrable (fun _ : ℝ => x ^ 2) law := integrable_const _
  have h₁ := h.integrable_id.const_mul (2 * x * a)
  have h₂ := h.integrable_sq.const_mul (a ^ 2)
  have hsum : Integrable (fun z => x ^ 2 + 2 * x * a * z) law := h₀.add h₁
  have hint : Integrable (fun z => (x + a * z) ^ 2) law := by
    rw [hexp]
    exact hsum.add h₂
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
    hexp, integral_add hsum h₂, integral_add h₀ h₁,
    integral_const, integral_const_mul, integral_const_mul, h.mean, h.second]
  simp only [probReal_univ, one_smul, mul_zero, add_zero]
  exact ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) h.nonneg)

end Stepped

/-- For the update using the old value of the first coordinate in the noise
coefficient, the second coordinate has no increment at the first mark. This
gives the sharper `2n(n-1)v²/r²` bound, including zero risk for n = 0 or 1. -/
theorem feedback_breach_choose {law : Measure ℝ} {v r : ℝ} (hlaw : Stepped.TwoMomentLaw law v)
    (hr : 0 < r) (n : ℕ) :
    Stepped.BreachWithin (fun p : ℝ × ℝ => fun z : ℝ => (p.1 + z, p.2 + 2 * p.1 * z))
      (0, 0) law n (fun p => |p.2| < r) (4 * (n.choose 2 : ℝ) * v ^ 2 / r ^ 2) := by
  have := hlaw.prob
  have hv := hlaw.nonneg
  let f := fun p : ℝ × ℝ => fun z : ℝ => (p.1 + z, p.2 + 2 * p.1 * z)
  let U := fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2)
  let V := fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)
  let c := ENNReal.ofReal (r ^ 2)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr 2)).ne'
  have hu (p : ℝ × ℝ) (_ : V p < c) : ∫⁻ z, U (f p z) ∂law ≤ U p + ENNReal.ofReal v := by
    simpa [f, U] using (hlaw.lintegral_affine_sq p.1 1).le
  have hw (p : ℝ × ℝ) (_ : V p < c) :
      ∫⁻ z, V (f p z) ∂law ≤ V p + ENNReal.ofReal (4 * v) * U p := by
    unfold f V U
    rw [hlaw.lintegral_affine_sq p.2 (2 * p.1),
      show (2 * p.1) ^ 2 * v = 4 * v * p.1 ^ 2 by ring,
      ENNReal.ofReal_mul (p := 4 * v) (q := p.1 ^ 2) (by positivity)]
  have he := Stepped.meas_breachSet_le_of_two_drifts
    (f := f) (x₀ := (0, 0)) (U := U) (V := V) law (by unfold f; fun_prop)
    (by unfold U; fun_prop) (by unfold V; fun_prop) hc ENNReal.ofReal_ne_top hu hw
    (by simp [U]) (by simp [V]) n
  refine ⟨hlaw.prob, by positivity, (measure_mono ?_).trans (he.trans ?_)⟩
  · rintro ω ⟨k, hk, hbad⟩
    refine ⟨k, hk, ENNReal.ofReal_le_ofReal ?_⟩
    rw [sq_le_sq, abs_of_pos hr]
    exact le_of_not_gt hbad
  · rw [ENNReal.ofReal_div_of_pos (pow_pos hr 2),
      show 4 * (n.choose 2 : ℝ) * v ^ 2 = (n.choose 2 : ℝ) * v * (4 * v) by ring,
      ENNReal.ofReal_mul (p := (n.choose 2 : ℝ) * v) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg (n.choose 2)),
      ENNReal.ofReal_natCast]

/-- A bound depending only on the total input variance `nv`, valid for the
entire prefix of the second coordinate. -/
theorem feedback_breach {law : Measure ℝ} {v r : ℝ} (hlaw : Stepped.TwoMomentLaw law v)
    (hr : 0 < r) (n : ℕ) :
    Stepped.BreachWithin (fun p : ℝ × ℝ => fun z : ℝ => (p.1 + z, p.2 + 2 * p.1 * z))
      (0, 0) law n (fun p => |p.2| < r) (2 * ((n : ℝ) * v) ^ 2 / r ^ 2) := by
  have hn : n.choose 2 * 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le _ _))
  have h : (n.choose 2 : ℝ) * 2 ≤ (n : ℝ) * n := by exact_mod_cast hn
  refine (feedback_breach_choose hlaw hr n).mono (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg v)]

end GimleLean.Probability
