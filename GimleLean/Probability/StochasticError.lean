/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.SteppedTransfer

/-!
# Maximal stochastic error on a coupled grid

The state may contain the reference and numerical states and any auxiliary
coordinates. A one-step estimate on the mean square of their discrepancy
is required only while the error is below the tolerance. Stopping at the
first failure converts it into an estimate over the *entire* prefix. The
geometric factor allows state-dependent amplification.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace GimleLean.Probability
namespace Stepped

variable {S D : Type*} [MeasurableSpace S] [MeasurableSpace D] {law : Measure D}
    [IsProbabilityMeasure law] {f : S → D → S} {err : S → ℝ} {ρ β δ : ℝ}

/-- If the mean square after a step is at most `ρ * err² + β` before exit,
the probability that any mark reaches tolerance δ is bounded by the geometric
accumulation of those costs divided by δ². Here ρ ≥ 1 so that the estimate
also holds on a frozen state. -/
theorem error_breach_of_sq_drift (hf : Measurable (fun p : S × D => f p.1 p.2))
    (he : Measurable err) (hρ : 1 ≤ ρ) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hstep : ∀ x, |err x| < δ →
      Integrable (fun d => err (f x d) ^ 2) law ∧
        (∫ d, err (f x d) ^ 2 ∂law) ≤ ρ * err x ^ 2 + β)
    (x₀ : S) (n : ℕ) :
    BreachWithin f x₀ law n (fun x => |err x| < δ)
      ((ρ ^ n * err x₀ ^ 2 + β * ∑ k ∈ range n, ρ ^ k) / δ ^ 2) := by
  let V := fun x => ENNReal.ofReal (err x ^ 2)
  let c := ENNReal.ofReal (δ ^ 2)
  have hc : 0 < δ ^ 2 := by positivity
  have hρ₀ : 0 ≤ ρ := zero_le_one.trans hρ
  have hV : Measurable V := ENNReal.measurable_ofReal.comp (he.pow_const 2)
  have hd (x : S) : ∫⁻ d, V (stopped f V c x d) ∂law ≤
      ENNReal.ofReal ρ * V x + ENNReal.ofReal β := by
    by_cases h : c ≤ V x
    · simp only [stopped_of_le h, lintegral_const, measure_univ, mul_one]
      exact (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hρ)).trans le_self_add
    · have hx := (ENNReal.ofReal_lt_ofReal_iff hc).mp (lt_of_not_ge h)
      rw [sq_lt_sq, abs_of_pos hδ] at hx
      obtain ⟨hi, hbound⟩ := hstep x hx
      simp only [stopped_of_not_le h]
      unfold V
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul hρ₀, ← ENNReal.ofReal_add (by positivity) hβ]
      exact ENNReal.ofReal_le_ofReal hbound
  have hrun := lintegral_run_le_geom law (measurable_stopped hf hV c) hV hd x₀ n
  refine ⟨inferInstance, by positivity, ?_⟩
  have hsub : {d | ∃ k ≤ n, ¬ |err (run f x₀ d k)| < δ} ⊆ breachSet f V c x₀ n := by
    rintro d ⟨k, hk, h⟩
    exact ⟨k, hk, ENNReal.ofReal_le_ofReal (sq_le_sq.mpr
      (by rw [abs_of_pos hδ]; exact le_of_not_gt h))⟩
  refine (measure_mono hsub).trans ?_
  rw [breachSet_eq]
  refine (meas_ge_le_lintegral_div
    (hV.comp (measurable_run (measurable_stopped hf hV c) x₀ n)).aemeasurable
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).trans
    ((ENNReal.div_le_div_right hrun c).trans ?_)
  unfold V c
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (pow_nonneg hρ₀ n), ENNReal.ofReal_mul hβ,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_pow hρ₀]
  simp only [ENNReal.ofReal_pow hρ₀, le_refl]

/-- Sufficient local conditions for the square drift estimate. Both the
predictable part and the centred innovation can depend on the full coupled
state. Their combined square and variance budget allows the innovation
variance itself to grow with the current squared error. -/
theorem error_breach_of_centered (hf : Measurable (fun p : S × D => f p.1 p.2))
    (he : Measurable err) (hρ : 1 ≤ ρ) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (base : S → ℝ) (noise : S → D → ℝ)
    (hstep : ∀ x, |err x| < δ →
      (∀ d, err (f x d) = base x + noise x d) ∧
        Integrable (noise x) law ∧ Integrable (fun d => noise x d ^ 2) law ∧
        (∫ d, noise x d ∂law) = 0 ∧
        base x ^ 2 + (∫ d, noise x d ^ 2 ∂law) ≤ ρ * err x ^ 2 + β)
    (x₀ : S) (n : ℕ) :
    BreachWithin f x₀ law n (fun x => |err x| < δ)
      ((ρ ^ n * err x₀ ^ 2 + β * ∑ k ∈ range n, ρ ^ k) / δ ^ 2) := by
  refine error_breach_of_sq_drift hf he hρ hβ hδ ?_ x₀ n
  intro x hx
  obtain ⟨heq, hi, hi₂, hm, hv⟩ := hstep x hx
  have hexp : (fun d => err (f x d) ^ 2) =
      fun d => (base x ^ 2 + 2 * base x * noise x d) + noise x d ^ 2 := by
    funext d
    rw [heq]
    ring
  have h₀ : Integrable (fun _ : D => base x ^ 2) law := integrable_const _
  have h₁ := hi.const_mul (2 * base x)
  have hsum : Integrable (fun d => base x ^ 2 + 2 * base x * noise x d) law := h₀.add h₁
  rw [hexp]
  refine ⟨hsum.add hi₂, ?_⟩
  rw [integral_add hsum hi₂, integral_add h₀ h₁, integral_const, integral_const_mul, hm]
  simpa only [probReal_univ, one_smul, mul_zero, add_zero] using hv

/-- With zero initial error, amplification `1 + Lh` and variance cost `Ch²`
at step size `h = T/n`, the geometric certificate is bounded by a constant
divided by n. The multiplier can be greater than one at every step. -/
theorem sq_drift_cost_le {L C T : ℝ} {n : ℕ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hn : 0 < n) :
    let h := T / n
    ((1 + L * h) ^ n * (0 : ℝ) ^ 2 + C * h ^ 2 *
      ∑ k ∈ range n, (1 + L * h) ^ k) / δ ^ 2 ≤ C * T ^ 2 * Real.exp (L * T) / δ ^ 2 / n := by
  intro h
  have hh : 0 ≤ h := div_nonneg hT (by positivity)
  have hρ : 1 ≤ 1 + L * h := le_add_of_nonneg_right (by positivity)
  have hpow : (1 + L * h) ^ n ≤ Real.exp (L * T) := by
    calc
      _ ≤ Real.exp (L * h) ^ n := pow_le_pow_left₀ (by positivity)
        (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ = Real.exp (L * T) := by
        rw [← Real.exp_nat_mul]
        congr 1
        unfold h
        field_simp
  have hsum : ∑ k ∈ range n, (1 + L * h) ^ k ≤ n * Real.exp (L * T) := by
    calc
      _ ≤ ∑ _k ∈ range n, Real.exp (L * T) := by
        exact Finset.sum_le_sum fun k hk =>
          (pow_le_pow_right₀ hρ (mem_range.mp hk).le).trans hpow
      _ = _ := by simp
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ C * h ^ 2)) (sq_nonneg δ)).trans_eq ?_
  unfold h
  field_simp

end Stepped

/-- A vanishing maximal error probability can be added to a finite certificate on
arbitrarily fine grids. The two budgets are always evaluated at the same n. -/
theorem frequently_add_error_le {a e : ℕ → ℝ≥0∞} {q : ℝ} {cost : ℕ → ℝ}
    (hq : 0 ≤ q) (ha : ∃ᶠ n in atTop, a n ≤ ENNReal.ofReal q)
    (he : ∀ n : ℕ, 0 < n → e n ≤ ENNReal.ofReal (cost n))
    (hcost : Tendsto cost atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, a n + e n ≤ ENNReal.ofReal (q + ε) := by
  refine (ha.and_eventually ((eventually_gt_atTop (0 : ℕ)).and
    (hcost.eventually_lt_const hε))).mono ?_
  rintro n ⟨hn, hn₀, hsmall⟩
  rw [ENNReal.ofReal_add hq hε.le]
  exact add_le_add hn ((he n hn₀).trans (ENNReal.ofReal_le_ofReal hsmall.le))

/-- For an absolute barrier, it suffices to certify convergence of the maximum
grid error in probability for each fixed tolerance, and a breach bound for
the numerical process on arbitrarily fine grids. The cost can depend on δ. -/
theorem grid_transfer_of_stochastic_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b : ℝ} {q : ℝ → ℝ}
    (hb : 0 < b) (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hq : ContinuousAt q b)
    (hq₀ : ∀ r : ℝ, 0 < r → r < b → 0 ≤ q r) (A : ℕ → Ω → ℕ → ℝ)
    (hcert : ∀ r : ℝ, 0 < r → r < b → ∃ᶠ n : ℕ in atTop,
      P {ω | ∃ k ≤ n, r ≤ |A n ω k|} ≤ ENNReal.ofReal (q r))
    (herror : ∀ δ : ℝ, 0 < δ → ∃ cost : ℕ → ℝ, Tendsto cost atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < n → P {ω | ∃ k ≤ n, δ ≤ |Y (k • (T / n)) ω - A n ω k|} ≤
        ENNReal.ofReal (cost n)) :
    P {ω | ∃ t ≤ T, b ≤ |Y t ω|} ≤ ENNReal.ofReal (q b) := by
  refine grid_transfer_of_approximation (Y := fun t ω => |Y t ω|) (T := T) hb
    (hc.mono fun _ h => h.abs) hq (fun n ω k => |A n ω k|)
    (fun r n => {ω | ∃ k ≤ n, (b - r) / 2 ≤ |Y (k • (T / n)) ω - A n ω k|}) ?_ ?_
  · intro r _ _
    apply ae_of_all
    intro ω
    apply Eventually.of_forall
    intro n hout _ k hk
    have hlt : |Y (k • (T / n)) ω - A n ω k| < (b - r) / 2 :=
      lt_of_not_ge fun h => hout ⟨k, hk, h⟩
    exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hlt.le)
  · intro r hr hrb ε hε
    obtain ⟨cost, hcost, he⟩ := herror _ (half_pos (sub_pos.mpr hrb))
    exact frequently_add_error_le (hq₀ r hr hrb) (hcert r hr hrb) he hcost hε

end GimleLean.Probability
