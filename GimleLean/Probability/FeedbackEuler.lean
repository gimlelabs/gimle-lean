/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianIncrements
public import GimleLean.Probability.FeedbackBarrier
public import GimleLean.Probability.WeightedSquareError

/-!
# Euler approximation with a shared Brownian increment

Start from (0,0) and update (x,y) to (x+d, y+2xd). The first coordinate
samples the Brownian path exactly. The second approximates B²−t. Its signed
error at each mark is the cumulative sum of d²−h, so the maximal error
certificate applies to all marks simultaneously.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace GimleLean.Probability

open Stepped

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- The second coordinate of the left-point Euler scheme at the given mark. -/
noncomputable def feedbackEuler (B : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (ω : Ω) (k : ℕ) : ℝ :=
  (run (fun p : ℝ × ℝ => fun z : ℝ => (p.1 + z, p.2 + 2 * p.1 * z)) (0, 0)
    (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k).2

/-- The compensated square and the numerical output differ by the centred
realized quadratic variation. This is a pathwise identity for every mark. -/
theorem feedback_error_eq (h : ℝ≥0) {ω : Ω} (h₀ : B 0 ω = 0) (k : ℕ) :
    B (k • h) ω ^ 2 - ((k • h : ℝ≥0) : ℝ) - feedbackEuler B h ω k =
      run (fun e d : ℝ => e + (d ^ 2 - (h : ℝ))) 0
        (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k := by
  let f := fun p : ℝ × ℝ => fun z : ℝ => (p.1 + z, p.2 + 2 * p.1 * z)
  let d := fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω
  have hx (j : ℕ) : (run f (0, 0) d j).1 = B (j • h) ω := by
    induction j with
    | zero => simp [h₀]
    | succ j ih =>
      rw [run_succ]
      change (run f (0, 0) d j).1 + d j = _
      rw [ih]
      exact add_sub_cancel _ _
  unfold feedbackEuler
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    rw [run_succ, run_succ, ← ih]
    change B ((k + 1) • h) ω ^ 2 - _ -
      ((run f (0, 0) d k).2 + 2 * (run f (0, 0) d k).1 * d k) =
        B (k • h) ω ^ 2 - _ - (run f (0, 0) d k).2 + (d k ^ 2 - (h : ℝ))
    rw [hx, show d k = B ((k + 1) • h) ω - B (k • h) ω from rfl, succ_nsmul,
      NNReal.coe_add]
    ring

/-- The state-dependent Euler output has a two-sided prefix bound on every
uniform grid with positive step count. -/
theorem feedback_grid_breach (T : ℝ≥0) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    BreachWithin (fun p : ℝ × ℝ => fun z : ℝ => (p.1 + z, p.2 + 2 * p.1 * z))
      (0, 0) (gaussianReal 0 (T / n)) n (fun p => |p.2| < r)
      (2 * (T : ℝ) ^ 2 / r ^ 2) := by
  have hb := feedback_breach (gaussian_twoMoment (T / n)) hr n
  have heq : (n : ℝ) * ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) = T := by
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ (by positivity)]
  rwa [heq] at hb

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- At fixed tolerance δ the probability of *any* error of size at least δ
on the grid with n steps is bounded by 2T²/(nδ²). -/
theorem feedback_grid_error (hB : IsBrownianReal B P) (T : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    let h := T / (n : ℝ≥0)
    P {ω | ∃ k ≤ n, δ ≤ |B (k • h) ω ^ 2 - ((k • h : ℝ≥0) : ℝ) -
      feedbackEuler B h ω k|} ≤ ENNReal.ofReal (2 * (T : ℝ) ^ 2 / δ ^ 2 / n) := by
  intro h
  have hbound := weighted_square_error (h := h) (M := 1) (x₀ := 0)
    (f := fun e d : ℝ => e + (d ^ 2 - (h : ℝ))) (err := id) (by fun_prop)
    measurable_id rfl hδ (fun _ => 1) (fun _ _ => ⟨by simp, by simp⟩) n
  have heq : 2 * (1 : ℝ) ^ 2 * (h : ℝ) ^ 2 * n / δ ^ 2 =
      2 * (T : ℝ) ^ 2 / δ ^ 2 / n := by
    unfold h
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  rw [heq] at hbound
  apply hbound.measure_le (brownian_increment_law hB h)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h₀
  rintro ⟨k, hk, hhit⟩
  rw [feedback_error_eq h h₀ k] at hhit
  exact ⟨k, hk, not_lt.mpr hhit⟩

variable {b : ℝ}

/-- The compensated square has a null-measurable hitting event. -/
theorem square_hit_nullMeasurable (hB : IsBrownianReal B P) (T : ℝ≥0) (b : ℝ) :
    NullMeasurableSet {ω | ∃ t ≤ T, b ≤ |B t ω ^ 2 - (t : ℝ)|} P := by
  refine nullMeasurableSet_hit (Y := fun t ω => |B t ω ^ 2 - (t : ℝ)|)
    (hB.cont.mono fun _ h => ((h.pow 2).sub NNReal.continuous_coe).abs) ?_
  intro t
  exact continuous_abs.measurable.comp_aemeasurable
    (((hB.toIsPreBrownianReal.aemeasurable t).pow_const 2).sub aemeasurable_const)

/-- Bound the continuous compensated Brownian square using the coupled Euler
scheme, its finite prefix certificate and its maximal error probability. -/
theorem feedback_safety (hB : IsBrownianReal B P) (T : ℝ≥0) (hb : 0 < b) :
    P {ω | ∃ t ≤ T, b ≤ |B t ω ^ 2 - (t : ℝ)|} ≤
      ENNReal.ofReal (2 * (T : ℝ) ^ 2 / b ^ 2) := by
  refine grid_transfer_of_stochastic_error (Y := fun t ω => B t ω ^ 2 - (t : ℝ))
    (q := fun r => 2 * (T : ℝ) ^ 2 / r ^ 2) (T := T) hb
    (hB.cont.mono fun _ h => (h.pow 2).sub NNReal.continuous_coe)
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hb.ne'))
    (fun _ _ _ => by positivity) (fun n => feedbackEuler B (T / n)) ?_ ?_
  · intro r hr _
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply (feedback_grid_breach T hr hn).measure_le (brownian_increment_law hB (T / n))
    exact ae_of_all _ fun _ ⟨k, hk, hhit⟩ => ⟨k, hk, not_lt.mpr hhit⟩
  · intro δ hδ
    exact ⟨_, tendsto_const_div_atTop_nhds_zero_nat (2 * (T : ℝ) ^ 2 / δ ^ 2),
      feedback_grid_error hB T hδ⟩

end GimleLean.Probability
