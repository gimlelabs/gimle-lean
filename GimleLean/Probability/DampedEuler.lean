/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianIncrements
public import GimleLean.Probability.DampedMoments
public import GimleLean.Probability.EulerMoments
public import GimleLean.Probability.WeightedError

/-!
# Euler approximation with stabilizing drift and multiplicative noise

For dX = −X dt + X dB, a step of length at most one makes the squared
Euler register a supermartingale. A coupling with the exact multiplier
controls both the Euler error and the error of left sums on the reference.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace GimleLean.Probability

open Stepped

/-- Only the first two moments of the input are needed for the prefix bound. -/
theorem damped_breach {law : Measure ℝ} {h : ℝ} (hlaw : TwoMomentLaw law h)
    (hh : h ≤ 1) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    BreachWithin (fun x d => x + -x * h + x * d) 1 law n (fun x => |x| < r)
      (1 / r ^ 2) := by
  have := hlaw.prob
  have hs (x : ℝ) (_ : |x| < r) :
      (∀ d, id (x + -x * h + x * d) = x + -x * h + x * d) ∧
      Integrable (fun d => x * d) law ∧ Integrable (fun d => (x * d) ^ 2) law ∧
      (∫ d, x * d ∂law) = 0 ∧
      (x + -x * h) ^ 2 + (∫ d, (x * d) ^ 2 ∂law) ≤ 1 * x ^ 2 + 0 := by
    refine ⟨fun _ => rfl, hlaw.integrable_id.const_mul _, ?_, ?_, ?_⟩
    · simp only [mul_pow]
      exact hlaw.integrable_sq.const_mul _
    · rw [integral_const_mul, hlaw.mean, mul_zero]
    · simp only [mul_pow, integral_const_mul, hlaw.second]
      linarith [mul_nonneg (mul_nonneg hlaw.nonneg (sub_nonneg.mpr hh)) (sq_nonneg x)]
  simpa using error_breach_of_centered (f := fun x d => x + -x * h + x * d)
    (err := id) (ρ := 1) (β := 0) (by fun_prop) measurable_id le_rfl le_rfl hr
    (fun x => x + -x * h) (fun x d => x * d) hs 1 n

/-- Use the reference coordinate for left sums and the second for Euler. -/
noncomputable def dampedPair (h : ℝ≥0) (q : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (d : ℝ) : ℝ × ℝ :=
  (p.1 * dampedFactor h d, p.2 + -q p * (h : ℝ) + q p * d)

/-- Numerator of the maximal error bound before division by n and δ². -/
noncomputable def dampedGridCost (T : ℝ≥0) : ℝ :=
  Real.exp ((3 + 3 * (T : ℝ)) * T) * ((3 + (T : ℝ)) * T)

/-- Both evaluation rules have the same error bound. In the Euler case
the drift difference cancels two units of the diffusion contribution. -/
theorem damped_pair_breach (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    {q : ℝ × ℝ → ℝ} (hq : Measurable q)
    (hq' : ∀ p : ℝ × ℝ, q p = p.1 ∨ q p = p.2) {n : ℕ} (hn : 0 < n) :
    let h := T / (n : ℝ≥0)
    BreachWithin (dampedPair h q) (1, 1) (gaussianReal 0 h) n
      (fun p => |p.1 - p.2| < δ) (dampedGridCost T / δ ^ 2 / n) := by
  intro h
  let L := 1 + 3 * (T : ℝ)
  have ht : h ≤ T := div_le_self (by positivity) (by exact_mod_cast hn)
  have hf : Measurable (fun p : (ℝ × ℝ) × ℝ => dampedPair h q p.1 p.2) := by
    unfold dampedPair dampedFactor geometricFactor
    fun_prop
  have heq : Real.exp ((L + 1 + 1) * ((n : ℝ) * h)) *
      ((3 * 1 + (T : ℝ)) * h * (1 : ℝ) ^ 2) / δ ^ 2 = dampedGridCost T / δ ^ 2 / n := by
    unfold dampedGridCost L h
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ (by positivity),
      show 1 + 3 * (T : ℝ) + 1 + 1 = 3 + 3 * (T : ℝ) by ring]
    field_simp
  rw [← heq]
  refine weighted_error_breach (L := L + 1) (C := 3 * 1 + T) (law := gaussianReal 0 h)
    (x₀ := (1, 1)) (e := fun x => x.1 - x.2)
    (W := fun x => x.1 ^ 2) hf (by fun_prop) (by fun_prop) (fun _ => sq_nonneg _)
    (sub_self _) (by unfold L; positivity) (by positivity) h.coe_nonneg hδ ?_ n
  intro p _
  constructor
  · have hc : 2 * (p.1 - p.2) * (-(p.1 - q p)) + 3 * (h : ℝ) * (-(p.1 - q p)) ^ 2 +
        3 * (p.1 - q p) ^ 2 ≤ L * (p.1 - p.2) ^ 2 := by
      unfold L
      rcases hq' p with he | he <;> rw [he]
      · simp only [sub_self, neg_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        positivity
      · linarith [mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht)
          (sq_nonneg (p.1 - p.2))]
    obtain ⟨hi, hi₂, hm, hv⟩ := dampedDefect_moments ht
    have hr : Integrable (fun d => (p.1 * dampedDefect h d) ^ 2) (gaussianReal 0 h) := by
      simp only [mul_pow]
      exact hi₂.const_mul _
    have hb := (gaussian_twoMoment h).euler_error_moment (shock := id) (by simp)
      (lam := 1) (D := T) (C := 1) (sq_nonneg p.1) zero_le_one T.coe_nonneg hc
      (hi.const_mul p.1) hr (by
        rw [integral_const_mul, mul_pow]
        exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (by ring)) (by
        simp only [mul_pow, integral_const_mul]
        exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq (by ring))
    have hid (d : ℝ) :
        (dampedPair h q p d).1 - (dampedPair h q p d).2 =
        p.1 - p.2 + -(p.1 - q p) * (h : ℝ) + (p.1 - q p) * d + p.1 * dampedDefect h d := by
      unfold dampedPair dampedDefect
      dsimp
      ring
    simp only [hid]
    exact hb
  · obtain ⟨_, hi, _, hm⟩ := dampedFactor_moments h
    simp only [dampedPair, mul_pow]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, hm, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      ((neg_nonpos.mpr h.coe_nonneg).trans (by unfold L; positivity))) (sq_nonneg _)

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- The exponential Brownian path from one. -/
noncomputable def dampedPath (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  dampedFactor t (B t ω)

/-- The first coordinate samples the exponential exactly, whatever evaluation
point is used in the second coordinate. -/
theorem damped_pair_exact (h : ℝ≥0) (q : ℝ × ℝ → ℝ)
    {ω : Ω} (h₀ : B 0 ω = 0) (k : ℕ) :
    (run (dampedPair h q) (1, 1)
      (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k).1 =
        dampedPath B (k • h) ω := by
  induction k with
  | zero => simp [dampedPath, dampedFactor, geometricFactor, h₀]
  | succ k ih =>
    rw [run_succ]
    simp only [dampedPair, ih]
    simp only [dampedPath, dampedFactor, geometricFactor, ← Real.exp_add, succ_nsmul, NNReal.coe_add]
    congr 1
    ring

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Maximal error for Euler driven by the very increments of the target. -/
theorem damped_grid_error (hB : IsBrownianReal B P) (T : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    let h := T / (n : ℝ≥0)
    P {ω | ∃ k ≤ n, δ ≤ |dampedPath B (k • h) ω -
      run (fun x d => x + -x * (h : ℝ) + x * d) 1
        (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k|} ≤
      ENNReal.ofReal (dampedGridCost T / δ ^ 2 / n) := by
  intro h
  have hb := damped_pair_breach T hδ measurable_snd (fun _ => .inr rfl) hn
  apply hb.measure_le (brownian_increment_law hB h)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h₀
  let d := fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω
  have ha (k : ℕ) : (run (dampedPair h Prod.snd) (1, 1) d k).2 =
      run (fun x z => x + -x * (h : ℝ) + x * z) 1 d k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run_succ, run_succ]; simp only [dampedPair, ih]
  rintro ⟨k, hk, hhit⟩
  refine ⟨k, hk, not_lt.mpr ?_⟩
  change δ ≤ |(run (dampedPair h Prod.snd) (1, 1) d k).1 -
    (run (dampedPair h Prod.snd) (1, 1) d k).2|
  rw [ha, damped_pair_exact h _ h₀]
  exact hhit

/-- Left-point stochastic sums computed on the reference path obey the same
estimate. This endpoint form will identify the stochastic integral. -/
theorem damped_sum_error (hB : IsBrownianReal B P) (T : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    let h := T / (n : ℝ≥0)
    P {ω | δ ≤ |dampedPath B T ω - (1 + ∑ k ∈ Finset.range n,
      (-dampedPath B (k • h) ω * (h : ℝ) +
        dampedPath B (k • h) ω * (B ((k + 1) • h) ω - B (k • h) ω)))|} ≤
      ENNReal.ofReal (dampedGridCost T / δ ^ 2 / n) := by
  intro h
  have hb := damped_pair_breach T hδ measurable_fst (by simp) hn
  apply hb.measure_le (brownian_increment_law hB h)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h₀
  let d := fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω
  have ha (k : ℕ) : (run (dampedPair h Prod.fst) (1, 1) d k).2 =
      1 + ∑ i ∈ Finset.range k, (-dampedPath B (i • h) ω * (h : ℝ) +
        dampedPath B (i • h) ω * d i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [run_succ, Finset.sum_range_succ, ← add_assoc]
      simp only [dampedPair, ih]
      rw [damped_pair_exact h _ h₀, ← add_assoc (1 + _)]
  intro hhit
  refine ⟨n, le_rfl, not_lt.mpr ?_⟩
  change δ ≤ |(run (dampedPair h Prod.fst) (1, 1) d n).1 -
    (run (dampedPair h Prod.fst) (1, 1) d n).2|
  rw [ha, damped_pair_exact h _ h₀,
    show n • h = T by rw [nsmul_eq_mul]; exact mul_div_cancel₀ _ (by positivity)]
  exact hhit

end GimleLean.Probability
