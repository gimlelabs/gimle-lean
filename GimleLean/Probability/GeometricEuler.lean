/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianIncrements
public import GimleLean.Probability.EulerMoments
public import GimleLean.Probability.GeometricMoments
public import GimleLean.Probability.WeightedError

/-!
# Multiplicative Euler approximation

Couple the reference exponential to a second register. Evaluating the
diffusion coefficient on that register gives Euler. Evaluating it on the
reference gives left sums for the Itô integral. Both cases use the same
state-dependent local defect estimate and the same maximal error proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace GimleLean.Probability

open Stepped

/-- At each step, the reference is multiplied by the exact exponential
factor and the approximation uses the indicated evaluation point. -/
noncomputable def geometricPair (σ : ℝ) (h : ℝ≥0) (q : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (d : ℝ) : ℝ × ℝ :=
  (p.1 * geometricFactor σ h d, p.2 + σ * q p * d)

/-- Numerator of the grid error bound, before division by δ² and n. -/
noncomputable def geometricCost (σ : ℝ) (T : ℝ≥0) : ℝ :=
  Real.exp ((3 * σ ^ 2 + 1) * (T : ℝ)) *
    (3 * ((σ ^ 2) ^ 2 * Real.exp (σ ^ 2 * T)) * T)

/-- A state-dependent variance cost proportional to the squared reference
coordinate controls the error, even if the numerical coefficient changes
with the approximate state. -/
theorem geometric_pair_breach (σ : ℝ) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    {q : ℝ × ℝ → ℝ} (hq : Measurable q)
    (hq' : ∀ p : ℝ × ℝ, |p.1 - q p| ≤ |p.1 - p.2|) {n : ℕ} (hn : 0 < n) :
    let h := T / (n : ℝ≥0)
    BreachWithin (geometricPair σ h q) (1, 1) (gaussianReal 0 h) n
      (fun p => |p.1 - p.2| < δ) (geometricCost σ T / δ ^ 2 / n) := by
  intro h
  let L := 3 * σ ^ 2
  let K := (σ ^ 2) ^ 2 * Real.exp (σ ^ 2 * T)
  have ht : h ≤ T := div_le_self (by positivity) (by exact_mod_cast hn)
  have hf : Measurable (fun p : (ℝ × ℝ) × ℝ => geometricPair σ h q p.1 p.2) := by
    unfold geometricPair geometricFactor
    fun_prop
  have heq : Real.exp ((L + 1) * ((n : ℝ) * h)) * (3 * K * h * (1 : ℝ) ^ 2) / δ ^ 2 =
      geometricCost σ T / δ ^ 2 / n := by
    unfold geometricCost L K h
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ (by positivity)]
    field_simp
  rw [← heq]
  refine weighted_error_breach (L := L) (C := 3 * K) (law := gaussianReal 0 h)
    (x₀ := (1, 1)) (e := fun x => x.1 - x.2)
    (W := fun x => x.1 ^ 2) hf (by fun_prop) (by fun_prop) (fun _ => sq_nonneg _)
    (sub_self _) (by unfold L; positivity) (by unfold K; positivity) h.coe_nonneg hδ ?_ n
  intro p _
  constructor
  · have hc : 2 * (p.1 - p.2) * 0 + 3 * (h : ℝ) * 0 ^ 2 +
        3 * (σ * (p.1 - q p)) ^ 2 ≤ L * (p.1 - p.2) ^ 2 := by
      unfold L
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hq' p)) (by positivity)
    obtain ⟨hi, hi₂, hm, _⟩ := geometricDefect_moments σ h
    have hr : Integrable (fun d => (p.1 * geometricDefect σ h d) ^ 2) (gaussianReal 0 h) := by
      simp only [mul_pow]
      exact hi₂.const_mul _
    have hb := (gaussian_twoMoment h).euler_error_moment (shock := id) (by simp)
      (lam := 0) (D := 0) (C := K) (sq_nonneg p.1) le_rfl le_rfl hc (hi.const_mul p.1) hr
      (by rw [integral_const_mul, hm]; simp) (by
        simp only [mul_pow, integral_const_mul]
        rw [mul_comm (p.1 ^ 2)]
        exact mul_le_mul_of_nonneg_right (geometricDefect_bound σ ht) (sq_nonneg _))
    have hid (d : ℝ) :
        (geometricPair σ h q p d).1 - (geometricPair σ h q p d).2 =
        p.1 - p.2 + 0 * (h : ℝ) + σ * (p.1 - q p) * d + p.1 * geometricDefect σ h d := by
      unfold geometricPair geometricDefect
      dsimp
      ring
    simp only [hid]
    simpa only [add_zero, id_eq] using hb
  · obtain ⟨_, hi, _, hm⟩ := geometricFactor_moments σ h
    simp only [geometricPair, mul_pow]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, hm, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by unfold L; nlinarith [sq_nonneg σ]) h.coe_nonneg))
      (sq_nonneg _)

/-- Multiplicative Euler with any centred input of variance h. The coefficient
test is exact here, giving one factor 1 + σ²h per tick. -/
theorem multiplicative_breach {law : Measure ℝ} {h : ℝ} (hlaw : TwoMomentLaw law h)
    (σ : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    BreachWithin (fun x d => x + σ * x * d) 1 law n (fun x => |x| < r)
      ((1 + σ ^ 2 * h) ^ n / r ^ 2) := by
  have := hlaw.prob
  have h₀ := hlaw.nonneg
  have hs (x : ℝ) (_ : |x| < r) :
      (∀ d, id (x + σ * x * d) = x + σ * x * d) ∧
      Integrable (fun d => σ * x * d) law ∧ Integrable (fun d => (σ * x * d) ^ 2) law ∧
      (∫ d, σ * x * d ∂law) = 0 ∧
      x ^ 2 + (∫ d, (σ * x * d) ^ 2 ∂law) ≤ (1 + σ ^ 2 * h) * x ^ 2 + 0 := by
    refine ⟨fun _ => rfl, hlaw.integrable_id.const_mul _, ?_, ?_, ?_⟩
    · simp only [mul_pow]
      exact hlaw.integrable_sq.const_mul _
    · rw [integral_const_mul, hlaw.mean, mul_zero]
    · simp only [mul_pow, integral_const_mul, hlaw.second]
      exact le_of_eq (by ring)
  simpa using error_breach_of_centered (f := fun x d => x + σ * x * d) (err := id)
    (by fun_prop) measurable_id (le_add_of_nonneg_right (by positivity)) le_rfl hr id
    (fun x d => σ * x * d) hs 1 n

/-- Prefix bound independent of the mesh, including the initial mark. -/
theorem geometric_grid_breach (σ : ℝ) (T : ℝ≥0) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) :
    BreachWithin (fun x d => x + σ * x * d) 1 (gaussianReal 0 (T / n)) n
      (fun x => |x| < r) (Real.exp (σ ^ 2 * T) / r ^ 2) := by
  refine BreachWithin.mono ?_ (multiplicative_breach (gaussian_twoMoment _) σ hr n)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [NNReal.coe_div, NNReal.coe_natCast]
  refine (pow_le_pow_left₀ (by positivity)
    (show 1 + σ ^ 2 * ((T : ℝ) / n) ≤ Real.exp (σ ^ 2 * (T / n : ℝ)) by
      rw [add_comm]; exact Real.add_one_le_exp _) n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- The exponential Brownian path from one. -/
noncomputable def geometricPath (σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  geometricFactor σ t (B t ω)

/-- The first coordinate samples the exponential exactly, whatever evaluation
point is used in the second coordinate. -/
theorem geometric_pair_exact (σ : ℝ) (h : ℝ≥0) (q : ℝ × ℝ → ℝ)
    {ω : Ω} (h₀ : B 0 ω = 0) (k : ℕ) :
    (run (geometricPair σ h q) (1, 1)
      (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k).1 =
        geometricPath σ B (k • h) ω := by
  induction k with
  | zero => simp [geometricPath, geometricFactor, h₀]
  | succ k ih =>
    rw [run_succ]
    simp only [geometricPair, ih]
    simp only [geometricPath, geometricFactor, ← Real.exp_add, succ_nsmul, NNReal.coe_add]
    congr 1
    ring

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Maximal error for Euler driven by the very increments of the target. -/
theorem geometric_grid_error (hB : IsBrownianReal B P) (σ : ℝ) (T : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    let h := T / (n : ℝ≥0)
    P {ω | ∃ k ≤ n, δ ≤ |geometricPath σ B (k • h) ω -
      run (fun x d => x + σ * x * d) 1
        (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k|} ≤
      ENNReal.ofReal (geometricCost σ T / δ ^ 2 / n) := by
  intro h
  have hb := geometric_pair_breach σ T hδ measurable_snd (fun _ => le_rfl) hn
  apply hb.measure_le (brownian_increment_law hB h)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h₀
  let d := fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω
  have ha (k : ℕ) : (run (geometricPair σ h Prod.snd) (1, 1) d k).2 =
      run (fun x z => x + σ * x * z) 1 d k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run_succ, run_succ]; simp only [geometricPair, ih]
  rintro ⟨k, hk, hhit⟩
  refine ⟨k, hk, not_lt.mpr ?_⟩
  change δ ≤ |(run (geometricPair σ h Prod.snd) (1, 1) d k).1 -
    (run (geometricPair σ h Prod.snd) (1, 1) d k).2|
  rw [ha, geometric_pair_exact σ h _ h₀]
  exact hhit

/-- Left-point stochastic sums computed on the reference path obey the same
estimate. This endpoint form will identify the stochastic integral. -/
theorem geometric_sum_error (hB : IsBrownianReal B P) (σ : ℝ) (T : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    let h := T / (n : ℝ≥0)
    P {ω | δ ≤ |geometricPath σ B T ω - (1 + ∑ k ∈ Finset.range n,
      σ * geometricPath σ B (k • h) ω * (B ((k + 1) • h) ω - B (k • h) ω))|} ≤
      ENNReal.ofReal (geometricCost σ T / δ ^ 2 / n) := by
  intro h
  have hb := geometric_pair_breach σ T hδ measurable_fst (by simp) hn
  apply hb.measure_le (brownian_increment_law hB h)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω h₀
  let d := fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω
  have ha (k : ℕ) : (run (geometricPair σ h Prod.fst) (1, 1) d k).2 =
      1 + ∑ i ∈ Finset.range k, σ * geometricPath σ B (i • h) ω * d i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [run_succ, Finset.sum_range_succ, ← add_assoc]
      simp only [geometricPair, ih]
      rw [geometric_pair_exact σ h _ h₀]
  intro hhit
  refine ⟨n, le_rfl, not_lt.mpr ?_⟩
  change δ ≤ |(run (geometricPair σ h Prod.fst) (1, 1) d n).1 -
    (run (geometricPair σ h Prod.fst) (1, 1) d n).2|
  rw [ha, geometric_pair_exact σ h _ h₀,
    show n • h = T by rw [nsmul_eq_mul]; exact mul_div_cancel₀ _ (by positivity)]
  exact hhit

end GimleLean.Probability
