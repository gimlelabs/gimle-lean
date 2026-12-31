/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.CubicFactor
public import GimleLean.Probability.CubicSplit
public import GimleLean.Probability.DampedCrossing
public import GimleLean.Probability.SplitEuler

/-!
# A cubic drift factor along a Brownian exponential

Let G(t) = exp(B(t) − 3t/2). Multiply G by the reciprocal square root
of one plus twice the integral of G² from zero to t. We work directly
with this formula and its split approximation. The proof uses the law
of Brownian increments and ordinary pathwise integration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GimleLean.Probability

open Stepped

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- The damped exponential divided by the square root of one plus twice
its accumulated square integral. -/
noncomputable def cubicNoise (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  dampedPath B t ω * cubicFactor (fun s => dampedPath B s ω) t

/-- The factor keeps the entire trajectory in the positive half-line. -/
theorem cubicNoise_pos (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < cubicNoise B t ω :=
  mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (cubicFactor_pos _ _)

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- The process has continuous paths almost surely. -/
theorem cubicNoise_continuous (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (fun t => cubicNoise B t ω) :=
  (damped_continuous hB).mono fun _ hw => hw.mul (cubicFactor_continuous hw)

/-- The nonlinear split step applies the exact linear flow with a fresh
increment. Its reference trajectory converges uniformly on grid marks. -/
theorem cubic_noise_approx (hB : IsBrownianReal B P) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, let h := T / (n : ℝ≥0)
      ∀ k ≤ n, |cubicNoise B (k • h) ω -
        run (splitStep (fun x => x ^ 3) h) 1
          (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k| ≤ δ := by
  filter_upwards [hB.eval_zero_ae_eq_zero, damped_continuous hB] with ω h₀ hc
  have hw₀ : dampedPath B 0 ω = 1 := by simp [dampedPath, dampedFactor, geometricFactor, h₀]
  have hu := cubic_split_approx hc hw₀ (cubicFactor_continuous hc)
    (fun s => by rw [abs_of_pos (cubicFactor_pos _ _)]; exact cubicFactor_le_one _ _)
    (cubicFactor_integral hc) T hδ
  filter_upwards [hu] with n hn
  intro h k hk
  let d (i : ℕ) := B ((i + 1) • h) ω - B (i • h) ω
  let a := fun i => dampedFactor h (d i)
  have he (i : ℕ) : dampedPath B ((i + 1) • h) ω = dampedPath B (i • h) ω * a i := by
    simp only [dampedPath, a, d, dampedFactor, geometricFactor, ← Real.exp_add, succ_nsmul,
      NNReal.coe_add]
    congr 1
    ring
  have ha (j : ℕ) : run (splitStep (fun x => x ^ 3) h) 1 d j = run (cubicSplit h) 1 a j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [run_succ, run_succ, ih]; rfl
  change |cubicNoise B (k • h) ω - run (splitStep (fun x => x ^ 3) h) 1 d k| ≤ δ
  rw [ha]
  exact hn a he k hk

/-- The last split sample converges to the coordinate. Countably many
tolerances suffice to choose one full-measure set for this limit. -/
theorem cubicNoise_aemeasurable (hB : IsBrownianReal B P) (t : ℝ≥0) :
    AEMeasurable (cubicNoise B t) P := by
  let Y := fun (n : ℕ) (ω : Ω) =>
    let h := t / (n : ℝ≥0)
    run (splitStep (fun x => x ^ 3) h) 1
      (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) n
  refine aemeasurable_of_tendsto_metrizable_ae' (f := Y) (fun n => ?_) ?_
  · let h := t / (n : ℝ≥0)
    exact (measurable_run (f := splitStep (fun x => x ^ 3) h)
      (by unfold splitStep dampedFactor geometricFactor; fun_prop) 1 n).comp_aemeasurable
        (brownian_increment_law hB h).aemeasurable
  · filter_upwards [ae_all_iff.mpr (fun k : ℕ =>
      cubic_noise_approx hB t (δ := 1 / ((k : ℝ) + 1)) (by positivity))] with ω hw
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_gt_atTop (0 : ℕ), hw k] with n hn h
    have heq : n • (t / (n : ℝ≥0)) = t := by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    have hlast := h n le_rfl
    rw [heq] at hlast
    rw [Real.dist_eq, abs_sub_comm]
    exact hlast.trans_lt hk

end GimleLean.Probability
