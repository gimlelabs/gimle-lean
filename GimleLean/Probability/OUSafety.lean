/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.OUInnovations
public import GimleLean.Probability.SteppedTransfer
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Continuous crossings of a zero-start Ornstein–Uhlenbeck process

We use the centred Gaussian law and path continuity. A deterministic time
change gives an example for every supplied standard Brownian motion. The
time change gives a process with the required law, without asserting a
stochastic integral identity with the original Brownian motion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GimleLean.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X B : ℝ≥0 → Ω → ℝ} {θ σ b : ℝ}

/-- The event includes touching either barrier at any time up to T. -/
theorem ou_safety (hX : IsGaussianProcess X P) (hm : ∀ t, P[X t] = 0)
    (hcov : HasOUCovariance θ σ X P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (T : ℝ≥0) (hb : 0 < b) :
    let hit := {ω | ∃ t ≤ T, b ≤ |X t ω|}
    NullMeasurableSet hit P ∧ P hit ≤ ENNReal.ofReal (σ ^ 2 * T / b ^ 2) := by
  refine ⟨nullMeasurableSet_hit (Y := fun t ω => |X t ω|) (hc.mono fun _ h => h.abs)
    (fun t => continuous_abs.measurable.comp_aemeasurable (hX.aemeasurable t)), ?_⟩
  let v (h : ℝ≥0) := (σ ^ 2 / (2 * θ) * (1 - Real.exp (-2 * θ * h))).toNNReal
  have ha (h : ℝ≥0) : |Real.exp (-θ * h)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcov.1.le) h.coe_nonneg
  have hv (h : ℝ≥0) : ∃ w, Stepped.TwoMomentLaw (gaussianReal 0 (v h)) w ∧
      w ≤ σ ^ 2 * h := by
    have himp := ou_innovation_budget hcov.1 h.coe_nonneg σ
    refine ⟨_, Stepped.gaussian_twoMoment (v h), ?_⟩
    rw [show (v h : ℝ) = _ from Real.coe_toNNReal _ himp.1]
    exact himp.2
  have hlaw (h : ℝ≥0) : HasLaw (fun ω (k : ℕ) =>
      X ((k + 1) • h) ω - Real.exp (-θ * h) * X (k • h) ω)
      (Stepped.pathMeasure (gaussianReal 0 (v h))) P := by
    have ht : Monotone (fun k : ℕ => k • h) := fun _ _ hij => nsmul_le_nsmul_left zero_le hij
    simpa only [succ_nsmul, NNReal.coe_add, add_sub_cancel_left, v, Stepped.pathMeasure] using
      ou_innovations hX hm hcov ht
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using
    contraction_safety hc (ou_zero hX (hm 0) hcov) (fun h => Real.exp (-θ * h))
      (fun h => gaussianReal 0 (v h)) ha hlaw hv T hb

/-- The Brownian clock associated with exponential mean reversion. -/
noncomputable def ouSampleTime (θ : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  ((Real.exp (2 * θ * t) - 1) / (2 * θ)).toNNReal

/-- A realization of the OU law by rescaling a time-changed Brownian motion. -/
noncomputable def ouSample (θ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  σ * Real.exp (-θ * t) * B (ouSampleTime θ t) ω

/-- On ordered pairs the covariance of the Brownian input is the earlier clock. -/
theorem ou_sample_covariance (hB : IsPreBrownianReal B P) (hθ : 0 < θ) (σ : ℝ) :
    HasOUCovariance θ σ (ouSample θ σ B) P := by
  refine ⟨hθ, ?_⟩
  intro s t hst
  have hle : ouSampleTime θ s ≤ ouSampleTime θ t := by
    unfold ouSampleTime
    exact Real.toNNReal_mono (div_le_div_of_nonneg_right
      (sub_le_sub (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (by positivity))) le_rfl) (by positivity))
  have hs : (ouSampleTime θ s : ℝ) = (Real.exp (2 * θ * s) - 1) / (2 * θ) :=
    Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
      (by positivity))
  unfold ouSample
  rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval,
    min_eq_left hle, hs]
  have h₁ : Real.exp (-θ * s) * Real.exp (-θ * t) * Real.exp (2 * θ * s) =
      Real.exp (-θ * (t - (s : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h₂ : Real.exp (-θ * s) * Real.exp (-θ * t) =
      Real.exp (-2 * θ * s) * Real.exp (-θ * (t - (s : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    _ = σ ^ 2 / (2 * θ) * (Real.exp (-θ * s) * Real.exp (-θ * t) *
        Real.exp (2 * θ * s) - Real.exp (-θ * s) * Real.exp (-θ * t)) := by ring
    _ = _ := by rw [h₁, h₂]; ring

/-- A bound for the explicit Gaussian process on the given probability space. -/
theorem ou_sample_safety (hB : IsBrownianReal B P) (hθ : 0 < θ) (σ : ℝ)
    (T : ℝ≥0) (hb : 0 < b) :
    let hit := {ω | ∃ t ≤ T, b ≤ |ouSample θ σ B t ω|}
    NullMeasurableSet hit P ∧ P hit ≤ ENNReal.ofReal (σ ^ 2 * T / b ^ 2) := by
  have h := hB.toIsPreBrownianReal
  have hg : IsGaussianProcess (ouSample θ σ B) P := by
    have hu := (h.isGaussianProcess.comp_right (ouSampleTime θ)).smul
      (fun t : ℝ≥0 => σ * Real.exp (-θ * t))
    exact hu
  refine ou_safety hg ?_ (ou_sample_covariance h hθ σ) ?_ T hb
  · intro t
    unfold ouSample
    rw [integral_const_mul, h.integral_eval, mul_zero]
  · filter_upwards [hB.cont] with ω hw
    have htime : Continuous (ouSampleTime θ) := by unfold ouSampleTime; fun_prop
    exact (show Continuous (fun t : ℝ≥0 => σ * Real.exp (-θ * t)) by fun_prop).mul
      (hw.comp htime)

end GimleLean.Probability
