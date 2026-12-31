/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Centred laws with prescribed second moment -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GimleLean.Probability.Stepped

/-- A centred law with finite second moment: a probability measure on `ℝ` whose
identity coordinate and its square are integrable, with mean zero and second moment
`v`. -/
structure TwoMomentLaw (law : Measure ℝ) (v : ℝ) : Prop where
  /-- The law is a probability measure. -/
  prob : IsProbabilityMeasure law
  /-- The identity coordinate is integrable. -/
  integrable_id : Integrable (fun d : ℝ => d) law
  /-- Its square is integrable. -/
  integrable_sq : Integrable (fun d : ℝ => d ^ 2) law
  /-- The mean is zero. -/
  mean : ∫ d, d ∂law = 0
  /-- The second moment is `v`. -/
  second : ∫ d, d ^ 2 ∂law = v

/-- The second moment of a two-moment law is nonnegative. -/
theorem TwoMomentLaw.nonneg {law : Measure ℝ} {v : ℝ} (h : TwoMomentLaw law v) : 0 ≤ v :=
  h.second ▸ integral_nonneg fun d => sq_nonneg d

/-- The centred Gaussian of variance `v` has mean zero and second moment `v`. -/
theorem gaussian_twoMoment (v : ℝ≥0) : TwoMomentLaw (gaussianReal 0 v) v where
  prob := inferInstance
  integrable_id := (memLp_id_gaussianReal' (μ := 0) (v := v) 1 ENNReal.one_ne_top).integrable
    le_rfl
  integrable_sq := (memLp_two_iff_integrable_sq
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top).aestronglyMeasurable).1
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top)
  mean := integral_id_gaussianReal
  second := by
    have h := variance_eq_sub (μ := gaussianReal 0 v) (X := id)
      (memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top)
    rw [variance_id_gaussianReal] at h
    have hmean : (gaussianReal 0 v)[id] = 0 := integral_id_gaussianReal
    rw [hmean] at h
    simpa using h.symm

end GimleLean.Probability.Stepped
