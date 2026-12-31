/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.GaussianInnovations
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Exact innovations on nonuniform Ornstein–Uhlenbeck grids

The assumptions specify the mean and covariance of the zero-start Gaussian
law. The observation times are deterministic and nondecreasing. Gaps may
vanish, in which case the corresponding innovation is zero almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GimleLean.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {θ σ : ℝ}

/-- The OU covariance at ordered times. The scale parameter σ may be signed. -/
def HasOUCovariance (θ σ : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  0 < θ ∧ ∀ s t : ℝ≥0, s ≤ t → cov[X s, X t; P] =
    σ ^ 2 / (2 * θ) * (1 - Real.exp (-2 * θ * s)) * Real.exp (-θ * (t - (s : ℝ)))

private theorem variance_ou (hX : IsGaussianProcess X P)
    (hc : HasOUCovariance θ σ X P) (t : ℝ≥0) :
    Var[X t; P] = σ ^ 2 / (2 * θ) * (1 - Real.exp (-2 * θ * t)) := by
  have := hX.isProbabilityMeasure
  rw [← covariance_self (hX.aemeasurable t), hc.2 t t le_rfl]
  simp

/-- Zero initial variance and zero mean identify the initial value. -/
theorem ou_zero (hX : IsGaussianProcess X P) (hm : P[X 0] = 0)
    (hc : HasOUCovariance θ σ X P) : ∀ᵐ ω ∂P, X 0 ω = 0 := by
  have := hX.isProbabilityMeasure
  rw [← hm]
  exact ae_eq_integral_of_variance_eq_zero (hX.hasGaussianLaw_eval 0).memLp_two
    (by rw [variance_ou hX hc]; simp)

/-- The residuals have the product of the Gaussian transition noise laws.
The first observation can be at any nonnegative time. -/
theorem ou_innovations (hX : IsGaussianProcess X P) (hm : ∀ t, P[X t] = 0)
    (hc : HasOUCovariance θ σ X P) {t : ℕ → ℝ≥0} (ht : Monotone t) :
    let gap := fun i => (t (i + 1) : ℝ) - t i
    HasLaw (fun ω (i : ℕ) ↦ X (t (i + 1)) ω - Real.exp (-θ * gap i) * X (t i) ω)
      (Measure.infinitePi (fun i ↦
        gaussianReal 0 (σ ^ 2 / (2 * θ) * (1 - Real.exp (-2 * θ * gap i))).toNNReal)) P := by
  intro gap
  refine gaussian_innovations (hX.comp_right t) (fun i => Real.exp (-θ * gap i))
    (fun i => σ ^ 2 / (2 * θ) * (1 - Real.exp (-2 * θ * gap i))) ?_ ?_ ?_
  · intro j
    simp [hm]
  · intro i j hij
    simp only [Function.comp_apply, hc.2 _ _ (ht (hij.trans (Nat.le_succ j))), hc.2 _ _ (ht hij)]
    rw [show -θ * ((t (j + 1) : ℝ) - t i) =
      -θ * gap j + -θ * ((t j : ℝ) - t i) by unfold gap; ring, Real.exp_add]
    ring
  · intro j
    simp only [Function.comp_apply, variance_ou hX hc]
    rw [show -2 * θ * (t (j + 1) : ℝ) =
      -2 * θ * gap j + -2 * θ * (t j : ℝ) by unfold gap; ring, Real.exp_add,
      show Real.exp (-2 * θ * gap j) = Real.exp (-θ * gap j) ^ 2 by
        rw [sq, ← Real.exp_add]; congr 1; ring]
    ring

/-- Over any nonnegative time interval, mean reversion keeps the innovation
variance at most that of driftless motion with the same diffusion coefficient. -/
theorem ou_innovation_budget {θ h : ℝ} (hθ : 0 < θ) (hh : 0 ≤ h) (σ : ℝ) :
    0 ≤ σ ^ 2 / (2 * θ) * (1 - Real.exp (-2 * θ * h)) ∧
    σ ^ 2 / (2 * θ) * (1 - Real.exp (-2 * θ * h)) ≤ σ ^ 2 * h := by
  have hc : 0 ≤ σ ^ 2 / (2 * θ) := by positivity
  constructor
  · exact mul_nonneg hc (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  · calc
      _ ≤ σ ^ 2 / (2 * θ) * (2 * θ * h) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-2 * θ * h)]) hc
      _ = σ ^ 2 * h := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

end GimleLean.Probability
