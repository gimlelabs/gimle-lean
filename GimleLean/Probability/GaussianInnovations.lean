/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Independent innovations from Gaussian observations

The coefficient and innovation variance may change at each observation.
The covariance recurrence must hold against every earlier sample.
Only finite-dimensional Gaussianity is required, so the result includes
repeated observations with zero innovation variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace GimleLean.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Subtracting the linear prediction gives the full product law. -/
theorem gaussian_innovations {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P)
    (a v : ℕ → ℝ) (hm : ∀ j, P[X (j + 1)] = a j * P[X j])
    (hc : ∀ i j, i ≤ j → cov[X i, X (j + 1); P] = a j * cov[X i, X j; P])
    (hv : ∀ j, Var[X (j + 1); P] = (a j) ^ 2 * Var[X j; P] + v j) :
    HasLaw (fun ω (k : ℕ) ↦ X (k + 1) ω - a k * X k ω)
      (Measure.infinitePi (fun k ↦ gaussianReal 0 (v k).toNNReal)) P := by
  classical
  have := hX.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X (k + 1) ω - a k * X k ω
  have hG : IsGaussianProcess Y P := by
    apply hX.of_isGaussianProcess
    intro k
    exact ⟨{k, k + 1},
      { toFun x := x ⟨k + 1, by simp⟩ - a k * x ⟨k, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, fun ω ↦ rfl⟩
  have h2 := fun s ↦ (hX.hasGaussianLaw_eval s).memLp_two
  have hpast (j i : ℕ) (hi : i ≤ j) : cov[X i, Y j; P] = 0 := by
    unfold Y
    rw [covariance_fun_sub_right (h2 _) (h2 _) ((h2 _).const_mul _),
      covariance_const_mul_right, hc i j hi, sub_self]
  have horth (i j : ℕ) (hij : i < j) : cov[Y i, Y j; P] = 0 := by
    change cov[fun ω ↦ X (i + 1) ω - a i * X i ω, Y j; P] = 0
    rw [covariance_fun_sub_left (h2 _) ((h2 _).const_mul _)
      (hG.hasGaussianLaw_eval j).memLp_two, covariance_const_mul_left,
      hpast j _ hij, hpast j _ hij.le, mul_zero, sub_zero]
  have hind : iIndepFun Y P := by
    apply iIndepFun_iff_finset.mpr
    intro s
    apply HasGaussianLaw.iIndepFun_of_covariance_eq_zero (hG.hasGaussianLaw s)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact horth _ _ hlt
    · rw [covariance_comm]
      exact horth _ _ hgt
  refine hind.hasLaw_infinitePi (fun k ↦ ?_) (aemeasurable_pi_iff.mpr hG.aemeasurable)
  have hk := hG.hasGaussianLaw_eval k
  refine ⟨hk.aemeasurable, ?_⟩
  have hvar : Var[Y k; P] = v k := by
    unfold Y
    rw [variance_fun_sub (h2 _) ((h2 _).const_mul _), covariance_const_mul_right,
      covariance_comm, hc k k le_rfl, covariance_self (hX.aemeasurable k),
      variance_const_mul, hv k]
    ring
  rw [hk.map_eq_gaussianReal, hvar]
  unfold Y
  rw [integral_sub (hX.hasGaussianLaw_eval _).integrable
      ((hX.hasGaussianLaw_eval _).integrable.const_mul _),
    integral_const_mul, hm, sub_self]

end GimleLean.Probability
