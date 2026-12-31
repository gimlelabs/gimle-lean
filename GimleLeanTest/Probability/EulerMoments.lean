module

public import GimleLean.Probability.EulerMoments
public import GimleLean.Probability.WeightedError

@[expose] public section

open MeasureTheory ProbabilityTheory GimleLean.Probability

namespace GimleLeanTest.Probability.EulerMoments

/-- The synchronized drift −x and volatility x can use a smaller one-sided
constant than the generic Lipschitz estimate. -/
example (e h : ℝ) (hh : h ≤ 1) :
    2 * e * (-e) + 3 * h * (-e) ^ 2 + 3 * e ^ 2 ≤ 4 * e ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg e)]

/-- A deterministic local bias of h² meets the h³ squared-bias budget
for every step up to one. The common shock still multiplies the error. -/
example {law : Measure ℝ} {h : ℝ} (hlaw : Stepped.TwoMomentLaw law h)
    (hh : h ≤ 1) (e : ℝ) :
    (∫ d, (e + (-e) * h + e * d + h ^ 2) ^ 2 ∂law) ≤
      (1 + 5 * h) * e ^ 2 + 4 * h ^ 2 := by
  have := hlaw.prob
  have h₀ := hlaw.nonneg
  have h₂ : h ^ 2 ≤ h := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg h)
  have hc : 2 * e * (-e) + 3 * h * (-e) ^ 2 + 3 * e ^ 2 ≤ 4 * e ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg e)]
  have he := hlaw.euler_error_moment (law := law) (shock := id) (by simp)
    (w := 1) (C := 1) (D := 1) (lam := 1)
    (R := fun _ => h ^ 2) zero_le_one zero_le_one zero_le_one hc
    (integrable_const _) (integrable_const _) (by simp; nlinarith) (by simp; nlinarith)
  norm_num at he
  simpa only [neg_mul] using he.2

/-- The coefficient test is stable under signed parameters. -/
example (a b e : ℝ) {h : ℝ} (hh : 0 ≤ h) (ht : h ≤ 1) :
    2 * e * (a * e) + 3 * h * (a * e) ^ 2 + 3 * (b * e) ^ 2 ≤
      (2 * |a| + 3 * 1 * |a| ^ 2 + 3 * |b| ^ 2) * e ^ 2 :=
  Stepped.euler_coefficients_of_lipschitz hh ht (abs_mul _ _).le (abs_mul _ _).le

/--
info: 'GimleLean.Probability.Stepped.euler_coefficients_of_lipschitz'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.euler_coefficients_of_lipschitz

/--
info: 'GimleLean.Probability.Stepped.TwoMomentLaw.euler_error_moment'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.TwoMomentLaw.euler_error_moment

/--
info: 'GimleLean.Probability.Stepped.weighted_error_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.weighted_error_breach

end GimleLeanTest.Probability.EulerMoments
