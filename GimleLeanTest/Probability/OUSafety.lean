module

public import GimleLean.Probability.OUSafety

/-! Regular grids include zero spacing. Continuous monitoring includes time zero. -/

@[expose] public section

namespace GimleLeanTest.Probability.OUSafety

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The process is specified by a time change of the supplied Brownian motion. -/
example (hB : IsBrownianReal B P) :
    P {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ 1 ≤ |ouSample 1 (1 / 2) B t ω|} ≤ ENNReal.ofReal (1 / 4) := by
  have h := (ou_sample_safety hB zero_lt_one (1 / 2) 1 zero_lt_one).2
  norm_num at h ⊢
  exact h

example (hB : IsBrownianReal B P) (T : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    P {ω | ∃ t ≤ T, b ≤ |ouSample 1 0 B t ω|} = 0 := by
  simpa using (ou_sample_safety hB zero_lt_one 0 T hb).2

example (hB : IsBrownianReal B P) (σ : ℝ) :
    P {ω | ∃ t : ℝ≥0, t ≤ 0 ∧ 1 ≤ |ouSample 1 σ B t ω|} = 0 := by
  simpa using (ou_sample_safety hB zero_lt_one σ 0 zero_lt_one).2

/-- Repeated observations produce a degenerate innovation even at nonzero volatility. -/
example {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P) (hm : ∀ t, P[X t] = 0)
    (hc : HasOUCovariance 1 (-2) X P) (s : ℝ≥0) :
    HasLaw (fun ω (_ : ℕ) => X s ω - X s ω)
      (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 0)) P := by
  simpa using ou_innovations hX hm hc (show Monotone (fun _ : ℕ => s) from monotone_const)

/-- The nonuniform grid t(k) = k² has gaps 2k + 1. -/
example {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P) (hm : ∀ t, P[X t] = 0)
    (hc : HasOUCovariance 1 1 X P) :
    HasLaw (fun ω (k : ℕ) => X ((k + 1 : ℝ≥0) ^ 2) ω -
      Real.exp (-(2 * (k : ℝ) + 1)) * X ((k : ℝ≥0) ^ 2) ω)
      (Measure.infinitePi (fun k : ℕ => gaussianReal 0
        ((1 / 2 : ℝ) * (1 - Real.exp (-2 * (2 * (k : ℝ) + 1)))).toNNReal)) P := by
  let t (i : ℕ) := (i : ℝ≥0) ^ 2
  have ht : Monotone t := fun _ _ h => pow_le_pow_left₀ zero_le (Nat.cast_le.mpr h) 2
  have gap (k : ℕ) : (t (k + 1) : ℝ) - t k = 2 * (k : ℝ) + 1 := by
    simp [t]
    ring
  have he := ou_innovations hX hm hc ht
  simp only [gap, neg_one_mul, one_pow, mul_one] at he
  simpa only [t, Nat.cast_add, Nat.cast_one] using he

/--
info: 'GimleLean.Probability.ou_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ou_zero

/--
info: 'GimleLean.Probability.ou_sample_covariance'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ou_sample_covariance

/--
info: 'GimleLean.Probability.gaussian_innovations'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gaussian_innovations

/--
info: 'GimleLean.Probability.ou_innovations'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ou_innovations

/--
info: 'GimleLean.Probability.ou_innovation_budget'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ou_innovation_budget

/--
info: 'GimleLean.Probability.ou_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ou_safety

/--
info: 'GimleLean.Probability.ou_sample_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ou_sample_safety

end GimleLeanTest.Probability.OUSafety
