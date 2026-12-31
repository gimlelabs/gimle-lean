module

public import GimleLean.Probability.BrownianSquare
public import Mathlib.Analysis.PSeries

/-! The compensated Brownian square and left sums. -/

@[expose] public section

namespace GimleLeanTest.Probability.BrownianSquare

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The correction at time one is essential. -/
example (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, itoIntegral hB (brownianIntegrand hB 1) ω = (B 1 ω ^ 2 - 1) / 2 := by
  simpa using brownian_square_ito hB 1

/-- At time zero the integral vanishes. -/
example (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, itoIntegral hB (brownianIntegrand hB 0) ω = 0 := by
  filter_upwards [brownian_square_ito hB 0, hB.eval_zero_ae_eq_zero] with ω he hz
  simp [he, hz]

/-- The algebraic identity also holds for a path with a nonzero initial value. -/
example (t : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    2 * itoSum B t (fun i => B (t i)) n ω =
      B (t n) ω ^ 2 - B (t 0) ω ^ 2 - quadraticSum B t n ω :=
  eq_sub_of_add_eq (square_increment_sum B t n ω)

/-- A single exceptional set allows evaluation at a path-dependent time. -/
example (hB : IsBrownianReal B P) (X : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hv : ∀ t, X t =ᵐ[P] ⇑(itoIntegral hB.toIsPreBrownianReal
      (brownianIntegrand hB.toIsPreBrownianReal t))) (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, X (τ ω) ω = (B (τ ω) ω ^ 2 - (τ ω : ℝ)) / 2 := by
  filter_upwards [brownian_square_ito_all hB hc hv] with ω hω using hω (τ ω)

/-- Consecutive square counts give nonnested uniform grids. Both limits
hold on the same full-measure set. -/
example (hB : IsPreBrownianReal B P) :
    let m : ℕ → ℕ := fun k : ℕ => (k + 1) ^ 2
    let v := fun k (i : ℕ) => (i : ℝ≥0) / m k
    ∀ᵐ ω ∂P, Tendsto (fun k => quadraticSum B (v k) (m k) ω) atTop (𝓝 1) ∧
      Tendsto (fun k => itoSum B (v k) (fun i => B (v k i)) (m k) ω)
        atTop (𝓝 (itoIntegral hB (brownianIntegrand hB 1) ω)) := by
  intro m v
  have hm (k : ℕ) : 0 < m k := by unfold m; positivity
  have ht (k : ℕ) : Monotone (v k) :=
    fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) zero_le
  have ha (k : ℕ) : v k 0 = 0 := by simp [v]
  have hb (k : ℕ) : v k (m k) = 1 := div_self (by exact_mod_cast (hm k).ne')
  have hs : Summable (fun k => ∑ i ∈ Finset.range (m k),
      ((v k (i + 1) : ℝ) - v k i) ^ 2) := by
    have H := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    refine H.congr fun k => ?_
    have hw (i : ℕ) : (v k (i + 1) : ℝ) - v k i = 1 / (m k : ℝ) := by
      simp [v, add_div]
    simp_rw [hw]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold m
    push_cast
    field_simp
  have hq := quadraticSum_tendsto_ae hB ht ha hb hs
  simpa using hq.and (brownianLeftSum_tendsto_ae hB ht ha hb hs)

/--
info: 'GimleLean.Probability.square_increment_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms square_increment_sum

/--
info: 'GimleLean.Probability.brownianLeftSum_tendsto_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianLeftSum_tendsto_ae

/--
info: 'GimleLean.Probability.brownian_square_ito'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_square_ito

/--
info: 'GimleLean.Probability.brownian_square_ito_version'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_square_ito_version

/--
info: 'GimleLean.Probability.brownian_square_ito_all'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_square_ito_all

end GimleLeanTest.Probability.BrownianSquare
