module

public import GimleLean.Probability.WeightedVariation

/-! Continuously weighted Brownian quadratic sums. -/

@[expose] public section

namespace GimleLeanTest.Probability.WeightedVariation

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Weighting by elapsed time integrates t over the unit interval. -/
example (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (2 ^ k),
      (dyadicTime 1 k i : ℝ) *
        (B (dyadicTime 1 k (i + 1)) ω - B (dyadicTime 1 k i) ω) ^ 2)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  filter_upwards [dyadic_weighted_variation hB 1] with ω hw
  have h := hw (fun p => p.1) continuous_fst (fun k i => (dyadicTime 1 k i : ℝ))
    (fun k i => (dyadicTime 1 k i : ℝ))
    (fun k i => ⟨le_rfl, NNReal.coe_le_coe.mpr (dyadicTime_mono 1 k (Nat.le_succ i))⟩)
    (fun k i => ⟨le_rfl, NNReal.coe_le_coe.mpr (dyadicTime_mono 1 k (Nat.le_succ i))⟩)
  norm_num [integral_id] at h
  exact h

/-- Opposite endpoints in the same cell give the integral of t². -/
example (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (2 ^ k),
      (dyadicTime 1 k i : ℝ) * (dyadicTime 1 k (i + 1) : ℝ) *
        (B (dyadicTime 1 k (i + 1)) ω - B (dyadicTime 1 k i) ω) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  filter_upwards [dyadic_weighted_variation hB 1] with ω hw
  have h := hw (fun p => p.1 * p.2) (continuous_fst.mul continuous_snd)
    (fun k i => (dyadicTime 1 k i : ℝ)) (fun k i => (dyadicTime 1 k (i + 1) : ℝ))
    (fun k i => ⟨le_rfl, NNReal.coe_le_coe.mpr (dyadicTime_mono 1 k (Nat.le_succ i))⟩)
    (fun k i => ⟨NNReal.coe_le_coe.mpr (dyadicTime_mono 1 k (Nat.le_succ i)), le_rfl⟩)
  have he : (∫ s in (0 : ℝ)..((1 : ℝ≥0) : ℝ), s * s) = 1 / 3 := by
    simp_rw [← sq]
    norm_num [integral_pow]
  rw [he] at h
  exact h

/--
info: 'GimleLean.Probability.dyadicTime_refine'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicTime_refine

/--
info: 'GimleLean.Probability.dyadic_weighted_variation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadic_weighted_variation

end GimleLeanTest.Probability.WeightedVariation
