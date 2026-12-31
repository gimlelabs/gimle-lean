module

public import GimleLean.Probability.BrownianIntegrand

/-! Exact mean-square error for Brownian left sums. -/

@[expose] public section

namespace GimleLeanTest.Probability.BrownianIntegrand

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The mesh widths 1, 0, 2 give squared error (1 + 0 + 4)/2. -/
example (hB : IsPreBrownianReal B P) :
    let t := fun i : ℕ => if i = 0 then (0 : ℝ≥0) else if i ≤ 2 then 1 else 3
    let ht : Monotone t := by
      intro i j h
      unfold t
      split_ifs <;> norm_num <;> omega
    dist (itoIntegral hB (brownianIntegrand hB 3)) (brownianLeftSum hB ht 3) ^ 2 = 5 / 2 := by
  intro t ht
  rw [brownianLeftSum_error hB ht (by simp [t]) (by norm_num [t])]
  norm_num [Finset.sum_range_succ, t]

/-- Two equal steps on [0,1] attain the sharp lower bound. -/
example (hB : IsPreBrownianReal B P) :
    let t := fun i : ℕ => (i : ℝ≥0) / 2
    let ht : Monotone t := fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) zero_le
    dist (itoIntegral hB (brownianIntegrand hB 1)) (brownianLeftSum hB ht 2) ^ 2 = 1 / 4 := by
  intro t ht
  have he := (brownianLeftSum_optimal hB (n := 2) (T := 1) ht
    (by simp [t]) (by norm_num [t]) (by decide)).2
  have hu : ∀ i < (2 : ℕ), (t (i + 1) : ℝ) - t i = (1 : ℝ) / (2 : ℕ) := by
    intro i hi
    norm_num [t]
    ring
  convert he.mpr hu using 1
  norm_num

/-- At time zero even the empty sum is exact. -/
example (hB : IsPreBrownianReal B P) :
    dist (itoIntegral hB (brownianIntegrand hB 0))
      (brownianLeftSum hB (t := fun _ => 0) monotone_const 0) = 0 := by
  have h := brownianLeftSum_error hB (n := 0) (t := fun _ => 0) monotone_const rfl rfl
  simpa using h

/--
info: 'GimleLean.Probability.brownianPath_memLp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianPath_memLp

/--
info: 'GimleLean.Probability.brownianPath_mem_itoSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianPath_mem_itoSpace

/--
info: 'GimleLean.Probability.brownianIntegrand_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianIntegrand_ae

/--
info: 'GimleLean.Probability.brownianIntegral_second'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianIntegral_second

/--
info: 'GimleLean.Probability.brownianLeftSum_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianLeftSum_error

/--
info: 'GimleLean.Probability.brownianLeftSum_excess'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianLeftSum_excess

/--
info: 'GimleLean.Probability.brownianLeftSum_optimal'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianLeftSum_optimal

end GimleLeanTest.Probability.BrownianIntegrand
