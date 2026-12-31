module

public import GimleLean.Probability.BrownianVariation

/-! Quadratic variation on deterministic grids. -/

@[expose] public section

namespace GimleLeanTest.Probability.BrownianVariation

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The empty sum vanishes pathwise. -/
example (t : ℕ → ℝ≥0) (ω : Ω) : quadraticSum B t 0 ω = 0 := by
  simp [quadraticSum]

/-- A repeated observation adds no error. The two positive widths are 1 and 2. -/
example (hB : IsPreBrownianReal B P) :
    let t := fun i : ℕ => if i = 0 then (0 : ℝ≥0) else if i ≤ 2 then 1 else 3
    (∫ ω, (quadraticSum B t 3 ω - 3) ^ 2 ∂P) = 10 := by
  intro t
  have ht : Monotone t := by
    intro i j h
    unfold t
    split_ifs <;> norm_num <;> omega
  have h := quadraticSum_error hB ht (n := 3)
  norm_num [Finset.sum_range_succ, t] at h
  exact h

/-- Elapsed time is independent of the starting time. -/
example (hB : IsPreBrownianReal B P) :
    (∫ ω, quadraticSum B (fun i => (i : ℝ≥0) + 2) 3 ω ∂P) = 3 := by
  have ht : Monotone (fun i : ℕ => (i : ℝ≥0) + 2) :=
    fun _ _ h => add_le_add_left (Nat.cast_le.mpr h) _
  rw [(quadraticSum_moments hB ht 3).2]
  norm_num

/-- On dyadic grids of the unit interval the error halves at each refinement. -/
example (hB : IsPreBrownianReal B P) (k : ℕ) :
    (∫ ω, (quadraticSum B (dyadicTime 1 k) (2 ^ k) ω - 1) ^ 2 ∂P) =
      2 * (1 / 2 : ℝ) ^ k := by
  simpa using quadraticSum_dyadic_error hB 1 k

/-- No independence between levels is needed for the almost sure conclusion. -/
example (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => quadraticSum B (dyadicTime 1 k) (2 ^ k) ω)
      atTop (𝓝 1) := by
  simpa using quadraticSum_dyadic_ae hB 1

/-- Keeping the same nontrivial interval cannot give convergence. -/
example (hB : IsPreBrownianReal B P) :
    ¬ Tendsto (fun _ : ℕ => ∫ ω, (quadraticSum B (fun i => (i : ℝ≥0)) 1 ω - 1) ^ 2 ∂P)
      atTop (𝓝 0) := by
  intro hl
  have ht : Monotone (fun i : ℕ => (i : ℝ≥0)) := fun _ _ h => Nat.cast_le.mpr h
  obtain ⟨δ, hd, hw⟩ := (quadraticSum_tendsto_meanSquare_iff hB
    (v := fun _ => fun i => (i : ℝ≥0)) (m := fun _ => 1) (a := 0) (b := 1)
    (fun _ => ht) (by simp) (by simp)).mp (by simpa using hl)
  obtain ⟨k, hk⟩ := (hd.eventually_lt_const zero_lt_one).exists
  exact hk.not_ge (by simpa using hw k 0 zero_lt_one)

/--
info: 'GimleLean.Probability.quadraticSum_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadraticSum_moments

/--
info: 'GimleLean.Probability.quadraticSum_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadraticSum_error

/--
info: 'GimleLean.Probability.ae_tendsto_of_summable_meanSquare'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ae_tendsto_of_summable_meanSquare

/--
info: 'GimleLean.Probability.quadraticSum_tendsto_meanSquare'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadraticSum_tendsto_meanSquare

/--
info: 'GimleLean.Probability.quadraticSum_tendsto_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadraticSum_tendsto_ae

/--
info: 'GimleLean.Probability.dyadicTime_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicTime_mono

/--
info: 'GimleLean.Probability.dyadicTime_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicTime_zero

/--
info: 'GimleLean.Probability.dyadicTime_end'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicTime_end

/--
info: 'GimleLean.Probability.dyadicTime_sum_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicTime_sum_sq

/--
info: 'GimleLean.Probability.quadraticSum_dyadic_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadraticSum_dyadic_error

/--
info: 'GimleLean.Probability.quadraticSum_dyadic_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadraticSum_dyadic_ae

/--
info: 'GimleLean.Probability.quadraticSum_tendsto_meanSquare_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadraticSum_tendsto_meanSquare_iff

end GimleLeanTest.Probability.BrownianVariation
