module

public import GimleLean.Probability.AdditiveLangevin

/-! The barrier applies to any solution driven by the specified Brownian motion. -/

@[expose] public section

namespace GimleLeanTest.Probability.AdditiveLangevin

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B X : ℝ≥0 → Ω → ℝ}

/-- The constructed path has zero probability of a positive hit at time zero. -/
example (hB : IsBrownianReal B P) (σ : ℝ) :
    P {ω | ∃ t : ℝ≥0, t ≤ 0 ∧ 1 ≤ |σ * ouResponse 1 (fun s => B s ω) t|} = 0 := by
  simpa using (ou_path_safety hB zero_le_one σ 0 zero_lt_one).2

/-- At volatility one half, the constructed response has crossing probability at most 1/4. -/
example (hB : IsBrownianReal B P) :
    P {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ 1 ≤ |(1 / 2 : ℝ) * ouResponse 1 (fun s => B s ω) t|} ≤
      ENNReal.ofReal (1 / 4) := by
  have h := (ou_path_safety hB zero_le_one (1 / 2) 1 zero_lt_one).2
  norm_num at h ⊢
  exact h

example (hB : IsBrownianReal B P)
    (hs : ∀ᵐ ω ∂P, SolvesOU 1 (1 / 2) (fun t => B t ω) (fun t => X t ω)) :
    ENNReal.ofReal (3 / 4) ≤ P {ω | ∀ t : ℝ≥0, t ≤ 1 → |X t ω| < 1} := by
  have := (hB.hasLaw_sub 1 0).isProbabilityMeasure
  obtain ⟨hm, hp⟩ := ou_safety_of_solution hB zero_le_one hs 1 zero_lt_one
  have h := tsub_le_tsub_left hp 1
  rw [← prob_compl_eq_one_sub₀ hm, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)] at h
  norm_num [Set.compl_ofPred, not_exists, not_and, not_le] at h ⊢
  exact h

example (hB : IsBrownianReal B P) (T : ℝ≥0)
    (hs : ∀ᵐ ω ∂P, SolvesOU 1 0 (fun t => B t ω) (fun t => X t ω)) :
    P {ω | ∃ t ≤ T, 1 ≤ |X t ω|} = 0 := by
  simpa using (ou_safety_of_solution hB zero_le_one hs T zero_lt_one).2

/-- At zero mean reversion the initial offset cancels, even for w(0) ≠ 0. -/
example {w x : ℝ≥0 → ℝ} (hw : Continuous w) (σ : ℝ) :
    SolvesOU 0 σ w x ↔ x = fun t => σ * (w t - w 0) := by
  simp only [solvesOU_iff hw le_rfl, ouResponse, zero_mul, sub_zero]

example (hB : IsBrownianReal B P)
    (hs : ∀ᵐ ω ∂P, SolvesOU 1 (-2) (fun t => B t ω) (fun t => X t ω)) :
    P {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ 4 ≤ |X t ω|} ≤ ENNReal.ofReal (1 / 4) := by
  have h := (ou_safety_of_solution hB zero_le_one hs 1 (by norm_num : (0 : ℝ) < 4)).2
  norm_num at h ⊢
  exact h

/--
info: 'GimleLean.Probability.additive_euler_approx'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms additive_euler_approx

/--
info: 'GimleLean.Probability.additive_euler_limit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms additive_euler_limit

/--
info: 'GimleLean.Probability.ouResponse_solves'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ouResponse_solves

/--
info: 'GimleLean.Probability.solvesOU_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms solvesOU_iff

/--
info: 'GimleLean.Probability.ou_existsUnique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ou_existsUnique

/--
info: 'GimleLean.Probability.ou_path_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ou_path_safety

/--
info: 'GimleLean.Probability.ou_safety_of_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ou_safety_of_solution

end GimleLeanTest.Probability.AdditiveLangevin
