module

public import GimleLean.Probability.BrownianStep

/-! Examples of finite Brownian stochastic integrals. -/

@[expose] public section

namespace GimleLeanTest.Probability.BrownianStep

open MeasureTheory ProbabilityTheory GimleLean.Probability
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

example (t : ℕ → ℝ≥0) (H : ℕ → Ω → ℝ) (ω : Ω) : itoSum B t H 0 ω = 0 := by
  simp [itoSum]

example (s : ℝ≥0) (H : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    itoSum B (fun _ => s) H n ω = 0 := by
  simp [itoSum]

/-- On a unit grid, the left-endpoint Brownian weight is random and unbounded. -/
example (hB : IsPreBrownianReal B P) :
    (∫ ω, (itoSum B (fun i => i) (fun i => B i) 3 ω) ^ 2 ∂P) = 3 := by
  rw [itoSum_isometry hB (by intro i j h; exact Nat.cast_le.mpr h)
    (fun i _ => brownianPast_eval B le_rfl)
    (fun i _ => (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)]
  have he (i : ℝ≥0) : (∫ ω, (B i ω) ^ 2 ∂P) = (i : ℝ) := by
    have := (hB.hasLaw_eval i).isProbabilityMeasure
    have v := variance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval i).memLp_two
    rw [(hB.hasLaw_eval i).variance_eq, variance_id_gaussianReal, hB.integral_eval] at v
    simpa using v.symm
  simp_rw [he]
  norm_num [Finset.sum_range_succ]

/-- Splitting a holding interval leaves the payoff unchanged, path by path. -/
example (t : ℕ → ℝ≥0) (X : Ω → ℝ) :
    itoSum B (fun i => t (2 * i)) (fun _ => X) 1 = itoSum B t (fun _ => X) 2 := by
  exact itoSum_refine (r := fun i => 2 * i)
    (by intro i j h; exact Nat.mul_le_mul_left 2 h) rfl
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)

/-- Crossing a coarse boundary changes the fine-grid weight at the right index. -/
example (t : ℕ → ℝ≥0) (H : ℕ → Ω → ℝ) :
    itoSum B (fun i => t (2 * i)) H 2 = itoSum B t (fun j => H (j / 2)) 4 := by
  refine itoSum_refine (r := fun i => 2 * i)
    (by intro i j h; exact Nat.mul_le_mul_left 2 h) rfl (fun _ _ => rfl) ?_
  intro i _ j hj
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
  change 2 * i ≤ j at hl
  change j < 2 * (i + 1) at hu
  exact congrArg H (show j / 2 = i by omega)

/-- A signed position on a grid with a repeated mark. -/
example (hB : IsPreBrownianReal B P) :
    let t := fun i : ℕ => if i = 0 then (0 : ℝ≥0) else 2
    (∫ ω, (itoSum B t (fun _ _ => -1) 2 ω - itoSum B t (fun _ _ => 2) 2 ω) ^ 2 ∂P) =
      18 := by
  intro t
  have ht : Monotone t := by
    intro i j h
    unfold t
    split_ifs <;> first | exact le_rfl | positivity | omega
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [itoSum_sub_isometry hB ht (fun _ _ => measurable_const) (fun _ _ => memLp_const _)
    (fun _ _ => measurable_const) (fun _ _ => memLp_const _)]
  norm_num [Finset.sum_range_succ, t]

/-- The gap from the zero position has squared L² norm four on [0,1] and [1,4]
when the position is one on both intervals. -/
example [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P) :
    let t := fun i : ℕ => (i : ℝ≥0) ^ 2
    let ht : Monotone t := fun _ _ h => pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h) 2
    dist (itoSumL2 hB ht (n := 2) (H := fun _ _ => 1) (fun _ _ => measurable_const)
      (fun _ _ => memLp_const _))
      (itoSumL2 hB ht (n := 2) (H := fun _ _ => 0) (fun _ _ => measurable_const)
        (fun _ _ => MemLp.zero')) ^ 2 = 4 := by
  intro t ht
  rw [dist_itoSumL2_sq]
  norm_num [Finset.sum_range_succ, t]

/--
info: 'GimleLean.Probability.brownianPast_eval'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianPast_eval

/--
info: 'GimleLean.Probability.brownianPast_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownianPast_mono

/--
info: 'GimleLean.Probability.itoSum_refine'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoSum_refine

/--
info: 'GimleLean.Probability.indepFun_brownian_increment'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms indepFun_brownian_increment

/--
info: 'GimleLean.Probability.itoSum_measurable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoSum_measurable

/--
info: 'GimleLean.Probability.itoSum_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoSum_moments

/--
info: 'GimleLean.Probability.itoSum_isometry'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoSum_isometry

/--
info: 'GimleLean.Probability.itoSum_sub_isometry'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoSum_sub_isometry

/--
info: 'GimleLean.Probability.dist_itoSumL2_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dist_itoSumL2_sq

end GimleLeanTest.Probability.BrownianStep
