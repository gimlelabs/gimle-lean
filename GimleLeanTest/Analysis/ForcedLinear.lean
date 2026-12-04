module

public import GimleLean.Analysis.ForcedLinear

/-! Forced linear regressions. With `L = 0` and unit forcing, uniqueness pins
every forward solution from zero to the ramp `t`. A forcing that jumps at the
start is continuous on the half-line only, and still has a forward solution.
The last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Analysis.ForcedLinear
open GimleLean.Analysis.ForcedLinear

/-- The unit forcing. -/
def unit : ℝ → Fin 1 → ℝ := fun _ _ => 1

theorem ramp_solves (t : ℝ) (i : Fin 1) :
    HasDerivWithinAt (fun t => (fun _ : Fin 1 => t) i)
      (((0 : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ) ((fun _ : Fin 1 => t)) + unit t) i)
      (Set.Ici 0) t := by
  simpa [unit] using (hasDerivAt_id' t).hasDerivWithinAt

/-- Every forward solution of `x' = 1` from `0` is the ramp. -/
theorem ramp_unique (x : ℝ → Fin 1 → ℝ) (start : x 0 = 0)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (fun t => x t i)
      (((0 : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ) (x t) + unit t) i) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), x t = fun _ => t := by
  intro t ht
  exact unique_on 0 unit 0 x (fun t _ => t) (by rw [start]; rfl) hx
    (fun t _ i => ramp_solves t i) ht

/-- A forcing that jumps at the start: `1` from time `0` on, `0` before. -/
noncomputable def jump : ℝ → Fin 1 → ℝ := fun t _ => if 0 ≤ t then 1 else 0

theorem jump_continuousOn : ContinuousOn jump (Set.Ici 0) :=
  (continuousOn_const (c := fun _ : Fin 1 => (1 : ℝ))).congr fun t ht => by
    funext i
    simp [jump, Set.mem_Ici.mp ht]

theorem jump_not_continuous : ¬ Continuous jump := by
  intro h
  have left : Filter.Tendsto jump (nhdsWithin 0 (Set.Iio 0)) (nhds (fun _ => 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    funext i
    simp [jump, not_le.mpr (Set.mem_Iio.mp ht)]
  have at0 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
  have := congrFun (tendsto_nhds_unique left at0) 0
  simp [jump] at this

theorem jump_solution :
    ∃ state : ℝ → Fin 1 → ℝ, state 0 = 0 ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, HasDerivWithinAt (fun t => state t i)
        (((0 : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ) (state t) + jump t) i) (Set.Ici 0) t :=
  exists_solution_on 0 jump 0 jump_continuousOn 0

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Analysis.ForcedLinear.exists_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_solution

/--
info: 'GimleLean.Analysis.ForcedLinear.exists_solution_on'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_solution_on

/--
info: 'GimleLean.Analysis.ForcedLinear.unique_on'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms unique_on

/--
info: 'GimleLeanTest.Analysis.ForcedLinear.ramp_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ramp_unique

/--
info: 'GimleLeanTest.Analysis.ForcedLinear.jump_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms jump_solution

end GimleLeanTest.Analysis.ForcedLinear
