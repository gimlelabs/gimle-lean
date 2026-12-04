module

public import GimleLean.Analysis.QuadraticTrapping
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! Quadratic trapping regressions.

A contraction `x' = −x` in the plane is trapped in the unit disc by a weighted
sum of squares with a global decrease. The scalar field `x' = −x + x³` has
equilibria at `±1`, so no global decrease can hold for a level below them; on the
sublevel `x² ≤ 1/4` the quadratic `x²` decreases, which gives a unique forward
solution from inside it that stays there. The orbital derivative of the weighted
sum of squares is checked at one point. The last section asserts the axiom policy
with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Analysis.QuadraticTrapping
open GimleLean.Nonlinear GimleLean.Analysis.QuadraticTrapping Set

/-! ### A global decrease in the plane -/

noncomputable def unitDisc : Trapping 2 where
  weights := fun _ => 1
  centre := 0
  alpha := 2
  inner := 0
  bound := 1
  radius := 1
  weights_pos := fun _ => one_pos
  alpha_pos := two_pos
  margin := one_pos
  radius_nonneg := zero_le_one
  covers := fun _ => by norm_num

def contraction : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => -x

theorem contraction_decrease (x : Fin 2 → ℝ) :
    unitDisc.rate contraction x ≤ unitDisc.alpha * (unitDisc.inner - unitDisc.energy x) := by
  simp only [Trapping.rate, Trapping.energy, unitDisc, contraction, Fin.sum_univ_two,
    Pi.neg_apply, Pi.zero_apply]
  nlinarith

theorem unitDisc_fderiv : fderiv ℝ unitDisc.energy ![1, 2] ![3, 4] = 22 := by
  rw [weighted_fderiv]
  simp [unitDisc, Fin.sum_univ_two]
  norm_num

theorem contraction_solution :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![1 / 2, 1 / 2] ∧
      ∀ t ∈ Ici 0, ∀ i, HasDerivWithinAt (fun t => x t i) (contraction (x t) i) (Ici 0) t :=
  weighted_exists_solution unitDisc contraction (by unfold contraction; fun_prop)
    contraction_decrease 0 _ (by norm_num [Trapping.energy, unitDisc, Fin.sum_univ_two])

/-! ### A decrease on the sublevel only -/

noncomputable def nearOrigin : LocalTrapping 1 where
  matrix := fun _ _ => 1
  centre := 0
  alpha := 1
  inner := 0
  bound := 1 / 4
  radius := 1 / 2
  lower := 1
  symm := fun _ _ => rfl
  lower_pos := one_pos
  coercive := fun y => by simp [sq]
  alpha_pos := one_pos
  margin := by norm_num
  radius_nonneg := by norm_num
  covers := by norm_num

/-- `x' = −x + x³`: equilibria at `0` and `±1`. -/
def cubic : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => -x 0 + x 0 ^ 3

theorem cubic_smooth : ContDiff ℝ 1 cubic :=
  contDiff_pi.mpr fun _ => by unfold cubic; fun_prop

theorem cubic_decreases : nearOrigin.Decreases cubic := by
  intro x hx
  simp only [LocalTrapping.energy, LocalTrapping.rate, nearOrigin, cubic, Fin.sum_univ_one,
    Pi.zero_apply, sub_zero, one_mul] at hx ⊢
  nlinarith [mul_nonneg (mul_self_nonneg (x 0)) (sub_nonneg.mpr hx)]

/-- At the equilibrium `1` the rate is zero while `α (C' − V) = −1`. -/
theorem cubic_not_global :
    ¬ ∀ x, nearOrigin.rate cubic x ≤
      nearOrigin.alpha * (nearOrigin.inner - nearOrigin.energy x) := by
  intro h
  have := h fun _ => 1
  norm_num [LocalTrapping.energy, LocalTrapping.rate, nearOrigin, cubic] at this

theorem cubic_initial : nearOrigin.energy (fun _ => 1 / 4) ≤ nearOrigin.bound := by
  norm_num [LocalTrapping.energy, nearOrigin]

theorem cubic_solution :
    ∃ x : ℝ → Fin 1 → ℝ, x 0 = (fun _ => 1 / 4) ∧
      ∀ t ∈ Ici 0, ∀ i, HasDerivWithinAt (fun t => x t i) (cubic (x t) i) (Ici 0) t :=
  quadratic_exists_solution nearOrigin cubic cubic_smooth cubic_decreases 0 _ cubic_initial

/-- Every forward solution from `1/4` stays in `x² ≤ 1/4`, and any two agree. -/
theorem cubic_trapped (x y : ℝ → Fin 1 → ℝ) (hx0 : x 0 = fun _ => 1 / 4)
    (hy0 : y 0 = fun _ => 1 / 4)
    (hx : ∀ t ∈ Ici 0, ∀ i, HasDerivWithinAt (fun t => x t i) (cubic (x t) i) (Ici 0) t)
    (hy : ∀ t ∈ Ici 0, ∀ i, HasDerivWithinAt (fun t => y t i) (cubic (y t) i) (Ici 0) t) :
    (∀ t ∈ Ici 0, nearOrigin.energy (x t) ≤ 1 / 4) ∧ EqOn x y (Ici 0) :=
  ⟨quadratic_invariant nearOrigin cubic cubic_decreases 0 x hx (by rw [hx0]; exact cubic_initial),
    quadratic_unique nearOrigin cubic cubic_smooth cubic_decreases 0 hx hy (hx0.trans hy0.symm)
      (by rw [hx0]; exact cubic_initial)⟩

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Analysis.QuadraticTrapping.weighted_fderiv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms weighted_fderiv

/--
info: 'GimleLean.Analysis.QuadraticTrapping.weighted_exists_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms weighted_exists_solution

/--
info: 'GimleLean.Analysis.QuadraticTrapping.quadratic_invariant'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadratic_invariant

/--
info: 'GimleLean.Analysis.QuadraticTrapping.quadratic_exists_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadratic_exists_solution

/--
info: 'GimleLean.Analysis.QuadraticTrapping.quadratic_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadratic_unique

/--
info: 'GimleLean.Nonlinear.Trapping.clamped_solution_on'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Trapping.clamped_solution_on

/--
info: 'GimleLean.Nonlinear.Trapping.clamped_unique_on'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Trapping.clamped_unique_on

/--
info: 'GimleLean.Nonlinear.LocalTrapping.energy_hasDerivWithinAt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LocalTrapping.energy_hasDerivWithinAt

/--
info: 'GimleLeanTest.Analysis.QuadraticTrapping.cubic_trapped'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_trapped

/--
info: 'GimleLeanTest.Analysis.QuadraticTrapping.contraction_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contraction_solution

end GimleLeanTest.Analysis.QuadraticTrapping
