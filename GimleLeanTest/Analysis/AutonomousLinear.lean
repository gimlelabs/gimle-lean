module

public import GimleLean.Analysis.AutonomousLinear

/-! Autonomous linear regressions. A rational matrix acts by exact row sums;
the zero operator's exponential solution is constant; and uniqueness pins every
forward solution of `x' = 0` to its initial value. The derivative of the
exponential solution is also checked against the generic forward existence
statement. The last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Analysis.AutonomousLinear
open GimleLean.Analysis.AutonomousLinear

/-- The damped rotation `[[-1, 2], [-1, -1]]` applied to `e₁`. -/
example : rationalOperator ![![-1, 2], ![-1, -1]] ![1, 0] = ![-1, -1] := by
  funext i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The zero operator leaves every initial value in place. -/
theorem zero_solution {n : Nat} (start t : ℝ) (initial : Fin n → ℝ) :
    solution 0 start initial t = initial := by
  simp [solution, NormedSpace.exp_zero]

/-- Every forward solution of `x' = 0` is constant on the half-line. -/
theorem zero_unique {n : Nat} (start : ℝ) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t ∈ Set.Ici start, ∀ i,
      HasDerivWithinAt (fun t => x t i)
        (((0 : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (x t)) i) (Set.Ici start) t) :
    ∀ t ∈ Set.Ici start, x t = x start := by
  intro t ht
  refine unique_on 0 start x (fun _ => x start) rfl hx ?_ ht
  intro t _ i
  simpa using hasDerivWithinAt_const t (Set.Ici start) (x start i)

/-- The exponential solution is a witness of `exists_solution`. -/
example {n : Nat} (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (start : ℝ) (initial : Fin n → ℝ) :
    ∃ state : ℝ → Fin n → ℝ, state start = initial ∧
      ∀ t ∈ Set.Ici start, ∀ i,
        HasDerivWithinAt (fun t => state t i) (L (state t) i) (Set.Ici start) t :=
  exists_solution L start initial

/-! ### Axioms -/

/--
info: 'GimleLean.Analysis.AutonomousLinear.rationalOperator_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Analysis.AutonomousLinear.rationalOperator_apply
/--
info: 'GimleLean.Analysis.AutonomousLinear.solution_initial'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Analysis.AutonomousLinear.solution_initial
/--
info: 'GimleLean.Analysis.AutonomousLinear.solution_hasDerivAt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Analysis.AutonomousLinear.solution_hasDerivAt
/--
info: 'GimleLean.Analysis.AutonomousLinear.exists_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Analysis.AutonomousLinear.exists_solution
/--
info: 'GimleLean.Analysis.AutonomousLinear.unique_on'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Analysis.AutonomousLinear.unique_on
/--
info: 'GimleLeanTest.Analysis.AutonomousLinear.zero_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLeanTest.Analysis.AutonomousLinear.zero_unique

end GimleLeanTest.Analysis.AutonomousLinear
