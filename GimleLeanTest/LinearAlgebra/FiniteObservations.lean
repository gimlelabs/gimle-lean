module

public import GimleLean.LinearAlgebra.FiniteObservations
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-! Boundary regressions for fixed-initial-state rational output equivalence.
The positive examples use Atlas's finite criterion to obtain an infinite theorem;
the negative examples expose initialization, horizon and readout mistakes. The
last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.LinearAlgebra.FiniteObservations

open Matrix
open GimleLean.LinearAlgebra.FiniteObservations
open scoped Matrix

def fibonacci : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 1], ![1, 0]]

-- Swap the visible coordinates and add an unobserved growing coordinate.
def extendedFibonacci : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![0, 1, 0], ![1, 1, 0], ![0, 0, 2]]

theorem fibonacci_equivalent :
    ∀ n, observation fibonacci ![0, 1] ![1, 0] n =
      observation extendedFibonacci ![1, 0, 1] ![0, 1, 0] n := by
  apply (observation_prefix_iff_all fibonacci ![0, 1] ![1, 0]
    extendedFibonacci ![1, 0, 1] ![0, 1, 0]).mp
  intro n hn
  interval_cases n <;> decide +kernel

theorem empty_equivalent
    (A B : Matrix (Fin 0) (Fin 0) ℚ) (x c u v : Fin 0 → ℚ) :
    ∀ n, observation A x c n = observation B u v n := by
  apply (observation_prefix_iff_all A x c B u v).mp
  intro n hn
  omega

def emptyMatrix : Matrix (Fin 0) (Fin 0) ℚ := fun i => Fin.elim0 i
def emptyVector : Fin 0 → ℚ := Fin.elim0

theorem one_empty_equivalent :
    ∀ n, observation (![![2]] : Matrix (Fin 1) (Fin 1) ℚ) ![0] ![1] n =
      observation emptyMatrix emptyVector emptyVector n := by
  apply (observation_prefix_iff_all (![![2]]) ![0] ![1]
    emptyMatrix emptyVector emptyVector).mp
  intro n hn
  interval_cases n
  decide +kernel

def hiddenGrowth : Matrix (Fin 2) (Fin 2) ℚ := ![![1 / 2, 0], ![0, 2]]

theorem hidden_output_equivalent :
    ∀ n, observation (![![1 / 2]] : Matrix (Fin 1) (Fin 1) ℚ) ![1] ![1] n =
      observation hiddenGrowth ![1, 1] ![1, 0] n := by
  apply (observation_prefix_iff_all (![![1 / 2]]) ![1] ![1]
    hiddenGrowth ![1, 1] ![1, 0]).mp
  intro n hn
  interval_cases n <;> decide +kernel

/-- The unobserved coordinate is exactly `2 ^ n`, despite output equivalence. -/
theorem hidden_state (n : ℕ) :
    (hiddenGrowth ^ n) *ᵥ ![1, 1] = ![(1 / 2 : ℚ) ^ n, (2 : ℚ) ^ n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i <;> simp [hiddenGrowth, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      pow_succ']

-- A changed observed initial value must fail already at time zero.
example : observation fibonacci ![1, 1] ![1, 0] 0 ≠
    observation extendedFibonacci ![1, 0, 1] ![0, 1, 0] 0 := by
  decide +kernel

-- Total dimension two: one matching observation is insufficient.
example : observation (![![0]] : Matrix (Fin 1) (Fin 1) ℚ) ![1] ![1] 0 =
    observation (![![1]] : Matrix (Fin 1) (Fin 1) ℚ) ![1] ![1] 0 := by
  decide +kernel

example : observation (![![0]] : Matrix (Fin 1) (Fin 1) ℚ) ![1] ![1] 1 ≠
    observation (![![1]] : Matrix (Fin 1) (Fin 1) ℚ) ![1] ![1] 1 := by
  decide +kernel

-- An asymmetric nilpotent transition tests the column-state convention.
def shiftThree : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0]]

theorem shift_prefix :
    ∀ n < 2, observation shiftThree ![1, 0, 0] ![0, 0, 1] n = 0 := by
  intro n hn
  interval_cases n <;> decide +kernel

theorem shift_distinguishes :
    observation shiftThree ![1, 0, 0] ![0, 0, 1] 2 = 1 := by
  decide +kernel

theorem shift_witness :
    ∃ n < 3, observation shiftThree ![1, 0, 0] ![0, 0, 1] n ≠
      observation emptyMatrix emptyVector emptyVector n := by
  exact observation_distinguishing_index shiftThree ![1, 0, 0] ![0, 0, 1]
    emptyMatrix emptyVector emptyVector ⟨2, by decide +kernel⟩

-- The distinguishing index is stated over any field, not only the rationals.
example {K : Type*} [Field K] (A : Matrix (Fin 1) (Fin 1) K) (x c : Fin 1 → K)
    (B : Matrix (Fin 0) (Fin 0) K) (u v : Fin 0 → K)
    (h : ∃ n, observation A x c n ≠ observation B u v n) :
    observation A x c 0 ≠ observation B u v 0 := by
  obtain ⟨n, hn, hne⟩ := observation_distinguishing_index A x c B u v h
  interval_cases n
  exact hne

/-- Outside the theorem's linear-readout hypotheses. -/
def nonlinearReadout (z : ℚ) : ℚ := (z - 1) * (z - 2)

theorem nonlinear_readout_control :
    (∀ n < 2, nonlinearReadout ((2 : ℚ) ^ n) = nonlinearReadout ((1 : ℚ) ^ n)) ∧
    nonlinearReadout ((2 : ℚ) ^ 2) ≠ nonlinearReadout ((1 : ℚ) ^ 2) := by
  constructor
  · intro n hn
    interval_cases n <;> decide +kernel
  · decide +kernel

/-- Affine updates must account for an additional homogeneous coordinate. -/
theorem affine_control :
    (∀ n < 2, ((fun z : ℚ => z + 1)^[n]) 1 = ((fun z : ℚ => 2 * z)^[n]) 1) ∧
    ((fun z : ℚ => z + 1)^[2]) 1 ≠ ((fun z : ℚ => 2 * z)^[2]) 1 := by
  constructor
  · intro n hn
    interval_cases n <;> decide +kernel
  · decide +kernel

/-! ### The axiom policy, asserted -/

/--
info: 'Module.End.observation_zero_of_prefix'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Module.End.observation_zero_of_prefix

/--
info: 'Matrix.observation_prefix_iff_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Matrix.observation_prefix_iff_all

/--
info: 'GimleLean.LinearAlgebra.FiniteObservations.observation_distinguishing_index'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms observation_distinguishing_index

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.fibonacci_equivalent'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fibonacci_equivalent

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.empty_equivalent'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms empty_equivalent

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.one_empty_equivalent'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms one_empty_equivalent

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.hidden_output_equivalent'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hidden_output_equivalent

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.hidden_state'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hidden_state

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.shift_prefix'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms shift_prefix

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.shift_distinguishes'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms shift_distinguishes

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.shift_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms shift_witness

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.nonlinear_readout_control'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms nonlinear_readout_control

/--
info: 'GimleLeanTest.LinearAlgebra.FiniteObservations.affine_control'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms affine_control

end GimleLeanTest.LinearAlgebra.FiniteObservations
