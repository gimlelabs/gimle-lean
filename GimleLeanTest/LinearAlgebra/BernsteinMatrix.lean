module

public import GimleLean.LinearAlgebra.BernsteinMatrix
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! Regressions for tensor Bernstein positivity: both closed endpoints, a basis
value outside the box, rejected square data, both tensor axes, and binding a
separately stated target matrix. The last section asserts the axiom policy with
`#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.LinearAlgebra.BernsteinMatrix
open GimleLean.LinearEnergy GimleLean.LinearAlgebra.BernsteinMatrix

-- Both closed endpoints of [0, 1] are included.
example : basis 3 0 (0 : ℝ) = 1 := by norm_num [basis]
example : basis 3 3 (1 : ℝ) = 1 := by norm_num [basis]
example : basis 0 0 (0 : ℝ) = 1 := by norm_num [basis]

-- A mixed-sign basis outside the box cannot support a global positivity claim.
example : basis 1 0 (2 : ℝ) < 0 := by norm_num [basis]

def square : WeightedSquares 2 where
  count := 1
  weight := ![1]
  vector := ![![1, 1]]

example : square.Represents ![![1, 1], ![1, 1]] := by
  unfold WeightedSquares.Represents
  decide +kernel

-- Check every entry: retaining diagonals but changing a cross term is invalid.
example : ¬ square.Represents ![![1, 0], ![1, 1]] := by
  unfold WeightedSquares.Represents
  decide +kernel

-- Negative weights cannot be silently admitted, even for a zero vector.
def negative : WeightedSquares 1 where
  count := 1
  weight := ![-1]
  vector := ![![0]]
example : ¬ negative.Represents 0 := by
  unfold WeightedSquares.Represents
  decide +kernel

example (s u : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : Fin 2 → ℝ) :
    0 ≤ tensorQuadratic (fun (_ : Fin 3) (_ : Fin 2) => square.matrix) s u x := by
  apply tensor_nonnegative (certificates := fun _ _ => square) _ hs hu
  intro i j
  unfold WeightedSquares.Represents
  decide +kernel

-- Vary both tensor axes, so accidentally dropping either sum changes the value.
def varying (i j : Fin 2) : QMatrix 1 := ![![(1 + i.val + 2*j.val : ℚ)]]
def varyingSquares (i j : Fin 2) : WeightedSquares 1 where
  count := 1
  weight := ![(1 + i.val + 2*j.val : ℚ)]
  vector := ![![1]]
theorem varying_valid : ∀ i j, (varyingSquares i j).Represents (varying i j) := by
  unfold WeightedSquares.Represents
  decide +kernel
example : tensorQuadratic varying (1/2) (1/4) ![1] = 2 := by
  norm_num [tensorQuadratic, basis, varying, quadratic, realMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
example (s u : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : Fin 1 → ℝ) :
    0 ≤ tensorQuadratic varying s u x :=
  tensor_nonnegative varyingSquares varying_valid hs hu x


/-! ### Binding a target matrix to its Bernstein form -/

-- A target identity is an independent obligation, even with valid square data.
example (s u : ℝ) :
    tensorMatrix (fun (_ : Fin 1) (_ : Fin 1) => (![![1]] : QMatrix 1)) s u 0 0 = 1 := by
  norm_num [tensorMatrix, basis, Fin.sum_univ_succ]

example : (0 : Fin 1 → Fin 1 → ℝ) ≠
    tensorMatrix (fun (_ : Fin 1) (_ : Fin 1) => (![![1]] : QMatrix 1)) 0 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num [tensorMatrix, basis, Fin.sum_univ_succ] at this

-- Vary both axes and bind a separately stated affine target.

theorem varying_binding (s u : ℝ) :
    (![![1+s+2*u]] : Fin 1 → Fin 1 → ℝ) = tensorMatrix varying s u := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [tensorMatrix, basis, varying, Fin.sum_univ_succ]
  ring

example (s u : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : Fin 1 → ℝ) :
    0 ≤ matrixForm (![![1+s+2*u]]) x :=
  target_nonnegative varyingSquares varying_valid (varying_binding s u) hs hu x

-- Omitting the parameter contribution cannot satisfy the same binding.
example : (![![3/2]] : Fin 1 → Fin 1 → ℝ) ≠ tensorMatrix varying (1/2) (1/4) := by
  rw [← varying_binding]
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num at this

-- A nonsymmetric matrix retains both cross terms.
example (x y : ℝ) : matrixForm (![![1, 2], ![3, 4]]) ![x,y] =
    x^2 + 5*x*y + 4*y^2 := by
  simp [matrixForm, Fin.sum_univ_succ]
  ring


/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.LinearAlgebra.BernsteinMatrix.tensor_nonnegative'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tensor_nonnegative

/--
info: 'GimleLean.LinearAlgebra.BernsteinMatrix.quadratic_scale'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadratic_scale

/--
info: 'GimleLean.LinearAlgebra.BernsteinMatrix.cubic_identity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cubic_identity

/--
info: 'GimleLean.LinearAlgebra.BernsteinMatrix.tensor_matrixForm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tensor_matrixForm

/--
info: 'GimleLean.LinearAlgebra.BernsteinMatrix.target_nonnegative'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms target_nonnegative

/--
info: 'GimleLeanTest.LinearAlgebra.BernsteinMatrix.varying_valid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms varying_valid

/--
info: 'GimleLeanTest.LinearAlgebra.BernsteinMatrix.varying_binding'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms varying_binding

end GimleLeanTest.LinearAlgebra.BernsteinMatrix
