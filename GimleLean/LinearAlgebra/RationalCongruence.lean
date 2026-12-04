/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.LinearAlgebra.RationalQuadraticForm
public import MathlibExt.LinearAlgebra.Matrix.DiagonalDominance
public import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rational congruence certificates for nonnegative quadratic forms

A symmetric rational matrix whose diagonal entries dominate the absolute row
sums of its off-diagonal entries has a nonnegative real quadratic form
(`nonnegative_of_diagonallyDominant`). The dominance is weak, so zero
eigenvalues are allowed. The criterion itself is Atlas's
`Matrix.posSemidef_of_diagonallyDominant` for real symmetric matrices, applied
to the exact real cast; it is not proved again here.

An invertible change of coordinates `Q` preserves the conclusion: if `QᵀMQ` is
diagonally dominant then the form of `M` is nonnegative. The congruence identity
`quadratic_transform` is Atlas's `quadForm_congr` on the real cast. Invertibility is
supplied either by an explicit right inverse (`nonnegative_of_inverse`) or by an
upper triangular `Q` with nonzero diagonal (`nonnegative_of_upperTriangular`),
which needs no inverse data. `integer_scaled_nonnegative` states the triangular
case for integer matrices with a positive common denominator.

All hypotheses are exact rational or integer checks. No numerical inverse and no
floating-point eigenvalue computation is trusted.
-/

@[expose] public section

namespace GimleLean.LinearAlgebra.RationalCongruence
open LinearEnergy
open scoped Matrix

/-- Matrix operations use matrix multiplication, not pointwise function multiplication. -/
abbrev RationalMatrix (n : Nat) := Matrix (Fin n) (Fin n) ℚ

/-- Symmetry checked entry by entry over the rationals. -/
def Symmetric {n : Nat} (M : RationalMatrix n) : Prop := ∀ i j, M i j = M j i

/-- Weak row dominance, allowing zero eigenvalues. -/
def DiagonallyDominant {n : Nat} (M : RationalMatrix n) : Prop :=
  ∀ i, (∑ j, if i = j then 0 else |M i j|) ≤ M i i

/-- Exact change of coordinates, without modifying the target matrix. -/
def transform {n : Nat} (Q M : RationalMatrix n) : RationalMatrix n := Q.transpose * M * Q

/-- The elementary row-dominance bound is sound for every dimension. This is
Atlas's `Matrix.posSemidef_of_diagonallyDominant` read on the exact real cast. -/
theorem nonnegative_of_diagonallyDominant {n : Nat} {M : RationalMatrix n}
    (hs : Symmetric M) (hd : DiagonallyDominant M) (x : Fin n → ℝ) :
    0 ≤ quadratic M x := by
  have hherm : (realMatrix M).IsHermitian := by
    ext i j
    simp [realMatrix, hs j i]
  have hrow (i : Fin n) :
      (∑ j, if i = j then 0 else |realMatrix M i j|) ≤ realMatrix M i i := by
    have he (j : Fin n) : (if i = j then 0 else |realMatrix M i j|) =
        ((if i = j then 0 else |M i j| : ℚ) : ℝ) := by
      by_cases h : i = j <;> simp [realMatrix, h]
    simp_rw [he]
    change _ ≤ ((M i i : ℚ) : ℝ)
    exact_mod_cast hd i
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (Matrix.posSemidef_of_diagonallyDominant hherm hrow)).2 x
  simpa only [quadratic, star_trivial] using h

@[simp] theorem realMatrix_mul {n : Nat} (A B : RationalMatrix n) :
    realMatrix (A * B) = realMatrix A * realMatrix B := by
  ext i j
  simp [realMatrix, Matrix.mul_apply]

@[simp] theorem realMatrix_transpose {n : Nat} (A : RationalMatrix n) :
    realMatrix A.transpose = (realMatrix A).transpose := rfl

/-- Congruence has exactly the intended real quadratic semantics. -/
theorem quadratic_transform {n : Nat} (Q M : RationalMatrix n) (x : Fin n → ℝ) :
    quadratic (transform Q M) x = quadratic M ((realMatrix Q).mulVec x) := by
  simpa only [quadratic, transform, realMatrix_mul, realMatrix_transpose,
    MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence.quadForm] using
    MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence.quadForm_congr
      (realMatrix M) (realMatrix Q) x

theorem transform_symmetric {n : Nat} {M : RationalMatrix n} (hs : Symmetric M)
    (Q : RationalMatrix n) : Symmetric (transform Q M) := by
  have hm : M.transpose = M := Matrix.ext fun i j => hs j i
  have ht : (transform Q M).transpose = transform Q M := by
    simp [transform, Matrix.transpose_mul, hm, Matrix.mul_assoc]
  intro i j
  exact congrFun (congrFun ht j) i

/-- A supplied right inverse is an alternative explicit invertibility witness. -/
theorem nonnegative_of_inverse {n : Nat} (M Q S : RationalMatrix n)
    (hs : Symmetric M) (hinv : Q * S = 1)
    (hd : DiagonallyDominant (transform Q M)) (x : Fin n → ℝ) :
    0 ≤ quadratic M x := by
  have hinv' : realMatrix Q * realMatrix S = 1 := by
    rw [← realMatrix_mul, hinv]
    ext i j
    by_cases h : i = j <;> simp [realMatrix, Matrix.one_apply, h]
  obtain ⟨y, rfl⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨realMatrix S, hinv'⟩ x
  rw [← quadratic_transform]
  exact nonnegative_of_diagonallyDominant (transform_symmetric hs Q) hd y

/-- Upper triangular bases with nonzero diagonals require no inverse data. -/
theorem nonnegative_of_upperTriangular {n : Nat} (M Q : RationalMatrix n)
    (hs : Symmetric M) (htri : Q.IsUpperTriangular) (hdiag : ∀ i, Q i i ≠ 0)
    (hd : DiagonallyDominant (transform Q M)) (x : Fin n → ℝ) :
    0 ≤ quadratic M x := by
  have ht : (realMatrix Q).IsUpperTriangular := by
    intro i j h
    simp [realMatrix, htri h]
  have hdet : (realMatrix Q).det ≠ 0 := ht.det_ne_zero_iff.mpr (fun i => by
    simpa [Matrix.diag, realMatrix] using (Rat.cast_ne_zero.mpr (hdiag i) :
      (Q i i : ℝ) ≠ 0))
  have hu : IsUnit (realMatrix Q) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨y, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu x
  rw [← quadratic_transform]
  exact nonnegative_of_diagonallyDominant (transform_symmetric hs Q) hd y

/-- Exact entrywise inclusion of an integer matrix into the rational matrices. -/
def integerMatrix {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) : RationalMatrix n :=
  fun i j => A i j

@[simp] theorem integerMatrix_mul {n : Nat} (A B : Matrix (Fin n) (Fin n) ℤ) :
    integerMatrix (A * B) = integerMatrix A * integerMatrix B := by
  ext i j
  simp [integerMatrix, Matrix.mul_apply]

@[simp] theorem integerMatrix_transpose {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) :
    integerMatrix A.transpose = (integerMatrix A).transpose := rfl

/-- Integer row inequalities can certify the unchanged rational quadratic form
with a positive common denominator. Scaling the coordinate basis requires no
inverse and introduces no additional approximation. -/
theorem integer_scaled_nonnegative {n : Nat} (A B : Matrix (Fin n) (Fin n) ℤ)
    (D : ℕ) (hD : 0 < D) (hs : ∀ i j, A i j = A j i)
    (ht : B.IsUpperTriangular) (hb : ∀ i, B i i ≠ 0)
    (hd : ∀ i, (∑ j, if i = j then 0 else |(B.transpose * A * B) i j|) ≤
      (B.transpose * A * B) i i) (x : Fin n → ℝ) :
    0 ≤ quadratic (fun i j => (A i j : ℚ) / (D : ℚ)) x := by
  have hsym : Symmetric (integerMatrix A) := by
    intro i j
    simp only [integerMatrix, hs i j]
  have htri : (integerMatrix B).IsUpperTriangular := by
    intro i j h
    simp [integerMatrix, ht h]
  have hdiag : ∀ i, integerMatrix B i i ≠ 0 := by
    intro i
    change (B i i : ℚ) ≠ 0
    exact_mod_cast hb i
  have htransform : transform (integerMatrix B) (integerMatrix A) =
      integerMatrix (B.transpose * A * B) := by
    simp only [transform, integerMatrix_mul, integerMatrix_transpose]
  have hdd : DiagonallyDominant (transform (integerMatrix B) (integerMatrix A)) := by
    rw [htransform]
    intro i
    have he (j : Fin n) :
        (if i = j then 0 else |integerMatrix (B.transpose * A * B) i j|) =
          ((if i = j then 0 else |(B.transpose * A * B) i j| : ℤ) : ℚ) := by
      by_cases h : i = j <;> simp [integerMatrix, h]
    simp_rw [he]
    simp only [integerMatrix]
    exact_mod_cast hd i
  have hnonnegative := nonnegative_of_upperTriangular (integerMatrix A)
    (integerMatrix B) hsym htri hdiag hdd x
  have heq : quadratic (fun i j => (A i j : ℚ) / (D : ℚ)) x =
      quadratic (integerMatrix A) x / (D : ℝ) := by
    simp only [quadratic, realMatrix, integerMatrix, Matrix.mulVec, dotProduct,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact div_nonneg hnonnegative (by exact_mod_cast hD.le)

#print axioms nonnegative_of_diagonallyDominant
#print axioms nonnegative_of_inverse
#print axioms nonnegative_of_upperTriangular
#print axioms integer_scaled_nonnegative
end GimleLean.LinearAlgebra.RationalCongruence
