/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring

/-!
# Rational quadratic forms and weighted-square certificates

A square rational matrix `p` defines the real quadratic form `xᵀ P x`, where `P`
casts every entry of `p` exactly. A finite family of rational vectors `v r` with
rational weights `w r` represents `p` when every `w r` is nonnegative and every
entry of `p` equals `∑ r, w r * v r i * v r j`. Then
`xᵀ P x = ∑ r, w r * (∑ i, v r i * x i) ^ 2`, so the form is nonnegative at every
real vector (`WeightedSquares.nonnegative`). The representation is finite exact
rational data that the kernel can recheck; no symmetry, rank or triangular shape
is assumed, and no producer of such data is trusted.

`dissipation a p` recomputes `-(AᵀP + PA)` entrywise over the rationals. A pair of
weighted-square families for `p` and for `dissipation a p` is the algebraic
content of a quadratic Lyapunov certificate (`Certificate.Valid`). The calculus
that turns it into a statement about solutions of `x' = A x` is in
`GimleLean.Analysis.QuadraticEnergy`.

Nothing here gives a norm bound, a strict inequality or a convergence result.
-/

@[expose] public section

namespace GimleLean.LinearEnergy
open scoped Matrix

/-- A square rational matrix, as a function of its two indices. -/
abbrev QMatrix (n : Nat) := Fin n → Fin n → ℚ

/-- Cast every rational entry exactly into the real matrix interpretation. -/
noncomputable def realMatrix {n : Nat} (p : QMatrix n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => p i j

/-- The exact quadratic form xᵀ P x, with both matrix indices retained. -/
noncomputable def quadratic {n : Nat} (p : QMatrix n) (x : Fin n → ℝ) : ℝ :=
  dotProduct x ((realMatrix p).mulVec x)

/-- Recompute minus AᵀP+PA entrywise over rational arithmetic. -/
def dissipation {n : Nat} (a p : QMatrix n) : QMatrix n :=
  fun i j => -((∑ k, a k i * p k j) + ∑ k, p i k * a k j)

@[simp] theorem real_dissipation {n : Nat} (a p : QMatrix n) :
    realMatrix (dissipation a p) =
      -((realMatrix a).transpose * realMatrix p + realMatrix p * realMatrix a) := by
  ext i j
  simp [realMatrix, dissipation, Matrix.mul_apply]

@[simp] theorem quadratic_zero {n : Nat} (x : Fin n → ℝ) :
    quadratic (0 : QMatrix n) x = 0 := by
  simp [quadratic, realMatrix, Matrix.mulVec, dotProduct]

@[simp] theorem quadratic_add {n : Nat} (p q : QMatrix n) (x : Fin n → ℝ) :
    quadratic (p + q) x = quadratic p x + quadratic q x := by
  simp [quadratic, realMatrix, Matrix.mulVec, dotProduct, add_mul, mul_add,
    Finset.sum_add_distrib]

theorem quadratic_sum {n : Nat} {ι : Type} (s : Finset ι) (p : ι → QMatrix n)
    (x : Fin n → ℝ) : quadratic (∑ r ∈ s, p r) x = ∑ r ∈ s, quadratic (p r) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

def termMatrix {n : Nat} (weight : ℚ) (vector : Fin n → ℚ) : QMatrix n :=
  fun i j => weight * vector i * vector j

theorem quadratic_term {n : Nat} (weight : ℚ) (vector : Fin n → ℚ) (x : Fin n → ℝ) :
    quadratic (termMatrix weight vector) x =
      (weight : ℝ) * (∑ i, (vector i : ℝ) * x i)^2 := by
  simp only [quadratic, realMatrix, termMatrix, Matrix.mulVec, dotProduct,
    Rat.cast_mul, pow_two, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Untrusted finite rational data; validity is a separate proposition. -/
structure WeightedSquares (n : Nat) where
  count : Nat
  weight : Fin count → ℚ
  vector : Fin count → Fin n → ℚ

def WeightedSquares.matrix {n : Nat} (s : WeightedSquares n) : QMatrix n :=
  ∑ r, termMatrix (s.weight r) (s.vector r)

@[simp] theorem WeightedSquares.matrix_entry {n : Nat} (s : WeightedSquares n)
    (i j : Fin n) : s.matrix i j = ∑ r, s.weight r * s.vector r i * s.vector r j := by
  simp [matrix, termMatrix]

/-- The same nonnegative weights and exact entry identities are replayed natively. -/
def WeightedSquares.Represents {n : Nat} (s : WeightedSquares n) (p : QMatrix n) : Prop :=
  (∀ r, 0 ≤ s.weight r) ∧ ∀ i j, p i j = s.matrix i j

theorem WeightedSquares.nonnegative {n : Nat} (s : WeightedSquares n) (p : QMatrix n)
    (valid : s.Represents p) (x : Fin n → ℝ) : 0 ≤ quadratic p x := by
  have eq : p = s.matrix := funext (fun i => funext (valid.2 i))
  rw [eq, matrix, quadratic_sum]
  apply Finset.sum_nonneg
  intro r _
  rw [quadratic_term]
  exact mul_nonneg (by exact_mod_cast valid.1 r) (sq_nonneg _)

/-- Separate decompositions certify the energy and its negative derivative. -/
structure Certificate (n : Nat) where
  positive : WeightedSquares n
  decrease : WeightedSquares n

/-- Every coefficient and weight is checked, including the recomputed dissipation. -/
def Certificate.Valid {n : Nat} (certificate : Certificate n) (a p : QMatrix n) : Prop :=
  certificate.positive.Represents p ∧ certificate.decrease.Represents (dissipation a p)

#print axioms WeightedSquares.nonnegative
end GimleLean.LinearEnergy
