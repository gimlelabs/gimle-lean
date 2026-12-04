/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.LinearAlgebra.RationalQuadraticForm
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quadratic energies along differentiable curves and linear flows

For a rational matrix `p` and a curve `x(t)` in `ℝⁿ` whose coordinates are
differentiable within a set, `xᵀ P x` has derivative `vᵀ P x + xᵀ P v`, where `v`
is the coordinate velocity (`quadratic_hasDerivWithinAt`). Both products are kept:
`p` need not be symmetric.

When the velocity is `A x`, this derivative is `-xᵀ D x` with
`D = -(AᵀP + PA)`, the matrix `dissipation a p` (`dissipation_identity`,
`quadratic_hasDerivWithinAt_of_linear`). If `D` is nonnegative as a form, the
energy is antitone on a forward half-line (`quadratic_antitoneOn`), and a pair
of weighted-square certificates for `p` and `D` bounds the energy between zero
and its initial value (`certificate_energy_bound`).

The hypotheses are derivative relations within the given set at the given
points. Existence and uniqueness of a curve satisfying them are not asserted
here, and no decay rate or norm bound follows from a semidefinite certificate.
-/

@[expose] public section

namespace GimleLean.LinearEnergy

/-- The product rule for a dot product of two coordinatewise differentiable curves. -/
theorem dotProduct_derivative {n : Nat} (x y : ℝ → Fin n → ℝ) (dx dy : Fin n → ℝ)
    (domain : Set ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivWithinAt (fun t => x t i) (dx i) domain t)
    (hy : ∀ i, HasDerivWithinAt (fun t => y t i) (dy i) domain t) :
    HasDerivWithinAt (fun t => dotProduct (x t) (y t))
      (dotProduct dx (y t) + dotProduct (x t) dy) domain t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun (i : Fin n) _ => (hx i).mul (hy i))
  convert! h using 1
  simp [dotProduct, Finset.sum_add_distrib]

end GimleLean.LinearEnergy

namespace GimleLean.Analysis.QuadraticEnergy
open GimleLean.LinearEnergy
open scoped Matrix

/-- `(Ax)ᵀ(Px) + xᵀ(P(Ax)) = -xᵀ D x` for `D = -(AᵀP + PA)`. The identity is
algebraic: it needs no symmetry or positivity assumption. -/
theorem dissipation_identity {n : Nat} (a p : QMatrix n) (x : Fin n → ℝ) :
    dotProduct ((realMatrix a).mulVec x) ((realMatrix p).mulVec x) +
        dotProduct x ((realMatrix p).mulVec ((realMatrix a).mulVec x)) =
      -quadratic (dissipation a p) x := by
  rw [quadratic, real_dissipation, Matrix.neg_mulVec, dotProduct_neg, neg_neg,
    Matrix.add_mulVec, dotProduct_add]
  apply congrArg₂ (· + ·)
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec]
  · rw [Matrix.mulVec_mulVec]

/-- The derivative of a quadratic form along a coordinatewise differentiable
curve, retaining both matrix factors. -/
theorem quadratic_hasDerivWithinAt {n : Nat} (p : QMatrix n) (state : ℝ → Fin n → ℝ)
    (velocity : Fin n → ℝ) (domain : Set ℝ) (t : ℝ)
    (derivative : ∀ i, HasDerivWithinAt (fun t => state t i) (velocity i) domain t) :
    HasDerivWithinAt (fun t => quadratic p (state t))
      (dotProduct velocity ((realMatrix p).mulVec (state t)) +
        dotProduct (state t) ((realMatrix p).mulVec velocity)) domain t := by
  have image : ∀ i, HasDerivWithinAt (fun t => (realMatrix p).mulVec (state t) i)
      ((realMatrix p).mulVec velocity i) domain t := by
    intro i
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun (j : Fin n) _ => (derivative j).const_mul (realMatrix p i j))
    simpa only [Matrix.mulVec, dotProduct] using h
  exact dotProduct_derivative state (fun t => (realMatrix p).mulVec (state t)) velocity
    ((realMatrix p).mulVec velocity) domain t derivative image

/-- Along a curve with velocity `A x`, the quadratic energy of `p` has derivative
minus the quadratic form of `dissipation a p`. -/
theorem quadratic_hasDerivWithinAt_of_linear {n : Nat} (a p : QMatrix n)
    (state : ℝ → Fin n → ℝ) (domain : Set ℝ) (t : ℝ)
    (flow : ∀ i, HasDerivWithinAt (fun t => state t i)
      ((realMatrix a).mulVec (state t) i) domain t) :
    HasDerivWithinAt (fun t => quadratic p (state t))
      (-quadratic (dissipation a p) (state t)) domain t := by
  have h := quadratic_hasDerivWithinAt p state _ domain t flow
  rwa [dissipation_identity] at h

/-- A nonnegative dissipation form makes the quadratic energy antitone on the
forward half-line, including its initial point. -/
theorem quadratic_antitoneOn {n : Nat} (a p : QMatrix n) (state : ℝ → Fin n → ℝ)
    (start : ℝ)
    (flow : ∀ t ∈ Set.Ici start, ∀ i, HasDerivWithinAt (fun t => state t i)
      ((realMatrix a).mulVec (state t) i) (Set.Ici start) t)
    (decreases : ∀ x, 0 ≤ quadratic (dissipation a p) x) :
    AntitoneOn (fun t => quadratic p (state t)) (Set.Ici start) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => -quadratic (dissipation a p) (state t)) (convex_Ici start)
  · intro t ht
    exact (quadratic_hasDerivWithinAt_of_linear a p state _ t (flow t ht)).continuousWithinAt
  · intro t ht
    exact (quadratic_hasDerivWithinAt_of_linear a p state _ t
      (flow t (interior_subset ht))).mono interior_subset
  · intro t _
    exact neg_nonpos.mpr (decreases (state t))

/-- Weighted-square certificates for `p` and for `dissipation a p` keep the
quadratic energy of every forward solution of `x' = A x` between zero and its
initial value. -/
theorem certificate_energy_bound {n : Nat} (a p : QMatrix n) (certificate : Certificate n)
    (valid : certificate.Valid a p) (state : ℝ → Fin n → ℝ) (start : ℝ)
    (flow : ∀ t ∈ Set.Ici start, ∀ i, HasDerivWithinAt (fun t => state t i)
      ((realMatrix a).mulVec (state t) i) (Set.Ici start) t)
    {t : ℝ} (forward : start ≤ t) :
    0 ≤ quadratic p (state t) ∧ quadratic p (state t) ≤ quadratic p (state start) :=
  ⟨certificate.positive.nonnegative p valid.1 _,
    quadratic_antitoneOn a p state start flow (certificate.decrease.nonnegative _ valid.2)
      Set.self_mem_Ici forward forward⟩

end GimleLean.Analysis.QuadraticEnergy
