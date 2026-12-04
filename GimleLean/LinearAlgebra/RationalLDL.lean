/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.LinearAlgebra.RationalQuadraticForm

/-!
# Rational LDLᵀ proposals for weighted-square certificates

`factors` runs the LDLᵀ recursion over the rationals: it returns the pivots and
the rows of the transposed unit lower triangular factor. `propose` packages them
as weighted-square data for `WeightedSquares.Represents`.

The recursion is a producer, not a validity rule. Division by a zero pivot and
negative pivots are allowed in a proposal; `WeightedSquares.Represents` must
still check every weight and every matrix entry in the kernel. No soundness
claim relies on the recursion finding a valid decomposition, and no theorem here
says that it does for a positive semidefinite input.
-/

@[expose] public section

namespace GimleLean.LinearAlgebra.RationalLDL
open GimleLean.LinearEnergy

/-- Rational pivots and rows of the transposed unit lower triangular factor. -/
def factors : (n : Nat) → QMatrix n → (Fin n → ℚ) × QMatrix n
  | 0, _ => (Fin.elim0, fun i => Fin.elim0 i)
  | n + 1, a =>
    let pivot := a 0 0
    let row : Fin n → ℚ := fun j => a 0 j.succ / pivot
    let remainder : QMatrix n := fun i j => a i.succ j.succ - pivot * row i * row j
    let tail := factors n remainder
    (Fin.cons pivot tail.1,
      Fin.cons (Fin.cons 1 row) (fun i => Fin.cons 0 (tail.2 i)))

/-- Recompute proposed square data from a target, avoiding repeated large literals. -/
def propose {n : Nat} (a : QMatrix n) : WeightedSquares n where
  count := n
  weight := (factors n a).1
  vector := (factors n a).2

end GimleLean.LinearAlgebra.RationalLDL
