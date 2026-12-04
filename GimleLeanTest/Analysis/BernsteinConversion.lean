module

public import GimleLean.Analysis.BernsteinConversion
public import Mathlib.Tactic.NormNum

/-! Small exact conversions: monomials, constants, duplicate terms, both axes and
the degree check. The second section pins the use of Atlas's Bernstein identity:
the explicit basis, unrestricted real arguments, degree zero and both endpoints.
The last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Analysis.BernsteinConversion
open GimleLean.Analysis.RationalPolynomial GimleLean.Analysis.BernsteinConversion

-- `s` in degree two has Bernstein coefficients `0, 1/2, 1`.
example : (List.range 3).map (coefficient 2 0 time · 0) = [0, 1/2, 1] := by decide +kernel

-- A constant has the same coefficient at every index.
example : (List.range 4).map (coefficient 3 0 (constant (-7/11)) · 0) =
    [-7/11, -7/11, -7/11, -7/11] := by decide +kernel

-- `s u` on both axes: only the far corner of a (1, 1) table is one.
example : [coefficient 1 1 (mul time parameter) 0 0, coefficient 1 1 (mul time parameter) 0 1,
    coefficient 1 1 (mul time parameter) 1 0, coefficient 1 1 (mul time parameter) 1 1] =
      [0, 0, 0, 1] := by decide +kernel

-- Repeated monomials are summed, as evaluation does.
example : coefficient 1 0 [⟨1, 0, 2⟩, ⟨1, 0, 3⟩] 1 0 = 5 := by decide +kernel

-- The degree check rejects a term above either bound.
example : withinDegree 2 1 (mul (power time 2) parameter) = true ∧
    withinDegree 1 1 (mul (power time 2) parameter) = false ∧
    withinDegree 2 0 (mul (power time 2) parameter) = false := by decide +kernel

-- The falling-factorial binomial agrees with `Nat.choose`, including below `k`.
example : (List.range 10).map (binomial 9) = (List.range 10).map (Nat.choose 9) ∧
    binomial 2 5 = 0 := by decide +kernel

/-! ### The Atlas identity through the explicit basis -/
open GimleLean.LinearAlgebra.BernsteinMatrix

example (n k : ℕ) (s : ℝ) :
    basis n k s = (bernsteinPolynomial ℝ n k).eval s :=
  basis_eq_bernstein n k s

example (n k : ℕ) (hk : k ≤ n) (s : ℝ) :
    ∑ ν ∈ Finset.range (n + 1), (ν.choose k : ℝ) * basis n ν s =
      (n.choose k : ℝ) * s ^ k := choose_bernstein_sum n k hk s

example (s : ℝ) : ∑ ν : Fin 1, (weight 0 0 ν : ℝ) * basis 0 ν s = 1 := by
  simpa using monomial_bernstein 0 0 (by omega) s

example : (∑ ν : Fin 4, (weight 3 2 ν : ℝ) * basis 3 ν 0) = 0 := by
  simpa using monomial_bernstein 3 2 (by omega) 0

example : (∑ ν : Fin 4, (weight 3 2 ν : ℝ) * basis 3 ν 1) = 1 := by
  simpa using monomial_bernstein 3 2 (by omega) 1

example : (∑ ν : Fin 4, (weight 3 2 ν : ℝ) * basis 3 ν (-2)) = 4 := by
  convert monomial_bernstein 3 2 (by omega) (-2) using 1
  norm_num


/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Analysis.BernsteinConversion.basis_eq_bernstein'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms basis_eq_bernstein

/--
info: 'GimleLean.Analysis.BernsteinConversion.choose_bernstein_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms choose_bernstein_sum

/--
info: 'GimleLean.Analysis.BernsteinConversion.monomial_bernstein'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms monomial_bernstein

/--
info: 'GimleLean.Analysis.BernsteinConversion.eval_eq_bernstein'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eval_eq_bernstein

/--
info: 'GimleLean.Analysis.BernsteinConversion.binding'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms binding

/--
info: 'GimleLean.Analysis.BernsteinConversion.table_binding'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms table_binding

end GimleLeanTest.Analysis.BernsteinConversion
