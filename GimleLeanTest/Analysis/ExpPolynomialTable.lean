module

public import GimleLean.Analysis.ExpPolynomialTable

/-! Kernel computations cover every resonance branch, including negative c. -/

@[expose] public section

namespace GimleLeanTest.Analysis.ExpPolynomialTable

open GimleLean.Streams

example : ExpPoly.Table.coeff 2 1 (ExpPoly.Table.duhamel 0 1 [((2, 0), 1)]) = 1 := by
  decide +kernel

example : ExpPoly.Table.coeff 2 1 (ExpPoly.Table.duhamel 1 2 [((2, 0), 1)]) = 1 := by
  decide +kernel

example : ExpPoly.Table.coeff 2 0 (ExpPoly.Table.duhamel 1 1 [((2, 0), 1)]) = -1 := by
  decide +kernel

example : ExpPoly.Table.coeff 1 0 (ExpPoly.Table.duhamel 1 1 [((2, 0), 1)]) = 1 := by
  decide +kernel

example (ν : ℚ) (μ : ℕ) (l : ExpPoly.Table) :
    (ExpPoly.Table.duhamel ν μ l).toExp = ExpPoly.duhamel ν μ l.toExp :=
  ExpPoly.Table.toExp_duhamel ν μ l

end GimleLeanTest.Analysis.ExpPolynomialTable
