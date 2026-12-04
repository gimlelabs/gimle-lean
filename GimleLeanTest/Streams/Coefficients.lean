module

public import GimleLean.Streams.Coefficients

/-! Regressions for the coefficients of the stream primitives.

Pinned here: the derivative reads one coefficient past the observed one, with
the factor `k + 1` in the ordinary basis and `1` in the exponential one; two
streams equal on a window have different observed second derivatives; the
integral reads the boundary at degree zero and divides by the degree above
it; a product coefficient is the sum over every split of the degree vector,
with multinomial weights in the exponential basis; constants and axis
variables. The last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Streams.Coefficients

open GimleLean.Streams
open GimleLean.Streams.Lowering

/-! ### The factors compute -/

example : derivativeFactor .ogf (1 : Fin 2) ![0, 2] = 3 := by decide +kernel
example : derivativeFactor .egf (1 : Fin 2) ![0, 2] = 1 := by decide +kernel
example : integralFactor .ogf (0 : Fin 2) ![2, 3] = 1 / 2 := by decide +kernel
example : integralFactor .egf (0 : Fin 2) ![2, 3] = 1 := by decide +kernel

/-- `(1,1)!/((1,0)!·(0,1)!) = 1` and `(2,2)!/((1,1)!·(1,1)!) = 4`. -/
example : productWeight .egf ![1, 1] ![1, 0] = 1 ∧ productWeight .egf ![2, 2] ![1, 1] = 4 := by
  decide +kernel

example : productWeight .ogf ![2, 2] ![1, 1] = 1 := by decide +kernel

example : Degrees.factorial (![2, 3] : Degrees 2) = 12 := by decide +kernel

example : Degrees.set (![2, 3] : Degrees 2) 0 5 = ![5, 3] := by decide +kernel

example : constantCoefficient (7 : ℚ) (![0, 0] : Degrees 2) = 7 ∧
    constantCoefficient (7 : ℚ) (![0, 1] : Degrees 2) = 0 := by decide +kernel

example : variableCoefficient (1 : Fin 2) ![0, 1] = 1 ∧
    variableCoefficient (1 : Fin 2) ![1, 0] = 0 ∧
    variableCoefficient (1 : Fin 2) ![0, 2] = 0 := by decide +kernel

/-! ### The derivative halo -/

/-- `x²` in OGF coefficients: `1` at `(0,2)`. -/
noncomputable def xSquared : Stream 2 := fun index => if index 0 = 0 ∧ index 1 = 2 then 1 else 0

/-- `x²` and `0` agree on the window `degree ≤ (1,1)`… -/
example (index : Index 2) (inside : index 0 ≤ 1 ∧ index 1 ≤ 1) :
    xSquared index = (0 : Stream 2) index := by
  simp only [xSquared]
  rw [ite_eq_right (by omega)]
  rfl

/-- …but `D_x² x²` at `(0,0)` is `2`, because it reads `(0,2)`: a window of the
input does not determine the same window of its derivative. -/
theorem second_derivative_halo :
    derivative .ogf 1 (derivative .ogf 1 xSquared) (Degrees.toIndex ![0, 0]) = 2 := by
  rw [derivative_coefficient, derivative_coefficient]
  simp [derivativeFactor, Degrees.set, xSquared]
  norm_num

/-- The EGF derivative only shifts: the same coefficient is read with factor `1`. -/
example (a : Stream 2) :
    derivative .egf 1 a (Degrees.toIndex ![0, 1]) = a (Degrees.toIndex ![0, 2]) := by
  rw [derivative_coefficient]
  simp only [derivativeFactor, one_mul]
  congr 2
  decide +kernel

/-! ### Integrals read the boundary at degree zero -/

example (a boundary : Stream 2) :
    integral .ogf 0 a boundary (Degrees.toIndex ![0, 3]) = boundary (Degrees.toIndex ![0, 3]) := by
  rw [integral_coefficient]
  rfl

example (a boundary : Stream 2) :
    integral .ogf 0 a boundary (Degrees.toIndex ![2, 3]) =
      1 / 2 * a (Degrees.toIndex ![1, 3]) := by
  rw [integral_coefficient]
  simp only [integralFactor]
  norm_num
  congr 2
  decide +kernel

/-! ### Products read every split -/

/-- The coefficient of `t·x` in a product is the sum over the four splits. -/
theorem product_tx (a b : Stream 2) :
    product .ogf a b (Degrees.toIndex ![1, 1]) =
      a (Degrees.toIndex ![0, 0]) * b (Degrees.toIndex ![1, 1]) +
      a (Degrees.toIndex ![0, 1]) * b (Degrees.toIndex ![1, 0]) +
      a (Degrees.toIndex ![1, 0]) * b (Degrees.toIndex ![0, 1]) +
      a (Degrees.toIndex ![1, 1]) * b (Degrees.toIndex ![0, 0]) := by
  rw [product_coefficient]
  have splits : grid 2 ![1, 1] = [![0, 0], ![0, 1], ![1, 0], ![1, 1]] := by decide +kernel
  have d00 : (![1, 1] - ![0, 0] : Degrees 2) = ![1, 1] := by decide +kernel
  have d01 : (![1, 1] - ![0, 1] : Degrees 2) = ![1, 0] := by decide +kernel
  have d10 : (![1, 1] - ![1, 0] : Degrees 2) = ![0, 1] := by decide +kernel
  have d11 : (![1, 1] - ![1, 1] : Degrees 2) = ![0, 0] := by decide +kernel
  simp only [splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, productWeight,
    d00, d01, d10, d11]
  ring

/-- The grid below `(1,1)` has `2 · 2` splits, and below `(2,3)` has `3 · 4`. -/
example : (grid 2 ![1, 1]).length = 4 ∧ (grid 2 ![2, 3]).length = 12 := by decide +kernel

/-- Constants and axis variables at a degree vector, in either basis. -/
example (basis : Basis) (q : ℚ) :
    constant (d := 2) basis q (Degrees.toIndex ![0, 0]) = q ∧
      axisVariable (d := 2) basis 1 (Degrees.toIndex ![0, 1]) = 1 := by
  rw [constant_coefficient, axisVariable_coefficient]
  exact ⟨ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)⟩

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Streams.Lowering.constant_coefficient'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms constant_coefficient
/--
info: 'GimleLean.Streams.Lowering.axisVariable_coefficient'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms axisVariable_coefficient
/--
info: 'GimleLean.Streams.Lowering.derivative_coefficient'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms derivative_coefficient
/--
info: 'GimleLean.Streams.Lowering.integral_coefficient'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integral_coefficient
/--
info: 'GimleLean.Streams.Lowering.product_coefficient'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms product_coefficient
/--
info: 'GimleLean.Streams.Lowering.Degrees.toIndex_update'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Degrees.toIndex_update
/--
info: 'GimleLeanTest.Streams.Coefficients.second_derivative_halo'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms second_derivative_halo
/--
info: 'GimleLeanTest.Streams.Coefficients.product_tx'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms product_tx

end GimleLeanTest.Streams.Coefficients
