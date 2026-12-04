module

public import GimleLean.Streams.Scaling

/-! Regressions for scaling a formal stream by a rational.

Pinned here: a constant stream is its value at the zero index and nothing
elsewhere, in either basis; the product with a constant scales every
coefficient, with no factorial left over in the exponential basis; scaling by
a nonzero rational is undone by its inverse, which is what dividing a linear
equation through by its leading coefficient uses; and scaling by zero forgets
the stream. The last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Streams.Scaling

open GimleLean.Streams

/-- The constant `3` has coefficient `3` at the zero index, in either basis. -/
example (basis : Basis) : constant (d := 2) basis 3 0 = 3 := by
  rw [constant_apply]
  simp

/-- …and none at `x`: the exponential basis adds no factorial there either. -/
example (basis : Basis) : constant (d := 2) basis 3 (Finsupp.single 1 1) = 0 := by
  rw [constant_apply]
  simp

/-- The product with `1/2` halves the coefficient at `(1, 2)` in the
exponential basis: the weight `1!·2!` cancels. -/
example (a : Stream 2) :
    product .egf (constant .egf (1 / 2)) a (Finsupp.single 0 1 + Finsupp.single 1 2) =
      1 / 2 * a (Finsupp.single 0 1 + Finsupp.single 1 2) := by
  rw [product_constant]
  rfl

/-- The constant may stand on either side. -/
example (basis : Basis) (q : ℚ) (a : Stream 2) :
    product basis a (constant basis q) = scaled q a := by
  rw [product_comm, product_constant]

/-- Constants multiply. -/
example (basis : Basis) : product (d := 2) basis (constant basis 2) (constant basis 3) =
    constant basis 6 := by
  rw [product_constant, scaled_constant]
  norm_num

/-- Scaling by a nonzero rational is undone by its inverse. -/
theorem scaled_inv_cancel {d : Nat} (q : ℚ) (nonzero : q ≠ 0) (a : Stream d) :
    scaled q⁻¹ (scaled q a) = a := by
  funext n
  simp only [scaled]
  field_simp

/-- Hence `q · u = v` has the one solution `u = q⁻¹ · v`. -/
theorem solve_scaled {d : Nat} (basis : Basis) (q : ℚ) (nonzero : q ≠ 0) (u v : Stream d) :
    product basis (constant basis q) u = v ↔ u = scaled q⁻¹ v := by
  rw [product_constant]
  constructor
  · rintro rfl
    exact (scaled_inv_cancel q nonzero u).symm
  · rintro rfl
    funext n
    simp only [scaled]
    field_simp

/-- Scaling by zero forgets the stream: a zero leading coefficient cannot be
divided out. -/
example (basis : Basis) (a b : Stream 2) :
    product basis (constant basis 0) a = product basis (constant basis 0) b := by
  rw [product_constant, product_constant]
  funext n
  simp [scaled]

/-- Scaling by one is the identity. -/
example (a : Stream 3) : scaled 1 a = a := scaled_one a

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Streams.constant_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms constant_apply
/--
info: 'GimleLean.Streams.product_constant'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms product_constant
/--
info: 'GimleLean.Streams.product_comm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms product_comm
/--
info: 'GimleLean.Streams.scaled_constant'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms scaled_constant
/--
info: 'GimleLean.Streams.scaled_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms scaled_one
/--
info: 'GimleLeanTest.Streams.Scaling.solve_scaled'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms solve_scaled

end GimleLeanTest.Streams.Scaling
