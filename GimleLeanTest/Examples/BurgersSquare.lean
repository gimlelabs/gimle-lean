module

public import GimleLean.Examples.BurgersSquare

/-! Regressions for Burgers from `x²` at `ν = 1/10`.

Pinned here: the stream's coefficients that rest on the example's second and
third Picard iterates, and the viscous contribution to the `t` coefficient. The
last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Examples.BurgersSquare

open GimleLean.Streams GimleLean.Streams.Burgers GimleLean.Examples.BurgersSquare

local notation "X" => (MvPolynomial.X 1 : Poly 2)

example : stream .ogf ν (ofPoly .ogf (X ^ 2)) (Finsupp.single 0 2 + Finsupp.single 1 1) = -4 / 5 :=
  coeff_t2_x

example : stream .ogf ν (ofPoly .ogf (X ^ 2)) (Finsupp.single 0 2 + Finsupp.single 1 4) = 5 :=
  coeff_t2_x4

example : stream .ogf ν (ofPoly .ogf (X ^ 2)) (Finsupp.single 0 3 + Finsupp.single 1 2) = 16 / 5 :=
  coeff_t3_x2

/-- Viscosity alone makes the `t` coefficient nonzero. -/
example : stream .ogf ν (ofPoly .ogf (X ^ 2)) (Finsupp.single 0 1) ≠
    stream .ogf 0 (ofPoly .ogf (X ^ 2)) (Finsupp.single 0 1) := by
  rw [coeff_t, coeff_t_inviscid]; norm_num

/-! ### Axioms -/

/--
info: 'GimleLean.Examples.BurgersSquare.picard_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.picard_one
/--
info: 'GimleLean.Examples.BurgersSquare.picard_two'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.picard_two
/--
info: 'GimleLean.Examples.BurgersSquare.picard_three'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.picard_three
/--
info: 'GimleLean.Examples.BurgersSquare.coeff_t'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.coeff_t
/--
info: 'GimleLean.Examples.BurgersSquare.coeff_t_x3'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.coeff_t_x3
/--
info: 'GimleLean.Examples.BurgersSquare.coeff_t2_x'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.coeff_t2_x
/--
info: 'GimleLean.Examples.BurgersSquare.coeff_t2_x4'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.coeff_t2_x4
/--
info: 'GimleLean.Examples.BurgersSquare.coeff_t3_x2'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.coeff_t3_x2
/--
info: 'GimleLean.Examples.BurgersSquare.coeff_t3_x5'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.coeff_t3_x5
/--
info: 'GimleLean.Examples.BurgersSquare.coeff_t_inviscid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.coeff_t_inviscid
/--
info: 'GimleLean.Examples.BurgersSquare.picard_affine_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.picard_affine_one

/--
info: 'GimleLean.Examples.BurgersSquare.coeff_T_mul_slice'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.coeff_T_mul_slice

/--
info: 'GimleLean.Examples.BurgersSquare.coeff_T_pow_mul_slice'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.coeff_T_pow_mul_slice

/--
info: 'GimleLean.Examples.BurgersSquare.C_fifth'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.C_fifth

/--
info: 'GimleLean.Examples.BurgersSquare.C_two_fifths'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.C_two_fifths

/--
info: 'GimleLean.Examples.BurgersSquare.C_neg_four_fifths'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.C_neg_four_fifths

/--
info: 'GimleLean.Examples.BurgersSquare.iterate_identity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.iterate_identity

/--
info: 'GimleLean.Examples.BurgersSquare.picard_one_inviscid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersSquare.picard_one_inviscid

end GimleLeanTest.Examples.BurgersSquare
