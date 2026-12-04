module

public import GimleLean.Examples.PolynomialHeat

/-! Regressions for the polynomial heat fixtures.

Pinned here: the real fields of the `x²` and `x⁴` solutions at sample points;
the affine profile `x` is stationary; the tailed stream differs from the
`x²` stream only outside the window and is not polynomial. The last section
asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Examples.PolynomialHeat

open GimleLean.Streams GimleLean.Streams.Heat GimleLean.Examples.PolynomialHeat

example : field (solution (_root_.Polynomial.X ^ 2)) ![1, 2] = 6 := by
  rw [square_field]; norm_num

example : field (solution (_root_.Polynomial.X ^ 4)) ![1, 1] = 25 := by
  rw [quartic]; simp; norm_num

example : solution _root_.Polynomial.X = MvPolynomial.X 1 := by
  simpa using affine 1 0

/-- The tail is outside the window: the two streams differ at `x⁵`. -/
example : tailed (Finsupp.single 1 5) ≠ stream .ogf (_root_.Polynomial.X ^ 2) (Finsupp.single 1 5) := by
  intro h
  change stream .ogf _ _ + tail _ = _ at h
  simp [tail] at h

example : ¬ ∃ q, Realizes .ogf tailed q := tailed_not_realized

/-! ### Axioms -/

/--
info: 'GimleLean.Examples.PolynomialHeat.square'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.square
/--
info: 'GimleLean.Examples.PolynomialHeat.quartic'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.quartic
/--
info: 'GimleLean.Examples.PolynomialHeat.affine'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.affine
/--
info: 'GimleLean.Examples.PolynomialHeat.zero_profile'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.zero_profile
/--
info: 'GimleLean.Examples.PolynomialHeat.square_field'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.square_field
/--
info: 'GimleLean.Examples.PolynomialHeat.square_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.square_unique
/--
info: 'GimleLean.Examples.PolynomialHeat.egf_coefficients'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.egf_coefficients
/--
info: 'GimleLean.Examples.PolynomialHeat.transported'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.transported
/--
info: 'GimleLean.Examples.PolynomialHeat.same_prefix'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.same_prefix
/--
info: 'GimleLean.Examples.PolynomialHeat.tail_infinite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.tail_infinite
/--
info: 'GimleLean.Examples.PolynomialHeat.tailed_not_realized'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.PolynomialHeat.tailed_not_realized

end GimleLeanTest.Examples.PolynomialHeat
