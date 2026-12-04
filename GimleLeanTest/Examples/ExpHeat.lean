module

public import GimleLean.Examples.ExpHeat

/-! Regressions for the `e^x` heat example.

Pinned here: every raw EGF coefficient is `1`; the certificate's error at the
example window is the kernel-computed `1/12288`, in both bases; a larger
window still lies inside the radii and has a smaller error; the window field
is within that error of `exp (x + t)` at the origin. The last section asserts
the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Examples.ExpHeat

open GimleLean.Streams GimleLean.Examples.ExpHeat
open GimleLean.Streams.AnalyticHeat (stream)

example : stream .egf g (Finsupp.single 0 3 + Finsupp.single 1 5) = 1 := stream_egf _

example (basis : Basis) : (certificate basis).error window = 1 / 12288 :=
  (certificate_error basis).trans error_eq

/-- Doubling the window lowers the certified error. -/
example : tailBound majorant box ![16, 32] < error := by decide +kernel

/-- The worked bound at the origin, where `exp (x + t) = 1`. -/
example (basis : Basis) : |1 - windowField basis window (stream basis g) 0| ≤ 1 / 12288 := by
  have h := exp_bound basis 0 (fun i => by fin_cases i <;> norm_num [box])
  simpa using h

/-! ### Axioms -/

/--
info: 'GimleLean.Examples.ExpHeat.stream_egf'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.ExpHeat.stream_egf
/--
info: 'GimleLean.Examples.ExpHeat.profileBound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.ExpHeat.profileBound
/--
info: 'GimleLean.Examples.ExpHeat.inside'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.ExpHeat.inside
/--
info: 'GimleLean.Examples.ExpHeat.error_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.ExpHeat.error_eq
/--
info: 'GimleLean.Examples.ExpHeat.bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.ExpHeat.bound
/--
info: 'GimleLean.Examples.ExpHeat.hasSum_field'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.ExpHeat.hasSum_field
/--
info: 'GimleLean.Examples.ExpHeat.analyticField_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.ExpHeat.analyticField_eq
/--
info: 'GimleLean.Examples.ExpHeat.exp_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.ExpHeat.exp_bound

/--
info: 'GimleLean.Examples.ExpHeat.certificate_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.ExpHeat.certificate_error

end GimleLeanTest.Examples.ExpHeat
