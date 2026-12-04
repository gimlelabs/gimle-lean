module

public import GimleLean.Examples.BurgersFront

/-! Regressions for the Cole–Hopf front example.

Pinned here: the checked window table's first entry and its refusal when one
entry is wrong; the front's window at the origin agrees with the hand-computed
constant coefficient; the spread over the box, the window at the corner, and a
narrower band that this route does not reach; and the closed-form band at the
origin. The last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Examples.BurgersFront

open GimleLean.Streams GimleLean.Streams.ColeHopf GimleLean.Examples.BurgersFront
open GimleLean.Streams.ColeHopfWindow (WindowIdentity frontWindow windowSpread frontValue)
open GimleLean.Streams.Lowering

/-- The checked table's first entry is `1/2`, and the table is refused when
one entry is wrong. -/
example : Q 0 = 1 / 2 := by decide +kernel

example : ¬ WindowIdentity ν terms N (fun k => if k = 0 then 1 / 3 else Q k) := by
  decide +kernel

/-- The front's window agrees with the hand-computed constant coefficient. -/
example : frontWindow ν terms Q 0 = 1 / 2 := by decide +kernel

/-- The spread of the window over the box and the window at the corner. -/
example : windowSpread ν terms Q box N < 6 / 100 := by decide +kernel
example : (55 / 100 : ℚ) < frontValue ν terms Q N ![1 / 6, -1 / 8] := by decide +kernel

/-- A narrower band than the spread admits is not reached by this route. -/
example : ¬ (45 / 100 : ℚ) ≤ frontWindow ν terms Q 0 - windowSpread ν terms Q box N - 1 / 16384 := by
  decide +kernel

/-- At the origin the closed form is `1/2`, inside the band. -/
example : analyticField .ogf (front ν terms) 0 = 1 / 2 := by
  rw [front_field_eq (fun i => by fin_cases i <;> norm_num [box])]
  norm_num

/-! ### Axioms -/

/--
info: 'GimleLean.Examples.BurgersFront.constantCoeff_front_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.constantCoeff_front_eq
/--
info: 'GimleLean.Examples.BurgersFront.frontBound_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.frontBound_eq
/--
info: 'GimleLean.Examples.BurgersFront.error_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.error_eq
/--
info: 'GimleLean.Examples.BurgersFront.front_field_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.front_field_eq
/--
info: 'GimleLean.Examples.BurgersFront.front_band'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.front_band
/--
info: 'GimleLean.Examples.BurgersFront.front_corner_gt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.front_corner_gt
/--
info: 'GimleLean.Examples.BurgersFront.windowIdentity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.windowIdentity
/--
info: 'GimleLean.Examples.BurgersFront.band_window_low'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.band_window_low
/--
info: 'GimleLean.Examples.BurgersFront.band_window_high'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.band_window_high
/--
info: 'GimleLean.Examples.BurgersFront.corner_window_above'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.corner_window_above

/--
info: 'GimleLean.Examples.BurgersFront.hν'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.hν

/--
info: 'GimleLean.Examples.BurgersFront.hρ'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.hρ

/--
info: 'GimleLean.Examples.BurgersFront.c0'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.c0

/--
info: 'GimleLean.Examples.BurgersFront.fits'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.fits

/--
info: 'GimleLean.Examples.BurgersFront.hr'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.hr

/--
info: 'GimleLean.Examples.BurgersFront.inside'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.inside

/--
info: 'GimleLean.Examples.BurgersFront.small'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.small

/--
info: 'GimleLean.Examples.BurgersFront.boxInside'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.boxInside

/--
info: 'GimleLean.Examples.BurgersFront.corner_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.corner_mem

/--
info: 'GimleLean.Examples.BurgersFront.corner_in_box'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.corner_in_box

/--
info: 'GimleLean.Examples.BurgersFront.positiveWindow'
  depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.BurgersFront.positiveWindow

end GimleLeanTest.Examples.BurgersFront
