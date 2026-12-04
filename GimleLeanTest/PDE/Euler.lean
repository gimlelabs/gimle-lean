module

public import GimleLean.Examples.EulerBand

/-! # Three-mode Euler regression

The formal stream's computed coefficient, invariants, growth bound, truncation
and field band are checked here. The classical-solution theorem applies on
`|t| < 1/648`. The one-axis `TruncationBound` and its rational `tailBound`
are the reusable result for trigonometric streams. The axiom checks cover the
general Euler and viscous-stream theorems used by these examples. -/

@[expose] public section

namespace GimleLeanTest.PDE.Euler

open GimleLean.Streams.Torus GimleLean.Streams.TrigStream GimleLean.Streams.NS
open GimleLean.Examples.EulerThreeMode GimleLean.Examples.EulerBand

example : stream .ogf 0 start 1 (1, 0) = -3 / 40 := euler_t_x

example (n : ℕ) : l1 (stream .ogf 0 start n) ≤ 9 * 648 ^ n := euler_l1 n

example : TruncationBound (stream .ogf 0 start) (1 / 6480) 3 (1 / 100) := truncation

example {t : ℝ} (ht : |t| < 1 / 648) (x : ℝ × ℝ) :
    IsClassicalSolution (stream .ogf 0 start) t x := classical ht x

example {t : ℝ} (ht : |t| < 1 / 648) (x : ℝ × ℝ) :
    seriesDt (stream .ogf 0 start) t x +
      (-seriesD₂ (psi (stream .ogf 0 start)) t x * seriesD₁ (stream .ogf 0 start) t x +
        seriesD₁ (psi (stream .ogf 0 start)) t x * seriesD₂ (stream .ogf 0 start) t x) = 0 :=
  vorticity_equation ht x

example (x : ℝ × ℝ) :
    analyticField (stream .ogf 0 start) 0 x =
      Real.cos x.1 + Real.cos (x.1 + x.2) + Real.cos (2 * x.1 + x.2) := initial x

example : tailBound 9 648 (1 / 6480) 3 = 1 / 100 := by norm_num [tailBound]

example {t : ℝ} (x : ℝ × ℝ) (ht : |t| ≤ 1 / 6480) :
    |analyticField (stream .ogf 0 start) t x -
      (Real.cos x.1 + Real.cos (x.1 + x.2) + Real.cos (2 * x.1 + x.2))| ≤ 1 / 50 :=
  band x ht

/--
info: 'GimleLean.Streams.NS.formal_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.NS.formal_unique
/--
info: 'GimleLean.Streams.NS.euler_wnorm_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.NS.euler_wnorm_bound
/--
info: 'GimleLean.Streams.TrigStream.truncationBound_rat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.TrigStream.truncationBound_rat
/--
info: 'GimleLean.Streams.NS.gevrey_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.NS.gevrey_one
/--
info: 'GimleLean.Examples.EulerThreeMode.euler_t3_x'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.EulerThreeMode.euler_t3_x
/--
info: 'GimleLean.Examples.EulerBand.euler_l1'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.EulerBand.euler_l1
/--
info: 'GimleLean.Examples.EulerBand.hasSum_field'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.EulerBand.hasSum_field
/--
info: 'GimleLean.Examples.EulerBand.truncation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.EulerBand.truncation
/--
info: 'GimleLean.Examples.EulerBand.band'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.EulerBand.band
/--
info: 'GimleLean.Examples.EulerBand.viscous_gevrey'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Examples.EulerBand.viscous_gevrey

end GimleLeanTest.PDE.Euler
