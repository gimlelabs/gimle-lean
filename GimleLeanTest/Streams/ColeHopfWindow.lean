module

public import GimleLean.Streams.ColeHopfWindow

/-! Exact rational windows for constant and nonconstant heat profiles. -/

@[expose] public section

namespace GimleLeanTest.Streams.ColeHopfWindow

open GimleLean.Streams GimleLean.Streams.Lowering
open GimleLean.Streams.ColeHopfWindow

private def terms : List (ℚ × ℚ) := [(2, 0)]

private def inverse (k : Degrees 2) : ℚ := if k = 0 then 1 / 2 else 0

example : WindowIdentity 1 terms ![2, 2] inverse := by decide +kernel

example : ¬ WindowIdentity 1 terms ![1, 1] (fun _ => 0) := by decide +kernel

example : frontWindow 1 terms inverse 0 = 0 := by decide +kernel

private def repeatedTerms : List (ℚ × ℚ) := [(1, 1), (1, 1)]

private def repeatedInverse (k : Degrees 2) : ℚ := if k = 0 then 1 / 2 else 0

example : heatCoeff 1 repeatedTerms ![0, 1] = 2 := by decide +kernel

example : WindowIdentity 1 repeatedTerms ![1, 1] repeatedInverse := by decide +kernel

example : frontWindow 1 repeatedTerms repeatedInverse 0 = -2 := by decide +kernel

example (ν : ℚ) (profile : List (ℚ × ℚ)) (k : Degrees 2) :
    MvPowerSeries.coeff k.toIndex (atlasHeat ν profile) = heatCoeff ν profile k :=
  coeff_atlasHeat ν profile k

example (ν : ℚ) (profile : List (ℚ × ℚ)) :
    MvPowerSeries.pderiv 1 (atlasHeat ν profile) = atlasHeatDx ν profile :=
  pderiv_atlasHeat ν profile

example (ν : ℚ) (profile : List (ℚ × ℚ)) (k : Degrees 2) :
    MvPowerSeries.coeff k.toIndex (atlasHeatDx ν profile) =
      heatCoeff ν (shifted profile) k :=
  coeff_atlasHeatDx ν profile k

example : ∀ k ∈ grid 2 (fun i => (![2, 2] : Fin 2 → ℕ) i - 1),
    MvPowerSeries.coeff k.toIndex (atlasHeat 1 terms)⁻¹ = inverse k := by
  apply coeff_inv_atlasHeat_window (ν := 1) (terms := terms) (N := ![2, 2])
    (Q := inverse)
  · decide +kernel
  · decide +kernel
  · decide +kernel

example {ν : ℚ} {profile : List (ℚ × ℚ)}
    (c0 : expSum profile 0 ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν profile N Q) :
    ∀ k ∈ grid 2 (fun i => N i - 1),
      MvPowerSeries.coeff k.toIndex (atlasFront ν profile) =
        frontWindow ν profile Q k :=
  coeff_atlasFront_window c0 hN identity

example {ν : ℚ} {profile : List (ℚ × ℚ)}
    (c0 : expSum profile 0 ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν profile N Q)
    (p : Fin 2 → ℚ) :
    windowField .ogf N (atlasFront ν profile) (fun i => (p i : ℝ)) =
      ((frontValue ν profile Q N p : ℚ) : ℝ) :=
  frontValue_eq c0 hN identity p

/--
info: 'GimleLean.Streams.ColeHopfWindow.coeff_atlasHeat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopfWindow.coeff_atlasHeat
/--
info: 'GimleLean.Streams.ColeHopfWindow.coeff_inv_atlasHeat_window'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopfWindow.coeff_inv_atlasHeat_window
/--
info: 'GimleLean.Streams.ColeHopfWindow.pderiv_atlasHeat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopfWindow.pderiv_atlasHeat
/--
info: 'GimleLean.Streams.ColeHopfWindow.coeff_atlasHeatDx'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopfWindow.coeff_atlasHeatDx
/--
info: 'GimleLean.Streams.ColeHopfWindow.coeff_atlasFront_window'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopfWindow.coeff_atlasFront_window
/--
info: 'GimleLean.Streams.ColeHopfWindow.frontValue_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopfWindow.frontValue_eq
/--
info: 'GimleLean.Streams.ColeHopfWindow.windowSpread_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopfWindow.windowSpread_eq
/--
info: 'GimleLean.Streams.ColeHopfWindow.frontWindow_zero_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.ColeHopfWindow.frontWindow_zero_eq

end GimleLeanTest.Streams.ColeHopfWindow
