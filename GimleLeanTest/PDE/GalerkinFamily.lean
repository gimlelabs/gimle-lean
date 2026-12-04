module

public import GimleLean.PDE.GalerkinCoupling
public import Mathlib.Data.Fin.VecNotation

/-! Cosine Galerkin family regressions.

The family theorems are applied to members outside the half-plane convention
for representatives — a 2-mode list and a list holding a `±` pair — so they are seen
to be family-wide. A concrete instance of the energy and enstrophy identities is
evaluated by hand on a 3-mode field with a real triad, and the energy identity
is shown to fail when the forced mode has `λ ≠ 2`. The family's energy
`Trapping` gives a forward solution through
`GimleLean.Analysis.QuadraticTrapping.weighted_exists_solution`. The coupling is
checked against the torus cosine coupling. The last section asserts the axiom
policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.PDE.GalerkinFamily

open GimleLean
open GimleLean.PDE
open GimleLean.Analysis.QuadraticTrapping Set

/-! ### Members outside the half-plane convention -/

/-- Two modes, the forced one first. -/
def two : Fin 2 → GalerkinFamily.Wave := ![(1, 1), (1, 0)]

theorem two_nonzero : ∀ i, two i ≠ 0 := by decide

/-- Three modes including the pair `(1, 0)`, `(-1, 0)`: outside the half-plane
convention, but every theorem still applies. -/
def pair : Fin 3 → GalerkinFamily.Wave := ![(1, 0), (1, 1), (-1, 0)]

theorem pair_nonzero : ∀ i, pair i ≠ 0 := by decide

example (x : Fin 2 → ℝ) :
    GalerkinFamily.rate two (GalerkinFamily.field 1 1 two 0) x = -2 * 1 * GalerkinFamily.enstrophy x + 1 * x 0 :=
  GalerkinFamily.energy_identity 1 1 two two_nonzero 0 rfl x

example (x : Fin 3 → ℝ) :
    GalerkinFamily.rate pair (GalerkinFamily.field (1 / 3) 2 pair 1) x =
      -2 * (1 / 3) * GalerkinFamily.enstrophy x + 2 * x 1 :=
  GalerkinFamily.energy_identity (1 / 3) 2 pair pair_nonzero 1 rfl x

example (x : Fin 3 → ℝ) :
    2 * (1 / 3) * (2 ^ 2 / (8 * (1 / 3) ^ 2) - GalerkinFamily.energy pair x) -
        GalerkinFamily.rate pair (GalerkinFamily.field (1 / 3) 2 pair 1) x =
      1 / 3 * (x 1 - 2 / (2 * (1 / 3))) ^ 2 +
        2 * (1 / 3) * ∑ i ∈ Finset.univ.erase 1, (1 - 1 / GalerkinFamily.lam (pair i)) * x i ^ 2 :=
  GalerkinFamily.certificate (1 / 3) 2 (by norm_num) pair pair_nonzero 1 rfl x

example : ContDiff ℝ 1 (GalerkinFamily.field (1 / 3) 2 pair 1) := GalerkinFamily.contDiff_field _ _ _ _

/-! ### The energy `Trapping` gives a forward solution -/

/-- The 2-mode member at level `1 > f²/(8ν²) = 1/8`: from a start with `E ≤ 1`,
`QuadraticTrapping` gives a forward solution on `[0, ∞)`. -/
example (x₀ : Fin 2 → ℝ) (initial : GalerkinFamily.energy two x₀ ≤ 1) :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ ∀ t ∈ Ici 0, ∀ i,
      HasDerivWithinAt (fun t => x t i) (GalerkinFamily.field 1 1 two 0 (x t) i) (Ici 0) t :=
  weighted_exists_solution (GalerkinFamily.trapping 1 1 one_pos two two_nonzero 1 (by norm_num))
    (GalerkinFamily.field 1 1 two 0) (GalerkinFamily.contDiff_field _ _ _ _)
    (GalerkinFamily.decrease 1 1 one_pos two two_nonzero 0 rfl 1 (by norm_num)) 0 x₀
    (by rwa [GalerkinFamily.trapping_energy])

/-! ### The enstrophy, on the same members -/

example (x : Fin 2 → ℝ) :
    GalerkinFamily.zrate (GalerkinFamily.field 1 1 two 0) x = -2 * 1 * GalerkinFamily.palinstrophy two x + 2 * 1 * x 0 :=
  GalerkinFamily.enstrophy_identity 1 1 two two_nonzero 0 x

example (x : Fin 3 → ℝ) :
    2 * (1 / 3) * (2 ^ 2 / (4 * (1 / 3) ^ 2) - GalerkinFamily.enstrophy x) -
        GalerkinFamily.zrate (GalerkinFamily.field (1 / 3) 2 pair 1) x =
      2 * (1 / 3) * ∑ i ∈ Finset.univ.erase 1, ((GalerkinFamily.lam (pair i) : ℝ) - 1) * x i ^ 2 +
        2 * (1 / 3) * (x 1 - 2 / (2 * (1 / 3))) ^ 2 :=
  GalerkinFamily.enstrophy_certificate (1 / 3) 2 (by norm_num) pair pair_nonzero 1 rfl x

/-- Every mode is bounded by the enstrophy: `a_i² ≤ Z`. -/
example (x : Fin 3 → ℝ) (i : Fin 3) : x i ^ 2 ≤ GalerkinFamily.enstrophy x :=
  GalerkinFamily.mode_sq_le_enstrophy x i

/-! ### The unforced energy -/

/-- The unforced energy identity on the `±` member: only the forced mode's cubic
term feeds `E_rest`. -/
example (x : Fin 3 → ℝ) :
    GalerkinFamily.restRate pair 1 (GalerkinFamily.field (1 / 3) 2 pair 1) x =
      -2 * (1 / 3) * GalerkinFamily.restEnstrophy 1 x - x 1 * GalerkinFamily.forcedCubic pair 1 x :=
  GalerkinFamily.rest_identity (1 / 3) 2 pair pair_nonzero 1 rfl x

/-! ### A concrete instance, evaluated by hand -/

/-- A real triad: the couplings are nonzero and cancel in `E'`. -/
def triad : Fin 3 → GalerkinFamily.Wave := ![(1, 0), (1, 1), (2, 1)]

/-- The ordered-pair coupling by hand: `c((1,1), (2,1), (1,0)) = (1·1 − 1·2)/(2·2) ·
[(1,1) − (2,1) = −(1,0)] = −1/4` and `c((2,1), (1,1), (1,0)) = (2·1 − 1·1)/(2·5) ·
[(2,1) − (1,1) = (1,0)] = 1/10`; summed over both orders, `−3/20`. -/
example : GalerkinFamily.coefficient (1, 1) (2, 1) (1, 0) = -1 / 4 := by
  simp [GalerkinFamily.coefficient, GalerkinFamily.S, GalerkinFamily.cross, GalerkinFamily.lam]
  norm_num

example : GalerkinFamily.coefficient (2, 1) (1, 1) (1, 0) = 1 / 10 := by
  simp [GalerkinFamily.coefficient, GalerkinFamily.S, GalerkinFamily.cross, GalerkinFamily.lam]
  norm_num

/-- `E'` at `(1, 2, 3)` with `ν = 1`, `f = 1`: `−2·14 + 2 = −26`, computed from the
field directly (27 coupling terms), not through the theorem. -/
example : GalerkinFamily.rate triad (GalerkinFamily.field 1 1 triad 1) ![1, 2, 3] = -26 := by
  simp [GalerkinFamily.rate, GalerkinFamily.field, GalerkinFamily.coefficient, GalerkinFamily.S, GalerkinFamily.cross, GalerkinFamily.lam,
    Fin.sum_univ_succ, triad]
  norm_num

/-- The same value through the theorem. -/
example : GalerkinFamily.rate triad (GalerkinFamily.field 1 1 triad 1) ![1, 2, 3] = -26 := by
  rw [GalerkinFamily.energy_identity 1 1 triad (by decide) 1 rfl]
  simp [GalerkinFamily.enstrophy, Fin.sum_univ_succ]
  norm_num

/-- `Z'` at `(1, 2, 3)` with `ν = 1`, `f = 1`: `−2·(1 + 8 + 45) + 2·2 = −104`, directly
from the field, and the same through the enstrophy identity. -/
example : GalerkinFamily.zrate (GalerkinFamily.field 1 1 triad 1) ![1, 2, 3] = -104 := by
  simp [GalerkinFamily.zrate, GalerkinFamily.field, GalerkinFamily.coefficient, GalerkinFamily.S, GalerkinFamily.cross, GalerkinFamily.lam,
    Fin.sum_univ_succ, triad]
  norm_num

example : GalerkinFamily.zrate (GalerkinFamily.field 1 1 triad 1) ![1, 2, 3] = -104 := by
  rw [GalerkinFamily.enstrophy_identity 1 1 triad (by decide) 1]
  simp [GalerkinFamily.palinstrophy, GalerkinFamily.lam, Fin.sum_univ_succ, triad]
  norm_num

/-- `λ(k forced) = 2` is what the identity uses: forcing `(1, 0)` instead, the
forcing enters `E'` as `2 f a_forced / λ = 2 f a_forced`, so the right-hand side
`−2νZ + f a_forced` is off by `f a_forced` at `(1, 2, 3)`. -/
example : GalerkinFamily.rate triad (GalerkinFamily.field 1 1 triad 0) ![1, 2, 3] ≠
    -2 * 1 * GalerkinFamily.enstrophy ![1, 2, 3] + 1 * (![1, 2, 3] : Fin 3 → ℝ) 0 := by
  simp [GalerkinFamily.rate, GalerkinFamily.field, GalerkinFamily.coefficient, GalerkinFamily.S, GalerkinFamily.cross, GalerkinFamily.lam,
    GalerkinFamily.enstrophy, Fin.sum_univ_succ, triad]
  norm_num

/-- The forced-mode coupling sum by hand: the pair `{(1,0), (2,1)}` couples to
`(1,1)` with `c((1,0),(2,1),(1,1)) = 1/2` and `c((2,1),(1,0),(1,1)) = −1/10`, so the
symmetric coefficient is `1/5` on each order and `K = 2/5`. -/
example : GalerkinFamily.couplingSum triad 1 = 2 / 5 := by
  simp only [GalerkinFamily.couplingSum, GalerkinFamily.symCoefficient, Fin.sum_univ_succ, Fin.sum_univ_zero, triad]
  simp [GalerkinFamily.coefficient, GalerkinFamily.S, GalerkinFamily.cross, GalerkinFamily.lam]
  norm_num

/-! ### The coupling is the torus cosine coupling -/

example (p q k : GalerkinFamily.Wave) :
    GalerkinFamily.coefficient p q k = ((GimleLean.Streams.Torus.cosineCoupling p q k : ℚ) : ℝ) :=
  GalerkinFamily.coefficient_eq_cosineCoupling p q k

/-- At the triad `((1, 0), (1, 1), (2, 1))` both couplings are `−1/2`. -/
example : GalerkinFamily.coefficient (1, 0) (1, 1) (2, 1) = -1 / 2 := by
  rw [GalerkinFamily.coefficient_eq_cosineCoupling]
  norm_num [GimleLean.Streams.Torus.cosineCoupling, GimleLean.Streams.Torus.S,
    GimleLean.Streams.Torus.cross, GimleLean.Streams.Torus.lam]

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.PDE.GalerkinFamily.energy_antisymm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.energy_antisymm

/--
info: 'GimleLean.PDE.GalerkinFamily.cubic_flux_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.cubic_flux_zero

/--
info: 'GimleLean.PDE.GalerkinFamily.energy_identity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.energy_identity

/--
info: 'GimleLean.PDE.GalerkinFamily.certificate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.certificate

/--
info: 'GimleLean.PDE.GalerkinFamily.decrease_rate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.decrease_rate

/--
info: 'GimleLean.PDE.GalerkinFamily.decrease'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.decrease

/--
info: 'GimleLean.PDE.GalerkinFamily.contDiff_field'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.contDiff_field

/--
info: 'GimleLean.PDE.GalerkinFamily.enstrophy_antisymm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.enstrophy_antisymm

/--
info: 'GimleLean.PDE.GalerkinFamily.cubic_enstrophy_flux_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.cubic_enstrophy_flux_zero

/--
info: 'GimleLean.PDE.GalerkinFamily.enstrophy_identity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.enstrophy_identity

/--
info: 'GimleLean.PDE.GalerkinFamily.enstrophy_certificate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.enstrophy_certificate

/--
info: 'GimleLean.PDE.GalerkinFamily.enstrophy_decrease_rate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.enstrophy_decrease_rate

/--
info: 'GimleLean.PDE.GalerkinFamily.decreaseZ'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.decreaseZ

/--
info: 'GimleLean.PDE.GalerkinFamily.rest_identity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.rest_identity

/--
info: 'GimleLean.PDE.GalerkinFamily.abs_forcedCubic_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.abs_forcedCubic_le

/--
info: 'GimleLean.PDE.GalerkinFamily.rest_decrease_rate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.rest_decrease_rate

/--
info: 'GimleLean.PDE.GalerkinFamily.coefficient_eq_cosineCoupling'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GalerkinFamily.coefficient_eq_cosineCoupling

end GimleLeanTest.PDE.GalerkinFamily
