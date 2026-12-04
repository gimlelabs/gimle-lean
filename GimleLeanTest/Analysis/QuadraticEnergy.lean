module

public import GimleLean.Analysis.QuadraticEnergy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! Regressions for quadratic energies along curves: the dissipation identity
with an asymmetric flow matrix, the derivative of a nonsymmetric form along an
explicit line, and a certified bound for an explicit decaying solution. The
controls show a growing flow that admits no certificate, and a rotation whose
dissipation is zero, certified with an empty decrease family. The last section asserts the axiom
policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Analysis.QuadraticEnergy
open GimleLean.LinearEnergy GimleLean.Analysis.QuadraticEnergy
open scoped Matrix

-- Asymmetric A and nonuniform P expose a mistaken transpose in AᵀP+PA.
def flowA : QMatrix 2 := ![![-1, 1], ![-2, -2]]
def energyP : QMatrix 2 := ![![2, 0], ![0, 1]]

theorem flow_dissipation : dissipation flowA energyP = ![![4, 0], ![0, 4]] := by
  decide +kernel

theorem flow_identity (x y : ℝ) :
    dotProduct ((realMatrix flowA).mulVec ![x, y]) ((realMatrix energyP).mulVec ![x, y]) +
        dotProduct ![x, y] ((realMatrix energyP).mulVec ((realMatrix flowA).mulVec ![x, y])) =
      -(4 * x^2 + 4 * y^2) := by
  rw [dissipation_identity, flow_dissipation]
  simp [quadratic, realMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

-- A nonsymmetric form along the line `(t, 1)`: `t² + t` has derivative `2t + 1`.
def skew : QMatrix 2 := ![![1, 1], ![0, 0]]

theorem line_derivative (t : ℝ) :
    HasDerivAt (fun t : ℝ => quadratic skew ![t, 1]) (2 * t + 1) t := by
  have h := quadratic_hasDerivWithinAt skew (fun t => ![t, 1]) ![1, 0] Set.univ t (by
    intro i
    fin_cases i
    · simpa using hasDerivAt_id' t
    · simpa using hasDerivAt_const t (1 : ℝ))
  rw [hasDerivWithinAt_univ] at h
  convert h using 1
  simp [realMatrix, skew, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

-- Scalar decay `x' = -x` with energy `x²`, checked on the explicit solution `e⁻ᵗ`.
def decayA : QMatrix 1 := ![![-1]]
def unitP : QMatrix 1 := ![![1]]
def decayCertificate : Certificate 1 where
  positive := { count := 1, weight := ![1], vector := ![![1]] }
  decrease := { count := 1, weight := ![2], vector := ![![1]] }

theorem decay_valid : decayCertificate.Valid decayA unitP := by
  simp only [Certificate.Valid, WeightedSquares.Represents]
  decide +kernel

theorem decay_flow (t : ℝ) (i : Fin 1) :
    HasDerivWithinAt (fun t => (fun _ : Fin 1 => Real.exp (-t)) i)
      ((realMatrix decayA).mulVec (fun _ => Real.exp (-t)) i) (Set.Ici 0) t := by
  have h : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg' t).exp
  convert h.hasDerivWithinAt using 1
  simp [realMatrix, decayA, Matrix.mulVec, dotProduct]

/-- The certificate bounds the explicit solution's energy by its initial value. -/
theorem decay_bound (t : ℝ) (forward : 0 ≤ t) : Real.exp (-t) ^ 2 ≤ 1 := by
  have h := (certificate_energy_bound decayA unitP decayCertificate decay_valid
    (fun t _ => Real.exp (-t)) 0 (fun t _ i => decay_flow t i) forward).2
  simpa [quadratic, realMatrix, unitP, Matrix.mulVec, dotProduct, pow_two] using h

-- Growth `x' = x` has a negative dissipation form, so no certificate can be valid.
example : ¬ ∀ x : Fin 1 → ℝ, 0 ≤ quadratic (dissipation ![![1]] unitP) x := by
  intro h
  have h1 := h ![1]
  have e : dissipation ![![1]] unitP = ![![-2]] := by decide +kernel
  rw [e] at h1
  norm_num [quadratic, realMatrix, Matrix.mulVec, dotProduct] at h1

example (certificate : Certificate 1) : ¬ certificate.Valid ![![1]] unitP := by
  intro valid
  have h := certificate.decrease.nonnegative _ valid.2 ![1]
  have e : dissipation ![![1]] unitP = ![![-2]] := by decide +kernel
  rw [e] at h
  norm_num [quadratic, realMatrix, Matrix.mulVec, dotProduct] at h

-- For a rotation and `P = I` the dissipation vanishes: the certificate is valid
-- with an empty decrease family, so it yields a bound and nothing more.
def rotation : QMatrix 2 := ![![0, 1], ![-1, 0]]
def identityP : QMatrix 2 := ![![1, 0], ![0, 1]]
example : dissipation rotation identityP = 0 := by decide +kernel
example : (Certificate.mk
    { count := 2, weight := ![1, 1], vector := ![![1, 0], ![0, 1]] }
    { count := 0, weight := Fin.elim0, vector := Fin.elim0 }).Valid rotation identityP := by
  simp only [Certificate.Valid, WeightedSquares.Represents]
  decide +kernel

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.LinearEnergy.dotProduct_derivative'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dotProduct_derivative

/--
info: 'GimleLean.Analysis.QuadraticEnergy.dissipation_identity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dissipation_identity

/--
info: 'GimleLean.Analysis.QuadraticEnergy.quadratic_hasDerivWithinAt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadratic_hasDerivWithinAt

/--
info: 'GimleLean.Analysis.QuadraticEnergy.quadratic_hasDerivWithinAt_of_linear'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadratic_hasDerivWithinAt_of_linear

/--
info: 'GimleLean.Analysis.QuadraticEnergy.quadratic_antitoneOn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadratic_antitoneOn

/--
info: 'GimleLean.Analysis.QuadraticEnergy.certificate_energy_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certificate_energy_bound

/--
info: 'GimleLeanTest.Analysis.QuadraticEnergy.flow_identity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms flow_identity

/--
info: 'GimleLeanTest.Analysis.QuadraticEnergy.line_derivative'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms line_derivative

/--
info: 'GimleLeanTest.Analysis.QuadraticEnergy.decay_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms decay_bound

end GimleLeanTest.Analysis.QuadraticEnergy
