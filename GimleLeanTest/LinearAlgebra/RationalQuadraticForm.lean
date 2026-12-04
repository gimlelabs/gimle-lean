module

public import GimleLean.LinearAlgebra.RationalQuadraticForm
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

/-! Regressions for rational quadratic forms and weighted-square certificates:
cross terms, transposes in `AᵀP + PA`, fractional weights, semidefinite and empty
cases, and data that must be rejected. The last section asserts the axiom policy
with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.LinearAlgebra.RationalQuadraticForm
open GimleLean.LinearEnergy

-- A damped oscillator `x' = y, y' = -x - 2y` with energy `2x² + 2y²`.
def oscillatorA : QMatrix 2 := ![![0, 1], ![-1, -2]]
def oscillatorP : QMatrix 2 := ![![2, 0], ![0, 2]]

def oscillatorCertificate : Certificate 2 where
  positive := { count := 2, weight := ![2, 2], vector := ![![1, 0], ![0, 1]] }
  decrease := { count := 1, weight := ![8], vector := ![![0, 1]] }

theorem oscillator_valid : oscillatorCertificate.Valid oscillatorA oscillatorP := by
  simp only [Certificate.Valid, WeightedSquares.Represents]
  decide +kernel

-- Full entry recomputation recovers D=diag(0,8), hence V'=-8y².
example : dissipation oscillatorA oscillatorP = ![![0, 0], ![0, 8]] := by
  decide +kernel

-- A changed damping sign invalidates the stored decrease decomposition.
def changedDamping : QMatrix 2 := ![![0, 1], ![-1, 2]]
example : ¬ oscillatorCertificate.Valid changedDamping oscillatorP := by
  simp only [Certificate.Valid, WeightedSquares.Represents]
  decide +kernel

-- Off-diagonal entries contribute TWICE to a symmetric quadratic's cross term.
abbrev sharedSquare : WeightedSquares 2 where
  count := 1
  weight := ![1]
  vector := ![![1, 1]]

example : sharedSquare.Represents ![![1, 1], ![1, 1]] := by
  simp only [WeightedSquares.Represents]
  decide +kernel
example (x : Fin 2 → ℝ) : quadratic sharedSquare.matrix x = (x 0 + x 1)^2 := by
  simp [quadratic, realMatrix, Matrix.mulVec, dotProduct,
    WeightedSquares.matrix, termMatrix, sharedSquare, Fin.sum_univ_two]
  ring

-- Check every entry: retaining diagonals but changing a cross term is invalid.
example : ¬ sharedSquare.Represents ![![1, 0], ![1, 1]] := by
  simp only [WeightedSquares.Represents]
  decide +kernel

-- A nonsymmetric matrix keeps both cross terms in its form.
example (x y : ℝ) : quadratic ![![1, 2], ![3, 4]] ![x, y] = x^2 + 5*x*y + 4*y^2 := by
  simp [quadratic, realMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

-- Asymmetric A and nonuniform P expose mistaken transposes in AᵀP+PA.
def asymmetricA : QMatrix 2 := ![![-1, 1], ![-2, -2]]
def asymmetricP : QMatrix 2 := ![![2, 0], ![0, 1]]
def asymmetricCertificate : Certificate 2 where
  positive := { count := 2, weight := ![2, 1], vector := ![![1, 0], ![0, 1]] }
  decrease := { count := 2, weight := ![4, 4], vector := ![![1, 0], ![0, 1]] }
theorem asymmetric_valid : asymmetricCertificate.Valid asymmetricA asymmetricP := by
  simp only [Certificate.Valid, WeightedSquares.Represents]
  decide +kernel

-- Three dimensions, noncommuting A/P and a fractional weighted-square factor.
def threeA : QMatrix 3 := ![![-1, 1, 0], ![0, -2, 0], ![0, 0, -3]]
def threeP : QMatrix 3 := ![![2, 1, 0], ![1, 1, 0], ![0, 0, 1]]
def threeCertificate : Certificate 3 where
  positive :=
    { count := 3
      weight := ![1, 1, 1]
      vector := ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]] }
  decrease :=
    { count := 3
      weight := ![4, 7/4, 6]
      vector := ![![1, 1/4, 0], ![0, 1, 0], ![0, 0, 1]] }
theorem three_valid : threeCertificate.Valid threeA threeP := by
  simp only [Certificate.Valid, WeightedSquares.Represents]
  decide +kernel
example : dissipation threeA threeP = ![![4, 1, 0], ![1, 2, 0], ![0, 0, 6]] := by
  decide +kernel

/-- Validity gives nonnegativity of both forms at every real vector. -/
theorem three_nonnegative (x : Fin 3 → ℝ) :
    0 ≤ quadratic threeP x ∧ 0 ≤ quadratic (dissipation threeA threeP) x :=
  ⟨threeCertificate.positive.nonnegative _ three_valid.1 x,
    threeCertificate.decrease.nonnegative _ three_valid.2 x⟩

-- A semidefinite energy certificate does not control the unobserved unstable state.
def partialA : QMatrix 2 := ![![-1, 0], ![0, 1]]
def partialP : QMatrix 2 := ![![1, 0], ![0, 0]]
def partialCertificate : Certificate 2 where
  positive := { count := 1, weight := ![1], vector := ![![1, 0]] }
  decrease := { count := 1, weight := ![2], vector := ![![1, 0]] }
example : partialCertificate.Valid partialA partialP := by
  simp only [Certificate.Valid, WeightedSquares.Represents]
  decide +kernel
example (y : ℝ) : quadratic partialP ![0, y] = 0 := by
  simp [quadratic, realMatrix, partialP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Empty square families certify zero energy, including zero-dimensional systems.
abbrev noSquares (n : Nat) : WeightedSquares n where
  count := 0
  weight := Fin.elim0
  vector := Fin.elim0

example {n : Nat} (a : QMatrix n) :
    (Certificate.mk (noSquares n) (noSquares n)).Valid a 0 := by
  simp [Certificate.Valid, WeightedSquares.Represents, noSquares,
    WeightedSquares.matrix, dissipation]

-- Negative weights fail even when a zero vector makes the entry sums vanish.
def negativeZero : WeightedSquares 1 where
  count := 1
  weight := ![-1]
  vector := ![![0]]
example : ¬ negativeZero.Represents 0 := by
  simp only [WeightedSquares.Represents]
  decide +kernel

-- An indefinite form has no weighted-square representation: it is negative somewhere.
example : ¬ ∃ s : WeightedSquares 2, s.Represents ![![1, 0], ![0, -1]] := by
  rintro ⟨s, valid⟩
  have h := s.nonnegative _ valid ![0, 1]
  norm_num [quadratic, realMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.LinearEnergy.real_dissipation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms real_dissipation

/--
info: 'GimleLean.LinearEnergy.quadratic_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadratic_sum

/--
info: 'GimleLean.LinearEnergy.quadratic_term'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quadratic_term

/--
info: 'GimleLean.LinearEnergy.WeightedSquares.nonnegative'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WeightedSquares.nonnegative

/--
info: 'GimleLeanTest.LinearAlgebra.RationalQuadraticForm.oscillator_valid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms oscillator_valid

/--
info: 'GimleLeanTest.LinearAlgebra.RationalQuadraticForm.three_nonnegative'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms three_nonnegative

end GimleLeanTest.LinearAlgebra.RationalQuadraticForm
