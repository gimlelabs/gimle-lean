module

public import GimleLean.Streams.Heat

/-! Regressions for polynomial heat evolution.

Pinned here: the heat polynomials of `x²`, `x⁴`, affine and zero profiles; the
evaluated field and its uniqueness among polynomial fields; the factorials an
exponential-basis coefficient carries; the closed-form stream is the Picard
solution of the causal recurrence; integration from a different boundary does
not reconstruct the stream, and a changed coefficient is not a solution. The
last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Streams.Heat

open GimleLean.Streams
open GimleLean.Streams.Heat

local notation "T" => (MvPolynomial.X 0 : Poly 2)
local notation "X" => (MvPolynomial.X 1 : Poly 2)

/-! ### Heat polynomials -/

theorem square : solution (_root_.Polynomial.X ^ 2) = X ^ 2 + 2 * T := by
  rw [solution, cutoff, _root_.Polynomial.natDegree_X_pow]
  simp [Finset.sum_range_succ, term, lift]
  ring

theorem quartic : solution (_root_.Polynomial.X ^ 4) =
    X ^ 4 + 12 * T * X ^ 2 + 12 * T ^ 2 := by
  rw [solution, cutoff, _root_.Polynomial.natDegree_X_pow]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, term, lift,
    _root_.Polynomial.iterate_derivative_X_pow_eq_natCast_mul]
  apply field_injective
  intro y
  simp [Nat.descFactorial_succ, Nat.factorial_succ, map_ofNat]
  ring

/-- Affine profiles are stationary. -/
theorem affine (a b : ℚ) :
    solution (_root_.Polynomial.C a * _root_.Polynomial.X + _root_.Polynomial.C b) =
      MvPolynomial.C a * X + MvPolynomial.C b := by
  rw [solution_of_natDegree_le_one _ (_root_.Polynomial.natDegree_linear_le)]
  simp [lift]

theorem zero_profile : solution 0 = 0 := by
  rw [solution_of_natDegree_le_one _ (by simp)]
  simp [lift]

/-- The cutoff only stops the sum: a longer range adds zero terms. -/
example : solution (_root_.Polynomial.X ^ 2) =
    ∑ k ∈ Finset.range (7 + 1), term (_root_.Polynomial.X ^ 2) k :=
  solution_eq_sum _ (by rw [cutoff, _root_.Polynomial.natDegree_X_pow]; norm_num)

/-! ### The real field -/

/-- The evaluated field of the `x²` solution is `x² + 2t`. -/
theorem square_field (t x : ℝ) :
    field (solution (_root_.Polynomial.X ^ 2)) ![t, x] = x ^ 2 + 2 * t := by
  rw [square]
  simp

/-- A polynomial field satisfying the heat equation with profile `x²` is `x² + 2t`. -/
theorem square_unique (q : Poly 2)
    (pde : ∀ t x : ℝ, deriv (fun s => field q ![s, x]) t =
      deriv (fun y => deriv (fun z => field q ![t, z]) y) x)
    (initial : ∀ x : ℝ, field q ![0, x] = x ^ 2) : q = X ^ 2 + 2 * T := by
  rw [← square]
  exact field_unique _ q pde (fun x => by simpa using initial x)

/-- The constructed field satisfies the equation and the initial profile. -/
example (p : Profile) (t x : ℝ) :
    deriv (fun s => field (solution p) ![s, x]) t =
        deriv (fun y => deriv (fun z => field (solution p) ![t, z]) y) x ∧
      field (solution p) ![0, x] = _root_.Polynomial.aeval x p :=
  ⟨solution_pde p t x, solution_initial p x⟩

/-! ### The formal stream, in both bases -/

private theorem single_eq_iff (i : Fin 2) (k : ℕ) (n : Index 2) :
    Finsupp.single i k = n ↔ n 0 = Finsupp.single i k 0 ∧ n 1 = Finsupp.single i k 1 := by
  rw [Finsupp.ext_iff, Fin.forall_fin_two]
  exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩

/-- EGF raw coefficients carry the factorials: `x²` at `(0,2)` is `2!·1`, `2t`
at `(1,0)` is `1!·2`. -/
theorem egf_coefficients :
    stream .egf (_root_.Polynomial.X ^ 2) (Finsupp.single 1 2) = 2 ∧
      stream .egf (_root_.Polynomial.X ^ 2) (Finsupp.single 0 1) = 2 ∧
      stream .ogf (_root_.Polynomial.X ^ 2) (Finsupp.single 1 2) = 1 := by
  simp only [stream, ofPoly_egf_apply, ofPoly_ogf_apply, square, factorial, Fin.prod_univ_two]
  simp [MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X, coeff_ofNat_mul, single_eq_iff]

/-- The closed-form stream is the Picard solution of the causal recurrence:
the general construction agrees with the special case built independently. -/
theorem stream_eq_solution (basis : Basis) (p : Profile) :
    stream basis p = Causal.solution basis 0
      (fun u => derivative basis 1 (derivative basis 1 u)) (boundary basis p) :=
  Causal.eq_solution
    (fun _ _ _ h => Causal.derivative_causal basis (by decide)
      (Causal.derivative_causal basis (by decide) h)) _
    (stream_pde basis p) (stream_boundary basis p)

/-- Integrating the stream's own `D_x²` from its profile returns it. -/
theorem stream_reconstructs (basis : Basis) (p : Profile) :
    integral basis 0 (derivative basis 1 (derivative basis 1 (stream basis p)))
      (boundary basis p) = stream basis p :=
  (reconstructs_iff basis _ _).mpr ⟨stream_pde basis p, stream_boundary basis p⟩

/-! ### What fails -/

/-- The `x²` stream is not reconstructed from the `x⁴` boundary. -/
theorem changed_boundary (basis : Basis) :
    integral basis 0
        (derivative basis 1 (derivative basis 1 (stream basis (_root_.Polynomial.X ^ 2))))
        (boundary basis (_root_.Polynomial.X ^ 4)) ≠
      stream basis (_root_.Polynomial.X ^ 2) := by
  intro reconstructed
  obtain ⟨pde, slice⟩ := (reconstructs_iff basis _ _).mp reconstructed
  have same := formal_unique basis _ _ pde (stream_pde basis (_root_.Polynomial.X ^ 4))
    (fun n zero => by rw [slice n zero, stream_boundary basis _ n zero])
  have h := ofPoly_injective basis same
  rw [square, quartic] at h
  have c := congrArg (fun q => field q ![0, 2]) h
  norm_num at c

/-- Changing the `t` coefficient of `x² + 2t` to 3 leaves the profile but breaks
the equation: uniqueness refuses it. -/
theorem changed_coefficient :
    ¬ (MvPolynomial.pderiv 0 (X ^ 2 + 3 * T) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (X ^ 2 + 3 * T))) := by
  intro pde
  have h := poly_unique (_root_.Polynomial.X ^ 2) (X ^ 2 + 3 * T) pde (fun n zero => by
    rw [← coeff_solution_slice _ n zero, square]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    congr 1
    rw [MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
    simp [zero])
  rw [square] at h
  have c := congrArg (fun q => field q ![1, 0]) h
  norm_num at c

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Streams.Heat.solution_eq_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms solution_eq_sum
/--
info: 'GimleLean.Streams.Heat.solution_of_natDegree_le_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms solution_of_natDegree_le_one
/--
info: 'GimleLean.Streams.Heat.pde_poly'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pde_poly
/--
info: 'GimleLean.Streams.Heat.coeff_solution_slice'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coeff_solution_slice
/--
info: 'GimleLean.Streams.Heat.field_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms field_solution
/--
info: 'GimleLean.Streams.Heat.field_pde_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms field_pde_iff
/--
info: 'GimleLean.Streams.Heat.field_initial_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms field_initial_iff
/--
info: 'GimleLean.Streams.Heat.solution_pde'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms solution_pde
/--
info: 'GimleLean.Streams.Heat.solution_initial'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms solution_initial
/--
info: 'GimleLean.Streams.Heat.stream_pde'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stream_pde
/--
info: 'GimleLean.Streams.Heat.stream_boundary'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stream_boundary
/--
info: 'GimleLean.Streams.Heat.reconstructs_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms reconstructs_iff
/--
info: 'GimleLean.Streams.Heat.formal_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms formal_unique
/--
info: 'GimleLean.Streams.Heat.poly_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms poly_unique
/--
info: 'GimleLean.Streams.Heat.field_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms field_unique
/--
info: 'GimleLeanTest.Streams.Heat.quartic'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms quartic
/--
info: 'GimleLeanTest.Streams.Heat.square_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms square_unique
/--
info: 'GimleLeanTest.Streams.Heat.stream_eq_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stream_eq_solution
/--
info: 'GimleLeanTest.Streams.Heat.changed_boundary'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms changed_boundary
/--
info: 'GimleLeanTest.Streams.Heat.changed_coefficient'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms changed_coefficient

end GimleLeanTest.Streams.Heat
