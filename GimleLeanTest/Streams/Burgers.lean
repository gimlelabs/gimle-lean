module

public import GimleLean.Streams.Burgers
public import GimleLeanTest.Streams.Heat

/-! Regressions for the formal Burgers stream.

Pinned here: the right-hand side is causal along `t` while `D_t` itself is
not, so the equation has exactly one formal solution from any boundary and
only the boundary's `t = 0` slice enters; the first Picard iterate from `x²`
at `ν = 1/10` and the low coefficients read off it in both bases, including
one where only the viscous term contributes (zero without viscosity) and one
where only the nonlinearity does; and the heat stream from `x²` is not the
Burgers stream. The last section asserts the axiom policy with `#guard_msgs`. -/

@[expose] public section

namespace GimleLeanTest.Streams.Burgers

open GimleLean.Streams
open GimleLean.Streams.Burgers

local notation "T" => (MvPolynomial.X 0 : Poly 2)
local notation "X" => (MvPolynomial.X 1 : Poly 2)

/-- The viscosity of these regressions. -/
def ν : ℚ := 1 / 10

/-! ### Causality and uniqueness -/

example (basis : Basis) (ν : ℚ) : Causal.IsCausal (0 : Fin 2) (rhs basis ν) := rhs_causal basis ν

/-- `D_t` reads a higher `t`-degree than it writes: it is not causal along `t`,
which is why `derivative_causal` asks for another axis. -/
theorem time_derivative_not_causal : ¬ Causal.IsCausal (0 : Fin 2) (derivative .ogf 0) := by
  intro causal
  have agree : Causal.AgreeBelow (0 : Fin 2) 0 (0 : Stream 2) (MvPowerSeries.X 0) := by
    intro m hm
    have zero : m 0 = 0 := Nat.le_zero.mp hm
    change (0 : ℚ) = MvPowerSeries.coeff m (MvPowerSeries.X 0)
    rw [MvPowerSeries.coeff_X, ite_eq_right]
    intro same
    have := congrArg (fun q : Index 2 => q 0) same
    simp [zero] at this
  have := causal 0 _ _ agree 0 le_rfl
  simp [derivative] at this
  change (0 : ℚ) = MvPowerSeries.coeff (Finsupp.single 0 1) (MvPowerSeries.X 0) at this
  simp [MvPowerSeries.coeff_X] at this

/-- Coefficients at `n 0 = 0` of `T * q` vanish. -/
theorem coeff_T_mul_slice (q : Poly 2) (n : Index 2) (zero : n 0 = 0) :
    (T * q).coeff n = 0 := by
  rw [MvPolynomial.coeff_X_mul']
  simp [zero]

/-- Positive `t`-degrees of the boundary argument do not reach the stream. -/
theorem boundary_slice_only (basis : Basis) (ν : ℚ) (g : Poly 2) :
    stream basis ν (ofPoly basis (X ^ 2 + T * g)) = stream basis ν (ofPoly basis (X ^ 2)) := by
  apply stream_congr_slice
  intro m zero
  cases basis <;> simp only [ofPoly_ogf_apply, ofPoly_egf_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_T_mul_slice _ _ zero, add_zero]

/-- Two solutions with the same profile agree, in either basis and for any `ν`. -/
example (basis : Basis) (ν : ℚ) (a b : Stream 2)
    (ha : derivative basis 0 a = rhs basis ν a) (hb : derivative basis 0 b = rhs basis ν b)
    (slice : ∀ m : Index 2, m 0 = 0 → a m = b m) : a = b :=
  formal_unique basis ν a b ha hb slice

/-- The constructed stream solves the equation, carries the slice and is
returned by integrating its own right-hand side. -/
example (basis : Basis) (ν : ℚ) (b : Stream 2) :
    derivative basis 0 (stream basis ν b) = rhs basis ν (stream basis ν b) ∧
      (∀ m : Index 2, m 0 = 0 → stream basis ν b m = b m) ∧
      integral basis 0 (rhs basis ν (stream basis ν b)) b = stream basis ν b :=
  ⟨stream_pde basis ν b, stream_slice basis ν b, stream_reconstructs basis ν b⟩

/-! ### Coefficients from `x²` -/

theorem C_fifth : (MvPolynomial.C (1 / 5) : Poly 2) = MvPolynomial.C ν * 2 := by
  rw [ν, show (1 / 5 : ℚ) = 1 / 10 * 2 by norm_num, MvPolynomial.C_mul, map_ofNat]

/-- First iterate: `x² + t(1/5 − 2x³)`. -/
theorem picard_one :
    picard ν (X ^ 2) 1 = X ^ 2 + T * (MvPolynomial.C (1 / 5) - 2 * X ^ 3) := by
  rw [picard, picard]
  apply integralPoly_eq
  · rw [C_fifth]
    simp only [rhsPoly, map_sub, map_add, Derivation.leibniz_pow, Derivation.leibniz,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, pderiv_ofNat]
    simp
    ring
  · intro n zero
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul_slice _ _ zero, add_zero]

/-- The stream's coefficient of `t` is `1/5`: the viscous term alone, since
`u₀·D_x u₀ = 2x³` has no constant part. -/
theorem coeff_t : stream .ogf ν (ofPoly .ogf (X ^ 2)) (Finsupp.single 0 1) = 1 / 5 := by
  rw [stream_ogf_coeff, Finsupp.single_eq_same, picard_one]
  simp [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C,
    Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.single_apply]

/-- The coefficient of `t x³` is `−2`: the nonlinearity alone. -/
theorem coeff_t_x3 :
    stream .ogf ν (ofPoly .ogf (X ^ 2)) (Finsupp.single 0 1 + Finsupp.single 1 3) = -2 := by
  have idx : (Finsupp.single 0 1 + Finsupp.single 1 3 : Index 2) 0 = 1 := by simp
  rw [stream_ogf_coeff, idx, picard_one]
  simp [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C,
    Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.single_apply]

/-- The EGF raw coefficient carries the factorials: `1!·3!·(−2) = −12`. -/
theorem coeff_t_x3_egf :
    stream .egf ν (ofPoly .egf (X ^ 2)) (Finsupp.single 0 1 + Finsupp.single 1 3) = -12 := by
  have idx : (Finsupp.single 0 1 + Finsupp.single 1 3 : Index 2) 0 = 1 := by simp
  rw [stream_ofPoly_apply, idx, picard_one, ofPoly_egf_apply]
  simp [factorial, Fin.prod_univ_two, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_pow,
    MvPolynomial.coeff_C, Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.single_apply]
  norm_num

/-- The slice is the profile: the coefficient of `x²` at `t⁰` is `1`. -/
example : stream .ogf ν (ofPoly .ogf (X ^ 2)) (Finsupp.single 1 2) = 1 := by
  rw [stream_slice _ _ _ _ (by simp), ofPoly_ogf_apply, MvPolynomial.coeff_X_pow]
  simp

/-- A wrong coefficient is refuted by the same computation. -/
example : stream .ogf ν (ofPoly .ogf (X ^ 2)) (Finsupp.single 0 1) ≠ 0 := by
  rw [coeff_t]; norm_num

/-- Without viscosity the first iterate is `x² − 2t x³`. -/
theorem picard_one_inviscid : picard 0 (X ^ 2) 1 = X ^ 2 - T * (2 * X ^ 3) := by
  rw [picard, picard]
  apply integralPoly_eq
  · simp only [rhsPoly, map_sub, Derivation.leibniz_pow, Derivation.leibniz,
      MvPolynomial.pderiv_X, pderiv_ofNat]
    simp
    ring
  · intro n zero
    rw [MvPolynomial.coeff_sub, coeff_T_mul_slice _ _ zero, sub_zero]

/-- Without viscosity the `t`-coefficient vanishes: `1/5` is the viscous term's. -/
theorem coeff_t_inviscid : stream .ogf 0 (ofPoly .ogf (X ^ 2)) (Finsupp.single 0 1) = 0 := by
  rw [stream_ogf_coeff, Finsupp.single_eq_same, picard_one_inviscid]
  simp [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_pow, Finsupp.ext_iff,
    Fin.forall_fin_two, Finsupp.single_apply]

/-- Affine data: the first iterate of `x` is `x − t x`, the start of `x/(1+t)`;
the viscous term vanishes identically. -/
theorem picard_affine_one : picard ν X 1 = X - T * X := by
  rw [picard, picard]
  apply integralPoly_eq
  · simp only [rhsPoly, map_sub, Derivation.leibniz, MvPolynomial.pderiv_X]
    simp
  · intro n zero
    rw [MvPolynomial.coeff_sub, coeff_T_mul_slice _ _ zero, sub_zero]

/-! ### The heat stream from `x²` is not the Burgers stream -/

/-- `x² + 2t` solves heat, not Burgers: its `t`-coefficient is `2`, not `1/5`. -/
theorem heat_ne_burgers :
    Heat.stream .ogf (_root_.Polynomial.X ^ 2) ≠ stream .ogf ν (ofPoly .ogf (X ^ 2)) := by
  intro same
  have := congrFun same (Finsupp.single 0 1)
  rw [coeff_t, Heat.stream, GimleLeanTest.Streams.Heat.square, ofPoly_ogf_apply] at this
  simp [MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X, Finsupp.ext_iff, Fin.forall_fin_two,
    Finsupp.single_apply] at this
  norm_num at this

/-! ### The axiom policy, asserted -/

/--
info: 'GimleLean.Streams.Causal.solution_reconstructs'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.Causal.solution_reconstructs
/--
info: 'GimleLean.Streams.Causal.solution_pde'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.Causal.solution_pde
/--
info: 'GimleLean.Streams.Causal.formal_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.Causal.formal_unique
/--
info: 'GimleLean.Streams.Causal.eq_solution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.Causal.eq_solution
/--
info: 'GimleLean.Streams.Causal.solution_congr_slice'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.Causal.solution_congr_slice
/--
info: 'GimleLean.Streams.Causal.reconstructs_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GimleLean.Streams.Causal.reconstructs_iff
/--
info: 'GimleLean.Streams.Burgers.rhs_causal'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rhs_causal
/--
info: 'GimleLean.Streams.Burgers.stream_pde'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stream_pde
/--
info: 'GimleLean.Streams.Burgers.stream_slice'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stream_slice
/--
info: 'GimleLean.Streams.Burgers.stream_reconstructs'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stream_reconstructs
/--
info: 'GimleLean.Streams.Burgers.formal_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms formal_unique
/--
info: 'GimleLean.Streams.Burgers.eq_stream'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_stream
/--
info: 'GimleLean.Streams.Burgers.stream_congr_slice'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stream_congr_slice
/--
info: 'GimleLean.Streams.Burgers.reconstructs_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms reconstructs_iff
/--
info: 'GimleLean.Streams.Burgers.rhs_ofPoly'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rhs_ofPoly
/--
info: 'GimleLean.Streams.Burgers.approx_ofPoly'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms approx_ofPoly
/--
info: 'GimleLean.Streams.Burgers.stream_ofPoly_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stream_ofPoly_apply
/--
info: 'GimleLean.Streams.Burgers.stream_ogf_coeff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stream_ogf_coeff
/--
info: 'GimleLean.Streams.Burgers.integralPoly_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integralPoly_eq
/--
info: 'GimleLeanTest.Streams.Burgers.time_derivative_not_causal'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms time_derivative_not_causal
/--
info: 'GimleLeanTest.Streams.Burgers.boundary_slice_only'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms boundary_slice_only
/--
info: 'GimleLeanTest.Streams.Burgers.coeff_t'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coeff_t
/--
info: 'GimleLeanTest.Streams.Burgers.coeff_t_x3_egf'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coeff_t_x3_egf
/--
info: 'GimleLeanTest.Streams.Burgers.coeff_t_inviscid'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coeff_t_inviscid
/--
info: 'GimleLeanTest.Streams.Burgers.heat_ne_burgers'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms heat_ne_burgers

end GimleLeanTest.Streams.Burgers
