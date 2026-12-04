/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.Streams.Grid

/-! # Coefficients of the stream primitives at a degree vector

Each primitive operation on formal streams has an exact coefficient formula
at a degree vector `k : Fin d → ℕ`, in either coefficient basis:

* a constant is its value at `k = 0` and zero elsewhere, an axis variable is
  one at the unit vector of its axis (`constant_coefficient`,
  `axisVariable_coefficient`);
* a derivative reads the next coefficient along its axis, with the factor
  `k_axis + 1` in the ordinary basis and `1` in the exponential one
  (`derivative_coefficient`);
* an integral reads the boundary at degree zero and otherwise the previous
  coefficient, divided by `k_axis` in the ordinary basis
  (`integral_coefficient`);
* a product is the sum over the grid of splits `k = g + (k − g)`, weighted by
  the multinomial `k! / (g! (k − g)!)` in the exponential basis
  (`product_coefficient`).

The factors are plain rational functions of the degree vector, so they
compute. -/

@[expose] public section

namespace GimleLean.Streams.Lowering

open GimleLean.Streams

namespace Degrees

variable {d : Nat}

/-- One axis moved to a given degree. A plain `if` rather than a dependent
update, so it reduces in the kernel. -/
def set (k : Degrees d) (axis : Fin d) (degree : ℕ) : Degrees d :=
  fun i => if i = axis then degree else k i

/-- The index with one axis moved to a given degree. -/
theorem toIndex_update (k : Degrees d) (axis : Fin d) (degree : ℕ) :
    (k.toIndex).update axis degree = (k.set axis degree).toIndex := by
  ext i
  by_cases same : i = axis
  · subst same; simp [set]
  · simp [Finsupp.update_apply, same, set]

/-- `α₁!⋯α_d!`, computably. -/
def factorial (k : Degrees d) : ℚ := ∏ i, ((k i).factorial : ℚ)

theorem factorial_toIndex (k : Degrees d) : Streams.factorial k.toIndex = k.factorial := rfl

theorem toIndex_eq_zero (k : Degrees d) : k.toIndex = 0 ↔ k = 0 := by
  constructor
  · intro zero; funext i; simpa using congrArg (· i) zero
  · rintro rfl; ext i; simp

theorem toIndex_eq_single (k : Degrees d) (axis : Fin d) :
    k.toIndex = Finsupp.single axis 1 ↔ k = Pi.single axis 1 := by
  constructor
  · intro same
    funext i
    have := congrArg (· i) same
    simp only [Degrees.toIndex_apply] at this
    rw [this]
    by_cases h : i = axis
    · subst h; simp
    · simp [h]
  · rintro rfl
    ext i
    by_cases h : i = axis
    · subst h; simp
    · simp [h]

end Degrees

/-- The raw coefficient of a constant at a degree vector. -/
def constantCoefficient {d : Nat} (q : ℚ) (k : Degrees d) : ℚ :=
  if k = 0 then q else 0

theorem constant_coefficient {d : Nat} (basis : Basis) (q : ℚ) (k : Degrees d) :
    Streams.constant basis q k.toIndex = constantCoefficient q k := by
  have plain : (MvPowerSeries.C q : Stream d) k.toIndex = constantCoefficient q k := by
    change MvPowerSeries.coeff k.toIndex (MvPowerSeries.C q) = _
    rw [MvPowerSeries.coeff_C]
    simp [constantCoefficient, Degrees.toIndex_eq_zero]
  cases basis with
  | ogf => exact plain
  | egf =>
      change Streams.factorial k.toIndex * _ = _
      rw [plain]
      by_cases zero : k = 0
      · subst zero; simp [constantCoefficient, Streams.factorial]
      · simp [constantCoefficient, zero]

/-- The raw coefficient of an axis variable at a degree vector. -/
def variableCoefficient {d : Nat} (axis : Fin d) (k : Degrees d) : ℚ :=
  if k = Pi.single axis 1 then 1 else 0

theorem axisVariable_coefficient {d : Nat} (basis : Basis) (axis : Fin d) (k : Degrees d) :
    Streams.axisVariable basis axis k.toIndex = variableCoefficient axis k := by
  have plain : (MvPowerSeries.X axis : Stream d) k.toIndex = variableCoefficient axis k := by
    change MvPowerSeries.coeff k.toIndex (MvPowerSeries.X axis) = _
    rw [MvPowerSeries.coeff_X]
    simp [variableCoefficient, Degrees.toIndex_eq_single]
  cases basis with
  | ogf => exact plain
  | egf =>
      change Streams.factorial k.toIndex * _ = _
      rw [plain]
      by_cases one : k = Pi.single axis 1
      · subst one
        simp [variableCoefficient, Streams.factorial, Pi.single_apply]
        apply Finset.prod_eq_one
        intro i _
        by_cases h : i = axis <;> simp [h]
      · simp [variableCoefficient, one]

/-- The factor a derivative applies to the next coefficient along its axis. -/
def derivativeFactor {d : Nat} (basis : Basis) (axis : Fin d) (k : Degrees d) : ℚ :=
  match basis with
  | .ogf => (k axis + 1 : ℚ)
  | .egf => 1

theorem derivative_coefficient {d : Nat} (basis : Basis) (axis : Fin d) (a : Stream d)
    (k : Degrees d) :
    Streams.derivative basis axis a k.toIndex =
      derivativeFactor basis axis k * a ((k.set axis (k axis + 1)).toIndex) := by
  cases basis <;> simp [Streams.derivative, derivativeFactor, Degrees.toIndex_update]

/-- The factor an integral applies to the previous coefficient along its axis. -/
def integralFactor {d : Nat} (basis : Basis) (axis : Fin d) (k : Degrees d) : ℚ :=
  match basis with
  | .ogf => 1 / (k axis : ℚ)
  | .egf => 1

theorem integral_coefficient {d : Nat} (basis : Basis) (axis : Fin d) (a boundary : Stream d)
    (k : Degrees d) :
    Streams.integral basis axis a boundary k.toIndex =
      if k axis = 0 then boundary k.toIndex else
        integralFactor basis axis k * a ((k.set axis (k axis - 1)).toIndex) := by
  cases basis <;> by_cases zero : k axis = 0 <;>
    simp [Streams.integral, integralFactor, zero, Degrees.toIndex_update, div_eq_inv_mul]

/-- The weight of one split `k = g + (k − g)` in a product. -/
def productWeight {d : Nat} (basis : Basis) (k g : Degrees d) : ℚ :=
  match basis with
  | .ogf => 1
  | .egf => k.factorial / (g.factorial * (k - g).factorial)

theorem product_coefficient {d : Nat} (basis : Basis) (a b : Stream d) (k : Degrees d) :
    Streams.product basis a b k.toIndex =
      ((grid d k).map fun g => productWeight basis k g * a g.toIndex * b (k - g).toIndex).sum := by
  have split (u v : Stream d) :
      (u * v : Stream d) k.toIndex =
        ((grid d k).map fun g => u g.toIndex * v (k - g).toIndex).sum := by
    change MvPowerSeries.coeff k.toIndex (u * v) = _
    rw [MvPowerSeries.coeff_mul]
    exact sum_antidiagonal k (fun p q => u p * v q)
  cases basis with
  | ogf =>
      change (decode .ogf a * decode .ogf b) k.toIndex = _
      simp [decode, split, productWeight]
  | egf =>
      change Streams.factorial k.toIndex * (decode .egf a * decode .egf b) k.toIndex = _
      rw [split, ← List.sum_map_mul_left, Degrees.factorial_toIndex]
      congr 1
      apply List.map_congr_left
      intro g _
      simp only [decode, productWeight, Degrees.factorial_toIndex]
      have gpos : g.factorial ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
        exact_mod_cast Nat.factorial_ne_zero (g i)
      have rpos : (k - g).factorial ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
        exact_mod_cast Nat.factorial_ne_zero ((k - g) i)
      field_simp

end GimleLean.Streams.Lowering
