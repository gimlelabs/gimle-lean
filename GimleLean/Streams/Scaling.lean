/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.Streams.Core

/-! # Scaling a formal stream by a rational

The Cauchy product with a constant stream is coefficientwise scaling, in
either coefficient basis: the factorial weights of the exponential basis
cancel against the constant's single coefficient. Hence the product of two
constants is the constant of the product, and scaling by one is the identity.
The stream product is commutative.

These are the identities a linear equation `q · D u + r = o` needs in order
to be solved for `D u` by dividing through by an exact nonzero `q`. -/

@[expose] public section

namespace GimleLean.Streams

/-- Coefficientwise scaling by an exact rational. -/
def scaled {d : Nat} (q : ℚ) (a : Stream d) : Stream d := fun n => q * a n

theorem constant_apply {d : Nat} (basis : Basis) (q : ℚ) (n : Index d) :
    constant basis q n = if n = 0 then q else 0 := by
  cases basis with
  | ogf =>
    change MvPowerSeries.coeff n (MvPowerSeries.C q) = _
    rw [MvPowerSeries.coeff_C]
  | egf =>
    change factorial n * MvPowerSeries.coeff n (MvPowerSeries.C q) = _
    rw [MvPowerSeries.coeff_C]
    split
    · subst n; simp [factorial]
    · simp

/-- The product with a constant is coefficientwise scaling, in either basis. -/
theorem product_constant {d : Nat} (basis : Basis) (q : ℚ) (a : Stream d) :
    product basis (constant basis q) a = scaled q a := by
  funext n
  cases basis with
  | ogf =>
    change MvPowerSeries.coeff n (MvPowerSeries.C q * a) = _
    rw [MvPowerSeries.coeff_C_mul]
    rfl
  | egf =>
    change factorial n * MvPowerSeries.coeff n
      (decode .egf (encode .egf (MvPowerSeries.C q)) * decode .egf a) = _
    rw [decode_encode, MvPowerSeries.coeff_C_mul]
    change factorial n * (q * (a n / factorial n)) = q * a n
    field_simp [factorial_ne_zero n]

theorem product_comm {d : Nat} (basis : Basis) (a b : Stream d) :
    product basis a b = product basis b a := by
  rw [product, product, mul_comm]

theorem scaled_constant {d : Nat} (basis : Basis) (q c : ℚ) :
    scaled q (constant (d := d) basis c) = constant basis (q * c) := by
  funext n
  simp only [scaled, constant_apply]
  split <;> simp

theorem scaled_one {d : Nat} (a : Stream d) : scaled 1 a = a := by
  funext n; simp [scaled]

end GimleLean.Streams
