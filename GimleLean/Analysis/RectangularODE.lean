/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# Finite-interval solutions in a closed coordinate rectangle

A rectangle in `ℝⁿ` is a product of closed intervals `[lowerᵢ, upperᵢ]`;
degenerate intervals are permitted. A field is inward on it when its `i`-th
rate is nonnegative on the lower face `xᵢ = lowerᵢ` and nonpositive on the upper
face `xᵢ = upperᵢ`.

A field that is Lipschitz on the rectangle and inward there has, from every
point of the rectangle and for every natural duration `m`, a solution on
`[a, a + m]` that stays in the rectangle (`Rectangle.exists_solution`). This is
Atlas's `exists_forward_solution_in_Icc`, which gives a forward solution on the
whole half-line by coordinate projection, restricted to the interval. Only the
field on the rectangle is constrained, so no uniqueness is claimed.
-/

@[expose] public section

namespace GimleLean.Analysis.RectangularODE

structure Rectangle (n : ℕ) where
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  ordered : ∀ i, lower i ≤ upper i

namespace Rectangle
variable {n : ℕ} (R : Rectangle n)

def box : Set (Fin n → ℝ) := Set.Icc R.lower R.upper

/-- Inward-pointing lower and upper faces, including equality on a face. -/
def Inward (F : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ x ∈ R.box, ∀ i,
    (x i = R.lower i → 0 ≤ F x i) ∧ (x i = R.upper i → F x i ≤ 0)

/-- Actual existence for the original field, with its invariant rectangle. -/
theorem exists_solution {F : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}
    (hK : LipschitzOnWith K F R.box) (hin : R.Inward F)
    (a : ℝ) (x0 : Fin n → ℝ) (h0 : x0 ∈ R.box) (m : ℕ) :
    ∃ state : ℝ → Fin n → ℝ, state a = x0 ∧
      (∀ t ∈ Set.Icc a (a + m), state t ∈ R.box) ∧
      ∀ t ∈ Set.Icc a (a + m), ∀ i,
        HasDerivWithinAt (fun s => state s i) (F (state t) i)
          (Set.Icc a (a + m)) t := by
  obtain ⟨state, hs, hbox, hd⟩ :=
    MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc (fun i => R.ordered i) hK hin a h0
  exact ⟨state, hs, fun t ht => hbox t ht.1,
    fun t ht i => ((hasDerivAt_pi.mp (hd t ht.1)) i).hasDerivWithinAt⟩

end Rectangle
end GimleLean.Analysis.RectangularODE
