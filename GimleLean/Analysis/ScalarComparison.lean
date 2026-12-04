/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.Analysis.ScalarBarrier
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Scalar comparison on a closed interval

Throughout, `v : ℝ → ℝ` has derivative `r t` within `[a, b]` at every
`t ∈ [a, b]`.

* If `v a ≥ 0` and `r t ≥ 0` at every `t ∈ [a, b)` with `v t ≤ 0`, then `v ≥ 0` on
  `[a, b]` (`nonnegative_of_derivative`). Zero rates on the boundary are allowed,
  and rates may be negative where `v > 0`. The rate condition must hold on the
  whole nonpositive region, not only on `{v = 0}`: `-t³` on `[0, 1]` has a zero
  rate where it vanishes and still becomes negative. The proof tilts `-v` by
  `δ (t − a)` for a small `δ > 0`, which makes the boundary rate strict, and
  applies the barrier of `GimleLean.Analysis.ScalarBarrier`.
* If `B` has derivative `B' t` within `[a, b]`, `v a ≤ B a` and `r ≤ B'` on
  `[a, b)`, then `v ≤ B` on `[a, b]` (`le_of_derivative_le`), by applying the
  first rule to `B − v`. This is the conclusion of Mathlib's
  `image_le_of_deriv_right_le_deriv_boundary`, under closed-interval derivative
  hypotheses.

-/

@[expose] public section

namespace GimleLean.Analysis.ScalarComparison

/-- Nonnegative rates throughout the nonpositive region prevent a scalar solution
from leaving the nonnegative half-line, including at the closed right endpoint. -/
theorem nonnegative_of_derivative (value rate : ℝ → ℝ) (a b : ℝ)
    (derivative : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt value (rate t) (Set.Icc a b) t)
    (initial : 0 ≤ value a)
    (inward : ∀ t ∈ Set.Ico a b, value t ≤ 0 → 0 ≤ rate t) :
    ∀ t ∈ Set.Icc a b, 0 ≤ value t := by
  intro t ht
  by_contra h
  have hv : value t < 0 := lt_of_not_ge h
  have hab : 0 < b - a + 1 := by linarith [ht.1, ht.2]
  let delta := -value t / (b - a + 1)
  have hd : 0 < delta := div_pos (neg_pos.mpr hv) hab
  have hmul : delta * (b - a + 1) = -value t := div_mul_cancel₀ _ (ne_of_gt hab)
  have fence := ScalarBarrier.sublevel_of_boundary_derivative
    (fun s => -value s - delta * (s - a)) (fun s => -rate s - delta) a b 0
    (fun s hs => by
      simpa only [Pi.neg_apply, Pi.sub_apply, id_eq, mul_one] using! (derivative s hs).neg.sub
        (((hasDerivAt_id s).hasDerivWithinAt.sub_const a).const_mul delta))
    (by simpa using neg_nonpos.mpr initial) (by
      intro s hs hb
      have nonpos : value s ≤ 0 := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hs.1)]
      have := inward s hs nonpos
      linarith)
  have := fence t ht
  nlinarith [mul_nonneg hd.le (sub_nonneg.mpr ht.2)]

/-- A closed-interval comparison with a supplied differentiable upper function. -/
theorem le_of_derivative_le (value rate bound slope : ℝ → ℝ) (a b : ℝ)
    (derivative : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt value (rate t) (Set.Icc a b) t)
    (bound_derivative : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt bound (slope t) (Set.Icc a b) t)
    (initial : value a ≤ bound a)
    (rates : ∀ t ∈ Set.Ico a b, rate t ≤ slope t) :
    ∀ t ∈ Set.Icc a b, value t ≤ bound t := by
  have h := nonnegative_of_derivative (fun t => bound t - value t)
    (fun t => slope t - rate t) a b
    (fun t ht => (bound_derivative t ht).sub (derivative t ht))
    (sub_nonneg.mpr initial) (fun t ht _ => sub_nonneg.mpr (rates t ht))
  exact fun t ht => sub_nonneg.mp (h t ht)

end GimleLean.Analysis.ScalarComparison
