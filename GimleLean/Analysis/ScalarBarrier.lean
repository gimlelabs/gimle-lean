/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A scalar barrier on a closed interval

Let `v : ℝ → ℝ` have derivative `r t` within `[a, b]` at every `t ∈ [a, b]`, and
let `v a ≤ C`. If `r t < 0` at every `t ∈ [a, b)` with `v t = C`, then `v ≤ C` on
all of `[a, b]`, the closed right endpoint included
(`sublevel_of_boundary_derivative`). No sign of `r` is asked where `v < C`, and
no positive width of the interval is assumed.

This is Mathlib's `image_le_of_deriv_right_lt_deriv_boundary` for a constant
barrier, with the derivative hypothesis on the closed interval supplying both the
continuity and the right derivatives it needs. The strict inequality cannot be
weakened: `t³` on `[0, 1]` has derivative zero on the level set `{t³ = 0}` and
still leaves `{t³ ≤ 0}`.
-/

@[expose] public section

namespace GimleLean.Analysis.ScalarBarrier

/-- Strictly negative boundary derivatives preserve a closed scalar sublevel.
The derivative hypothesis also supplies continuity at both closed endpoints. -/
theorem sublevel_of_boundary_derivative (value rate : ℝ → ℝ) (a b bound : ℝ)
    (derivative : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt value (rate t) (Set.Icc a b) t)
    (initial : value a ≤ bound)
    (boundary : ∀ t ∈ Set.Ico a b, value t = bound → rate t < 0) :
    ∀ t ∈ Set.Icc a b, value t ≤ bound := by
  have h := image_le_of_deriv_right_lt_deriv_boundary
    (fun t ht => (derivative t ht).continuousWithinAt)
    (fun t ht => (derivative t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) initial (fun t => hasDerivAt_const t bound) boundary
  intro t ht
  exact h ht

end GimleLean.Analysis.ScalarBarrier
