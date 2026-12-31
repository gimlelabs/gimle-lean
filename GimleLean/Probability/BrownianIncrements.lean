/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.Stepped
public import Mathlib.Probability.BrownianMotion.Basic

/-! Independent Gaussian inputs for uniformly sampled Brownian paths. -/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- For each grid, the Brownian input sequence has the full product law. -/
theorem brownian_increment_law (hB : IsBrownianReal B P) (h : ℝ≥0) :
    HasLaw (fun ω (k : ℕ) => B ((k + 1) • h) ω - B (k • h) ω)
      (Stepped.pathMeasure (gaussianReal 0 h)) P := by
  have hind := hB.hasIndepIncrements.nat (t := fun k => k • h)
    (fun _ _ hij => nsmul_le_nsmul_left zero_le hij)
  have hlaw (k : ℕ) : HasLaw (B ((k + 1) • h) - B (k • h)) (gaussianReal 0 h) P := by
    have hn (t : ℝ≥0) : nndist (t + h).1 t.1 = h := by
      apply NNReal.eq
      change dist ((t : ℝ) + h) (t : ℝ) = (h : ℝ)
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg h.coe_nonneg]
    rw [succ_nsmul]
    simpa only [hn] using hB.hasLaw_sub (k • h + h) (k • h)
  exact hind.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.mpr fun k => (hlaw k).aemeasurable)

end GimleLean.Probability
