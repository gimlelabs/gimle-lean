/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.CubicNoise

/-!
# Continuous safety from a local comparison for cubic drift

The prefix proof and the one-step error proof only use states inside the
box. The two registers freeze together at the first exit for comparison.
The continuous bound includes every touch of the threshold.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace GimleLean.Probability

open Stepped

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- On the box of radius b, cubic secants are between zero and 3b². -/
theorem cubic_slopes (b : ℝ) : SlopesOn (fun x => x ^ 3) b (3 * b ^ 2) := by
  intro x y hx hy
  have hx₂ := sq_le_sq.mpr (hx.le.trans (le_abs_self b))
  have hy₂ := sq_le_sq.mpr (hy.le.trans (le_abs_self b))
  refine ⟨x ^ 2 + x * y + y ^ 2, ?_, ?_, by ring⟩
  · nlinarith [sq_nonneg (x + y)]
  · nlinarith [sq_nonneg (x - y)]

/-- The cubic magnitude is bounded using only the open interval. -/
theorem cubic_bound (x : ℝ) (hx : |x| < b) : |x ^ 3| ≤ b ^ 3 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx.le 3

/-- Continuous-time crossing estimate obtained via the stopped Euler comparison. -/
theorem cubic_noise_safety (hB : IsBrownianReal B P) (T : ℝ≥0) (hb : 0 < b) :
    P {ω | ∃ t ≤ T, b ≤ |cubicNoise B t ω|} ≤ ENNReal.ofReal (1 / b ^ 2) := by
  refine split_euler_safety hB T hb (cubicNoise_continuous hB) (cubic_slopes b)
    cubic_bound (by norm_num) (by fun_prop) (driftEuler _)
    (by intro h; unfold driftEuler; fun_prop) (fun _ _ _ _ => rfl) ?_
  intro δ hδ
  filter_upwards [cubic_noise_approx hB T hδ] with ω hw
  filter_upwards [hw] with n hn
  exact fun _ => hn

/-- With one probability bound, the explicit path stays in (0,b) at all
nonnegative times. Strict safety excludes a touch even at time zero. -/
theorem cubic_stays (hB : IsBrownianReal B P) (hb : 0 < b) :
    ENNReal.ofReal (1 - 1 / b ^ 2) ≤ P {ω | ∀ t, 0 < cubicNoise B t ω ∧ cubicNoise B t ω < b} := by
  have := (hB.hasLaw_sub 1 0).isProbabilityMeasure
  have hm (t : ℝ≥0) : AEMeasurable (fun ω => |cubicNoise B t ω|) P :=
    continuous_abs.measurable.comp_aemeasurable (cubicNoise_aemeasurable hB t)
  obtain ⟨hmeas, hhit⟩ := hit_ever_of_uniform_bound (Y := fun t ω => |cubicNoise B t ω|)
    (fun _ => nullMeasurableSet_hit ((cubicNoise_continuous hB).mono fun _ h => h.abs) hm)
    (fun T => cubic_noise_safety hB T hb)
  have bound := tsub_le_tsub_left hhit 1
  rw [← prob_compl_eq_one_sub₀ hmeas, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)] at bound
  refine bound.trans (measure_mono ?_)
  intro ω h t
  exact ⟨cubicNoise_pos B t ω, lt_of_not_ge fun hge => h ⟨t, hge.trans (le_abs_self _)⟩⟩

end GimleLean.Probability
