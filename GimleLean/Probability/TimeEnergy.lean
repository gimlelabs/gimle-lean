/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Time integration of finite-energy coefficients

The squared error from freezing a drift coefficient at a square-integrable random value is at most
the horizon times the integrated squared coefficient error. A finite energy
bound makes the drift integral square integrable and permits the subtraction
inside almost every time integral.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace GimleLean.Probability

/-- Cauchy–Schwarz in the time variable, with no division by the horizon. -/
private theorem time_integral_sq_le {f : ℝ → ℝ} (hf : Measurable f) (t : ℝ≥0) :
    ‖∫ u in Set.Ioc (0 : ℝ) t, f u‖ₑ ^ 2 ≤
      (t : ℝ≥0∞) * ∫⁻ u in Set.Ioc (0 : ℝ) t, ‖f u‖ₑ ^ 2 := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) t)
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => 1) aemeasurable_const hf.eNorm.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, μ,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal] at hc
  refine (pow_le_pow_left₀ zero_le ((eNorm_integral_le_lintegral_eNorm f).trans hc) 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
  norm_num

/-- Square integrability from the lower integral of the squared norm. -/
private theorem memLp_two_of_energy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) (h : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) < ∞) : MemLp f 2 μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num
  exact h

/-- The expected squared error of a drift integral relative to a random frozen value
is bounded by the horizon times its squared error in space and time. -/
theorem time_energy_sub_random_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hm : Measurable fun p : ℝ × Ω => H p.1.toNNReal p.2)
    (t : ℝ≥0) (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞)
    {c : Ω → ℝ} (hc : MemLp c 2 P) :
    let Y := fun ω => (∫ u in Set.Ioc (0 : ℝ) t, H u.toNNReal ω) - c ω * (t : ℝ)
    MemLp Y 2 P ∧ (∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P) ≤ (t : ℝ≥0∞) *
      ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω - c ω‖ₑ ^ 2) ∂P := by
  intro Y
  let μ := volume.restrict (Set.Ioc (0 : ℝ) t)
  let X := fun ω => ∫ u, H u.toNNReal ω ∂μ
  have hX : Measurable X :=
    (hm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hf (ω : Ω) : Measurable (fun u : ℝ => H u.toNNReal ω) :=
    hm.comp (measurable_id.prodMk measurable_const)
  constructor
  · have hX₂ : MemLp X 2 P := by
      apply memLp_two_of_energy hX
      refine lt_of_le_of_lt (lintegral_mono fun ω => time_integral_sq_le (hf ω) t) ?_
      rw [lintegral_const_mul' _ _ (by finiteness)]
      exact ENNReal.mul_lt_top (by finiteness) (lt_top_iff_ne_top.mpr hE)
    exact hX₂.sub (hc.mul_const _)
  · have hm' : Measurable (fun ω => ∫⁻ u, ‖H u.toNNReal ω‖ₑ ^ 2 ∂μ) :=
      Measurable.lintegral_prod_right ((hm.comp measurable_swap).eNorm.pow_const 2)
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono_ae
    filter_upwards [ae_lt_top hm' hE] with ω hω
    have hi := (memLp_two_of_energy (hf ω) hω).integrable (by norm_num)
    have hb := time_integral_sq_le (f := fun u => H u.toNNReal ω - c ω)
      ((hf ω).sub measurable_const) t
    rw [integral_sub hi (integrable_const _), setIntegral_const, Measure.real, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul, mul_comm (t : ℝ)] at hb
    exact hb

/-- The expected squared error of a drift integral relative to a frozen coefficient
is bounded by the horizon times its squared error in space and time. -/
theorem time_energy_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hm : Measurable fun p : ℝ × Ω => H p.1.toNNReal p.2)
    (t : ℝ≥0) (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞)
    (c : ℝ) :
    let Y := fun ω => (∫ u in Set.Ioc (0 : ℝ) t, H u.toNNReal ω) - c * (t : ℝ)
    MemLp Y 2 P ∧ (∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P) ≤ (t : ℝ≥0∞) *
      ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω - c‖ₑ ^ 2) ∂P := by
  exact time_energy_sub_random_le (H := H) hm t hE (memLp_const c)

end GimleLean.Probability
