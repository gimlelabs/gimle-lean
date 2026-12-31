/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.EulerItoSums
import Mathlib.MeasureTheory.Integral.Prod

/-! # Itô isometry on a finite interval and the effect of freezing a coefficient -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GimleLean.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B H : ℝ≥0 → Ω → ℝ}
    {U : itoSpace B P} {t : ℝ≥0}

/-- Expected square energy on the time interval. -/
noncomputable def processEnergy (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P

private theorem lintegral_sq_of_lp (Z : Lp ℝ 2 P) :
    (∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P) = ENNReal.ofReal (‖Z‖ ^ 2) := by
  have he : ‖Z‖ ^ 2 = ∫ ω, Z ω ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, sq]
  rw [he, ofReal_integral_eq_lintegral_ofReal (Lp.memLp Z).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Express the isometry using the original measurable process on (0,t].
Representative equalities need only hold almost everywhere in time and sample. -/
theorem ito_energy (hB : IsPreBrownianReal B P)
    (hm : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2)
    (hu : ∀ᵐ s : ℝ, ⇑(U.val s) =ᵐ[P] onHorizon t H s) :
    (∫⁻ ω, ‖itoIntegral hB U ω‖ₑ ^ 2 ∂P) = processEnergy P H t := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp U.val).aestronglyMeasurable).mp
    (Lp.memLp U.val)
  have he : ‖itoIntegral hB U‖ ^ 2 = ∫ s : ℝ, ‖U.val s‖ ^ 2 := by
    rw [← itoIntegral_isometry hB, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, sq]
  have hme : Measurable fun p : Ω × ℝ => ‖H p.2.toNNReal p.1‖ₑ ^ 2 :=
    (hm.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)).eNorm.pow_const 2
  rw [lintegral_sq_of_lp, he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => sq_nonneg _), processEnergy, lintegral_lintegral_swap hme.aemeasurable,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [hu] with s hs
  rw [← lintegral_sq_of_lp]
  by_cases h : s ∈ Set.Ioc (0 : ℝ) (t : ℝ)
  · rw [Set.indicator_of_mem h]
    exact lintegral_congr_ae (hs.mono fun ω hω => by simp [hω, onHorizon, h])
  · rw [Set.indicator_of_notMem h, ← lintegral_zero_fun]
    exact lintegral_congr_ae (hs.mono fun ω hω => by simp [hω, onHorizon, h])

/-- Freezing the diffusion at any deterministic value leaves a centred error.
Its second moment is exactly the expected energy of the coefficient difference. -/
theorem ito_frozen_moments (hB : IsPreBrownianReal B P)
    (hm : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2)
    (hu : ∀ᵐ s : ℝ, ⇑(U.val s) =ᵐ[P] onHorizon t H s) (c : ℝ) :
    let V := fun ω => itoIntegral hB U ω - c * (B t ω - B 0 ω)
    MemLp V 2 P ∧ (∫ ω, V ω ∂P) = 0 ∧
      (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P) = processEnergy P (fun s ω => H s ω - c) t := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro V
  let I : ItoInterval B P := ⟨0, t, zero_le, fun _ => c, measurable_const, memLp_const _⟩
  have he : V =ᵐ[P] ⇑(itoIntegral hB (U - I.integrand)) := by
    rw [map_sub, itoIntegral_interval]
    refine EventuallyEq.symm ((Lp.coeFn_sub _ _).trans ?_)
    filter_upwards [(weighted_increment_sq hB I.le I.past I.square).1.coeFn_toLp] with ω hw
    exact congrArg (fun y => itoIntegral hB U ω - y) hw
  refine ⟨(Lp.memLp _).ae_eq he.symm, (integral_congr_ae he).trans (integral_itoIntegral _ _), ?_⟩
  refine Eq.trans (lintegral_congr_ae (he.mono fun _ hw =>
    congrArg (fun a : ℝ => ‖a‖ₑ ^ 2) hw)) (ito_energy hB (hm.sub measurable_const) ?_)
  have hi : ⇑I.step =ᵐ[volume] (Set.Ioc (I.start : ℝ) (I.stop : ℝ)).indicator
      (fun _ => I.square.toLp _) := indicatorConstLp_coeFn
  filter_upwards [hu, hi, Lp.coeFn_sub U.val I.step] with s hs h₁ h₂
  change ⇑((U.val - I.step) s) =ᵐ[P] _
  rw [h₂, Pi.sub_apply, h₁]
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [hs, I.square.coeFn_toLp] with ω hω hc
  by_cases h : s ∈ Set.Ioc (0 : ℝ) (t : ℝ) <;>
    simp [Pi.sub_apply, hω, onHorizon, I, h]

end GimleLean.Probability
