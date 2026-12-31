/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Process.Adapted
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-!
# A finite-variation factor for the cubic drift

For a continuous path `w`, the reciprocal square root of one plus twice
the accumulated square integral solves `z' = -w² z³` from one. The factor
is positive and at most one. For a continuous adapted process, integration
of its squared path through each time preserves adaptation.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace GimleLean.Probability

/-- The factor compensating the cubic drift along a given multiplicative path. -/
noncomputable def cubicFactor (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  1 / Real.sqrt (1 + 2 * ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), w u.toNNReal ^ 2)

/-- The factor starts from one. -/
@[simp] theorem cubicFactor_zero (w : ℝ≥0 → ℝ) : cubicFactor w 0 = 1 := by
  simp [cubicFactor]

/-- The square-root argument is at least one, since the accumulated energy is nonnegative. -/
private theorem cubicFactor_arg_ge (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    1 ≤ 1 + 2 * ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), w u.toNNReal ^ 2 :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))

/-- The denominator never vanishes. -/
theorem cubicFactor_pos (w : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 < cubicFactor w t :=
  one_div_pos.mpr (Real.sqrt_pos_of_pos (zero_lt_one.trans_le (cubicFactor_arg_ge w t)))

/-- The factor can only decrease the magnitude of the multiplicative solution. -/
theorem cubicFactor_le_one (w : ℝ≥0 → ℝ) (t : ℝ≥0) : cubicFactor w t ≤ 1 := by
  simpa only [one_div_one, cubicFactor] using
    one_div_le_one_div_of_le zero_lt_one (Real.one_le_sqrt.mpr (cubicFactor_arg_ge w t))

/-- Use a signed interval integral to differentiate with respect to a real endpoint. -/
private noncomputable def factorReal (w : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  1 / Real.sqrt (1 + 2 * ∫ u in (0 : ℝ)..t, w u.toNNReal ^ 2)

/-- The real extension agrees at nonnegative times. -/
private theorem factorReal_coe (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    factorReal w t = cubicFactor w t := by
  rw [factorReal, intervalIntegral.integral_of_le t.coe_nonneg, cubicFactor]

/-- Differentiate the reciprocal square root. The factor of two in the
primitive cancels the factor of one half from the derivative of the root. -/
private theorem factorReal_hasDerivAt {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (factorReal w) (-(w t.toNNReal ^ 2 * cubicFactor w t.toNNReal ^ 3)) t := by
  let a := fun u : ℝ => w u.toNNReal ^ 2
  let q := fun s : ℝ => 1 + 2 * ∫ u in (0 : ℝ)..s, a u
  have ha : Continuous a := (hw.comp continuous_real_toNNReal).pow 2
  have hq : HasDerivAt q (2 * a t) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
    exact (hi.const_mul 2).const_add 1
  have hp : 0 < q t := by
    unfold q a
    rw [intervalIntegral.integral_of_le ht]
    have h := cubicFactor_arg_ge w t.toNNReal
    rw [Real.coe_toNNReal t ht] at h
    exact zero_lt_one.trans_le h
  have hr := Real.sqrt_pos_of_pos hp
  have hd := (hasDerivAt_const t (1 : ℝ)).fun_div (hq.sqrt hp.ne') hr.ne'
  rw [← factorReal_coe, Real.coe_toNNReal t ht]
  change HasDerivAt (fun s => 1 / Real.sqrt (q s)) (-(a t * (1 / Real.sqrt (q t)) ^ 3)) t
  convert hd using 1
  field_simp
  ring

/-- The factor solves the scalar cubic equation, using a right derivative at zero. -/
theorem cubicFactor_hasDerivWithinAt {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => cubicFactor w s.toNNReal)
      (-(w t.toNNReal ^ 2 * cubicFactor w t.toNNReal ^ 3)) (Ici 0) t := by
  have he (u : ℝ) (hu : 0 ≤ u) : cubicFactor w u.toNNReal = factorReal w u := by
    rw [← factorReal_coe, Real.coe_toNNReal u hu]
  exact (factorReal_hasDerivAt hw ht).hasDerivWithinAt.congr he (he _ ht)

/-- Continuity of the drift factor for any continuous driving path. -/
theorem cubicFactor_continuous {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (cubicFactor w) := by
  have he : cubicFactor w = factorReal w ∘ NNReal.toReal :=
    funext fun t => (factorReal_coe w t).symm
  rw [he]
  exact continuous_iff_continuousAt.mpr fun t =>
    (factorReal_hasDerivAt hw t.coe_nonneg).continuousAt.comp NNReal.continuous_coe.continuousAt

/-- Integrating the derivative gives the finite-variation part of the solution. -/
theorem cubicFactor_integral {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) :
    cubicFactor w t = 1 + ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
      -(w u.toNNReal ^ 2 * cubicFactor w u.toNNReal ^ 3) := by
  have hc : ContinuousOn (factorReal w) (Icc 0 (t : ℝ)) :=
    fun _ hu => (factorReal_hasDerivAt hw hu.1).continuousAt.continuousWithinAt
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg hc
    (f' := fun u => -(w u.toNNReal ^ 2 * cubicFactor w u.toNNReal ^ 3))
    (fun _ hu => factorReal_hasDerivAt hw hu.1.le)
    ((((hw.comp continuous_real_toNNReal).pow 2).mul
      (((cubicFactor_continuous hw).comp continuous_real_toNNReal).pow 3)).neg.intervalIntegrable _ _)
  have hz : factorReal w 0 = 1 := (factorReal_coe w 0).trans (cubicFactor_zero w)
  rw [intervalIntegral.integral_of_le t.coe_nonneg, factorReal_coe, hz] at hd
  rw [hd, add_sub_cancel]

/-- The factor at time t depends measurably only on the path through t.
Clamp the time argument at t so that the whole integrand is measurable
for the sigma-algebra available at that time. -/
theorem cubicFactor_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ}
    (ha : Adapted F G) (hc : ∀ ω, Continuous fun t => G t ω) :
    Adapted F (fun t ω => cubicFactor (fun s => G s ω) t) := by
  have hp := (ha.stronglyAdapted.isStronglyProgressive_of_continuous hc).isProgressive
  intro t
  let : MeasurableSpace Ω := F t
  have hg : Measurable fun p : Ω × ℝ => G (min p.2.toNNReal t) p.1 := by
    have hm : Measurable fun p : Ω × ℝ =>
        ((⟨min p.2.toNNReal t, min_le_right _ _⟩ : Set.Iic t), p.1) :=
      ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk.prodMk
        measurable_fst
    exact (hp t).comp hm
  have hi : Measurable (fun ω => ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), G u.toNNReal ω ^ 2) := by
    have he (ω : Ω) : (∫ u in Set.Ioc (0 : ℝ) (t : ℝ), G u.toNNReal ω ^ 2) =
        ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), G (min u.toNNReal t) ω ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)]
    simp_rw [he]
    exact ((hg.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (0 : ℝ) t))).measurable
  exact measurable_const.div (measurable_const.add (measurable_const.mul hi)).sqrt

end GimleLean.Probability
