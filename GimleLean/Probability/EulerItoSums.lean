/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.ContinuousItoSums

/-! # Identifying limits of coupled drift and noise sums -/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Uniform dyadic left sums for a continuous real drift. -/
theorem tendsto_drift_sums {a : ℝ≥0 → ℝ} (ha : Continuous a) (T : ℝ≥0) :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (2 ^ k),
      a (dyadicTime T k i) * ((T : ℝ) / 2 ^ k)) atTop
      (𝓝 (∫ u in Set.Ioc (0 : ℝ) (T : ℝ), a u.toNNReal)) := by
  let f := fun u : ℝ => a u.toNNReal
  have hc : Continuous f := ha.comp continuous_real_toNNReal
  rw [← intervalIntegral.integral_of_le T.coe_nonneg]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / ((T : ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
      hc.continuousOn) η hη
  have hw := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (T : ℝ)
  rw [mul_zero] at hw
  filter_upwards [hw.eventually_lt_const hδ] with k hk
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at hk
  let t (i : ℕ) : ℝ := dyadicTime T k i
  have ht (i : ℕ) : t (i + 1) - t i = (T : ℝ) / 2 ^ k := by simp [t, dyadicTime, add_mul]
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := 2 ^ k)
    (fun _ _ => hc.intervalIntegrable (μ := volume) _ _)
  simp only [show t 0 = 0 by simp [t], show t (2 ^ k) = (T : ℝ) by simp [t]] at hi
  rw [Real.dist_eq, ← hi, ← Finset.sum_sub_distrib]
  have he : (∑ i ∈ Finset.range (2 ^ k), η * (t (i + 1) - t i)) < ε := by
    rw [← Finset.mul_sum, Finset.sum_range_sub t]
    simp only [t, dyadicTime_end, dyadicTime_zero, NNReal.coe_zero, sub_zero]
    have : η * ((T : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs ..).trans ?_) he
  refine Finset.sum_le_sum fun i hi' => ?_
  have hle : t i ≤ t (i + 1) := NNReal.coe_le_coe.mpr (dyadicTime_mono T k (Nat.le_succ i))
  have hu : t (i + 1) ≤ T := NNReal.coe_le_coe.mpr
    ((dyadicTime_mono T k (Finset.mem_range.mp hi')).trans_eq (dyadicTime_end T k))
  have hl : 0 ≤ t i := NNReal.coe_nonneg _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := t i) (b := t (i + 1)) (C := η) (f := fun u => f (t i) - f u) (by
      rw [Set.uIoc_of_le hle]
      intro u h
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hd _ ⟨hl, hle.trans hu⟩ _ ⟨hl.trans h.1.le, h.2.trans hu⟩ ?_).le
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1.le)]
      exact (sub_le_sub h.2 le_rfl).trans_lt ((ht i).trans_lt hk))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (t (i + 1) - t i), Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hle)] at hb
  rw [← ht i]
  simpa only [f, t, Real.toNNReal_coe] using hb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {H A : ℝ≥0 → Ω → ℝ} {Y : Ω → ℝ} {x : ℝ} {T : ℝ≥0}

/-- Convert the expected time integral of the squared process to integrability
of the squared zero extension on time × sample space. -/
theorem integrable_onHorizon_sq [IsFiniteMeasure P]
    (hm : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞) :
    Integrable (fun p : ℝ × Ω => (onHorizon T H p.1 p.2) ^ 2) (volume.prod P) := by
  let I := Set.Ioc (0 : ℝ) (T : ℝ)
  have he : (fun p : ℝ × Ω => onHorizon T H p.1 p.2) =
      (Prod.fst ⁻¹' I).indicator (fun p => H p.1.toNNReal p.2) := by
    funext p
    by_cases h : p.1 ∈ Set.Ioc (0 : ℝ) (T : ℝ) <;> simp [onHorizon, I, h]
  have h : Measurable (fun p : ℝ × Ω => onHorizon T H p.1 p.2) := by
    rw [he]
    exact (hm.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)).indicator
      (measurable_fst measurableSet_Ioc)
  refine ⟨(h.pow_const 2).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [lintegral_prod_symm _ (h.pow_const 2).eNorm.aemeasurable]
  refine lt_of_eq_of_lt ?_ (lt_top_iff_ne_top.mpr hE)
  refine lintegral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ Set.Ioc (0 : ℝ) (T : ℝ) <;> simp [onHorizon, hu]

/-- At each fixed time a limit in probability of the coupled uniform sums
is the initial value plus the drift and Itô integrals, almost surely. -/
theorem ito_of_euler_sums (hB : IsPreBrownianReal B P)
    (hp : ∀ t, Measurable[brownianPast B t] (H t))
    (hm : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => H t ω)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞)
    (ha : ∀ᵐ ω ∂P, Continuous fun t => A t ω)
    (hl : TendstoInMeasure P (fun (n : ℕ) ω =>
      let h := T / (n : ℝ≥0)
      x + ∑ i ∈ Finset.range n, (A (i • h) ω * (h : ℝ) +
        H (i • h) ω * (B ((i + 1) • h) ω - B (i • h) ω))) atTop Y) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T H s) ∧
      ∀ᵐ ω ∂P, Y ω = x + (∫ u in Set.Ioc (0 : ℝ) T, A u.toNNReal ω) +
        itoIntegral hB X ω := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm' (t : ℝ≥0) : Measurable (H t) := hm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨X, hX, hs⟩ := continuous_ito_approximable hB T hp hm' hc (integrable_onHorizon_sq hm hE)
  refine ⟨X, hX, ?_⟩
  have hd := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  obtain ⟨r, hr, hy⟩ := (hl.comp hd).exists_seq_tendsto_ae
  obtain ⟨q, hq, hz⟩ := (hs.comp hr.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hy, hz, ha] with ω hw hv hu
  have h := (tendsto_drift_sums hu T).comp (hr.tendsto_atTop.comp hq.tendsto_atTop)
  refine tendsto_nhds_unique (hw.comp hq.tendsto_atTop)
    (((h.const_add x).add hv).congr (fun n => ?_))
  simp only [Function.comp_apply, itoSum, Finset.sum_add_distrib, add_assoc, dyadicTime,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat]

end GimleLean.Probability
