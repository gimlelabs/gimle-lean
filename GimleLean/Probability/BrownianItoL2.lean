/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianIto
public import GimleLean.Probability.ItoIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Order.Interval.Set.Union

/-!
# Itô's formula in L²

For Lipschitz g, the left step functions for g(B) are Cauchy in the
integrand space. The isometry then identifies the pathwise limit when
g is the derivative of a C² function.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

variable {K : ℝ≥0} {g : ℝ → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
  (hg : LipschitzWith K g)

include hB hg in
/-- A Lipschitz function of a Brownian coordinate is square integrable. -/
theorem brownian_lipschitz_memLp (s : ℝ≥0) : MemLp (g ∘ B s) 2 P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hl : LipschitzWith K (fun z => g z - g 0) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_sub_right]
    exact hg.dist_le_mul x y
  have hi := hl.comp_memLp (by simp) (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  simpa [Function.comp_def, Pi.add_def] using hi.add (memLp_const (g 0))

include hB hg in
private theorem weight_error {s t : ℝ≥0} (hs : s ≤ t) :
    (∫ ω, (g (B t ω) - g (B s ω)) ^ 2 ∂P) ≤ (K : ℝ) ^ 2 * ((t : ℝ) - s) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have he : (∫ ω, (B t ω - B s ω) ^ 2 ∂P) = (t : ℝ) - s := by
    simpa using (weighted_increment_sq hB hs (X := fun _ => 1)
      measurable_const (memLp_const _)).2
  rw [← he, ← integral_const_mul]
  have hi : MemLp (B t - B s) 2 P := hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  refine integral_mono ((brownian_lipschitz_memLp hB hg t).sub (brownian_lipschitz_memLp hB hg s)).integrable_sq
    (hi.integrable_sq.const_mul _) fun ω => ?_
  have h := hg.dist_le_mul (B t ω) (B s ω)
  rw [Real.dist_eq, Real.dist_eq] at h
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Left endpoint approximation to g(B) in the space of integrands. -/
noncomputable def dyadicIntegrand (k : ℕ) : itoSpace B P :=
  ∑ i : Fin (2 ^ k), (⟨dyadicTime T k i, dyadicTime T k (i.val + 1),
    dyadicTime_mono T k (Nat.le_succ i), g ∘ B (dyadicTime T k i),
    hg.continuous.measurable.comp (brownianPast_eval B le_rfl),
    brownian_lipschitz_memLp hB hg _⟩ : ItoInterval B P).integrand

private theorem grid_ae (k : ℕ) :
    ⇑(itoIntegral hB (dyadicIntegrand hB T hg k)) =ᵐ[P]
      itoSum B (dyadicTime T k) (fun i => g ∘ B (dyadicTime T k i)) (2 ^ k) := by
  have hm : ∀ i < 2 ^ k, Measurable[brownianPast B (dyadicTime T k i)]
      (g ∘ B (dyadicTime T k i)) :=
    fun _ _ => hg.continuous.measurable.comp (brownianPast_eval B le_rfl)
  have hi : ∀ i < 2 ^ k, MemLp (g ∘ B (dyadicTime T k i)) 2 P := fun _ _ => brownian_lipschitz_memLp hB hg _
  have he := itoIntegral_grid hB (dyadicTime_mono T k) hm hi
  unfold dyadicIntegrand
  rw [he]
  exact (itoSum_moments hB (dyadicTime_mono T k) hm hi).1.coeFn_toLp

/-- Squared distance between left approximations, uniformly in the
number of subsequent dyadic refinements. -/
theorem dyadicIntegrand_dist_sq (k l : ℕ) :
    dist (dyadicIntegrand hB T hg k) (dyadicIntegrand hB T hg (l + k)) ^ 2 ≤
      (K : ℝ) ^ 2 * ((T : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) := by
  let t := dyadicTime T (l + k)
  let a := fun j => dyadicTime T k (j / 2 ^ l)
  let X := fun j => g ∘ B (t j)
  let Y := fun j => g ∘ B (a j)
  let n := 2 ^ (l + k)
  have ht : Monotone t := dyadicTime_mono T _
  have ha (j : ℕ) : a j ≤ t j := by
    unfold a
    rw [← dyadicTime_refine T k l]
    exact ht (Nat.div_mul_le_self _ _)
  have hm : ∀ i < n, Measurable[brownianPast B (t i)] (X i) :=
    fun _ _ => hg.continuous.measurable.comp (brownianPast_eval B le_rfl)
  have hi : ∀ i < n, MemLp (X i) 2 P := fun _ _ => brownian_lipschitz_memLp hB hg _
  have km : ∀ i < n, Measurable[brownianPast B (t i)] (Y i) :=
    fun i _ => hg.continuous.measurable.comp (brownianPast_eval B (ha i))
  have ki : ∀ i < n, MemLp (Y i) 2 P := fun _ _ => brownian_lipschitz_memLp hB hg _
  have hf : itoIntegral hB (dyadicIntegrand hB T hg (l + k)) = itoSumL2 hB ht hm hi :=
    itoIntegral_grid hB ht hm hi
  have hc : itoIntegral hB (dyadicIntegrand hB T hg k) = itoSumL2 hB ht km ki := by
    apply Lp.ext
    refine (grid_ae hB T hg k).trans ?_
    have hr := itoSum_refine (B := B) (t := dyadicTime T k) (v := t)
      (H := fun i => g ∘ B (dyadicTime T k i)) (K := Y) (r := fun i => i * 2 ^ l)
      (n := 2 ^ k) (fun _ _ h => Nat.mul_le_mul_right _ h) (by simp)
      (fun i _ => (dyadicTime_refine T k l i).symm) (by
        intro i _ j hj
        have h := Finset.mem_Ico.mp hj
        simp only [Y, a, Nat.div_eq_of_lt_le h.1 h.2])
    rw [hr, ← pow_add, Nat.add_comm k l]
    exact (itoSum_moments hB ht km ki).1.coeFn_toLp.symm
  rw [← (itoIntegral hB).isometry.dist_eq, hc, hf, dist_comm, dist_itoSumL2_sq]
  have hw (j : ℕ) : (t j : ℝ) - a j ≤ (T : ℝ) / 2 ^ k := by
    have hj : j < (j / 2 ^ l + 1) * 2 ^ l := by
      rw [Nat.succ_mul, Nat.mul_comm (j / 2 ^ l)]
      have h₁ := Nat.mod_add_div j (2 ^ l)
      have h₂ := Nat.mod_lt j (show 0 < 2 ^ l by positivity)
      omega
    have h := (ht hj.le).trans_eq (dyadicTime_refine T k l _)
    apply (sub_le_sub (NNReal.coe_le_coe.mpr h) (le_refl (a j : ℝ))).trans
    simp [a, dyadicTime, add_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        ((K : ℝ) ^ 2 * ((T : ℝ) / 2 ^ k)) * ((t (j + 1) : ℝ) - t j) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht (Nat.le_succ j))))
      exact (weight_error hB hg (ha j)).trans (mul_le_mul_of_nonneg_left (hw j) (sq_nonneg _))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => (t j : ℝ))]
      simp only [t, n, dyadicTime_zero, dyadicTime_end, NNReal.coe_zero, sub_zero, div_pow,
        one_pow]
      ring

/-- Existence in the completed space with a bound on the squared L² error. -/
theorem dyadicIntegrand_limit :
    ∃ H : itoSpace B P, Tendsto (dyadicIntegrand hB T hg) atTop (𝓝 H) ∧
      ∀ k, dist (dyadicIntegrand hB T hg k) H ^ 2 ≤
        (K : ℝ) ^ 2 * ((T : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) := by
  let e (k : ℕ) := (K : ℝ) ^ 2 * ((T : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k)
  have he : Tendsto e atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [mul_zero] using (h.const_mul ((T : ℝ) ^ 2)).const_mul ((K : ℝ) ^ 2)
  have hd (k n : ℕ) (h : k ≤ n) :
      dist (dyadicIntegrand hB T hg k) (dyadicIntegrand hB T hg n) ^ 2 ≤ e k := by
    simpa only [Nat.sub_add_cancel h] using dyadicIntegrand_dist_sq hB T hg k (n - k)
  have hc : CauchySeq (dyadicIntegrand hB T hg) := by
    refine cauchySeq_of_le_tendsto_0' (fun k => Real.sqrt (e k)) (fun k n h => ?_)
      (by simpa only [Real.sqrt_zero] using he.sqrt)
    exact (Real.le_sqrt_of_sq_le (hd k n h))
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨H, hH, fun k => le_of_tendsto ((tendsto_const_nhds.dist hH).pow 2) ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  exact hd k n hn

/-- For a C² function with globally Lipschitz derivative, the left
approximations converge in the integrand space. The Itô integral of their
limit agrees almost surely with the corrected endpoint difference. -/
theorem brownian_ito_lipschitz (h : IsBrownianReal B P) (U : ℝ≥0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hl : LipschitzWith K (deriv f)) :
    ∃ H : itoSpace B P,
      Tendsto (dyadicIntegrand h.toIsPreBrownianReal U hl) atTop (𝓝 H) ∧
      ∀ᵐ ω ∂P, itoIntegral h.toIsPreBrownianReal H ω =
        f (B U ω) - f 0 - (∫ s in (0 : ℝ)..(U : ℝ), deriv (deriv f) (B s.toNNReal ω)) / 2 := by
  obtain ⟨H, hH, _⟩ := dyadicIntegrand_limit h.toIsPreBrownianReal U hl
  refine ⟨H, hH, ?_⟩
  obtain ⟨r, hr, ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_itoIntegral h.toIsPreBrownianReal hH)).exists_seq_tendsto_ae
  have he := ae_all_iff.mpr (grid_ae h.toIsPreBrownianReal U hl)
  filter_upwards [brownian_ito h U, ha, he] with ω hw hx hy
  exact tendsto_nhds_unique hx (((hw f hf).comp hr.tendsto_atTop).congr'
    (Eventually.of_forall fun i => (hy (r i)).symm))

private theorem grid_sample (k : ℕ) :
    ∀ᵐ s : ℝ, ∃ u : ℝ≥0, dist (u : ℝ) (s.toNNReal : ℝ) ≤ (T : ℝ) / 2 ^ k ∧
      ⇑((dyadicIntegrand hB T hg k).val s) =ᵐ[P]
        (Set.Ioc (0 : ℝ) T).indicator (fun _ => g ∘ B u) s := by
  let t (i : ℕ) : ℝ := dyadicTime T k i
  let J (i : Fin (2 ^ k)) := Set.Ioc (t i) (t (i.val + 1))
  let V (i : Fin (2 ^ k)) := (brownian_lipschitz_memLp hB hg (dyadicTime T k i)).toLp _
  have he : ⇑(dyadicIntegrand hB T hg k).val =ᵐ[volume]
      fun s => ∑ i, (J i).indicator (fun _ => V i) s := by
    unfold dyadicIntegrand
    rw [Submodule.coe_sum]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have hi (i : Fin (2 ^ k)) :
        ⇑(indicatorConstLp (μ := volume) 2 (show MeasurableSet (J i) from measurableSet_Ioc)
          (by simp [J, Real.volume_Ioc]) (V i)) =ᵐ[volume] (J i).indicator (fun _ => V i) :=
      indicatorConstLp_coeFn
    filter_upwards [ae_all_iff.mpr hi] with s h
    exact Finset.sum_congr rfl fun i _ => h i
  filter_upwards [he] with s hs
  rw [hs]
  have hm : Monotone t := fun _ _ h => NNReal.coe_le_coe.mpr (dyadicTime_mono T k h)
  by_cases h : s ∈ Set.Ioc (0 : ℝ) T
  · have h' : s ∈ Set.Ioc (t 0) (t (2 ^ k)) := by simpa [t] using h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Ioc_subset_biUnion_Ioc (2 ^ k) t h')
    obtain ⟨hin, hi⟩ := Set.mem_iUnion.mp hi
    let a : Fin (2 ^ k) := ⟨i, Finset.mem_range.mp hin⟩
    refine ⟨dyadicTime T k i, ?_, ?_⟩
    · rw [Real.coe_toNNReal _ h.1.le, dist_comm, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hi.1.le)]
      apply (sub_le_sub hi.2 (le_refl (t i))).trans
      simp [t, dyadicTime, add_mul]
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),
        Set.indicator_of_mem (show s ∈ J a from hi), Set.indicator_of_mem h]
      · exact (brownian_lipschitz_memLp hB hg _).coeFn_toLp
      intro j _ hj
      apply Set.indicator_of_notMem
      intro hj'
      rcases lt_or_gt_of_ne (show j.val ≠ i from fun e => hj (Fin.ext e)) with hlt | hgt
      · exact hi.1.not_ge (hj'.2.trans (hm hlt))
      · exact hj'.1.not_ge (hi.2.trans (hm hgt))
  · refine ⟨s.toNNReal, by rw [dist_self]; positivity, ?_⟩
    rw [Set.indicator_of_notMem h, Finset.sum_eq_zero]
    · exact Lp.coeFn_zero _ _ _
    intro i _
    apply Set.indicator_of_notMem
    intro hi
    apply h
    have hu := hi.2.trans (hm i.isLt)
    exact ⟨lt_of_le_of_lt (NNReal.coe_nonneg _) hi.1, by simpa [t] using hu⟩

/-- For almost every time, the L² limit agrees almost surely with g(B)
on (0,T] and with zero off that interval. -/
theorem dyadicIntegrand_limit_ae (h : IsBrownianReal B P) (U : ℝ≥0)
    (hl : LipschitzWith K g) {H : itoSpace B P}
    (hH : Tendsto (dyadicIntegrand h.toIsPreBrownianReal U hl) atTop (𝓝 H)) :
    ∀ᵐ s : ℝ, ⇑(H.val s) =ᵐ[P]
      (Set.Ioc (0 : ℝ) U).indicator (fun t => g ∘ B t.toNNReal) s := by
  obtain ⟨r, hr, ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_subtype_rng.mp hH)).exists_seq_tendsto_ae
  filter_upwards [ha, ae_all_iff.mpr (grid_sample h.toIsPreBrownianReal U hl)] with s hs he
  choose u hu hv using he
  have ht : Tendsto u atTop (𝓝 s.toNNReal) := by
    rw [← NNReal.tendsto_coe, tendsto_iff_dist_tendsto_zero]
    have hw := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (U : ℝ)
    refine squeeze_zero (fun k => dist_nonneg) hu ?_
    simpa only [mul_zero, div_pow, one_pow, ← mul_div_assoc, mul_one] using hw
  obtain ⟨q, hq, hb⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  filter_upwards [hb, ae_all_iff.mpr hv, h.cont] with ω hw hx hc
  refine tendsto_nhds_unique hw ?_
  simp only [hx]
  by_cases hm : s ∈ Set.Ioc (0 : ℝ) U
  · simp only [Set.indicator_of_mem hm, Function.comp_apply]
    exact ((hl.continuous.comp hc).continuousAt.tendsto.comp ht).comp
      (hr.tendsto_atTop.comp hq.tendsto_atTop)
  · simp only [Set.indicator_of_notMem hm]
    exact tendsto_const_nhds

end GimleLean.Probability
