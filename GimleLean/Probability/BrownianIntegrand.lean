/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.ItoIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Brownian motion as an integrand

The left endpoint approximation on an interval of length h has integrated
mean-square error h²/2. Uniform partitions therefore approximate the
Brownian path in L²(dt; L²(P)). The isometry gives the same error for the
integral on every deterministic partition.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B P)

/-- The Brownian coordinate in L²(P). -/
noncomputable def brownianValueL2 (s : ℝ≥0) : Lp ℝ 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two.toLp _

private theorem inner_value (s t : ℝ≥0) :
    inner ℝ (brownianValueL2 hB s) (brownianValueL2 hB t) = min (s : ℝ) t := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hs := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hc := hB.covariance_eval s t
  rw [covariance_eq_sub hs ht, hB.integral_eval, zero_mul, sub_zero, NNReal.coe_min] at hc
  rw [L2.inner_def, ← hc]
  apply integral_congr_ae
  filter_upwards [hs.coeFn_toLp, ht.coeFn_toLp] with ω h₁ h₂
  unfold brownianValueL2
  rw [Real.inner_apply, h₁, h₂]
  rfl

private theorem norm_value (s : ℝ≥0) : ‖brownianValueL2 hB s‖ ^ 2 = (s : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_value, min_self]

private theorem continuous_value : Continuous (brownianValueL2 hB) := by
  have hd (s t : ℝ≥0) : dist (brownianValueL2 hB s) (brownianValueL2 hB t) =
      Real.sqrt ((s : ℝ) - 2 * min (s : ℝ) t + (t : ℝ)) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
      norm_value, norm_value, inner_value]
  rw [continuous_iff_continuous_dist]
  simp_rw [hd]
  fun_prop

/-- The Brownian path on a finite horizon has finite integrated second moment. -/
theorem brownianPath_memLp (T : ℝ≥0) :
    MemLp ((Set.Ioc (0 : ℝ) T).indicator (fun s => brownianValueL2 hB s.toNNReal)) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  apply MemLp.of_bound ((continuous_value hB).comp
    continuous_real_toNNReal).aestronglyMeasurable (Real.sqrt T)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Function.comp_apply, ← Real.sqrt_sq (norm_nonneg _), norm_value, Real.coe_toNNReal _ hs.1.le]
  exact Real.sqrt_le_sqrt hs.2

/-- The Brownian path as an L²(P)-valued function of real time, zero off (0,T]. -/
noncomputable def brownianPathL2 (T : ℝ≥0) : Lp (Lp ℝ 2 P) 2 (volume : Measure ℝ) :=
  (brownianPath_memLp hB T).toLp _

private theorem norm_path (T : ℝ≥0) : ‖brownianPathL2 hB T‖ ^ 2 = (T : ℝ) ^ 2 / 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  trans ∫ s in Set.Ioc (0 : ℝ) T, s
  · rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [(brownianPath_memLp hB T).coeFn_toLp] with s hs
    unfold brownianPathL2
    rw [hs, real_inner_self_eq_norm_sq]
    by_cases h : s ∈ Set.Ioc (0 : ℝ) T
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, norm_value, Real.coe_toNNReal _ h.1.le]
    · simp [Set.indicator_of_notMem h]
  · rw [← intervalIntegral.integral_of_le T.coe_nonneg, integral_id]
    ring

private noncomputable def leftInterval (s t : ℝ≥0) (h : s ≤ t) : ItoInterval B P :=
  ⟨s, t, h, B s, brownianPast_eval B le_rfl,
    (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two⟩

private theorem inner_path {s t T : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T) :
    inner ℝ (leftInterval hB s t hs).step (brownianPathL2 hB T) =
      (s : ℝ) * ((t : ℝ) - s) := by
  unfold ItoInterval.step leftInterval
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  trans ∫ _ in Set.Ioc (s : ℝ) t, (s : ℝ)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (μ := volume) (brownianPath_memLp hB T).coeFn_toLp,
      ae_restrict_mem (measurableSet_Ioc (a := (s : ℝ)) (b := (t : ℝ)))] with u he hu
    have hu' : u ∈ Set.Ioc (0 : ℝ) T :=
      ⟨s.coe_nonneg.trans_lt hu.1, hu.2.trans (NNReal.coe_le_coe.mpr ht)⟩
    change inner ℝ (brownianValueL2 hB s) (brownianPathL2 hB T u) = (s : ℝ)
    unfold brownianPathL2
    rw [he, Set.indicator_of_mem hu', inner_value, Real.coe_toNNReal _ hu'.1.le,
      min_eq_left hu.1.le]
  · rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)), smul_eq_mul, mul_comm]

variable {t : ℕ → ℝ≥0} {n : ℕ}

/-- The L² class of the sum of Brownian left endpoint values times increments. -/
noncomputable def brownianLeftSum (ht : Monotone t) (n : ℕ) : Lp ℝ 2 P :=
  itoSumL2 hB ht (H := fun i => B (t i)) (n := n)
    (fun _ _ => brownianPast_eval B le_rfl)
    (fun _ _ => (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)

private noncomputable def leftGrid (ht : Monotone t) (n : ℕ) : itoSpace B P :=
  ∑ i : Fin n, (leftInterval hB (t i) (t (i.val + 1)) (ht (Nat.le_succ i))).integrand

private theorem grid_integral (ht : Monotone t) (n : ℕ) :
    itoIntegral hB (leftGrid hB ht n) = brownianLeftSum hB ht n :=
  itoIntegral_grid hB ht (H := fun i => B (t i)) (n := n)
    (fun _ _ => brownianPast_eval B le_rfl)
    (fun _ _ => (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)

private theorem norm_grid (ht : Monotone t) (n : ℕ) :
    ‖(leftGrid hB ht n).val‖ ^ 2 =
      ∑ i ∈ Finset.range n, (t i : ℝ) * ((t (i + 1) : ℝ) - t i) := by
  change ‖leftGrid hB ht n‖ ^ 2 = _
  rw [← (itoIntegral hB).norm_map, grid_integral, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hm (i : ℕ) (_ : i < n) := brownianPast_eval B (s := t i) le_rfl
  have hi (i : ℕ) (_ : i < n) := (hB.isGaussianProcess.hasGaussianLaw_eval (t i)).memLp_two
  trans ∫ ω, (itoSum B t (fun i => B (t i)) n ω) ^ 2 ∂P
  · apply integral_congr_ae
    filter_upwards [(itoSum_moments hB ht hm hi).1.coeFn_toLp] with ω hw
    unfold brownianLeftSum itoSumL2
    rw [Real.inner_apply, hw, sq]
  rw [itoSum_isometry hB ht hm hi]
  refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
  have he := inner_value hB (t i) (t i)
  rw [min_self, L2.inner_def] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [(hB.isGaussianProcess.hasGaussianLaw_eval (t i)).memLp_two.coeFn_toLp] with ω hw
  unfold brownianValueL2
  rw [Real.inner_apply, hw, sq]

private theorem grid_error {T : ℝ≥0} (ht : Monotone t) (h₀ : t 0 = 0) (hn : t n = T) :
    dist (leftGrid hB ht n).val (brownianPathL2 hB T) ^ 2 =
      (∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) ^ 2) / 2 := by
  subst T
  have he : inner ℝ (leftGrid hB ht n).val (brownianPathL2 hB (t n)) =
      ∑ i ∈ Finset.range n, (t i : ℝ) * ((t (i + 1) : ℝ) - t i) := by
    unfold leftGrid
    rw [Submodule.coe_sum, sum_inner, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => inner_path hB (ht (Nat.le_succ i)) (ht i.isLt)
  rw [dist_eq_norm, norm_sub_sq_real, norm_path, norm_grid, he]
  have hsum : (∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) ^ 2) =
      (t n : ℝ) ^ 2 - 2 * ∑ i ∈ Finset.range n, (t i : ℝ) * ((t (i + 1) : ℝ) - t i) := by
    have htel := Finset.sum_range_sub (fun i => (t i : ℝ) ^ 2) n
    rw [h₀, NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at htel
    trans ∑ i ∈ Finset.range n, (((t (i + 1) : ℝ) ^ 2 - (t i : ℝ) ^ 2) -
      2 * ((t i : ℝ) * ((t (i + 1) : ℝ) - t i)))
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htel]
  rw [hsum]
  ring

/-- Uniform left sums approximate the Brownian path in the adapted closed span. -/
theorem brownianPath_mem_itoSpace (T : ℝ≥0) : brownianPathL2 hB T ∈ itoSpace B P := by
  let S := Submodule.span ℝ (Set.range (ItoInterval.step (B := B) (P := P)))
  change brownianPathL2 hB T ∈ closure (S : Set _)
  rw [← closure_closure]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have htend := tendsto_const_div_atTop_nhds_zero_nat ((T : ℝ) ^ 2 / 2)
  obtain ⟨m, hm, he⟩ := ((eventually_gt_atTop 0).and
    (htend.eventually_lt_const (pow_pos hε 2))).exists
  let v := fun i : ℕ => (i : ℝ≥0) * (T / m)
  have hv : Monotone v := fun _ _ h => mul_le_mul_left (Nat.cast_le.mpr h) _
  have hv₀ : v 0 = 0 := by simp [v]
  have hvm : v m = T := by
    unfold v
    exact mul_div_cancel₀ _ (by positivity)
  refine ⟨(leftGrid hB hv m).val, (leftGrid hB hv m).property, ?_⟩
  rw [dist_comm, ← sq_lt_sq₀ dist_nonneg hε.le, grid_error hB hv hv₀ hvm]
  have hd (i : ℕ) : (v (i + 1) : ℝ) - v i = (T : ℝ) / m := by
    simp [v, add_mul]
  simp_rw [hd]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  convert he using 1
  field_simp

/-- Brownian motion on (0,T], extended by zero, as an adapted L² integrand. -/
noncomputable def brownianIntegrand (T : ℝ≥0) : itoSpace B P :=
  ⟨brownianPathL2 hB T, brownianPath_mem_itoSpace hB T⟩

/-- The Brownian integrand equals the Brownian coordinate in L²(P)
for almost every time in the interval. -/
theorem brownianIntegrand_ae (T : ℝ≥0) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      ⇑((brownianIntegrand hB T).val s) =ᵐ[P] B s.toNNReal := by
  filter_upwards [ae_restrict_of_ae (μ := volume) (brownianPath_memLp hB T).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioc] with s he hs
  unfold brownianIntegrand brownianPathL2
  simp only [he, Set.indicator_of_mem hs]
  exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.coeFn_toLp

/-- The exact second moment of the stochastic integral of Brownian motion. -/
theorem brownianIntegral_second (T : ℝ≥0) :
    (∫ ω, (itoIntegral hB (brownianIntegrand hB T) ω) ^ 2 ∂P) = (T : ℝ) ^ 2 / 2 := by
  rw [itoIntegral_isometry, ← norm_path hB T, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  rfl

/-- Exact mean-square error on any deterministic partition of [0,T]. -/
theorem brownianLeftSum_error {T : ℝ≥0} (ht : Monotone t) (h₀ : t 0 = 0) (hn : t n = T) :
    dist (itoIntegral hB (brownianIntegrand hB T)) (brownianLeftSum hB ht n) ^ 2 =
      (∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) ^ 2) / 2 := by
  rw [← grid_integral, (itoIntegral hB).isometry.dist_eq, dist_comm]
  exact grid_error hB ht h₀ hn

/-- Exact penalty for unequal time steps relative to the uniform partition. -/
theorem brownianLeftSum_excess {T : ℝ≥0} (ht : Monotone t) (h₀ : t 0 = 0)
    (hn : t n = T) (hp : 0 < n) :
    dist (itoIntegral hB (brownianIntegrand hB T)) (brownianLeftSum hB ht n) ^ 2 =
      (T : ℝ) ^ 2 / (2 * n) +
        (∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i - (T : ℝ) / n) ^ 2) / 2 := by
  rw [brownianLeftSum_error hB ht h₀ hn]
  let d := fun i : ℕ => (t (i + 1) : ℝ) - t i
  have hd : (∑ i ∈ Finset.range n, d i) = (T : ℝ) := by
    unfold d
    rw [Finset.sum_range_sub (fun i => (t i : ℝ)), h₀, hn, NNReal.coe_zero, sub_zero]
  have hs : (∑ i ∈ Finset.range n, (d i - (T : ℝ) / n) ^ 2) =
      (∑ i ∈ Finset.range n, (d i) ^ 2) - (T : ℝ) ^ 2 / n := by
    simp_rw [show ∀ x : ℝ, (x - (T : ℝ) / n) ^ 2 =
        x ^ 2 - (2 * T / n) * x + ((T : ℝ) / n) ^ 2 by intro x; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hd, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  unfold d at hs
  rw [hs]
  ring

/-- Among deterministic left sums with n positive or zero step widths, the
minimum error is attained exactly when every step has width T/n. -/
theorem brownianLeftSum_optimal {T : ℝ≥0} (ht : Monotone t) (h₀ : t 0 = 0)
    (hn : t n = T) (hp : 0 < n) :
    let err := dist (itoIntegral hB (brownianIntegrand hB T)) (brownianLeftSum hB ht n) ^ 2
    (T : ℝ) ^ 2 / (2 * n) ≤ err ∧
      (err = (T : ℝ) ^ 2 / (2 * n) ↔
        ∀ i < n, (t (i + 1) : ℝ) - t i = (T : ℝ) / n) := by
  dsimp only
  rw [brownianLeftSum_excess hB ht h₀ hn hp]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_eq_left, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp [sub_eq_zero]

end GimleLean.Probability
