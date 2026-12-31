/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianVariation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weighted quadratic variation

On one event of full measure for a fixed horizon, convergence holds for all
continuous weights and all pairs of tags in each cell. The tags can thus be
selected after fixing the path, without any measurable selection argument.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Refinement by l levels preserves every old mark. -/
theorem dyadicTime_refine (T : ℝ≥0) (k l j : ℕ) :
    dyadicTime T (l + k) (j * 2 ^ l) = dyadicTime T k j := by
  apply NNReal.eq
  simp [dyadicTime, pow_add]
  field_simp

private theorem sum_blocks (f : ℕ → ℝ) (k l : ℕ) :
    ∑ i ∈ Finset.range (2 ^ (l + k)), f i =
      ∑ j ∈ Finset.range (2 ^ k), ∑ i ∈ Finset.range (2 ^ l), f (j * 2 ^ l + i) := by
  rw [pow_add, mul_comm]
  generalize 2 ^ k = n
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem block_limits (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ k j : ℕ, Tendsto (fun l : ℕ =>
      quadraticSum B (fun i => dyadicTime T (l + k) (j * 2 ^ l + i)) (2 ^ l) ω)
      atTop (𝓝 ((dyadicTime T k (j + 1) : ℝ) - dyadicTime T k j)) := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => ?_
  refine quadraticSum_tendsto_ae hB (v := fun l i => dyadicTime T (l + k) (j * 2 ^ l + i))
    (m := fun l => 2 ^ l) (fun l => (dyadicTime_mono T _).comp (monotone_const.add monotone_id))
    (fun l => by simp [dyadicTime_refine]) (fun l => by rw [← Nat.succ_mul, dyadicTime_refine]) ?_
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (((T : ℝ) / 2 ^ k) ^ 2)).congr fun l => ?_
  have hw (i : ℕ) : (dyadicTime T (l + k) (j * 2 ^ l + (i + 1)) : ℝ) -
      dyadicTime T (l + k) (j * 2 ^ l + i) = (T : ℝ) / 2 ^ (l + k) := by
    simp [← add_assoc, dyadicTime, add_mul]
  simp_rw [hw]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow (1 : ℝ) 2 l, one_pow]
  push_cast
  rw [pow_add]
  field_simp

private theorem small_cells (T : ℝ≥0) (F : ℝ × ℝ → ℝ) (hc : Continuous F)
    {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, ∀ j < 2 ^ k, ∀ u ∈ Set.Icc (dyadicTime T k j : ℝ) (dyadicTime T k (j + 1)),
      ∀ v ∈ Set.Icc (dyadicTime T k j : ℝ) (dyadicTime T k (j + 1)),
      |F (u, v) - F (dyadicTime T k j, dyadicTime T k j)| ≤ η := by
  let I := Set.Icc (0 : ℝ) (T : ℝ)
  have hI : IsCompact I := isCompact_Icc
  obtain ⟨δ, hd, h⟩ := Metric.uniformContinuousOn_iff.mp
    ((hI.prod hI).uniformContinuousOn_of_continuous hc.continuousOn) η hη
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (T : ℝ)
  rw [mul_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hd).exists
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at hk
  refine ⟨k, ?_⟩
  intro j hj u hu v hv
  let a : ℝ := dyadicTime T k j
  let b : ℝ := dyadicTime T k (j + 1)
  have hb : b ≤ T := NNReal.coe_le_coe.mpr
    ((dyadicTime_mono T k hj).trans_eq (dyadicTime_end T k))
  have ha : 0 ≤ a := NNReal.coe_nonneg _
  have sub : Set.Icc a b ⊆ I := Set.Icc_subset_Icc ha hb
  have hmem : a ∈ I := sub ⟨le_rfl, hu.1.trans hu.2⟩
  have near (x : ℝ) (hx : x ∈ Set.Icc a b) : dist x a < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    apply (sub_le_sub hx.2 (le_refl a)).trans_lt
    simpa [a, b, dyadicTime, add_mul] using hk
  rw [← Real.dist_eq]
  exact (h (u, v) ⟨sub hu, sub hv⟩ (a, a) ⟨hmem, hmem⟩
    (by rw [Prod.dist_eq]; exact max_lt (near u hu) (near v hv))).le

private theorem cell_error (F : ℝ × ℝ → ℝ) (hc : Continuous F)
    {a b η : ℝ} (hab : a ≤ b)
    (hosc : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |F (u, v) - F (a, a)| ≤ η)
    (n : ℕ) (u v w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i < n, u i ∈ Set.Icc a b) (hv : ∀ i < n, v i ∈ Set.Icc a b) :
    |(∑ i ∈ Finset.range n, F (u i, v i) * w i) - ∫ s in a..b, F (s, s)| ≤
      η * (∑ i ∈ Finset.range n, w i) +
      |F (a, a) * (∑ i ∈ Finset.range n, w i) - F (a, a) * (b - a)| + η * (b - a) := by
  refine (abs_sub_le _ (F (a, a) * (b - a)) _).trans (add_le_add ?_ ?_)
  · refine (abs_sub_le _ (F (a, a) * ∑ i ∈ Finset.range n, w i) _).trans
      (add_le_add ?_ le_rfl)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_right
      (hosc _ (hu i (Finset.mem_range.mp hi)) _ (hv i (Finset.mem_range.mp hi))) (hw i)
  · have hd : Continuous (fun s => F (s, s)) := hc.comp (continuous_id.prodMk continuous_id)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := η) (f := fun s => F (a, a) - F (s, s)) (by
        rw [Set.uIoc_of_le hab]
        intro s hs
        have hm : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hosc _ hm _ hm)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hd.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a), Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact h

private theorem tag_in_block {T : ℝ≥0} {u : ℕ → ℕ → ℝ}
    (hu : ∀ k i, u k i ∈ Set.Icc (dyadicTime T k i : ℝ) (dyadicTime T k (i + 1)))
    (k l j i : ℕ) (hi : i < 2 ^ l) :
    u (l + k) (j * 2 ^ l + i) ∈ Set.Icc (dyadicTime T k j : ℝ) (dyadicTime T k (j + 1)) := by
  obtain ⟨ha, hb⟩ := hu (l + k) (j * 2 ^ l + i)
  constructor
  · rw [← dyadicTime_refine T k l j]
    exact (NNReal.coe_le_coe.mpr (dyadicTime_mono T _ (Nat.le_add_right _ _))).trans ha
  · rw [← dyadicTime_refine T k l (j + 1), Nat.succ_mul]
    exact hb.trans (NNReal.coe_le_coe.mpr (dyadicTime_mono T _ (by omega)))

/-- Two independently chosen time tags per cell, allowing different
intermediate points in two applications of the mean value theorem. -/
def HasWeightedVariation (T : ℝ≥0) (x : ℝ≥0 → ℝ) : Prop :=
  ∀ F : ℝ × ℝ → ℝ, Continuous F → ∀ u v : ℕ → ℕ → ℝ,
    (∀ k i, u k i ∈ Set.Icc (dyadicTime T k i : ℝ) (dyadicTime T k (i + 1))) →
    (∀ k i, v k i ∈ Set.Icc (dyadicTime T k i : ℝ) (dyadicTime T k (i + 1))) →
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (2 ^ k),
      F (u k i, v k i) * (x (dyadicTime T k (i + 1)) - x (dyadicTime T k i)) ^ 2)
      atTop (𝓝 (∫ s in (0 : ℝ)..(T : ℝ), F (s, s)))

private theorem weighted_limit (T : ℝ≥0) (w : ℕ → ℕ → ℝ)
    (hw : ∀ n i, 0 ≤ w n i)
    (hb : ∀ k j : ℕ, Tendsto (fun l : ℕ =>
      ∑ i ∈ Finset.range (2 ^ l), w (l + k) (j * 2 ^ l + i))
      atTop (𝓝 ((dyadicTime T k (j + 1) : ℝ) - dyadicTime T k j))) :
  ∀ F : ℝ × ℝ → ℝ, Continuous F → ∀ u v : ℕ → ℕ → ℝ,
    (∀ k i, u k i ∈ Set.Icc (dyadicTime T k i : ℝ) (dyadicTime T k (i + 1))) →
    (∀ k i, v k i ∈ Set.Icc (dyadicTime T k i : ℝ) (dyadicTime T k (i + 1))) →
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (2 ^ k),
      F (u k i, v k i) * w k i)
      atTop (𝓝 (∫ s in (0 : ℝ)..(T : ℝ), F (s, s))) := by
  intro F hc u v hu hv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (2 * (T : ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨k, hk⟩ := small_cells T F hc hη
  let t (j : ℕ) : ℝ := dyadicTime T k j
  let d (j : ℕ) := t (j + 1) - t j
  let q (j l : ℕ) := ∑ i ∈ Finset.range (2 ^ l), w (l + k) (j * 2 ^ l + i)
  let c (j : ℕ) := F (t j, t j)
  let err (j l : ℕ) := η * q j l + |c j * q j l - c j * d j| + η * d j
  have he (j : ℕ) : Tendsto (err j) atTop (𝓝 (2 * η * d j)) := by
    have hq : Tendsto (q j) atTop (𝓝 (d j)) := hb k j
    have h := ((hq.const_mul η).add ((hq.const_mul (c j)).sub_const (c j * d j)).abs).add_const
      (η * d j)
    rw [sub_self, abs_zero, add_zero, ← two_mul, ← mul_assoc] at h
    exact h
  have hs := tendsto_finsetSum (Finset.range (2 ^ k)) (fun j _ => he j)
  have ht : (∑ j ∈ Finset.range (2 ^ k), 2 * η * d j) < ε := by
    rw [← Finset.mul_sum, show ∑ j ∈ Finset.range (2 ^ k), d j = (T : ℝ) by
      unfold d
      rw [Finset.sum_range_sub t]
      simp [t]]
    have h : η * (2 * (T : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.eventually_lt_const ht)
  filter_upwards [eventually_ge_atTop (N + k)] with n hn
  obtain ⟨l, rfl⟩ : ∃ l, n = l + k := ⟨n - k, by omega⟩
  have hd : Continuous (fun s => F (s, s)) := hc.comp (continuous_id.prodMk continuous_id)
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := 2 ^ k)
    (fun _ _ => hd.intervalIntegrable (μ := volume) _ _)
  simp only [show t 0 = 0 by simp [t], show t (2 ^ k) = (T : ℝ) by simp [t]] at hi
  rw [Real.dist_eq, sum_blocks, ← hi, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs ..).trans ?_) (hN l (by omega))
  refine Finset.sum_le_sum fun j hj => ?_
  exact cell_error F hc (NNReal.coe_le_coe.mpr (dyadicTime_mono T k (Nat.le_succ j)))
    (hk j (Finset.mem_range.mp hj)) (2 ^ l)
    (fun i => u (l + k) (j * 2 ^ l + i)) (fun i => v (l + k) (j * 2 ^ l + i))
    (fun i => w (l + k) (j * 2 ^ l + i)) (fun _ => hw _ _)
    (tag_in_block hu k l j) (tag_in_block hv k l j)

/-- Two time tags can be sampled independently in each dyadic
cell without affecting the limiting integral. -/
theorem dyadic_tagged_sum (T : ℝ≥0) (F : ℝ × ℝ → ℝ) (hc : Continuous F)
    (u v : ℕ → ℕ → ℝ)
    (hu : ∀ k i, u k i ∈ Set.Icc (dyadicTime T k i : ℝ) (dyadicTime T k (i + 1)))
    (hv : ∀ k i, v k i ∈ Set.Icc (dyadicTime T k i : ℝ) (dyadicTime T k (i + 1))) :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (2 ^ k),
      F (u k i, v k i) * ((dyadicTime T k (i + 1) : ℝ) - dyadicTime T k i))
      atTop (𝓝 (∫ s in (0 : ℝ)..(T : ℝ), F (s, s))) := by
  refine weighted_limit T (fun k i => (dyadicTime T k (i + 1) : ℝ) - dyadicTime T k i)
    (fun k i => sub_nonneg.mpr (NNReal.coe_le_coe.mpr (dyadicTime_mono T k (Nat.le_succ i))))
    ?_ F hc u v hu hv
  intro k j
  refine tendsto_const_nhds.congr (fun l => ?_)
  have he := Finset.sum_range_sub
    (fun i => (dyadicTime T (l + k) (j * 2 ^ l + i) : ℝ)) (2 ^ l)
  rw [Nat.add_zero, ← Nat.succ_mul, dyadicTime_refine, dyadicTime_refine] at he
  exact he.symm

/-- Almost surely, every continuously weighted sum of squared increments
converges along dyadic subdivisions of this fixed interval. -/
theorem dyadic_weighted_variation (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, HasWeightedVariation T (fun s => B s ω) := by
  filter_upwards [block_limits hB T] with ω hb
  exact weighted_limit T
    (fun k i => (B (dyadicTime T k (i + 1)) ω - B (dyadicTime T k i) ω) ^ 2)
    (fun _ _ => sq_nonneg _) hb

end GimleLean.Probability
