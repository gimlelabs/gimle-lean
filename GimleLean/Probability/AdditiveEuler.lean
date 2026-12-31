/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.Stepped
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Euler approximation with continuous additive forcing

For dx = −f(x) dt + dw from zero, assume short drift steps are
nonexpanding on each bounded interval. On a box containing the exact path
with one unit to spare, uniform continuity bounds each local integral error.
The same input increments appear in both paths and cancel in the comparison.
The mesh threshold may depend on the exact path.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace GimleLean.Probability

variable {f : ℝ → ℝ} {w x : ℝ≥0 → ℝ} {T h : ℝ≥0}

/-- On a short interval the drift integral differs from its left rectangle by at
most the step size times the oscillation of the drift. -/
private theorem additive_local_error (hf₀ : Continuous f)
    (hs : Continuous x ∧ ∀ t : ℝ≥0,
      x t = (w t - w 0) - (∫ u in (0 : ℝ)..(t : ℝ), f (x u.toNNReal))) {ε ρ : ℝ}
    (hmod : ∀ a ∈ Icc (0 : ℝ) (T : ℝ), ∀ b ∈ Icc (0 : ℝ) (T : ℝ), dist a b ≤ ρ →
      dist (f (x a.toNNReal)) (f (x b.toNNReal)) ≤ ε)
    (hh : (h : ℝ) ≤ ρ) (t : ℝ≥0) (ht : t + h ≤ T) :
    |x (t + h) - (x t - (h : ℝ) * f (x t) + (w (t + h) - w t))| ≤ (h : ℝ) * ε := by
  have hf : Continuous (fun u : ℝ => f (x u.toNNReal)) :=
    hf₀.comp (hs.1.comp continuous_real_toNNReal)
  have ht' : (t : ℝ) + (h : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
  have ht₀ := le_add_of_nonneg_right (a := (t : ℝ)) h.coe_nonneg
  have heq : x (t + h) - (x t - (h : ℝ) * f (x t) + (w (t + h) - w t)) =
      ∫ u in (t : ℝ)..((t : ℝ) + h), (f (x t) - f (x u.toNNReal)) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      hs.2 (t + h), hs.2 t, NNReal.coe_add,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 (t : ℝ)) (hf.intervalIntegrable (t : ℝ) ((t : ℝ) + h))]
    ring
  rw [heq, ← Real.norm_eq_abs]
  have hbound : ∀ u ∈ uIoc (t : ℝ) ((t : ℝ) + h), ‖f (x t) - f (x u.toNNReal)‖ ≤ ε := by
    rw [uIoc_of_le ht₀]
    intro u hu
    have hdist : dist (t : ℝ) u ≤ ρ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
      exact (sub_le_iff_le_add'.mpr hu.2).trans hh
    have he := hmod t ⟨t.coe_nonneg, ht₀.trans ht'⟩ u
      ⟨t.coe_nonneg.trans hu.1.le, hu.2.trans ht'⟩ hdist
    simpa only [Real.toNNReal_coe, dist_eq_norm] using he
  simpa only [add_sub_cancel_left, abs_of_nonneg h.coe_nonneg, mul_comm ε]
    using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- The extra unit of room in the box keeps every numerical iterate in the region
where the drift step is nonexpanding. -/
private theorem additive_error_bound {M ε : ℝ} (hx₀ : x 0 = 0)
    (hM : ∀ t ≤ T, |x t| + 1 ≤ M)
    (hshort : ∀ a b, |a| ≤ M → |b| ≤ M →
      |(a - (h : ℝ) * f a) - (b - (h : ℝ) * f b)| ≤ |a - b|)
    (hε : 0 ≤ ε) (hT : (T : ℝ) * ε ≤ 1)
    (hloc : ∀ t : ℝ≥0, t + h ≤ T →
      |x (t + h) - (x t - (h : ℝ) * f (x t) + (w (t + h) - w t))| ≤ (h : ℝ) * ε)
    (y : ℕ → ℝ) (hy₀ : y 0 = 0)
    (hy : ∀ i, y (i + 1) = y i - (h : ℝ) * f (y i) + (w ((i + 1) • h) - w (i • h)))
    (k : ℕ) (hk : k • h ≤ T) :
    |x (k • h) - y k| ≤ ((k • h : ℝ≥0) : ℝ) * ε := by
  induction k with
  | zero => simp [hx₀, hy₀]
  | succ k ih =>
    rw [succ_nsmul] at hk
    have ht : k • h ≤ T := (le_add_of_nonneg_right zero_le).trans hk
    have herr := ih ht
    have hgap := herr.trans
      ((mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hε).trans hT)
    have hx : |x (k • h)| ≤ M := (le_add_of_nonneg_right zero_le_one).trans (hM _ ht)
    have hyM : |y k| ≤ M := by
      have htri := abs_sub_le 0 (x (k • h)) (y k)
      rw [zero_sub, abs_neg, zero_sub, abs_neg] at htri
      exact htri.trans ((add_le_add le_rfl hgap).trans (hM _ ht))
    rw [hy, succ_nsmul, NNReal.coe_add, add_mul, add_comm (_ * ε)]
    refine (abs_sub_le _ _ _).trans (add_le_add (hloc _ hk) ?_)
    rw [add_sub_add_right_eq_sub]
    exact (hshort _ _ hx hyM).trans herr

/-- For every solution of the additive integral equation, explicit Euler iteration
using the same driving increments converges uniformly over all grid marks up to T. -/
theorem additive_euler_approx (hf₀ : Continuous f)
    (hs : Continuous x ∧ ∀ t : ℝ≥0,
      x t = (w t - w 0) - (∫ u in (0 : ℝ)..(t : ℝ), f (x u.toNNReal)))
    (hstep : ∀ M : ℝ, ∃ K : ℝ, ∀ a b h : ℝ, |a| ≤ M → |b| ≤ M → 0 ≤ h → h * K ≤ 1 →
      |(a - h * f a) - (b - h * f b)| ≤ |a - b|) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, let h := T / (n : ℝ≥0)
      ∀ k ≤ n, |x (k • h) - Stepped.run (fun y d : ℝ => y - (h : ℝ) * f y + d) 0
        (fun i : ℕ => w ((i + 1) • h) - w (i • h)) k| ≤ δ := by
  obtain ⟨t, _, hmax⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le) hs.1.abs.continuousOn
  let M := |x t| + 1
  have hM : ∀ s ≤ T, |x s| + 1 ≤ M := fun _ h => add_le_add (hmax ⟨zero_le, h⟩) le_rfl
  let ε := min δ 1 / ((T : ℝ) + 1)
  have he : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by positivity)
  have hbudget : (T : ℝ) * ε ≤ min δ 1 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hf : Continuous (fun u : ℝ => f (x u.toNNReal)) :=
    hf₀.comp (hs.1.comp continuous_real_toNNReal)
  obtain ⟨ρ, hρ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc (a := 0) (b := (T : ℝ))).uniformContinuousOn_of_continuous
      hf.continuousOn) ε he
  have hx₀ : x 0 = 0 := by simpa using hs.2 0
  have hmesh : Tendsto (fun n : ℕ => ((T / (n : ℝ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_div, NNReal.coe_natCast]
      using tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)
  obtain ⟨K, hK⟩ := hstep M
  have hscale := hmesh.mul_const K
  rw [zero_mul] at hscale
  filter_upwards [eventually_gt_atTop (0 : ℕ), hmesh.eventually_lt_const hρ,
    hscale.eventually_lt_const zero_lt_one] with n hn hh hsmall
  intro h k hk
  have ht : k • h ≤ T := by
    refine (nsmul_le_nsmul_left zero_le hk).trans_eq ?_
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn.ne')
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) he.le).trans
    (hbudget.trans (min_le_left _ _)))
  exact additive_error_bound hx₀ hM (fun a b ha hb => hK a b h ha hb h.coe_nonneg hsmall.le)
    he.le (hbudget.trans (min_le_right _ _))
    (additive_local_error hf₀ hs hmod hh.le) _ (Stepped.run_zero _ _ _)
    (Stepped.run_succ _ _ _) k ht

/-- At the final mark the numerical states converge to the solution value.
This identifies each coordinate using only increments up to that time. -/
theorem additive_euler_limit (hf₀ : Continuous f)
    (hs : Continuous x ∧ ∀ t : ℝ≥0,
      x t = (w t - w 0) - (∫ u in (0 : ℝ)..(t : ℝ), f (x u.toNNReal)))
    (hstep : ∀ M : ℝ, ∃ K : ℝ, ∀ a b h : ℝ, |a| ≤ M → |b| ≤ M → 0 ≤ h → h * K ≤ 1 →
      |(a - h * f a) - (b - h * f b)| ≤ |a - b|) (t : ℝ≥0) :
    Tendsto (fun n : ℕ =>
      let h := t / (n : ℝ≥0)
      Stepped.run (fun y d : ℝ => y - (h : ℝ) * f y + d) 0
        (fun i : ℕ => w ((i + 1) • h) - w (i • h)) n) atTop (𝓝 (x t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), additive_euler_approx hf₀ hs hstep t (half_pos hε)]
    with n hn h
  have heq : n • (t / (n : ℝ≥0)) = t := by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hlast := h n le_rfl
  rw [heq] at hlast
  rw [Real.dist_eq, abs_sub_comm]
  exact hlast.trans_lt (half_lt_self hε)

end GimleLean.Probability
