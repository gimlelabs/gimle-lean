/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.CubicEuler
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Pathwise approximation by a cubic step followed by multiplication

Write the target as w z, with z solving the time-dependent drift −w² z³.
If the inputs advance w exactly, the numerical state also factors as w y.
The transformed Euler step preserves the unit interval in absolute value
and does not expand errors there on sufficiently fine meshes. The mesh
threshold may depend on the path.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace GimleLean.Probability

/-- Apply the explicit cubic drift step before the multiplicative input. -/
noncomputable def cubicSplit (h : ℝ≥0) (x a : ℝ) : ℝ :=
  (x - (h : ℝ) * x ^ 3) * a

variable {w z : ℝ≥0 → ℝ} {T h : ℝ≥0}

/-- Uniform continuity controls the left-rectangle error on every subinterval. -/
private theorem rectangle_error {F : ℝ → ℝ} (hf : Continuous F)
    (he : ∀ t : ℝ≥0, z t = 1 + ∫ u in Ioc (0 : ℝ) (t : ℝ), F u)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ h : ℝ≥0, (h : ℝ) ≤ ρ → ∀ t : ℝ≥0, t + h ≤ T →
      |z (t + h) - (z t + (h : ℝ) * F t)| ≤ (h : ℝ) * ε := by
  obtain ⟨ρ, hρ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc (a := 0) (b := (T : ℝ))).uniformContinuousOn_of_continuous
      hf.continuousOn) ε hε
  refine ⟨ρ, hρ, ?_⟩
  intro h hh t ht
  have ht' : (t : ℝ) + (h : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
  have ht₀ := le_add_of_nonneg_right (a := (t : ℝ)) h.coe_nonneg
  have heq : z (t + h) - (z t + (h : ℝ) * F t) =
      ∫ u in (t : ℝ)..((t : ℝ) + h), (F u - F t) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      he (t + h), he t, ← intervalIntegral.integral_of_le (t + h).coe_nonneg,
      ← intervalIntegral.integral_of_le t.coe_nonneg, NNReal.coe_add,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 (t : ℝ)) (hf.intervalIntegrable (t : ℝ) ((t : ℝ) + h))]
    ring
  rw [heq, ← Real.norm_eq_abs]
  have hbound : ∀ u ∈ uIoc (t : ℝ) ((t : ℝ) + h), ‖F u - F t‖ ≤ ε := by
    rw [uIoc_of_le ht₀]
    intro u hu
    have hdist : dist u (t : ℝ) ≤ ρ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
      exact (sub_le_iff_le_add'.mpr hu.2).trans hh
    rw [← dist_eq_norm]
    exact hmod u ⟨t.coe_nonneg.trans hu.1.le, hu.2.trans ht'⟩ t
      ⟨t.coe_nonneg, ht₀.trans ht'⟩ hdist
  simpa only [add_sub_cancel_left, abs_of_nonneg h.coe_nonneg, mul_comm ε]
    using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Factor the numerical state without dividing by w. Comparing the transformed
step to zero keeps y in the unit interval. Comparing it to z propagates the error. -/
private theorem split_estimate {ε : ℝ} (hw₀ : w 0 = 1) (hz₀ : z 0 = 1)
    (hb : ∀ t, |z t| ≤ 1) (hsmall : ∀ t ≤ T, (h : ℝ) * w t ^ 2 * 3 ≤ 1)
    (hloc : ∀ t : ℝ≥0, t + h ≤ T →
      |z (t + h) - (z t - (h : ℝ) * w t ^ 2 * z t ^ 3)| ≤ (h : ℝ) * ε)
    {a : ℕ → ℝ} (ha : ∀ i : ℕ, w ((i + 1) • h) = w (i • h) * a i)
    (k : ℕ) (hk : k • h ≤ T) :
    ∃ y : ℝ, Stepped.run (cubicSplit h) 1 a k = w (k • h) * y ∧
      |y| ≤ 1 ∧ |z (k • h) - y| ≤ ((k • h : ℝ≥0) : ℝ) * ε := by
  induction k with
  | zero => exact ⟨1, by simp [hw₀], by simp, by simp [hz₀]⟩
  | succ k ih =>
    rw [succ_nsmul] at hk
    have ht : k • h ≤ T := (le_add_of_nonneg_right zero_le).trans hk
    obtain ⟨y, hy, hy₁, herr⟩ := ih ht
    have hstep {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :=
      cubic_step_nonexpanding hu hv (show 0 ≤ (h : ℝ) * w (k • h) ^ 2 by positivity)
        (by simpa using hsmall _ ht)
    refine ⟨y - (h : ℝ) * w (k • h) ^ 2 * y ^ 3, ?_, ?_, ?_⟩
    · rw [Stepped.run_succ, hy, cubicSplit, ha]
      ring
    · refine le_trans ?_ hy₁
      simpa using hstep hy₁ (v := 0) (by simp)
    · rw [succ_nsmul, NNReal.coe_add, add_mul, add_comm (_ * ε)]
      exact (abs_sub_le _ _ _).trans (add_le_add (hloc _ hk) ((hstep (hb _) hy₁).trans herr))

/-- Uniform approximation at all grid marks up to T. The same mesh suffices
for every sequence of multipliers advancing the given continuous factor w. -/
theorem cubic_split_approx (hw : Continuous w) (hw₀ : w 0 = 1)
    (hz : Continuous z) (hb : ∀ t, |z t| ≤ 1)
    (he : ∀ t : ℝ≥0, z t = 1 + ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
      -(w u.toNNReal ^ 2 * z u.toNNReal ^ 3)) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, let h := T / (n : ℝ≥0)
      ∀ a : ℕ → ℝ, (∀ i : ℕ, w ((i + 1) • h) = w (i • h) * a i) →
        ∀ k ≤ n, |w (k • h) * z (k • h) - Stepped.run (cubicSplit h) 1 a k| ≤ δ := by
  obtain ⟨s, _, hmax⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le) hw.abs.continuousOn
  let M := |w s|
  have hM : ∀ t ≤ T, |w t| ≤ M := fun _ h => hmax ⟨zero_le, h⟩
  have hM₀ : 0 ≤ M := abs_nonneg _
  let ε := δ / (M * (T : ℝ) + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hbudget : M * ((T : ℝ) * ε) ≤ δ := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hf : Continuous (fun u : ℝ => -(w u.toNNReal ^ 2 * z u.toNNReal ^ 3)) :=
    (((hw.comp continuous_real_toNNReal).pow 2).mul ((hz.comp continuous_real_toNNReal).pow 3)).neg
  obtain ⟨ρ, hρ, hloc⟩ := rectangle_error hf he T hε
  have hz₀ : z 0 = 1 := by simpa using he 0
  have hmesh : Tendsto (fun n : ℕ => ((T / (n : ℝ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_div, NNReal.coe_natCast]
      using tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)
  have hscale := hmesh.mul_const (M ^ 2 * 3)
  rw [zero_mul] at hscale
  filter_upwards [eventually_gt_atTop (0 : ℕ), hmesh.eventually_lt_const hρ,
    hscale.eventually_lt_const zero_lt_one] with n hn hh hsmall
  intro h a ha k hk
  have ht : k • h ≤ T := by
    refine (nsmul_le_nsmul_left zero_le hk).trans_eq ?_
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn.ne')
  have hstep (t : ℝ≥0) (ht : t ≤ T) : (h : ℝ) * w t ^ 2 * 3 ≤ 1 := by
    have ht₂ := sq_le_sq.mpr ((hM t ht).trans (le_abs_self M))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₂ (by norm_num : (0 : ℝ) ≤ 3))
      h.coe_nonneg).trans hsmall.le
  have hrect := hloc h hh.le
  simp only [Real.toNNReal_coe, mul_neg, ← mul_assoc, ← sub_eq_add_neg] at hrect
  obtain ⟨y, hy, _, herr⟩ := split_estimate hw₀ hz₀ hb hstep hrect ha k ht
  rw [hy, ← mul_sub, abs_mul]
  have hg := herr.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hε.le)
  exact (mul_le_mul (hM _ ht) hg (abs_nonneg _) hM₀).trans hbudget

end GimleLean.Probability
