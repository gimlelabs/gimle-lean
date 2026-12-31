/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianIto
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Covariation and integration by parts for two functions of one Brownian motion

C¹ regularity suffices for the covariation limit. For C² functions both
left integrals exist separately and the product rule identifies their sum.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Sum of products of increments on a dyadic grid. -/
noncomputable def dyadicCovariation (T : ℝ≥0) (x y : ℝ≥0 → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ k),
    (x (dyadicTime T k (i + 1)) - x (dyadicTime T k i)) *
    (y (dyadicTime T k (i + 1)) - y (dyadicTime T k i))

private theorem slope_tag {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) {a b : ℝ≥0} (hab : a ≤ b) :
    ∃ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      f (x b) - f (x a) = deriv f (x t.toNNReal) * (x b - x a) := by
  have aux {r s : ℝ} (hrs : r < s) :
      ∃ c ∈ Set.uIcc r s, f s - f r = deriv f c * (s - r) := by
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hrs hf.continuous.continuousOn
      (hf.differentiable (by norm_num)).differentiableOn
    rw [Set.uIcc_of_le hrs.le]
    exact ⟨c, ⟨hc.1.le, hc.2.le⟩, ((eq_div_iff (sub_ne_zero.mpr hrs.ne')).mp he).symm⟩
  have h : ∃ c ∈ Set.uIcc (x a) (x b), f (x b) - f (x a) = deriv f c * (x b - x a) := by
    rcases lt_trichotomy (x a) (x b) with h | h | h
    · exact aux h
    · exact ⟨x a, Set.left_mem_uIcc, by simp [h]⟩
    · obtain ⟨c, hc, he⟩ := aux h
      rw [Set.uIcc_comm]
      exact ⟨c, hc, by linarith⟩
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hx.continuousOn hc
  rw [Set.uIcc_of_le hab] at ht
  exact ⟨t, ⟨NNReal.coe_le_coe.mpr ht.1, NNReal.coe_le_coe.mpr ht.2⟩, by simpa using he⟩

/-- Covariation of two C¹ functions of a single continuous path. -/
theorem HasWeightedVariation.covariation {T : ℝ≥0} {x : ℝ≥0 → ℝ}
    (hw : HasWeightedVariation T x) (hx : Continuous x)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Tendsto (dyadicCovariation T (f ∘ x) (g ∘ x)) atTop
      (𝓝 (∫ s in (0 : ℝ)..(T : ℝ), deriv f (x s.toNNReal) * deriv g (x s.toNNReal))) := by
  choose u hu he using fun k i => slope_tag hf hx (dyadicTime_mono T k (Nat.le_succ i))
  choose v hv hd using fun k i => slope_tag hg hx (dyadicTime_mono T k (Nat.le_succ i))
  have hc := hx.comp continuous_real_toNNReal
  have h := hw (fun p => deriv f (x p.1.toNNReal) * deriv g (x p.2.toNNReal))
    (((hf.continuous_deriv le_rfl).comp (hc.comp continuous_fst)).mul
      ((hg.continuous_deriv le_rfl).comp (hc.comp continuous_snd))) u v hu hv
  refine h.congr' (Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_)
  simp only [Function.comp_apply, he, hd]
  ring

/-- The Brownian covariation limit holds for all C¹ pairs on the same event. -/
theorem brownian_covariation (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ f g : ℝ → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      Tendsto (dyadicCovariation T (fun s => f (B s ω)) (fun s => g (B s ω))) atTop
        (𝓝 (∫ s in (0 : ℝ)..(T : ℝ), deriv f (B s.toNNReal ω) * deriv g (B s.toNNReal ω))) := by
  filter_upwards [dyadic_weighted_variation hB.toIsPreBrownianReal T, hB.cont] with ω hw hx
  exact fun _ _ hf hg => hw.covariation hx hf hg

/-- Discrete integration by parts on each grid, with the cross term retained. -/
theorem dyadic_product (T : ℝ≥0) (x y : ℝ≥0 → ℝ) (k : ℕ) :
    dyadicLeftSum T x y k + dyadicLeftSum T y x k + dyadicCovariation T x y k =
      x T * y T - x 0 * y 0 := by
  have ht := Finset.sum_range_sub (fun i => x (dyadicTime T k i) * y (dyadicTime T k i)) (2 ^ k)
  simp only [dyadicTime_zero, dyadicTime_end] at ht
  unfold dyadicLeftSum dyadicCovariation
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← ht]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Integration by parts for two C² functions of one Brownian motion. -/
theorem brownian_product (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ f g : ℝ → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 g → ∃ I J : ℝ,
      Tendsto (dyadicLeftSum T (fun s => f (B s ω)) (fun s => g (B s ω))) atTop (𝓝 I) ∧
      Tendsto (dyadicLeftSum T (fun s => g (B s ω)) (fun s => f (B s ω))) atTop (𝓝 J) ∧
      f (B T ω) * g (B T ω) - f 0 * g 0 = I + J +
        ∫ s in (0 : ℝ)..(T : ℝ), deriv f (B s.toNNReal ω) * deriv g (B s.toNNReal ω) := by
  filter_upwards [dyadic_weighted_variation hB.toIsPreBrownianReal T, hB.cont,
    hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hw hx h₀
  intro f g hf hg
  have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg' : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  obtain ⟨I, hi⟩ := hw.leftSum hx hf' hg
  obtain ⟨J, hj⟩ := hw.leftSum hx hg' hf
  refine ⟨I, J, hi, hj, ?_⟩
  have h := (hi.add hj).add (hw.covariation hx hf' hg')
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr' (Eventually.of_forall fun k => ?_))
  simpa only [h₀, Function.comp_def] using dyadic_product T (fun s => f (B s ω)) (fun s => g (B s ω)) k

end GimleLean.Probability
