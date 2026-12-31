/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.ItoIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dominated convergence for Brownian integrands

Apply the L² Cauchy criterion twice. No choice of a jointly measurable
representative for an element of the completed space is needed.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

private theorem dominated_cauchy {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : ℕ → Lp E 2 μ}
    {G : α → ℝ} (hi : Integrable G μ)
    (hc : ∀ᵐ a ∂μ, CauchySeq (fun n => X n a) ∧ ∀ n, ‖X n a‖ ^ 2 ≤ G a) :
    CauchySeq X := by
  let D (p : ℕ × ℕ) (a : α) := dist (X p.1 a) (X p.2 a) ^ 2
  have he (p : ℕ × ℕ) : dist (X p.1) (X p.2) ^ 2 = ∫ a, D p a ∂μ := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (X p.1) (X p.2)] with a ha
    rw [real_inner_self_eq_norm_sq, ha, Pi.sub_apply]
    exact congrArg (· ^ 2) (dist_eq_norm _ _).symm
  have ht : Tendsto (fun p => ∫ a, D p a ∂μ) atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => 4 * G a)
      (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
      (hi.const_mul 4) ?_
    · exact (((Lp.memLp (X p.1)).aestronglyMeasurable.dist
        (Lp.memLp (X p.2)).aestronglyMeasurable).pow 2)
    · filter_upwards [hc] with a ha
      unfold D
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ dist_nonneg
        (dist_le_norm_add_norm (X p.1 a) (X p.2 a)) 2
      nlinarith [ha.2 p.1, ha.2 p.2, sq_nonneg (‖X p.1 a‖ - ‖X p.2 a‖)]
    · filter_upwards [hc] with a ha
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (cauchySeq_iff_tendsto_dist_atTop_0.mp ha.1).pow 2
  simp only [← he, integral_zero] at ht
  exact cauchySeq_iff_tendsto_dist_atTop_0.mpr
    (by simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using ht.sqrt)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A dominated pointwise limit belongs to the closed space and has the
specified representative for almost every time and almost every outcome. -/
theorem itoSpace_dominated_limit {X : ℕ → itoSpace B P} {F G : ℝ → Ω → ℝ}
    (hi : ∀ᵐ s : ℝ, Integrable (G s) P)
    (hg : Integrable (fun s => ∫ ω, G s ω ∂P) volume)
    (hc : ∀ᵐ s : ℝ, ∀ᵐ ω ∂P, Tendsto (fun n => (X n).val s ω) atTop (𝓝 (F s ω)) ∧
      ∀ n, ‖(X n).val s ω‖ ^ 2 ≤ G s ω) :
    ∃ Y : itoSpace B P, (∀ᵐ s : ℝ, ⇑(Y.val s) =ᵐ[P] F s) ∧ Tendsto X atTop (𝓝 Y) := by
  have h : CauchySeq (fun n => (X n).val) := by
    refine dominated_cauchy hg ?_
    filter_upwards [hi, hc] with s hs he
    refine ⟨dominated_cauchy hs (he.mono fun ω hω => ⟨hω.1.cauchySeq, hω.2⟩), fun n => ?_⟩
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    exact integral_mono_ae ((memLp_two_iff_integrable_sq_norm
      (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp ((X n).val s))) hs
      (he.mono fun _ hw => hw.2 n)
  have hx : CauchySeq X := by
    have hd := cauchySeq_iff_tendsto_dist_atTop_0.mp h
    exact cauchySeq_iff_tendsto_dist_atTop_0.mpr hd
  obtain ⟨Y, hy⟩ := cauchySeq_tendsto_of_complete hx
  refine ⟨Y, ?_, hy⟩
  obtain ⟨r, hr, ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_subtype_rng.mp hy)).exists_seq_tendsto_ae
  filter_upwards [ha, hc] with s hs he
  obtain ⟨q, hq, hb⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  filter_upwards [hb, he] with ω hw hf
  exact tendsto_nhds_unique hw (hf.1.comp (hr.tendsto_atTop.comp hq.tendsto_atTop))

end GimleLean.Probability
