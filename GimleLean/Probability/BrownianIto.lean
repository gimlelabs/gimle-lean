/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.WeightedVariation
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Itô's formula on dyadic partitions

The chain rule is pathwise on a single full-measure event per horizon.
There is no growth condition on either derivative. The stochastic term
here is the almost sure limit of left sums.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Left sums of y against x on the level k dyadic subdivision of [0,T]. -/
noncomputable def dyadicLeftSum (T : ℝ≥0) (y x : ℝ≥0 → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ k), y (dyadicTime T k i) *
    (x (dyadicTime T k (i + 1)) - x (dyadicTime T k i))

private theorem taylor_tag {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) {a b : ℝ≥0} (hab : a ≤ b) :
    ∃ t ∈ Set.Icc (a : ℝ) (b : ℝ), f (x b) - f (x a) =
      deriv f (x a) * (x b - x a) +
        deriv (deriv f) (x t.toNNReal) * (x b - x a) ^ 2 / 2 := by
  by_cases he : x a = x b
  · exact ⟨a, ⟨le_rfl, NNReal.coe_le_coe.mpr hab⟩, by simp [he]⟩
  obtain ⟨y, hy, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) he
    hf.contDiffOn
  obtain ⟨t, hm, rfl⟩ := intermediate_value_uIcc (a := a) (b := b) hx.continuousOn
    (Set.uIoo_subset_uIcc_self hy)
  rw [Set.uIcc_of_le hab] at hm
  refine ⟨t, ⟨NNReal.coe_le_coe.mpr hm.1, NNReal.coe_le_coe.mpr hm.2⟩, ?_⟩
  rw [taylorWithinEval_succ f 0, taylor_within_zero_eval, iteratedDerivWithin_one,
    ((hf.differentiable (by norm_num)) _).derivWithin
      (uniqueDiffOn_uIcc he _ Set.left_mem_uIcc), iteratedDeriv_succ, iteratedDeriv_one] at ht
  norm_num [Nat.factorial] at ht ⊢
  linarith

/-- Deterministic chain rule for a continuous path with weighted variation dt. -/
theorem HasWeightedVariation.ito {T : ℝ≥0} {x : ℝ≥0 → ℝ} (hw : HasWeightedVariation T x)
    (hx : Continuous x) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (dyadicLeftSum T (deriv f ∘ x) x) atTop
      (𝓝 (f (x T) - f (x 0) - (∫ s in (0 : ℝ)..(T : ℝ), deriv (deriv f) (x s.toNNReal)) / 2)) := by
  choose u hu he using fun k i => taylor_tag hf hx (dyadicTime_mono T k (Nat.le_succ i))
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hc := (hd.continuous_deriv le_rfl).comp (hx.comp continuous_real_toNNReal)
  have h := hw (fun p => deriv (deriv f) (x p.1.toNNReal)) (hc.comp continuous_fst) u u hu hu
  refine ((h.div_const 2).const_sub (f (x T) - f (x 0))).congr'
    (Eventually.of_forall fun k => ?_)
  have ht := Finset.sum_range_sub (fun i => f (x (dyadicTime T k i))) (2 ^ k)
  simp only [dyadicTime_end, dyadicTime_zero, he, Finset.sum_add_distrib,
    ← Finset.sum_div] at ht
  exact sub_eq_of_eq_add ht.symm

/-- For each horizon, almost surely the Itô formula holds for all C² functions. -/
theorem brownian_ito (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
      Tendsto (dyadicLeftSum T (fun s => deriv f (B s ω)) (fun s => B s ω)) atTop
        (𝓝 (f (B T ω) - f 0 -
          (∫ s in (0 : ℝ)..(T : ℝ), deriv (deriv f) (B s.toNNReal ω)) / 2)) := by
  filter_upwards [dyadic_weighted_variation hB.toIsPreBrownianReal T, hB.cont,
    hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hw hx h₀
  intro f hf
  simpa only [h₀, Function.comp_def] using hw.ito hx hf

/-- Polynomial Itô formula with both derivatives computed algebraically. -/
theorem brownian_ito_polynomial (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ p : Polynomial ℝ,
      Tendsto (dyadicLeftSum T (fun s => p.derivative.eval (B s ω)) (fun s => B s ω)) atTop
        (𝓝 (p.eval (B T ω) - p.eval 0 -
          (∫ s in (0 : ℝ)..(T : ℝ), p.derivative.derivative.eval (B s.toNNReal ω)) / 2)) := by
  filter_upwards [brownian_ito hB T] with ω h
  intro p
  have hc : ContDiff ℝ 2 (fun z => p.eval z) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
    | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop
  have he (q : Polynomial ℝ) : deriv (fun z => q.eval z) = fun z => q.derivative.eval z :=
    funext fun _ => q.deriv
  simpa only [he] using h _ hc

/-- Existence of the individual left integral of f(x) against g(x).
Use a primitive of f g' for the first order term and weight the Taylor
remainder for g by the left value of f. -/
theorem HasWeightedVariation.leftSum {T : ℝ≥0} {x : ℝ≥0 → ℝ} (hw : HasWeightedVariation T x)
    (hx : Continuous x) {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g) :
    ∃ I : ℝ, Tendsto (dyadicLeftSum T (f ∘ x) (g ∘ x)) atTop (𝓝 I) := by
  let p := fun z => f z * deriv g z
  let A := fun z => ∫ y in (0 : ℝ)..z, p y
  have hg' : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hp : ContDiff ℝ 1 p := hf.mul hg'
  have hA (z : ℝ) : HasDerivAt A (p z) z :=
    intervalIntegral.integral_hasDerivAt_right (hp.continuous.intervalIntegrable _ _)
      (hp.continuous.stronglyMeasurableAtFilter _ _) hp.continuous.continuousAt
  have hd : deriv A = p := funext fun z => (hA z).deriv
  have hC : ContDiff ℝ (1 + 1) A := contDiff_succ_iff_deriv.mpr
    ⟨fun z => (hA z).differentiableAt, by simp, hd.symm ▸ hp⟩
  have h₁ := hw.ito hx hC
  rw [hd] at h₁
  choose v hv he using fun k i => taylor_tag hg hx (dyadicTime_mono T k (Nat.le_succ i))
  have hc := hx.comp continuous_real_toNNReal
  have h₂ := hw (fun r => f (x r.1.toNNReal) * deriv (deriv g) (x r.2.toNNReal))
    ((hf.continuous.comp (hc.comp continuous_fst)).mul
      ((hg'.continuous_deriv le_rfl).comp (hc.comp continuous_snd)))
    (fun k i => dyadicTime T k i) v
    (fun k i => ⟨le_rfl, NNReal.coe_le_coe.mpr (dyadicTime_mono T k (Nat.le_succ i))⟩) hv
  refine ⟨_, (h₁.add (h₂.div_const 2)).congr' (Eventually.of_forall fun k => ?_)⟩
  unfold dyadicLeftSum
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, p, he, Real.toNNReal_coe]
  ring

end GimleLean.Probability
