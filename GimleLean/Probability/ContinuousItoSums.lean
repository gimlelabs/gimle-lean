/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.ItoConvergence
public import GimleLean.Probability.ItoDyadicStep

/-!
# Continuous adapted integrands

For a fixed horizon, use the left sums on dyadic subdivisions. For bounded
weights they converge in L². With only finite energy, clip first and then
refine. On each continuous path clipping eventually has no effect.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {H : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)

/-- Extend a process by zero outside the integration interval. -/
noncomputable def onHorizon (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) : ℝ → Ω → ℝ :=
  (Set.Ioc (0 : ℝ) T).indicator (fun u => H u.toNNReal)

variable (hp : ∀ t, Measurable[brownianPast B t] (H t))
  (hm : ∀ t, Measurable (H t)) (hc : ∀ᵐ ω ∂P, Continuous fun t => H t ω)

include hB hp hm hc in
/-- Bounded adapted weights with continuous paths almost surely have
convergent dyadic step approximations in the integrand norm. -/
theorem bounded_ito_approximation {M : ℝ} (hb : ∀ t ω, |H t ω| ≤ M) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T H s) ∧
      ∃ S : ℕ → itoSpace B P, Tendsto S atTop (𝓝 X) ∧ ∀ k,
        ⇑(itoIntegral hB (S k)) =ᵐ[P]
          itoSum B (dyadicTime T k) (fun i => H (dyadicTime T k i)) (2 ^ k) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hi (t : ℝ≥0) : MemLp (H t) 2 P := MemLp.of_bound
    (hm t).aestronglyMeasurable M (ae_of_all _ fun ω => by simpa using hb t ω)
  let S := itoDyadicStep T hp hi
  let c := (Set.Ioc (0 : ℝ) T).indicator (fun _ => M ^ 2)
  have hc' : Integrable c volume := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hg : Integrable (fun s => ∫ _ : Ω, c s ∂P) volume := by simpa using hc'
  have ha : ∀ᵐ s : ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun k => (S k).val s ω) atTop (𝓝 (onHorizon T H s ω)) ∧
      ∀ k, ‖(S k).val s ω‖ ^ 2 ≤ c s := by
    filter_upwards [ae_all_iff.mpr (itoDyadicStep_sample T hp hi)] with s hs
    choose u hu hv using hs
    have ht : Tendsto u atTop (𝓝 s.toNNReal) := by
      rw [← NNReal.tendsto_coe, tendsto_iff_dist_tendsto_zero]
      have hw := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (T : ℝ)
      refine squeeze_zero (fun k => dist_nonneg) hu ?_
      simpa only [mul_zero, div_pow, one_pow, ← mul_div_assoc, mul_one] using hw
    filter_upwards [hc, ae_all_iff.mpr hv] with ω hw he
    by_cases h : s ∈ Set.Ioc (0 : ℝ) (T : ℝ)
    · simp only [S, he, onHorizon, c, Set.indicator_of_mem h, Real.norm_eq_abs]
      exact ⟨(hw.tendsto _).comp ht, fun k => pow_le_pow_left₀ (abs_nonneg _) (hb _ _) 2⟩
    · simp [S, he, onHorizon, c, Set.indicator_of_notMem h]
  obtain ⟨X, hx, hs⟩ := itoSpace_dominated_limit (X := S) (G := fun s _ => c s)
    (ae_of_all _ fun _ => integrable_const _) hg ha
  exact ⟨X, hx, S, hs, itoDyadicStep_integral T hp hi hB⟩

private def clip (n : ℕ) (x : ℝ) : ℝ := min (max x (-(n : ℝ))) n

private theorem clip_cont (n : ℕ) : Continuous (clip n) :=
  (continuous_id.max continuous_const).min continuous_const

private theorem clip_bound (n : ℕ) (x : ℝ) : |clip n x| ≤ (n : ℝ) :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (neg_le_self (Nat.cast_nonneg _)), min_le_right _ _⟩

private theorem clip_eq (n : ℕ) {x : ℝ} (hx : |x| ≤ (n : ℝ)) : clip n x = x := by
  unfold clip
  rw [max_eq_left (abs_le.mp hx).1, min_eq_left (abs_le.mp hx).2]

private theorem clip_le (n : ℕ) (x : ℝ) : |clip n x| ≤ |x| := by
  rcases le_total |x| (n : ℝ) with h | h
  · rw [clip_eq n h]
  · exact (clip_bound n x).trans h

variable (hE : Integrable (fun p : ℝ × Ω => (onHorizon T H p.1 p.2) ^ 2)
  (volume.prod P))

include hB hp hm hc hE in
private theorem clipped_limits :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T H s) ∧
      ∃ (Y : ℕ → itoSpace B P) (S : ℕ → ℕ → itoSpace B P),
        Tendsto Y atTop (𝓝 X) ∧ (∀ n, Tendsto (S n) atTop (𝓝 (Y n))) ∧
        ∀ n k, ⇑(itoIntegral hB (S n k)) =ᵐ[P] itoSum B (dyadicTime T k)
          (fun i => clip n ∘ H (dyadicTime T k i)) (2 ^ k) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let W := fun (n : ℕ) t => clip n ∘ H t
  have hw (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t => W n t ω :=
    hc.mono fun _ h => (clip_cont n).comp h
  choose Y hy S hs he using fun n => bounded_ito_approximation hB T (H := W n)
    (fun t => (clip_cont n).measurable.comp (hp t))
    (fun t => (clip_cont n).measurable.comp (hm t)) (hw n) (fun _ _ => clip_bound n _)
  let F := onHorizon T H
  have ha : ∀ᵐ s : ℝ, ∀ᵐ ω ∂P, Tendsto (fun n => (Y n).val s ω) atTop (𝓝 (F s ω)) ∧
      ∀ n, ‖(Y n).val s ω‖ ^ 2 ≤ (F s ω) ^ 2 := by
    filter_upwards [ae_all_iff.mpr hy] with s h
    filter_upwards [ae_all_iff.mpr h] with ω hh
    have hv (n : ℕ) : (Y n).val s ω = clip n (F s ω) := by
      rw [hh]
      by_cases hmem : s ∈ Set.Ioc (0 : ℝ) T
      · simp only [F, onHorizon, Set.indicator_of_mem hmem, W, Function.comp_apply]
      · simp [F, onHorizon, Set.indicator_of_notMem hmem, clip_eq]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop |F s ω|)] with n hn
      rw [hv, clip_eq n hn]
    · intro n
      rw [hv, Real.norm_eq_abs, ← sq_abs (F s ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clip_le _ _) 2
  obtain ⟨X, hx, ht⟩ := itoSpace_dominated_limit (X := Y) (G := fun s ω => (F s ω) ^ 2)
    hE.prod_right_ae hE.integral_prod_left ha
  exact ⟨X, hx, Y, S, ht, hs, he⟩

private theorem diagonal_grid {E : Type*} [MetricSpace E] {x : E}
    {Y : ℕ → E} {S : ℕ → ℕ → E} (hy : Tendsto Y atTop (𝓝 x))
    (hs : ∀ n, Tendsto (S n) atTop (𝓝 (Y n))) {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ m : ℕ → ℕ, (∀ n, n ≤ m n) ∧ Tendsto (fun n => S n (r (m n))) atTop (𝓝 x) := by
  have he (n : ℕ) : ∃ k ≥ n, dist (Y n) (S n (r k)) < 1 / ((n : ℝ) + 1) := by
    have h := Metric.tendsto_nhds.mp ((hs n).comp hr.tendsto_atTop)
      (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨k, hk, hd⟩ := ((eventually_ge_atTop n).and h).exists
    exact ⟨k, hk, (dist_comm _ _).trans_lt hd⟩
  choose m hm hd using he
  refine ⟨m, hm, tendsto_of_tendsto_of_dist hy ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

omit [MeasurableSpace Ω] in
/-- On a bounded path the clipped weights give exactly the same sum once
the clipping threshold exceeds the bound, uniformly in the level. -/
private theorem clip_sum {ω : Ω} {n : ℕ} (k : ℕ)
    (hb : ∀ t ≤ T, |H t ω| ≤ (n : ℝ)) :
    itoSum B (dyadicTime T k) (fun i => clip n ∘ H (dyadicTime T k i)) (2 ^ k) ω =
    itoSum B (dyadicTime T k) (fun i => H (dyadicTime T k i)) (2 ^ k) ω := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (dyadicTime_mono T k (Finset.mem_range.mp hi).le).trans_eq (dyadicTime_end T k)
  simp only [Function.comp_apply, clip_eq n (hb _ h)]

include hB hp hm hc hE in
/-- A continuous adapted process of finite energy defines an integrand.
Its unmodified dyadic left sums converge in probability over all levels.
Individual samples need not be square integrable. -/
theorem continuous_ito_approximable :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T H s) ∧
      TendstoInMeasure P (fun k => itoSum B (dyadicTime T k)
        (fun i => H (dyadicTime T k i)) (2 ^ k)) atTop ⇑(itoIntegral hB X) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨X, hx, Y, S, hy, hs, he⟩ := clipped_limits hB T hp hm hc hE
  refine ⟨X, hx, (exists_seq_tendstoInMeasure_atTop_iff ?_).mpr ?_⟩
  · intro k
    unfold itoSum
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (hm _).aestronglyMeasurable.mul
      ((hB.hasLaw_eval _).aemeasurable.sub (hB.hasLaw_eval _).aemeasurable).aestronglyMeasurable
  intro r hr
  obtain ⟨m, hm', ht⟩ := diagonal_grid hy hs hr
  obtain ⟨q, hq, hmq⟩ := strictMono_subseq_of_id_le hm'
  obtain ⟨v, hv, ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_itoIntegral hB (ht.comp hq.tendsto_atTop))).exists_seq_tendsto_ae
  refine ⟨(m ∘ q) ∘ v, hmq.comp hv, ?_⟩
  have hgrid := ae_all_iff.mpr fun n => he n (r (m n))
  filter_upwards [ha, hc, hgrid] with ω hw hω hsum
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hω.continuousOn
  have hqv : Tendsto (fun i => (q (v i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hq.tendsto_atTop.comp hv.tendsto_atTop)
  refine hw.congr' ?_
  filter_upwards [hqv.eventually (eventually_ge_atTop C)] with i hi
  refine (hsum (q (v i))).trans (clip_sum T _ ?_)
  intro t ht
  rw [← Real.norm_eq_abs]
  exact (hC t ⟨zero_le, ht⟩).trans hi

/-- Two integrands with the same representative almost everywhere coincide. -/
theorem itoSpace_ext {X Y : itoSpace B P}
    (h : ∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] ⇑(Y.val s)) : X = Y :=
  Subtype.ext (Lp.ext (h.mono fun _ he => Lp.ext he))

include hB hp hm hc hE in
/-- Select a deterministic subsequence with almost sure convergence to
the integral of any representative of the given process. -/
theorem exists_tendsto_ito_sums {X : itoSpace B P}
    (hX : ∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T H s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => itoSum B (dyadicTime T (r n))
        (fun i => H (dyadicTime T (r n) i)) (2 ^ r n) ω) atTop (𝓝 (itoIntegral hB X ω)) := by
  obtain ⟨Y, hY, ht⟩ := continuous_ito_approximable hB T hp hm hc hE
  have he : Y = X := itoSpace_ext (by
    filter_upwards [hX, hY] with _ hx hy
    exact hy.trans hx.symm)
  subst Y
  exact ht.exists_seq_tendsto_ae

end GimleLean.Probability
