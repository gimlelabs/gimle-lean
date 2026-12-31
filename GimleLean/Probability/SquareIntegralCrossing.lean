/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianSquare
public import GimleLean.Probability.GridTransfer
import Mathlib.Probability.Martingale.OptionalStopping

/-! # Continuous crossings of the compensated Brownian square

The squared compensated process is a submartingale on any deterministic
grid. Its terminal expectation is exactly twice the squared horizon.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace GimleLean.Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {s u : ℝ≥0} {b : ℝ}

private noncomputable def centeredSquare (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :=
  B s ω ^ 2 - (s : ℝ)

private theorem centered_stats (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    MemLp (centeredSquare B t) 2 P ∧
    (∫ ω, centeredSquare B t ω ^ 2 ∂P) = 2 * (t : ℝ) ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hi, he, hv⟩ := brownian_increment_square_stats hB (zero_le (a := t))
  rw [variance_eq_integral hi.aestronglyMeasurable.aemeasurable, he] at hv
  simp only [NNReal.coe_zero, sub_zero] at hv
  have ha : (fun ω => (B t ω - B 0 ω) ^ 2 - (t : ℝ)) =ᵐ[P] centeredSquare B t := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hw
    simp [hw, centeredSquare]
  refine ⟨(hi.sub (memLp_const (t : ℝ))).ae_eq ha, ?_⟩
  exact (integral_congr_ae (ha.symm.mono fun _ hw => congrArg (fun z : ℝ => z ^ 2) hw)).trans hv

/-- Orthogonality to every square-integrable weight known at time s. -/
private theorem centered_orthogonal (hB : IsPreBrownianReal B P) (hs : s ≤ u)
    {W : Ω → ℝ} (hm : Measurable[brownianPast B s] W) (hi : MemLp W 2 P) :
    (∫ ω, W ω * (centeredSquare B u ω - centeredSquare B s ω) ∂P) = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let d := B u - B s
  have hd : MemLp d 2 P := hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  have hw := hi.integrable one_le_two
  have hwB : Integrable (W * B s) P :=
    hi.integrable_mul (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hp := hm.mul (brownianPast_eval B le_rfl)
  have hc := weighted_increment_mean hB hs hp hwB
  have hci : Integrable (fun ω => (W * B s) ω * d ω) P :=
    (indepFun_brownian_increment hB hs hp).integrable_mul hwB (hd.integrable one_le_two)
  have hind : IndepFun W (fun ω => d ω ^ 2) P :=
    (indepFun_brownian_increment hB hs hm).comp measurable_id
      (show Measurable (fun z : ℝ => z ^ 2) by fun_prop)
  have hi₂ : Integrable (fun ω => W ω * d ω ^ 2) P := hind.integrable_mul hw hd.integrable_sq
  have he := hind.integral_fun_mul_eq_mul_integral hw.aestronglyMeasurable
    hd.integrable_sq.aestronglyMeasurable
  have hs₂ : (∫ ω, d ω ^ 2 ∂P) = (u : ℝ) - s :=
    (brownian_increment_square_stats hB hs).2.1
  have hsplit (ω : Ω) : W ω * (centeredSquare B u ω - centeredSquare B s ω) =
      2 * ((W * B s) ω * d ω) + W ω * d ω ^ 2 - W ω * ((u : ℝ) - s) := by
    simp only [centeredSquare, d, Pi.sub_apply, Pi.mul_apply]
    ring
  simp_rw [hsplit]
  rw [integral_sub (f := fun ω => 2 * ((W * B s) ω * d ω) + W ω * d ω ^ 2)
      ((hci.const_mul 2).add hi₂) (hw.mul_const ((u : ℝ) - s)),
    integral_add (hci.const_mul 2) hi₂, integral_const_mul, integral_mul_const, he, hs₂]
  change 2 * (∫ ω, (W * B s) ω * (B u - B s) ω ∂P) + _ - _ = _
  rw [hc]
  ring

private theorem centered_sq_mono (hB : IsPreBrownianReal B P) (hs : s ≤ u)
    {A : Set Ω} (ha : MeasurableSet[brownianPast B s] A) (ha' : MeasurableSet A) :
    (∫ ω in A, centeredSquare B s ω ^ 2 ∂P) ≤ ∫ ω in A, centeredSquare B u ω ^ 2 ∂P := by
  let W := A.indicator (centeredSquare B s)
  have hi := (centered_stats hB s).1
  have hj := (centered_stats hB u).1
  have hw : MemLp W 2 P := hi.indicator ha'.nullMeasurableSet
  have hm : Measurable[brownianPast B s] W :=
    (((brownianPast_eval B le_rfl).pow_const 2).sub measurable_const).indicator ha
  have hz := centered_orthogonal hB hs hm hw
  have hwi : Integrable (fun ω => W ω * (centeredSquare B u ω - centeredSquare B s ω)) P :=
    hw.integrable_mul (hj.sub hi)
  have h₁ := hi.integrable_sq.indicator ha'
  have h₂ := hj.integrable_sq.indicator ha'
  rw [← integral_indicator ha', ← integral_indicator ha']
  have hb := integral_mono (h₁.add (hwi.const_mul 2)) h₂ (fun ω => by
    by_cases h : ω ∈ A
    · simp only [W, Pi.add_apply, Set.indicator_of_mem h]
      linarith [sq_nonneg (centeredSquare B u ω - centeredSquare B s ω)]
    · simp [W, h])
  simp only [Pi.add_apply] at hb
  rw [integral_add h₁ (hwi.const_mul 2), integral_const_mul, hz, mul_zero, add_zero] at hb
  exact hb

private theorem centered_grid (hB : IsPreBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) {t : ℕ → ℝ≥0} (ht : Monotone t)
    (hb : 0 < b) (n : ℕ) :
    P {ω | ∃ k ≤ n, b ≤ |centeredSquare B (t k) ω|} ≤
      ENNReal.ofReal (2 * (t n : ℝ) ^ 2 / b ^ 2) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let F : Filtration ℕ mΩ := ⟨fun i => brownianPast B (t i), (brownianPast_mono B).comp ht,
    fun i => (show Measurable (fun ω (v : Set.Iic (t i)) => B v ω) from
      Measurable.of_eval fun v => hm v).comap_le⟩
  let M := fun i ω => centeredSquare B (t i) ω ^ 2
  have hsub : Submartingale M F P := by
    refine submartingale_of_setIntegral_le ?_ (fun i => (centered_stats hB (t i)).1.integrable_sq)
      (fun i j hij A ha => centered_sq_mono hB (ht hij) ha (F.le i A ha))
    intro i
    exact ((((brownianPast_eval B le_rfl).pow_const 2).sub
      measurable_const).pow_const 2).stronglyMeasurable
  let ε : ℝ≥0 := ⟨b ^ 2, sq_nonneg _⟩
  have he := maximal_ineq hsub (fun _ _ => sq_nonneg _) (ε := ε) n
  have hpos := sq_pos_of_pos hb
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm,
    show ENNReal.ofReal (b ^ 2) = ε by
      change ENNReal.ofReal (ε : ℝ) = _
      rw [ENNReal.ofReal_coe_nnreal]]
  refine le_trans (mul_le_mul_right (measure_mono ?_) _) (he.trans ?_)
  · rintro ω ⟨k, hk, hhit⟩
    have hh := pow_le_pow_left₀ hb.le hhit 2
    rw [sq_abs] at hh
    exact Finset.le_sup'_of_le (fun i => M i ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hh
  · apply ENNReal.ofReal_le_ofReal
    exact (setIntegral_le_integral (centered_stats hB (t n)).1.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)).trans_eq (centered_stats hB (t n)).2

/-- A continuous-time bound for a two-sided crossing, including a touch. -/
theorem compensated_square_crossing (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (T : ℝ≥0) (hb : 0 < b) :
    P {ω | ∃ t ≤ T, b ≤ |B t ω ^ 2 - (t : ℝ)|} ≤
      ENNReal.ofReal (2 * (T : ℝ) ^ 2 / b ^ 2) := by
  refine grid_transfer (T := T) (Y := fun t ω => |B t ω ^ 2 - (t : ℝ)|)
    (q := fun r => 2 * (T : ℝ) ^ 2 / r ^ 2) hb
    (hB.cont.mono fun _ hw => ((hw.pow 2).sub NNReal.continuous_coe).abs)
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hb.ne')) ?_
  intro r hr _ n hn
  have ht : Monotone fun k : ℕ => k • (T / (n : ℝ≥0)) :=
    fun _ _ h => nsmul_le_nsmul_left zero_le h
  have he := centered_grid hB.toIsPreBrownianReal hm ht hr n
  have hn' : (n : ℝ≥0) ≠ 0 := by positivity
  rw [show n • (T / (n : ℝ≥0)) = T by rw [nsmul_eq_mul, mul_div_cancel₀ _ hn']] at he
  exact he

/-- For any continuous version of the Brownian integral, twice its value
has the compensated square bound simultaneously over the whole interval. -/
theorem square_integral_crossing (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) {Y : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hv : ∀ t, Y t =ᵐ[P] ⇑(itoIntegral hB.toIsPreBrownianReal
      (brownianIntegrand hB.toIsPreBrownianReal t)))
    (T : ℝ≥0) (hb : 0 < b) :
    let hit := {ω | ∃ t ≤ T, b ≤ |2 * Y t ω|}
    NullMeasurableSet hit P ∧ P hit ≤ ENNReal.ofReal (2 * (T : ℝ) ^ 2 / b ^ 2) := by
  intro hit
  have he : hit =ᵐ[P] {ω | ∃ t ≤ T, b ≤ |B t ω ^ 2 - (t : ℝ)|} := by
    filter_upwards [brownian_square_ito_all hB hc hv] with ω hw
    have hu (t : ℝ≥0) : 2 * Y t ω = B t ω ^ 2 - (t : ℝ) := by rw [hw]; ring
    simp only [hit, Set.mem_ofPred_eq, hu]
  have hn : NullMeasurableSet {ω | ∃ t ≤ T, b ≤ |B t ω ^ 2 - (t : ℝ)|} P :=
    nullMeasurableSet_hit (Y := fun t ω => |B t ω ^ 2 - (t : ℝ)|)
      (hB.cont.mono fun _ hw => ((hw.pow 2).sub NNReal.continuous_coe).abs)
      (fun t => (show Measurable (fun ω => |B t ω ^ 2 - (t : ℝ)|) by
        simp only [← Real.norm_eq_abs]
        exact (((hm t).pow_const 2).sub measurable_const).norm).aemeasurable)
  exact ⟨hn.congr he.symm, (measure_congr he).trans_le (compensated_square_crossing hB hm T hb)⟩

/-- A crossing bound stated directly at level b of the integral itself. -/
theorem brownian_integral_crossing (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) {Y : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hv : ∀ t, Y t =ᵐ[P] ⇑(itoIntegral hB.toIsPreBrownianReal
      (brownianIntegrand hB.toIsPreBrownianReal t)))
    (T : ℝ≥0) (hb : 0 < b) :
    let hit := {ω | ∃ t ≤ T, b ≤ |Y t ω|}
    NullMeasurableSet hit P ∧ P hit ≤ ENNReal.ofReal ((T : ℝ) ^ 2 / (2 * b ^ 2)) := by
  intro hit
  have he := square_integral_crossing hB hm hc hv T (mul_pos (by norm_num : (0 : ℝ) < 2) hb)
  have heq : hit = {ω | ∃ t ≤ T, 2 * b ≤ |2 * Y t ω|} := by
    ext ω
    simp only [hit, Set.mem_ofPred_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  rw [heq]
  refine ⟨he.1, he.2.trans_eq (congrArg ENNReal.ofReal ?_)⟩
  field_simp

end GimleLean.Probability
