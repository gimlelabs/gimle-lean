/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # A maximal estimate for a recurrence driven by independent observations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace GimleLean.Probability

variable {Ω S D : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace D]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure D} [IsProbabilityMeasure Q]
    {ξ : ℕ → Ω → D} {F : S → D → S} {x : S} {V : S → ℝ} {ρ b : ℝ}

private def iterateSample (F : S → D → S) (x : S) (ξ : ℕ → Ω → D) : ℕ → Ω → S
  | 0 => fun _ => x
  | n + 1 => fun ω => F (iterateSample F x ξ n ω) (ξ n ω)

omit [MeasurableSpace Ω] in
private theorem measurable_past (hF : Measurable fun p : S × D => F p.1 p.2)
    (x : S) (ξ : ℕ → Ω → D) (n : ℕ) :
    ∃ r : (↥(Finset.range n) → D) → S, Measurable r ∧
      ∀ ω, iterateSample F x ξ n ω = r (fun i => ξ i.val ω) := by
  induction n with
  | zero => exact ⟨fun _ => x, measurable_const, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨r, hr, he⟩ := ih
    let j : ↥(Finset.range n) → ↥(Finset.range (n+1)) :=
      fun i => ⟨i.val, Finset.range_mono (Nat.le_succ n) i.property⟩
    let k : ↥(Finset.range (n+1)) := ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
    refine ⟨fun z => F (r (fun i => z (j i))) (z k), hF.comp
      ((hr.comp (Measurable.of_eval fun i => measurable_pi_apply (j i))).prodMk
        (measurable_pi_apply k)), ?_⟩
    intro ω
    simp only [iterateSample, he]
    rfl

private theorem expected_iterate (hi : iIndepFun ξ P) (hm : ∀ i, Measurable (ξ i))
    (hl : ∀ i, HasLaw (ξ i) Q P) (hF : Measurable fun p : S × D => F p.1 p.2)
    (hV : Measurable V) (hρ : 0 ≤ ρ)
    (hd : ∀ y, (∫⁻ d, ENNReal.ofReal (V (F y d)) ∂Q) ≤ ENNReal.ofReal (ρ * V y))
    (x : S) (n : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (V (iterateSample F x ξ n ω)) ∂P) ≤
      ENNReal.ofReal (ρ ^ n * V x) := by
  induction n with
  | zero => simp [iterateSample]
  | succ n ih =>
    let Y := iterateSample F x ξ n
    obtain ⟨r, hr, he⟩ := measurable_past hF x ξ n
    have hy : Measurable Y :=
      (show Y = _ from funext he).symm ▸
        (hr.comp (Measurable.of_eval fun i : ↥(Finset.range n) => hm i.val))
    have hj : IndepFun Y (ξ n) P := by
      have ha := hi.indepFun_finset (Finset.range n) {n}
        (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hm
      rw [show Y = _ from funext he]
      exact ha.comp hr (measurable_pi_apply (⟨n, by simp⟩ : ↥({n} : Finset ℕ)))
    have hdistr := hj.map_prod_eq_prod_map_map hy.aemeasurable (hm n).aemeasurable
    rw [(hl n).map_eq] at hdistr
    let G := fun p : S × D => ENNReal.ofReal (V (F p.1 p.2))
    have hG : Measurable G := (hV.comp hF).ennreal_ofReal
    change (∫⁻ ω, G (Y ω, ξ n ω) ∂P) ≤ _
    rw [← lintegral_map hG (hy.prodMk (hm n)), hdistr, lintegral_prod _ hG.aemeasurable]
    refine le_trans (lintegral_mono hd) ?_
    rw [lintegral_map (f := fun a => ENNReal.ofReal (ρ * V a)) (measurable_const.mul hV |>.ennreal_ofReal) hy, pow_succ',
      mul_assoc, ENNReal.ofReal_mul hρ]
    simp_rw [ENNReal.ofReal_mul hρ]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right ih _

/-- Stop at the first crossing of a nonnegative function. A multiplicative
one-step bound below the threshold controls the probability of ever reaching
it through step n. The observations may be entire independent path segments. -/
theorem iid_maximal_bound {Z : ℕ → Ω → S} (hi : iIndepFun ξ P)
    (hm : ∀ i, Measurable (ξ i)) (hl : ∀ i, HasLaw (ξ i) Q P)
    (hF : Measurable fun p : S × D => F p.1 p.2)
    (hV : Measurable V) (hv : ∀ y, 0 ≤ V y) (hρ : 1 ≤ ρ)
    (hd : ∀ y, V y < b → Integrable (fun d => V (F y d)) Q ∧
      (∫ d, V (F y d) ∂Q) ≤ ρ * V y)
    (hz : ∀ᵐ ω ∂P, Z 0 ω = x ∧ ∀ k, Z (k + 1) ω = F (Z k ω) (ξ k ω))
    (hb : 0 < b) (n : ℕ) :
    P {ω | ∃ k ≤ n, b ≤ V (Z k ω)} ≤ ENNReal.ofReal (ρ ^ n * V x / b) := by
  let G := fun y d => if V y < b then F y d else y
  let W := iterateSample G x ξ
  have hg : Measurable fun p : S × D => G p.1 p.2 :=
    Measurable.ite (measurableSet_lt (hV.comp measurable_fst) measurable_const) hF measurable_fst
  have hstep (y : S) :
      (∫⁻ d, ENNReal.ofReal (V (G y d)) ∂Q) ≤ ENNReal.ofReal (ρ * V y) := by
    by_cases h : V y < b
    · simp only [G, ite_eq_left h]
      rw [← ofReal_integral_eq_lintegral_ofReal (hd y h).1 (ae_of_all _ fun _ => hv _)]
      exact ENNReal.ofReal_le_ofReal (hd y h).2
    · simp only [G, ite_eq_right h, lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (hv _) hρ)
  have hw : Measurable (W n) := by
    obtain ⟨r, hr, he⟩ := measurable_past hg x ξ n
    rw [show W n = _ from funext he]
    exact hr.comp (Measurable.of_eval fun i => hm i.val)
  rw [ENNReal.ofReal_div_of_pos hb]
  refine le_trans (measure_mono_ae ?_) ((meas_ge_le_lintegral_div
    (hV.comp hw).ennreal_ofReal.aemeasurable (ENNReal.ofReal_pos.mpr hb).ne'
      ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right
        (expected_iterate hi hm hl hg hV (zero_le_one.trans hρ) hstep x n) _))
  filter_upwards [hz] with ω hω
  have aux (m : ℕ) : V (W m ω) < b → W m ω = Z m ω ∧ ∀ i ≤ m, V (Z i ω) < b := by
    induction m with
    | zero =>
      simp [W, iterateSample, hω.1]
    | succ m ih =>
      have he : W (m + 1) ω = if V (W m ω) < b then F (W m ω) (ξ m ω) else W m ω := rfl
      intro h
      rw [he] at h
      split at h
      · rename_i hlt
        obtain ⟨heq, hprev⟩ := ih hlt
        have hnext : W (m + 1) ω = Z (m + 1) ω := by rw [he, ite_eq_left hlt, heq, hω.2]
        refine ⟨hnext, fun i hle => ?_⟩
        rcases Nat.eq_or_lt_of_le hle with rfl | hi'
        · rwa [hω.2, ← heq]
        exact hprev i (Nat.le_of_lt_succ hi')
      · contradiction
  rintro ⟨k, hk, hhit⟩
  exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun h => hhit.not_gt ((aux n h).2 k hk))

end GimleLean.Probability
