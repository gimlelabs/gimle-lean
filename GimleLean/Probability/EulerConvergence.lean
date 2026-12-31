/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.GridTransfer
public import GimleLean.Probability.MaximalEulerError

/-! # Convergence in probability on uniform grids and continuous crossings -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GimleLean.Probability

variable {Ω Λ D : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace D]
  {P : Measure Ω} {μ : Measure Λ} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}
  {K : ℝ} {f g : ℝ → ℝ}

/-- Convergence of the maximum grid error in probability for scalar equations
with a common equilibrium at zero. At each sufficiently fine resolution we
assume a coupling to independent observations giving the correct joint law
of each solution endpoint and its Brownian increment. No independence across
resolutions is required. Only the first n observations of the pair are compared. -/
theorem drift_diffusion_euler_convergence (hB : IsPreBrownianReal B P)
    (hK : 0 ≤ K) (hf : ∀ x y, |f x - f y| ≤ K * |x - y|)
    (hg : ∀ x y, |g x - g y| ≤ K * |x - y|)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    {X : ℝ → ℝ≥0 → Ω → ℝ} (hs : ∀ x, IsDriftDiffusionSolution hB f g x (X x))
    {Y : ℝ≥0 → Λ → ℝ} {A : ℕ → Λ → ℕ → ℝ} {x₀ : ℝ} {T : ℝ≥0}
    (hgrid : ∀ᶠ n : ℕ in atTop, let h := T / (n : ℝ≥0)
      ∃ (Q : Measure D) (ref : ℝ → D → ℝ) (shock : D → ℝ) (ξ : ℕ → Λ → D) (Z : ℕ → Λ → ℝ × ℝ),
        IsProbabilityMeasure Q ∧ Measurable (fun p : ℝ × D => ref p.1 p.2) ∧ Measurable shock ∧
        (∀ x, IdentDistrib (fun ω => (X x h ω, B h ω - B 0 ω))
          (fun z => (ref x z, shock z)) P Q) ∧
        iIndepFun ξ μ ∧ (∀ i, Measurable (ξ i)) ∧ (∀ i, HasLaw (ξ i) Q μ) ∧
        (∀ᵐ ω ∂μ, Z 0 ω = (x₀, x₀) ∧ ∀ k, Z (k + 1) ω =
          (ref (Z k ω).1 (ξ k ω), (Z k ω).2 + f (Z k ω).2 * (h : ℝ) +
            g (Z k ω).2 * shock (ξ k ω))) ∧
        (∀ᵐ ω ∂μ, ∀ k ≤ n, Z k ω = (Y (k • h) ω, A n ω k)))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => μ {ω | ∃ k ≤ n, δ ≤ |Y (k • (T / n)) ω - A n ω k|})
      atTop (𝓝 0) := by
  let C := Real.exp ((2 * K + 19 * K ^ 2 + 2) * T) *
    (416 * K ^ 4 * (T : ℝ) * x₀ ^ 2) / δ ^ 2
  have hc : Tendsto (fun n : ℕ => ENNReal.ofReal (C / n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)
  have ht := tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)
  have hslope : Tendsto (fun n : ℕ => 32 * K ^ 2 * ((T : ℝ) / n)) atTop (𝓝 0) := by
    simpa using ht.const_mul (32 * K ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hgrid, ht.eventually_lt_const zero_lt_one, hslope.eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with n hn hh hsmall hn₀
  obtain ⟨Q, ref, shock, ξ, Z, hQ, hm, hd, hlaw, hi, hξ, hl, hz, he⟩ := hn
  have hb := drift_diffusion_euler_maximal hB hK hf hg hf₀ hg₀ hs (T / n)
    (by exact_mod_cast hh.le) (by simpa using hsmall.le) hm hd hlaw hi hξ hl hz hδ n
  refine le_trans (measure_mono_ae ?_) (hb.trans_eq ?_)
  · filter_upwards [he] with ω hw
    rintro ⟨k, hk, hhit⟩
    exact ⟨k, hk, by rw [hw k hk]; exact hhit⟩
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ hn']
    unfold C
    congr 1
    ring

/-- A numerical crossing bound on arbitrarily fine grids passes to a continuous
process when the maximum grid error converges to zero in probability. -/
theorem continuous_safety_of_maximal_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b : ℝ} {q : ℝ → ℝ}
    (hb : 0 < b) (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hq : ContinuousAt q b)
    (hq₀ : ∀ r : ℝ, 0 < r → r < b → 0 ≤ q r) (A : ℕ → Ω → ℕ → ℝ)
    (hcert : ∀ r : ℝ, 0 < r → r < b → ∃ᶠ n : ℕ in atTop,
      P {ω | ∃ k ≤ n, r ≤ |A n ω k|} ≤ ENNReal.ofReal (q r))
    (herror : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => P {ω | ∃ k ≤ n, δ ≤ |Y (k • (T / n)) ω - A n ω k|}) atTop (𝓝 0)) :
    P {ω | ∃ t ≤ T, b ≤ |Y t ω|} ≤ ENNReal.ofReal (q b) := by
  refine grid_transfer_of_approximation (Y := fun t ω => |Y t ω|) (T := T) hb
    (hc.mono fun _ h => h.abs) hq (fun n ω k => |A n ω k|)
    (fun r n => {ω | ∃ k ≤ n, (b - r) / 2 ≤ |Y (k • (T / n)) ω - A n ω k|}) ?_ ?_
  · intro r _ _
    apply ae_of_all
    intro ω
    apply Eventually.of_forall
    intro n hout _ k hk
    have hlt : |Y (k • (T / n)) ω - A n ω k| < (b - r) / 2 :=
      lt_of_not_ge fun h => hout ⟨k, hk, h⟩
    exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hlt.le)
  · intro r hr hrb ε hε
    have ht := herror _ (half_pos (sub_pos.mpr hrb))
    rw [ENNReal.ofReal_add (hq₀ r hr hrb) hε.le]
    exact ((hcert r hr hrb).and_eventually
      (ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))).mono
        fun _ h => add_le_add h.1 h.2.le

end GimleLean.Probability
