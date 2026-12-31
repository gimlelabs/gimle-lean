/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianIto
public import GimleLean.Probability.EulerItoSums
public import GimleLean.Probability.ExponentialPaths

/-! # Exponential diffusions driven by the prescribed Brownian motion -/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Exponential damping preserves finite energy on bounded intervals. -/
theorem damped_energy (hB : IsPreBrownianReal B P)
    (hBm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2) (t : ℝ≥0) :
    (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖dampedPath B u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
  have hm : Measurable fun p : ℝ≥0 × Ω => (1 : ℝ) * geometricPath 1 B p.1 p.2 := by
    unfold geometricPath geometricFactor
    fun_prop
  refine ne_top_of_le_ne_top (geometric_energy hB 1 hm t) ?_
  refine lintegral_mono fun ω => lintegral_mono fun u => pow_le_pow_left₀ zero_le ?_ 2
  rw [one_mul]
  change ‖Real.exp (-(u.toNNReal : ℝ)) * geometricPath 1 B u.toNNReal ω‖ₑ ≤ _
  rw [eNorm_mul]
  exact mul_le_of_le_one_left zero_le (by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.toNNReal.coe_nonneg)))

private theorem geometric_weighted_limit {T : ℝ≥0} {x z a : ℝ≥0 → ℝ}
    (hw : HasWeightedVariation T x) (hx : Continuous x) (hz : Continuous z) (ha : Continuous a)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => z s.toNNReal) (a t.toNNReal) t)
    (σ : ℝ) :
    Tendsto (dyadicLeftSum T (fun s => σ * (z s * geometricFactor σ s (x s))) x) atTop
      (𝓝 (z T * geometricFactor σ T (x T) - z 0 * geometricFactor σ 0 (x 0) -
        ∫ u in Set.Ioc (0 : ℝ) T, a u.toNNReal * geometricFactor σ u.toNNReal (x u.toNNReal))) := by
  let c := σ ^ 2 / 2
  let f := fun y : ℝ => Real.exp (σ * y)
  let g := fun t : ℝ≥0 => z t * Real.exp (-c * (t : ℝ))
  let d := fun t : ℝ≥0 => (a t - c * z t) * Real.exp (-c * (t : ℝ))
  have hg : Continuous g := by unfold g; fun_prop
  have hc : Continuous d := by unfold d; fun_prop
  have hgd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s : ℝ => g s.toNNReal) (d t.toNNReal) t := by
    have h := (hd t ht).mul (((hasDerivAt_id' t).const_mul (-c)).exp)
    have he : (fun s : ℝ => g s.toNNReal) =ᶠ[𝓝 t]
        fun s => z s.toNNReal * Real.exp (-c * s) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp only [g, Real.coe_toNNReal _ hs.le]
    apply HasDerivAt.congr_of_eventuallyEq _ he
    unfold d
    rw [Real.coe_toNNReal _ ht.le]
    convert h using 1
    ring
  have hf : ContDiff ℝ 2 f := by unfold f; fun_prop
  have hf' : deriv f = fun y => f y * σ := by
    funext y
    simpa [f] using (((hasDerivAt_id' y).const_mul σ).exp).deriv
  have hf'' : deriv (deriv f) = fun y => f y * σ * σ := by
    funext y
    rw [hf']
    simpa only [hf'] using (((hf.differentiable (by norm_num)) y).hasDerivAt.mul_const σ).deriv
  have he (t : ℝ≥0) : geometricFactor σ t (x t) = Real.exp (-c * (t : ℝ)) * f (x t) := by
    unfold geometricFactor f c
    rw [← Real.exp_add]
    congr 1
    ring
  have h₁ : (fun s => g s * deriv f (x s)) =
      (fun s => σ * (z s * geometricFactor σ s (x s))) := by
    funext s
    rw [hf', he]
    unfold g
    ring
  have h₂ (s : ℝ≥0) : d s * f (x s) + g s * deriv (deriv f) (x s) / 2 =
      a s * geometricFactor σ s (x s) := by
    rw [hf'', he]
    unfold d g c
    ring
  have h := hw.ito_time_mul hx hf hg hc hgd
  rw [h₁] at h
  simp_rw [h₂] at h
  simpa only [g, mul_assoc, ← he] using h

/-- Multiply an exponential Brownian path by a continuously differentiable
factor starting at one. Only the resulting noise coefficient needs to be
adapted and of finite energy. The time derivative can depend on the path. -/
theorem geometric_product_ito (hB : IsBrownianReal B P) (σ : ℝ) (T : ℝ≥0)
    {Y Z A : ℝ≥0 → Ω → ℝ}
    (hp : ∀ t, Measurable[brownianPast B t] (fun ω => σ * Y t ω))
    (hm : Measurable fun p : ℝ≥0 × Ω => σ * Y p.1 p.2)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖σ * Y u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞)
    (hz : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) ∧ Z 0 ω = 1)
    (ha : ∀ᵐ ω ∂P, Continuous fun t => A t ω)
    (hd : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => Z s.toNNReal ω) (A t.toNNReal ω) t)
    (hy : ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω * geometricPath σ B t ω) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P]
      onHorizon T (fun t ω => σ * Y t ω) s) ∧
      ∀ᵐ ω ∂P, Y T ω = 1 + (∫ u in Set.Ioc (0 : ℝ) T,
        A u.toNNReal ω * geometricPath σ B u.toNNReal ω) +
          itoIntegral hB.toIsPreBrownianReal X ω := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let H := fun t ω => σ * Y t ω
  have hm' (t : ℝ≥0) : Measurable (H t) := hm.comp (measurable_const.prodMk measurable_id)
  have hc : ∀ᵐ ω ∂P, Continuous fun t => H t ω := by
    filter_upwards [hz, hy, geometric_continuous hB σ] with ω hw he hg
    simp only [H, he]
    exact continuous_const.mul (hw.1.mul hg)
  obtain ⟨X, hx, ht⟩ := continuous_ito_approximable hB.toIsPreBrownianReal T hp hm' hc
    (integrable_onHorizon_sq hm hE)
  refine ⟨X, hx, ?_⟩
  obtain ⟨r, hr, hlim⟩ := ht.exists_seq_tendsto_ae
  filter_upwards [dyadic_weighted_variation hB.toIsPreBrownianReal T, hB.cont,
    hB.eval_zero_ae_eq_zero, hz, ha, hd, hy, hlim] with ω hw hb h₀ hZ hA hD hY hI
  have h := geometric_weighted_limit hw hb hZ.1 hA hD σ
  have hzero : geometricFactor σ 0 (B 0 ω) = 1 := by simp [geometricFactor, h₀]
  simp only [hZ.2, hzero, mul_one] at h
  simp only [itoSum, hY, geometricPath] at hI ⊢
  have he := tendsto_nhds_unique (h.comp hr.tendsto_atTop) hI
  linarith

variable (hB : IsBrownianReal B P)
  (hBm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2)

include hBm in
/-- The exponential from one solves dG = σG dB at each fixed time. -/
theorem geometric_ito (σ : ℝ) (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P]
      onHorizon T (fun t ω => σ * geometricPath σ B t ω) s) ∧
      ∀ᵐ ω ∂P, geometricPath σ B T ω = 1 + itoIntegral hB.toIsPreBrownianReal X ω := by
  let H := fun t ω => σ * geometricPath σ B t ω
  have hp (t : ℝ≥0) : Measurable[brownianPast B t] (H t) := by
    have := brownianPast_eval B (s := t) le_rfl
    unfold H geometricPath geometricFactor
    fun_prop
  have hm : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2 := by
    unfold H geometricPath geometricFactor
    fun_prop
  obtain ⟨X, hx, he⟩ := geometric_product_ito hB σ T (Y := geometricPath σ B)
    (Z := fun _ _ => 1) (A := fun _ _ => 0) hp hm
    (geometric_energy hB.toIsPreBrownianReal σ hm T)
    (ae_of_all _ fun _ => ⟨continuous_const, rfl⟩) (ae_of_all _ fun _ => continuous_const)
    (ae_of_all _ fun _ t _ => hasDerivAt_const t 1) (ae_of_all _ fun _ _ => (one_mul _).symm)
  exact ⟨X, hx, by simpa only [zero_mul, integral_zero, add_zero] using he⟩

include hBm in
/-- The damped exponential from one solves dG = −G dt + G dB. -/
theorem damped_ito (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T (dampedPath B) s) ∧
      ∀ᵐ ω ∂P, dampedPath B T ω =
        1 + (∫ u in Set.Ioc (0 : ℝ) T, -dampedPath B u.toNNReal ω) +
          itoIntegral hB.toIsPreBrownianReal X ω := by
  have hp (t : ℝ≥0) : Measurable[brownianPast B t] (dampedPath B t) := by
    have := brownianPast_eval B (s := t) le_rfl
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  have hm : Measurable fun p : ℝ≥0 × Ω => dampedPath B p.1 p.2 := by
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  let Z := fun (t : ℝ≥0) (_ : Ω) => Real.exp (-(t : ℝ))
  have hd (t : ℝ) (ht : 0 < t) (ω : Ω) :
      HasDerivAt (fun s : ℝ => Z s.toNNReal ω) (-Z t.toNNReal ω) t := by
    have hg : (fun s : ℝ => Z s.toNNReal ω) =ᶠ[𝓝 t] fun s => Real.exp (-s) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp only [Z, Real.coe_toNNReal _ hs.le]
    apply HasDerivAt.congr_of_eventuallyEq _ hg
    simpa [Z, Real.coe_toNNReal _ ht.le] using (hasDerivAt_id' t).neg.exp
  obtain ⟨X, hx, he⟩ := geometric_product_ito hB 1 T (Y := dampedPath B)
    (Z := Z) (A := fun t ω => -Z t ω) (by simpa only [one_mul] using hp)
    (by simpa only [one_mul] using hm)
    (by simpa only [one_mul] using damped_energy hB.toIsPreBrownianReal hBm T)
    (ae_of_all _ fun _ => ⟨by unfold Z; fun_prop, by simp [Z]⟩)
    (ae_of_all _ fun _ => by unfold Z; fun_prop)
    (ae_of_all _ fun ω t ht => hd t ht ω) (ae_of_all _ fun _ _ => rfl)
  exact ⟨X, by simpa only [one_mul] using hx, by simpa only [neg_mul, Z, dampedPath, dampedFactor, geometricPath] using he⟩

/-- Multiplication by a deterministic constant scales the integrand and
its Itô integral, preserving their almost everywhere representatives. -/
theorem ito_scale {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ} {X : itoSpace B P}
    (h : IsPreBrownianReal B P) (x : ℝ)
    (hx : ∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T H s) :
    (∀ᵐ s : ℝ, ⇑((x • X : itoSpace B P).val s) =ᵐ[P]
      onHorizon T (fun t ω => x * H t ω) s) ∧
    ⇑(itoIntegral h (x • X)) =ᵐ[P] fun ω => x * itoIntegral h X ω := by
  constructor
  · filter_upwards [hx, Lp.coeFn_smul x X.val] with s hs he
    change ⇑((x • X.val) s) =ᵐ[P] _
    rw [he, Pi.smul_apply]
    filter_upwards [hs, Lp.coeFn_smul x (X.val s)] with ω hw hω
    by_cases hmem : s ∈ Set.Ioc (0 : ℝ) T <;>
      simp [hω, Pi.smul_apply, smul_eq_mul, hw, onHorizon, hmem]
  · rw [map_smul]
    exact Lp.coeFn_smul x _

include hBm in
/-- The geometric solution for arbitrary initial value and volatility. -/
theorem geometric_solution (σ x : ℝ) (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P]
      onHorizon T (fun t ω => σ * (x * geometricPath σ B t ω)) s) ∧
      ∀ᵐ ω ∂P, x * geometricPath σ B T ω = x + itoIntegral hB.toIsPreBrownianReal X ω := by
  obtain ⟨X, hx, he⟩ := geometric_ito hB hBm σ T
  obtain ⟨hy, hi⟩ := ito_scale hB.toIsPreBrownianReal x hx
  refine ⟨x • X, ?_, ?_⟩
  · simpa only [mul_left_comm x σ] using hy
  filter_upwards [he, hi] with ω hw hv
  rw [hw, hv, mul_add, mul_one]

include hBm in
/-- The damped solution for arbitrary initial value, including zero. -/
theorem damped_solution (x : ℝ) (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P]
      onHorizon T (fun t ω => x * dampedPath B t ω) s) ∧
      ∀ᵐ ω ∂P, x * dampedPath B T ω =
        x + (∫ u in Set.Ioc (0 : ℝ) T, -(x * dampedPath B u.toNNReal ω)) +
          itoIntegral hB.toIsPreBrownianReal X ω := by
  obtain ⟨X, hx, he⟩ := damped_ito hB hBm T
  obtain ⟨hy, hi⟩ := ito_scale hB.toIsPreBrownianReal x hx
  refine ⟨x • X, hy, ?_⟩
  filter_upwards [he, hi] with ω hw hv
  rw [hw, hv, integral_neg, integral_neg, integral_const_mul]
  ring

end GimleLean.Probability
