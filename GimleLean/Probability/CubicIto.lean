/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.CubicFactor
public import GimleLean.Probability.ExponentialIto

/-!
# A cubic drift with multiplicative Brownian noise

Starting from one, the damped exponential G divided by the square root
of 1 + 2 ∫ G² has drift −X − X³ and diffusion coefficient X. The equations
are assertions at each fixed horizon with the given Brownian driver.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- The damped exponential divided by the square root of one plus twice
its accumulated square integral. -/
noncomputable def cubicNoise (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  dampedPath B t ω * cubicFactor (fun s => dampedPath B s ω) t

/-- The factor keeps the entire trajectory in the positive half-line. -/
theorem cubicNoise_pos (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < cubicNoise B t ω :=
  mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (cubicFactor_pos _ _)

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- The process has continuous paths almost surely. -/
theorem cubicNoise_continuous (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (fun t => cubicNoise B t ω) :=
  (damped_continuous hB).mono fun _ hw => hw.mul (cubicFactor_continuous hw)

/-- Multiplication of the damped exponential by a pathwise C¹ factor.
The derivative A contributes the ordinary drift term G A. -/
theorem damped_product_ito (hB : IsBrownianReal B P) (T : ℝ≥0)
    {Y Z A : ℝ≥0 → Ω → ℝ}
    (hp : ∀ t, Measurable[brownianPast B t] (Y t))
    (hm : Measurable fun p : ℝ≥0 × Ω => Y p.1 p.2)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖Y u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞)
    (hz : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) ∧ Z 0 ω = 1)
    (ha : ∀ᵐ ω ∂P, Continuous fun t => A t ω)
    (hd : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => Z s.toNNReal ω) (A t.toNNReal ω) t)
    (hy : ∀ᵐ ω ∂P, ∀ t, Y t ω = dampedPath B t ω * Z t ω) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T Y s) ∧
      ∀ᵐ ω ∂P, Y T ω = 1 + (∫ u in Set.Ioc (0 : ℝ) T,
        -Y u.toNNReal ω + dampedPath B u.toNNReal ω * A u.toNNReal ω) +
          itoIntegral hB.toIsPreBrownianReal X ω := by
  let W := fun (t : ℝ≥0) ω => Real.exp (-(t : ℝ)) * Z t ω
  let D := fun (t : ℝ≥0) ω => Real.exp (-(t : ℝ)) * (A t ω - Z t ω)
  have hw : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) ∧ W 0 ω = 1 := by
    filter_upwards [hz] with ω h
    exact ⟨((Real.continuous_exp.comp NNReal.continuous_coe.neg)).mul h.1, by simp [W, h.2]⟩
  have hc : ∀ᵐ ω ∂P, Continuous fun t => D t ω := by
    filter_upwards [hz, ha] with ω h h'
    exact (Real.continuous_exp.comp NNReal.continuous_coe.neg).mul (h'.sub h.1)
  have he : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => W s.toNNReal ω) (D t.toNNReal ω) t := by
    filter_upwards [hd] with ω h
    intro t ht
    have hg : (fun s : ℝ => W s.toNNReal ω) =ᶠ[𝓝 t]
        fun s => Real.exp (-s) * Z s.toNNReal ω := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp only [W, Real.coe_toNNReal _ hs.le]
    apply HasDerivAt.congr_of_eventuallyEq _ hg
    unfold D
    rw [Real.coe_toNNReal _ ht.le]
    convert ((hasDerivAt_id' t).neg.exp.mul (h t ht)) using 1
    simp only [Pi.neg_apply]
    ring
  have hmul : ∀ᵐ ω ∂P, ∀ t, Y t ω = W t ω * geometricPath 1 B t ω := by
    filter_upwards [hy] with ω h
    intro t
    rw [h]
    unfold W dampedPath dampedFactor geometricPath
    ring
  obtain ⟨X, hx, hi⟩ := geometric_product_ito hB 1 T (Y := Y)
    (by simpa only [one_mul] using hp) (by simpa only [one_mul] using hm)
    (by simpa only [one_mul] using hE) hw hc he hmul
  refine ⟨X, by simpa only [one_mul] using hx, ?_⟩
  filter_upwards [hy, hi] with ω h hy'
  have hid (t : ℝ≥0) : D t ω * geometricPath 1 B t ω =
      -Y t ω + dampedPath B t ω * A t ω := by
    rw [h]
    unfold D dampedPath dampedFactor geometricPath
    ring
  simpa only [hid] using hy'

omit [MeasurableSpace Ω] in
private theorem cubicNoise_le (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    cubicNoise B t ω ≤ dampedPath B t ω :=
  mul_le_of_le_one_right (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (cubicFactor_le_one _ _)

omit [MeasurableSpace Ω] in
/-- Cubing the damped exponential gives the undamped stochastic exponential
at volatility three. This provides a sixth-moment estimate for the solution. -/
private theorem damped_cube (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    dampedPath B t ω ^ 3 = geometricPath 3 B t ω := by
  unfold dampedPath dampedFactor geometricPath geometricFactor
  rw [← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

variable (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)

include hm hc in
private theorem cubic_measurable :
    (∀ t, Measurable[brownianPast B t] (cubicNoise B t)) ∧
    Measurable (fun p : ℝ≥0 × Ω => cubicNoise B p.1 p.2) := by
  let F : Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
    ⟨brownianPast B, brownianPast_mono B, fun t =>
      (show Measurable (fun ω (u : Set.Iic t) => B u ω) from
        Measurable.of_eval fun _ => hm _).comap_le⟩
  have ha : Adapted F (dampedPath B) := by
    intro t
    have hu : Measurable[F t] (B t) := brownianPast_eval B le_rfl
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  have hw (ω) : Continuous (fun t => dampedPath B t ω) := by
    have hu := hc ω
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  have hX : Adapted F (cubicNoise B) :=
    fun t => (ha t).mul (cubicFactor_adapted ha hw t)
  exact ⟨hX, measurable_uncurry_of_continuous_of_measurable
    (fun ω => (hw ω).mul (cubicFactor_continuous (hw ω))) (fun _ => hX.measurable)⟩

/-- Finite diffusion energy follows from domination by the damped exponential. -/
theorem cubic_noise_energy (hB : IsPreBrownianReal B P)
    (hj : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2) (T : ℝ≥0) :
    (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖cubicNoise B u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top (damped_energy hB hj T) ?_
  refine lintegral_mono fun ω => lintegral_mono fun u => pow_le_pow_left₀ zero_le ?_ 2
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_pos (cubicNoise_pos _ _ _)]
  exact ENNReal.ofReal_le_ofReal ((cubicNoise_le _ _ _).trans (le_abs_self _))

include hm hc in
/-- The drift has finite integrated second moment. Cubing the damped
exponential gives the geometric exponential at volatility three. -/
theorem cubic_drift_energy (hB : IsBrownianReal B P) (T : ℝ≥0) :
    MemLp (fun p : ℝ × Ω => onHorizon T
      (fun t ω => -cubicNoise B t ω - cubicNoise B t ω ^ 3) p.1 p.2) 2 (volume.prod P) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hj : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  have hg : Measurable fun p : ℝ≥0 × Ω => (3 : ℝ) * geometricPath 3 B p.1 p.2 := by
    unfold geometricPath geometricFactor
    fun_prop
  have hu : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T,
      ‖cubicNoise B u.toNNReal ω ^ 3‖ₑ ^ 2) ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top (geometric_energy hB.toIsPreBrownianReal 3 hg T) ?_
    refine lintegral_mono fun ω => lintegral_mono fun u => pow_le_pow_left₀ zero_le ?_ 2
    have hh := pow_le_pow_left₀ (cubicNoise_pos B u.toNNReal ω).le
      (cubicNoise_le B u.toNNReal ω) 3
    rw [damped_cube] at hh
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (pow_pos (cubicNoise_pos _ _ _) _)]
    refine ENNReal.ofReal_le_ofReal (hh.trans (le_trans ?_ (le_abs_self _)))
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
  have aux {H : ℝ≥0 → Ω → ℝ} (h : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2)
      (he : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞) :
      MemLp (fun p : ℝ × Ω => onHorizon T H p.1 p.2) 2 (volume.prod P) := by
    apply (memLp_two_iff_integrable_sq _).mpr (integrable_onHorizon_sq h he)
    have h' := (h.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)).indicator
      (measurable_fst (measurableSet_Ioc (a := (0 : ℝ)) (b := (T : ℝ))))
    refine h'.aestronglyMeasurable.congr (ae_of_all _ fun p => ?_)
    by_cases hmem : p.1 ∈ Set.Ioc (0 : ℝ) T <;> simp [onHorizon, hmem]
  have hx := (cubic_measurable hm hc).2
  have h₁ := aux hx (cubic_noise_energy hB.toIsPreBrownianReal hj T)
  have h₂ := aux (H := fun t ω => cubicNoise B t ω ^ 3) (hx.pow_const 3) hu
  refine (h₁.neg.sub h₂).ae_eq (ae_of_all _ fun p => ?_)
  by_cases hmem : p.1 ∈ Set.Ioc (0 : ℝ) T <;> simp [onHorizon, hmem]

/-- With a continuous version of the driver, the explicit positive process
solves dX = (−X − X³) dt + X dB from one, at each fixed time almost surely. -/
theorem cubic_noise_solution (hB : IsBrownianReal B P) (hM : ∀ t, Measurable (B t))
    (hC : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T (cubicNoise B) s) ∧
      ∀ᵐ ω ∂P, cubicNoise B T ω = 1 + (∫ u in Set.Ioc (0 : ℝ) T,
        -cubicNoise B u.toNNReal ω - cubicNoise B u.toNNReal ω ^ 3) +
          itoIntegral hB.toIsPreBrownianReal X ω := by
  let Z := fun t ω => cubicFactor (fun s => dampedPath B s ω) t
  let A := fun t ω => -(dampedPath B t ω ^ 2 * Z t ω ^ 3)
  have hw (ω) : Continuous (fun t => dampedPath B t ω) := by
    have hu := hC ω
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  have hz (ω) : Continuous (fun t => Z t ω) := cubicFactor_continuous (hw ω)
  have ha (ω) : Continuous (fun t => A t ω) :=
    (((hw ω).pow 2).mul ((hz ω).pow 3)).neg
  have hd (ω) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s : ℝ => Z s.toNNReal ω) (A t.toNNReal ω) t :=
    (cubicFactor_hasDerivWithinAt (hw ω) ht.le).hasDerivAt (Ici_mem_nhds ht)
  obtain ⟨hp, hj⟩ := cubic_measurable hM hC
  have he := cubic_noise_energy hB.toIsPreBrownianReal
    (measurable_uncurry_of_continuous_of_measurable hC hM) T
  obtain ⟨X, hx, hi⟩ := damped_product_ito hB T hp hj he
    (ae_of_all _ fun ω => ⟨hz ω, cubicFactor_zero _⟩)
    (ae_of_all _ ha) (ae_of_all _ hd) (ae_of_all _ fun _ _ => rfl)
  have hid (t : ℝ≥0) (ω : Ω) : -cubicNoise B t ω + dampedPath B t ω * A t ω =
      -cubicNoise B t ω - cubicNoise B t ω ^ 3 := by
    unfold cubicNoise A Z
    ring
  exact ⟨X, hx, by simpa only [hid] using hi⟩

end GimleLean.Probability
