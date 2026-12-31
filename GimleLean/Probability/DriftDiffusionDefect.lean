/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.ItoEnergy
import GimleLean.Probability.TimeEnergy
import Mathlib.Probability.Moments.Variance

/-!
# Local Euler error with drift and diffusion

Start a solution and a single Euler step at the same deterministic
point `x` and drive both by the same Brownian motion. The Itô integral representation supplies finite diffusion energy.
We assume finite expected drift energy. Global Lipschitz bounds give a common estimate
on their variation during a short step, without an explicit solution formula.

The stochastic integral of the diffusion variation has zero mean. The time
integral of the drift variation gains an extra factor of the step length in
its second moment. This accounts for the different powers of the step length
in the squared bias and the mean-square error.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GimleLean.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B X : ℝ≥0 → Ω → ℝ}
    {f g : ℝ → ℝ} {x K : ℝ}

/-- Energy can only increase as the integration window grows. -/
private theorem energy_mono (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ) : Monotone (processEnergy P H) :=
  fun _ _ hst => lintegral_mono fun _ =>
    lintegral_mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst))

/-- The expected energy of a constant integrand on the time interval. -/
private theorem constant_energy (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) (t : ℝ≥0) :
    (∫⁻ _ω, (∫⁻ _u in Set.Ioc (0 : ℝ) t, ‖c‖ₑ ^ 2) ∂P) = ‖c‖ₑ ^ 2 * (t : ℝ≥0∞) := by
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal,
    lintegral_const, measure_univ, mul_one]

/-- A bound on the motion from x controls either coefficient's expected squared
variation over the step. The almost sure solution identities can be used at
individual times, since expectation is taken before the time integration. -/
private theorem variation_le [IsProbabilityMeasure P] {A : ℝ≥0∞} {h : ℝ≥0}
    (hK : 0 ≤ K) (hf : ∀ a, |f a - f x| ≤ K * |a - x|)
    (hmf : Measurable fun p : ℝ≥0 × Ω => f (X p.1 p.2))
    (hmove : ∀ t ≤ h, (∫⁻ ω, ‖X t ω - x‖ₑ ^ 2 ∂P) ≤ A) :
    processEnergy P (fun s ω => f (X s ω) - f x) h ≤
      ENNReal.ofReal K ^ 2 * A * (h : ℝ≥0∞) := by
  have hm : Measurable fun p : Ω × ℝ => ‖f (X p.2.toNNReal p.1) - f x‖ₑ ^ 2 :=
    ((hmf.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)).sub
      measurable_const).eNorm.pow_const 2
  unfold processEnergy
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _u in Set.Ioc (0 : ℝ) h, ENNReal.ofReal K ^ 2 * A := by
      refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
      refine le_trans ?_ (mul_le_mul_right (hmove u.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr hu.2)) (ENNReal.ofReal K ^ 2))
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono fun ω => ?_
      rw [← mul_pow, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_mul hK]
      exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (hf _)) 2
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- Recover a coefficient's energy from its variation and initial value. -/
private theorem energy_le_variation [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    {c : ℝ} {D : ℝ≥0∞} {h : ℝ≥0}
    (hd : processEnergy P (fun s ω => H s ω - c) h ≤ D) :
    processEnergy P H h ≤ 2 * D + 2 * (‖c‖ₑ ^ 2 * (h : ℝ≥0∞)) := by
  refine le_trans ?_ (add_le_add (mul_le_mul_right hd 2) le_rfl)
  rw [← constant_energy P c h, processEnergy, processEnergy, ← mul_add,
    ← lintegral_add_right _ measurable_const, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_add_right _ measurable_const, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun u => ?_
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg (H u.toNNReal ω - 2 * c)])

/-- Convert a squared moment to the same form as the Itô isometry. -/
private theorem integral_sq_eq_toReal {U : Ω → ℝ} (hU : MemLp U 2 P) :
    (∫ ω, U ω ^ 2 ∂P) = (∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (U ω))
    hU.integrable_sq.aestronglyMeasurable]
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Absorb the contribution of the defect in the energy inequality. -/
private theorem absorb_error {A D : ℝ≥0∞} {c : ℝ} {h : ℝ≥0}
    (hK : 0 ≤ K) (hh : 4 * K ^ 2 * (h : ℝ) ≤ 1) (hA : A ≠ ∞)
    (hD : D ≤ ENNReal.ofReal K ^ 2 * A * (h : ℝ≥0∞))
    (hT : A ≤ 2 * D + 2 * (‖c‖ₑ ^ 2 * (h : ℝ≥0∞))) :
    D.toReal ≤ 4 * K ^ 2 * c ^ 2 * (h : ℝ) ^ 2 := by
  have hd : D ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hD
  have h₁ := ENNReal.toReal_mono (by finiteness) hD
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hK,
    ENNReal.coe_toReal] at h₁
  have h₂ := ENNReal.toReal_mono (by finiteness) hT
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), sq_abs,
    ENNReal.coe_toReal] at h₂
  have he : A.toReal ≤ 4 * c ^ 2 * h := by
    linarith [mul_le_mul_of_nonneg_right hh (ENNReal.toReal_nonneg (a := A))]
  exact h₁.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (sq_nonneg K)) h.coe_nonneg).trans_eq (by ring))

/-- The Itô representation itself implies finite energy. -/
private theorem energy_finite {H : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hm : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2) {U : itoSpace B P} {t : ℝ≥0}
    (hu : ∀ᵐ s : ℝ, ⇑(U.val s) =ᵐ[P] onHorizon t H s) : processEnergy P H t ≠ ∞ := by
  rw [← ito_energy hB hm hu]
  have hi := (Lp.memLp (itoIntegral hB U)).integrable_sq
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- The Euler defect of a driftless Itô solution from a deterministic point
is centred and has second moment of order h² for a sufficiently short step. -/
theorem diffusion_defect_moments (hB : IsPreBrownianReal B P)
    (hm : Measurable fun p : ℝ≥0 × Ω => g (X p.1 p.2))
    (hs : ∀ t, ∃ U : itoSpace B P,
      (∀ᵐ s : ℝ, ⇑(U.val s) =ᵐ[P] onHorizon t (fun r ω => g (X r ω)) s) ∧
      X t =ᵐ[P] fun ω => x + itoIntegral hB U ω)
    (hK : 0 ≤ K) (hg : ∀ z, |g z - g x| ≤ K * |z - x|)
    (h : ℝ≥0) (hh : 4 * K ^ 2 * (h : ℝ) ≤ 1) :
    let R := fun ω => X h ω - (x + g x * B h ω)
    Integrable R P ∧ Integrable (fun ω => R ω ^ 2) P ∧
      (∫ ω, R ω ∂P) = 0 ∧
      (∫ ω, R ω ^ 2 ∂P) ≤ 4 * K ^ 2 * (g x) ^ 2 * (h : ℝ) ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro R
  obtain ⟨U, hu, he⟩ := hs h
  obtain ⟨hv, hz, hi⟩ := ito_frozen_moments hB hm hu (g x)
  have hr : R =ᵐ[P] fun ω => itoIntegral hB U ω - g x * (B h ω - B 0 ω) := by
    filter_upwards [he, hB.eval_zero_ae_eq_zero] with ω hw h₀
    unfold R
    rw [hw, h₀]
    ring
  have hR := hv.ae_eq hr.symm
  refine ⟨hR.integrable one_le_two, hR.integrable_sq, (integral_congr_ae hr).trans hz, ?_⟩
  rw [integral_congr_ae (hr.mono fun _ hw => congrArg (fun z : ℝ => z ^ 2) hw), integral_sq_eq_toReal hv, hi]
  refine absorb_error hK hh (energy_finite hB hm hu) (variation_le hK hg hm ?_)
    (energy_le_variation le_rfl)
  intro t ht
  obtain ⟨V, hv', he'⟩ := hs t
  refine le_trans ?_ (energy_mono P (fun s ω => g (X s ω)) ht)
  rw [← ito_energy hB hm hv']
  refine lintegral_mono_ae ?_
  filter_upwards [he'] with ω hw
  simp [hw]

/-- Scalar Itô equation driven by B, with finite drift energy. Each time has
its own almost sure identity. The integrand belongs to the closed Itô space. -/
structure IsDriftDiffusionSolution (hB : IsPreBrownianReal B P)
    (f g : ℝ → ℝ) (x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  measurable : Measurable fun p : ℝ≥0 × Ω => X p.1 p.2
  drift_energy : ∀ t, processEnergy P (fun s ω => f (X s ω)) t ≠ ∞
  equation : ∀ t, ∃ U : itoSpace B P,
    (∀ᵐ s : ℝ, ⇑(U.val s) =ᵐ[P] onHorizon t (fun r ω => g (X r ω)) s) ∧
    X t =ᵐ[P] fun ω => x + (∫ u in Set.Ioc (0 : ℝ) t, f (X u.toNNReal ω)) +
      itoIntegral hB U ω

/-- Composing a measurable process with a Lipschitz coefficient preserves measurability. -/
private theorem measurable_coeff (hK : 0 ≤ K) (hf : ∀ a b, |f a - f b| ≤ K * |a - b|)
    (hX : Measurable fun p : ℝ≥0 × Ω => X p.1 p.2) : Measurable fun p : ℝ≥0 × Ω => f (X p.1 p.2) := by
  have hl : LipschitzWith ⟨K, hK⟩ f :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq]
      exact hf a b
  exact hl.continuous.measurable.comp hX

/-- The components can be correlated within the time step. -/
private theorem lintegral_sq_add_le {U V : Ω → ℝ} (hU : MemLp U 2 P) :
    (∫⁻ ω, ‖U ω + V ω‖ₑ ^ 2 ∂P) ≤
      2 * ((∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P) + ∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P) := by
  rw [← lintegral_add_left' (hU.aestronglyMeasurable.eNorm.pow_const 2),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun ω => ?_
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg (U ω - V ω)])

/-- Convert an energy estimate to real arithmetic after proving finiteness. -/
private theorem energy_toReal_le {A D : ℝ≥0∞} {c : ℝ} {h : ℝ≥0}
    (hd : D ≠ ∞) (ha : A ≤ 2 * D + 2 * (‖c‖ₑ ^ 2 * (h : ℝ≥0∞))) :
    A.toReal ≤ 2 * D.toReal + 2 * (c ^ 2 * (h : ℝ)) := by
  have he := ENNReal.toReal_mono (by finiteness) ha
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), sq_abs,
    ENNReal.coe_toReal] at he
  exact he

/-- Absorb the two variation terms using the small-step hypothesis. -/
private theorem variation_toReal_le {A B D : ℝ≥0∞} {a b : ℝ} {h : ℝ≥0}
    (hK : 0 ≤ K) (hsmall : 32 * K ^ 2 * (h : ℝ) ≤ 1) (ha : A ≠ ∞) (hb : B ≠ ∞)
    (hd : D = ENNReal.ofReal K ^ 2 * (2 * (A + B)) * (h : ℝ≥0∞))
    (hf : A ≤ 2 * D + 2 * (‖a‖ₑ ^ 2 * (h : ℝ≥0∞)))
    (hg : B ≤ 2 * D + 2 * (‖b‖ₑ ^ 2 * (h : ℝ≥0∞))) :
    D.toReal ≤ 16 * K ^ 2 * (h : ℝ) ^ 2 * (a ^ 2 + b ^ 2) := by
  have hfin : D ≠ ∞ := by rw [hd]; finiteness
  have he := congrArg ENNReal.toReal hd
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hK,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add ha hb, ENNReal.coe_toReal] at he
  have hpos : 0 ≤ A.toReal + B.toReal := by positivity
  have hbound : A.toReal + B.toReal ≤ 8 * (h : ℝ) * (a ^ 2 + b ^ 2) := by
    linarith [energy_toReal_le hfin hf, energy_toReal_le hfin hg,
      mul_le_mul_of_nonneg_right hsmall hpos]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg K))
    h.coe_nonneg) ?_
  exact le_of_eq (by ring)

/-- Combine the deterministic and stochastic integrals of the variations.
Only the drift can contribute to the mean. -/
private theorem combine_defects [IsProbabilityMeasure P] {R U V : Ω → ℝ}
    (hr : R =ᵐ[P] fun ω => U ω + V ω) (hu : MemLp U 2 P) (hv : MemLp V 2 P)
    (hz : (∫ ω, V ω ∂P) = 0)
    {D : ℝ≥0∞} {h : ℝ≥0} {W : ℝ} (hh : h ≤ 1)
    (hd : D ≠ ∞) (hcost : D.toReal ≤ 16 * K ^ 2 * (h : ℝ) ^ 2 * W)
    (h₁ : (∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P) ≤ (h : ℝ≥0∞) * D)
    (h₂ : (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P) ≤ D) :
    Integrable R P ∧ Integrable (fun ω => R ω ^ 2) P ∧
      (∫ ω, R ω ∂P) ^ 2 ≤ 16 * K ^ 2 * (h : ℝ) ^ 3 * W ∧
      (∫ ω, R ω ^ 2 ∂P) ≤ 64 * K ^ 2 * (h : ℝ) ^ 2 * W := by
  have hR : MemLp R 2 P := (hu.add hv).ae_eq hr.symm
  refine ⟨hR.integrable one_le_two, hR.integrable_sq, ?_, ?_⟩
  · rw [integral_congr_ae hr, integral_add (hu.integrable one_le_two)
      (hv.integrable one_le_two), hz, add_zero]
    have hvar := variance_nonneg U P
    rw [variance_eq_sub hu] at hvar
    refine le_trans (show (∫ ω, U ω ∂P) ^ 2 ≤ ∫ ω, U ω ^ 2 ∂P from sub_nonneg.mp hvar) ?_
    rw [integral_sq_eq_toReal hu]
    refine (ENNReal.toReal_mono (by finiteness) h₁).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact (mul_le_mul_of_nonneg_left hcost h.coe_nonneg).trans_eq (by ring)
  · have h₁' : (∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P) ≤ D :=
      h₁.trans (mul_le_of_le_one_left zero_le (by exact_mod_cast hh))
    rw [integral_sq_eq_toReal hR]
    have hsum : (∫⁻ ω, ‖R ω‖ₑ ^ 2 ∂P) ≤ 2 * (D + D) := by
      refine le_trans ?_ (mul_le_mul_right (add_le_add h₁' h₂) 2)
      refine le_trans ?_ (lintegral_sq_add_le (V := V) hu)
      exact le_of_eq (lintegral_congr_ae (hr.mono fun _ hω => congrArg (fun z : ℝ => ‖z‖ₑ ^ 2) hω))
    refine (ENNReal.toReal_mono (by finiteness) hsum).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add hd hd]
    linarith

/-- Over a time interval of length at most one, the second moment of the
displacement is controlled by the two terminal energies. -/
private theorem displacement_le (hB : IsPreBrownianReal B P)
    (hf : Measurable fun p : ℝ≥0 × Ω => f (X p.1 p.2))
    (hg : Measurable fun p : ℝ≥0 × Ω => g (X p.1 p.2))
    (hs : IsDriftDiffusionSolution hB f g x X)
    {h : ℝ≥0} (hh : h ≤ 1) (t : ℝ≥0) (ht : t ≤ h) :
    (∫⁻ ω, ‖X t ω - x‖ₑ ^ 2 ∂P) ≤
      2 * (processEnergy P (fun s ω => f (X s ω)) h + processEnergy P (fun s ω => g (X s ω)) h) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let U := fun ω => ∫ u in Set.Ioc (0 : ℝ) t, f (X u.toNNReal ω)

  obtain ⟨W, hw, he⟩ := hs.equation t
  let V := itoIntegral hB W
  have hd := time_energy_sub_le (H := fun s ω => f (X s ω))
    (hf.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)) t (hs.drift_energy t) 0
  simp only [zero_mul, sub_zero] at hd
  have hu : MemLp U 2 P := hd.1
  have hi := ito_energy hB hg hw
  calc
    _ = ∫⁻ ω, ‖U ω + V ω‖ₑ ^ 2 ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [he] with ω hω
      rw [hω, add_assoc, add_sub_cancel_left]
    _ ≤ _ := by
      refine (lintegral_sq_add_le (V := V) hu).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
      · refine hd.2.trans ((mul_le_of_le_one_left zero_le ?_).trans
          (energy_mono P (fun s ω => f (X s ω)) ht))
        exact_mod_cast ht.trans hh
      · exact hi.le.trans (energy_mono P (fun s ω => g (X s ω)) ht)

/-- Cubic and quadratic upper bounds on squared bias and mean-square defect,
respectively, for an Euler step from the same deterministic starting point. -/
theorem drift_diffusion_defect_moments (hB : IsPreBrownianReal B P)
    (hK : 0 ≤ K) (hf : ∀ a b, |f a - f b| ≤ K * |a - b|)
    (hg : ∀ a b, |g a - g b| ≤ K * |a - b|) (hs : IsDriftDiffusionSolution hB f g x X)
    (h : ℝ≥0) (hh : h ≤ 1) (hsmall : 32 * K ^ 2 * (h : ℝ) ≤ 1) :
    let R := fun ω => X h ω - (x + f x * (h : ℝ) + g x * (B h ω - B 0 ω))
    Integrable R P ∧ Integrable (fun ω => R ω ^ 2) P ∧
      (∫ ω, R ω ∂P) ^ 2 ≤ 16 * K ^ 2 * (h : ℝ) ^ 3 * (f x ^ 2 + g x ^ 2) ∧
      (∫ ω, R ω ^ 2 ∂P) ≤ 64 * K ^ 2 * (h : ℝ) ^ 2 * (f x ^ 2 + g x ^ 2) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  intro R
  let H := fun s ω => f (X s ω)
  let G := fun s ω => g (X s ω)
  have hH := measurable_coeff hK hf hs.measurable
  have hG := measurable_coeff hK hg hs.measurable
  obtain ⟨W, hw, he⟩ := hs.equation h
  have hfin := energy_finite hB hG hw
  -- A single budget controls the variation of both coefficients.
  let D := ENNReal.ofReal K ^ 2 * (2 * (processEnergy P H h + processEnergy P G h)) * (h : ℝ≥0∞)
  have hd : D ≠ ∞ := by
    have ha : processEnergy P H h ≠ ∞ := hs.drift_energy h
    have hb : processEnergy P G h ≠ ∞ := hfin
    unfold D
    finiteness
  have hmove := displacement_le hB hH hG hs hh
  have h₁ : processEnergy P (fun s ω => H s ω - f x) h ≤ D :=
    variation_le hK (fun a => hf a x) hH hmove
  have h₂ : processEnergy P (fun s ω => G s ω - g x) h ≤ D :=
    variation_le hK (fun a => hg a x) hG hmove
  have hcost : D.toReal ≤ 16 * K ^ 2 * (h : ℝ) ^ 2 * (f x ^ 2 + g x ^ 2) :=
    variation_toReal_le hK hsmall (hs.drift_energy h) (hfin) rfl
      (energy_le_variation h₁) (energy_le_variation h₂)
  -- Decompose the defect into the two integrals of these variations.

  let U := fun ω => (∫ u in Set.Ioc (0 : ℝ) h, H u.toNNReal ω) - f x * (h : ℝ)
  let V := fun ω => itoIntegral hB W ω - g x * (B h ω - B 0 ω)
  have hr : R =ᵐ[P] fun ω => U ω + V ω := by
    filter_upwards [he] with ω hsω
    unfold R U V H
    rw [hsω]
    ring
  obtain ⟨hu, hu'⟩ := time_energy_sub_le (H := H)
    (hH.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)) h (hs.drift_energy h) (f x)
  obtain ⟨hv, hz, hv'⟩ := ito_frozen_moments hB hG hw (g x)
  exact combine_defects hr hu hv hz hh hd hcost
    (hu'.trans (mul_le_mul_right h₁ _)) (hv'.le.trans h₂)

end GimleLean.Probability
