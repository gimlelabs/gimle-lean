/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.DriftDiffusionDefect
public import GimleLean.Probability.EulerStepMoments
public import GimleLean.Probability.IndependentMaximal
public import Mathlib.Probability.IdentDistrib

/-! # Strong Euler error on an entire grid

The exact endpoint and the Brownian increment must have their joint law
preserved on every step. Independent copies of that pair of functions give
an approximation on any probability space carrying the observations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GimleLean.Probability

open Stepped

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    {f g : ℝ → ℝ} {K : ℝ}

/-- The driftless integral equation from a deterministic start. -/
structure IsDriftlessSolution (hB : IsPreBrownianReal B P)
    (g : ℝ → ℝ) (x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  measurable : Measurable fun p : ℝ≥0 × Ω => g (X p.1 p.2)
  equation : ∀ t, ∃ U : itoSpace B P,
    (∀ᵐ s : ℝ, ⇑(U.val s) =ᵐ[P] onHorizon t (fun r ω => g (X r ω)) s) ∧
    X t =ᵐ[P] fun ω => x + itoIntegral hB U ω

/-- Starting the exact and numerical steps at possibly different points gives
a mean-square recursion determined by the diffusion coefficient alone. -/
theorem lipschitz_euler_moment (hB : IsPreBrownianReal B P) (hK : 0 ≤ K)
    (hg : ∀ x y, |g x - g y| ≤ K * |x - y|) {x : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hs : IsDriftlessSolution hB g x X) (y : ℝ)
    (h : ℝ≥0) (hh : 4 * K ^ 2 * (h : ℝ) ≤ 1) :
    let err := fun ω => X h ω - (y + g y * B h ω)
    Integrable (fun ω => err ω ^ 2) P ∧
      (∫ ω, err ω ^ 2 ∂P) ≤ (1 + 3 * K ^ 2 * h) * (x - y) ^ 2 +
        12 * K ^ 2 * (h : ℝ) ^ 2 * (g x) ^ 2 := by
  intro err
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let R := fun ω => X h ω - (x + g x * B h ω)
  obtain ⟨hi, hi₂, hm, hv⟩ := diffusion_defect_moments hB hs.measurable hs.equation
    hK (fun z => hg z x) h hh
  have hc : 2 * (x - y) * 0 + 3 * (h : ℝ) * 0 ^ 2 +
      3 * (g x - g y) ^ 2 ≤ 3 * K ^ 2 * (x - y) ^ 2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hg x y) 2
    rw [sq_abs, mul_pow, sq_abs] at hu
    linarith
  have he := (gaussian_twoMoment h).euler_error_moment (hB.hasLaw_eval h)
    (lam := 0) (D := 0) (C := 4 * K ^ 2) (sq_nonneg (g x)) le_rfl le_rfl hc hi hi₂
    (by rw [hm]; simp) (hv.trans_eq (by ring))
  have hid (ω : Ω) : err ω = x - y + 0 * (h : ℝ) + (g x - g y) * B h ω + R ω := by
    unfold err R
    ring
  simp only [hid]
  simpa only [add_zero, show (3 : ℝ) * (4 * K ^ 2) = 12 * K ^ 2 by ring, R] using he

/-- Two Lipschitz bounds give the local mean-square recursion. The
drift contributes a bias, charged once via the term 1 in the growth rate. -/
theorem drift_diffusion_euler_moment (hB : IsPreBrownianReal B P) (hK : 0 ≤ K)
    (hf : ∀ x y, |f x - f y| ≤ K * |x - y|) (hg : ∀ x y, |g x - g y| ≤ K * |x - y|)
    {x : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hs : IsDriftDiffusionSolution hB f g x X) (y : ℝ)
    (h : ℝ≥0) (hh : h ≤ 1) (hsmall : 32 * K ^ 2 * (h : ℝ) ≤ 1) :
    let err := fun ω => X h ω - (y + f y * (h : ℝ) + g y * (B h ω - B 0 ω))
    Integrable (fun ω => err ω ^ 2) P ∧
      (∫ ω, err ω ^ 2 ∂P) ≤ (1 + (2 * K + 6 * K ^ 2 + 1) * h) * (x - y) ^ 2 +
        208 * K ^ 2 * (h : ℝ) ^ 2 * (f x ^ 2 + g x ^ 2) := by
  intro err
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let d := fun ω => B h ω - B 0 ω
  have hd : HasLaw d (gaussianReal 0 h) P := by
    refine (hB.hasLaw_eval h).congr ?_
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hw
    simp [d, hw]
  let R := fun ω => X h ω - (x + f x * (h : ℝ) + g x * d ω)
  obtain ⟨hi, hi₂, hm, hv⟩ :=
    drift_diffusion_defect_moments hB hK hf hg hs h hh hsmall
  have hc := euler_coefficients_of_lipschitz h.coe_nonneg
    (show (h : ℝ) ≤ 1 by exact_mod_cast hh) (hf x y) (hg x y)
  have he := (gaussian_twoMoment h).euler_error_moment hd
    (lam := 1) (D := 16 * K ^ 2) (C := 64 * K ^ 2) (w := f x ^ 2 + g x ^ 2)
    (by positivity) zero_le_one (by positivity) hc hi hi₂ (hm.trans_eq (by ring)) hv
  have hid (ω : Ω) : err ω = x - y + (f x - f y) * (h : ℝ) + (g x - g y) * d ω + R ω := by
    unfold err R d
    ring
  simp only [hid]
  rw [show 2 * K + 3 * 1 * K ^ 2 + 3 * K ^ 2 = 2 * K + 6 * K ^ 2 by ring,
    show 3 * (64 * K ^ 2) + 16 * K ^ 2 = 208 * K ^ 2 by ring] at he
  exact he

private theorem coefficient_measurable (hK : 0 ≤ K)
    {a : ℝ → ℝ} (ha : ∀ x y, |a x - a y| ≤ K * |x - y|) :
    Measurable a := by
  have hl : LipschitzWith ⟨K, hK⟩ a :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      exact ha x y
  exact hl.continuous.measurable

private theorem factor_le {L h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) :
    Real.exp (L * h) + h ≤ Real.exp ((L + 1) * h) := by
  rw [add_mul, one_mul, Real.exp_add]
  have h₁ : 1 ≤ Real.exp (L * h) := Real.one_le_exp (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hh
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) (Real.exp_pos (L * h)).le]

variable {Λ D : Type*} [MeasurableSpace Λ] [MeasurableSpace D]
    {μ : Measure Λ} [IsProbabilityMeasure μ] {Q : Measure D} [IsProbabilityMeasure Q]
    {ξ : ℕ → Λ → D} {Z : ℕ → Λ → ℝ × ℝ}

/-- Weight the reference second moment by C h. Its initial contribution then
vanishes with the step size, while controlling the accumulation of local errors. -/
theorem coupled_maximal_error {F : ℝ × ℝ → D → ℝ × ℝ} {x₀ L C h δ : ℝ}
    (hi : iIndepFun ξ μ) (hm : ∀ i, Measurable (ξ i)) (hl : ∀ i, HasLaw (ξ i) Q μ)
    (hf : Measurable fun p : (ℝ × ℝ) × D => F p.1 p.2)
    (hz : ∀ᵐ ω ∂μ, Z 0 ω = (x₀, x₀) ∧ ∀ k, Z (k + 1) ω = F (Z k ω) (ξ k ω))
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hh : 0 ≤ h) (hδ : 0 < δ)
    (hstep : ∀ p,
      (Integrable (fun d => ((F p d).1 - (F p d).2) ^ 2) Q ∧
        (∫ d, ((F p d).1 - (F p d).2) ^ 2 ∂Q) ≤
          (1 + L * h) * (p.1 - p.2) ^ 2 + C * h ^ 2 * p.1 ^ 2) ∧
      (Integrable (fun d => (F p d).1 ^ 2) Q ∧
        (∫ d, (F p d).1 ^ 2 ∂Q) ≤ Real.exp (L * h) * p.1 ^ 2)) (n : ℕ) :
    μ {ω | ∃ k ≤ n, δ ≤ |(Z k ω).1 - (Z k ω).2|} ≤
      ENNReal.ofReal (Real.exp ((L + 1) * ((n : ℝ) * h)) * (C * h * x₀ ^ 2) / δ ^ 2) := by
  let V := fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 + C * h * p.1 ^ 2
  have hV : Measurable V := by unfold V; fun_prop
  have hv : ∀ p, 0 ≤ V p := by intro p; unfold V; positivity
  have hρ := Real.one_le_exp (show 0 ≤ (L + 1) * h by positivity)
  have hd (p : ℝ × ℝ) (_ : V p < δ ^ 2) :
      Integrable (fun d => V (F p d)) Q ∧
        (∫ d, V (F p d) ∂Q) ≤ Real.exp ((L + 1) * h) * V p := by
    obtain ⟨⟨he, hsq⟩, hwi, hwt⟩ := hstep p
    unfold V
    refine ⟨he.add (hwi.const_mul _), ?_⟩
    rw [integral_add he (hwi.const_mul _), integral_const_mul]
    refine (add_le_add hsq (mul_le_mul_of_nonneg_left hwt (by positivity : 0 ≤ C * h))).trans ?_
    have h₁ : 1 + L * h ≤ Real.exp ((L + 1) * h) :=
      (by rw [add_comm]; exact Real.add_one_le_exp _ : 1 + L * h ≤ Real.exp (L * h)).trans
        ((le_add_of_nonneg_right hh).trans (factor_le hL hh))
    linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (p.1 - p.2)),
      mul_le_mul_of_nonneg_right (factor_le hL hh) (by positivity : 0 ≤ C * h * p.1 ^ 2)]
  have hb := iid_maximal_bound hi hm hl hf hV hv hρ hd hz (sq_pos_of_pos hδ) n
  rw [show (L + 1) * ((n : ℝ) * h) = n * ((L + 1) * h) by ring, Real.exp_nat_mul]
  have hx : V (x₀, x₀) = C * h * x₀ ^ 2 := by simp [V]
  rw [hx] at hb
  refine le_trans (measure_mono ?_) hb
  rintro ω ⟨k, hk, hhit⟩
  refine ⟨k, hk, ?_⟩
  have ht := pow_le_pow_left₀ hδ.le hhit 2
  rw [sq_abs] at ht
  exact ht.trans (le_add_of_nonneg_right (by positivity))

/-- The probability of any grid error of at least δ is O(h) at fixed horizon.
The exact endpoint and increment can be sampled on another space provided
their joint distribution is preserved at every deterministic starting point. -/
theorem drift_diffusion_euler_maximal (hB : IsPreBrownianReal B P)
    (hK : 0 ≤ K) (hf : ∀ x y, |f x - f y| ≤ K * |x - y|)
    (hg : ∀ x y, |g x - g y| ≤ K * |x - y|) {ref : ℝ → D → ℝ} {shock : D → ℝ}
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    {X : ℝ → ℝ≥0 → Ω → ℝ} (hs : ∀ x, IsDriftDiffusionSolution hB f g x (X x))
    (h : ℝ≥0) (hh : h ≤ 1) (hsmall : 32 * K ^ 2 * (h : ℝ) ≤ 1)
    (hm : Measurable (fun p : ℝ × D => ref p.1 p.2)) (hd : Measurable shock)
    (hlaw : ∀ x, IdentDistrib (fun ω => (X x h ω, B h ω - B 0 ω))
      (fun z => (ref x z, shock z)) P Q)
    (hiid : iIndepFun ξ μ) (hξ : ∀ i, Measurable (ξ i)) (hl : ∀ i, HasLaw (ξ i) Q μ)
    {x₀ : ℝ} (hz : ∀ᵐ ω ∂μ, Z 0 ω = (x₀, x₀) ∧ ∀ k, Z (k + 1) ω =
      (ref (Z k ω).1 (ξ k ω), (Z k ω).2 + f (Z k ω).2 * (h : ℝ) + g (Z k ω).2 * shock (ξ k ω)))
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    μ {ω | ∃ k ≤ n, δ ≤ |(Z k ω).1 - (Z k ω).2|} ≤ ENNReal.ofReal
      (Real.exp ((2 * K + 19 * K ^ 2 + 2) * ((n : ℝ) * h)) *
        (416 * K ^ 4 * h * x₀ ^ 2) / δ ^ 2) := by
  let step := fun p : ℝ × ℝ => fun z =>
    (ref p.1 z, p.2 + f p.2 * (h : ℝ) + g p.2 * shock z)
  have hstep : Measurable (fun p : (ℝ × ℝ) × D => step p.1 p.2) := by
    have hfm := coefficient_measurable hK hf
    have hgm := coefficient_measurable hK hg
    exact (hm.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (measurable_fst.snd.add ((hfm.comp measurable_fst.snd).mul measurable_const) |>.add
        ((hgm.comp measurable_fst.snd).mul (hd.comp measurable_snd)))
  rw [show 2 * K + 19 * K ^ 2 + 2 = (2 * K + 19 * K ^ 2 + 1) + 1 by ring]
  refine coupled_maximal_error (F := step) (L := 2 * K + 19 * K ^ 2 + 1)
    (C := 416 * K ^ 4) hiid hξ hl hstep hz (by positivity) (by positivity) h.coe_nonneg hδ ?_ n
  intro p
  have hx : f p.1 ^ 2 + g p.1 ^ 2 ≤ 2 * K ^ 2 * p.1 ^ 2 := by
    have hu := add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hf p.1 0) 2)
      (pow_le_pow_left₀ (abs_nonneg _) (hg p.1 0) 2)
    simp only [hf₀, hg₀, sub_zero, sq_abs, mul_pow] at hu
    linarith
  have hd := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 208 * K ^ 2 * (h : ℝ) ^ 2)
  have he := drift_diffusion_euler_moment hB hK hf hg (hs p.1)
  constructor
  · obtain ⟨hi, hv⟩ := he p.2 h hh hsmall
    have hu := (hlaw p.1).comp (u := fun q =>
      (q.1 - (p.2 + f p.2 * (h : ℝ) + g p.2 * q.2)) ^ 2) (by fun_prop)
    refine ⟨hu.integrable_snd hi, hu.integral_eq.symm.le.trans (hv.trans ?_)⟩
    linarith [show 0 ≤ K ^ 2 * (h : ℝ) * (p.1 - p.2) ^ 2 by positivity]
  · have hzero := he 0 h hh hsmall
    simp only [hf₀, hg₀, zero_mul, add_zero, sub_zero] at hzero
    have hu := (hlaw p.1).comp (u := fun q => q.1 ^ 2) (by fun_prop)
    refine ⟨hu.integrable_snd hzero.1, hu.integral_eq.symm.le.trans (hzero.2.trans ?_)⟩
    have hau := mul_le_mul_of_nonneg_right hsmall
      (by positivity : 0 ≤ 13 * K ^ 2 * (h : ℝ) * p.1 ^ 2)
    linarith [mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp ((2 * K + 19 * K ^ 2 + 1) * h)) (sq_nonneg p.1)]

/-- Sharper constants for driftless equations, using independent copies
of the original driving space. No upper bound of one on h is needed. -/
theorem lipschitz_euler_maximal (hB : IsPreBrownianReal B P) (hK : 0 ≤ K)
    (hg : ∀ x y, |g x - g y| ≤ K * |x - y|) (hg₀ : g 0 = 0)
    {X : ℝ → ℝ≥0 → Ω → ℝ} (hs : ∀ x, IsDriftlessSolution hB g x (X x))
    (h : ℝ≥0) (hh : 4 * K ^ 2 * (h : ℝ) ≤ 1)
    (hm : Measurable fun p : ℝ × Ω => X p.1 h p.2) (hb : Measurable (B h))
    {η : ℕ → Λ → Ω} (hiid : iIndepFun η μ) (hη : ∀ i, Measurable (η i))
    (hl : ∀ i, HasLaw (η i) P μ)
    {x₀ : ℝ} (hz : ∀ᵐ ω ∂μ, Z 0 ω = (x₀, x₀) ∧ ∀ k, Z (k + 1) ω =
      (X (Z k ω).1 h (η k ω), (Z k ω).2 + g (Z k ω).2 * B h (η k ω)))
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    μ {ω | ∃ k ≤ n, δ ≤ |(Z k ω).1 - (Z k ω).2|} ≤ ENNReal.ofReal
      (Real.exp ((6 * K ^ 2 + 1) * ((n : ℝ) * h)) *
        (12 * (K ^ 2) ^ 2 * h * x₀ ^ 2) / δ ^ 2) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmeas := coefficient_measurable hK hg
  have hf : Measurable (fun p : (ℝ × ℝ) × Ω =>
      (X p.1.1 h p.2, p.1.2 + g p.1.2 * B h p.2)) :=
    (hm.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (measurable_fst.snd.add ((hmeas.comp measurable_fst.snd).mul
        (hb.comp measurable_snd)))
  refine coupled_maximal_error (F := fun p ω => (X p.1 h ω, p.2 + g p.2 * B h ω))
    (L := 6 * K ^ 2) (C := 12 * (K ^ 2) ^ 2) hiid hη hl hf hz (by positivity)
    (by positivity) h.coe_nonneg hδ ?_ n
  intro p
  have hx : g p.1 ^ 2 ≤ K ^ 2 * p.1 ^ 2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hg p.1 0) 2
    simpa only [hg₀, sub_zero, sq_abs, mul_pow] using hu
  have hd := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 12 * K ^ 2 * (h : ℝ) ^ 2)
  constructor
  · obtain ⟨hi, he⟩ := lipschitz_euler_moment hB hK hg (hs p.1) p.2 h hh
    refine ⟨hi, he.trans ?_⟩
    linarith [show 0 ≤ K ^ 2 * (h : ℝ) * (p.1 - p.2) ^ 2 by positivity]
  · have hzero := lipschitz_euler_moment hB hK hg (hs p.1) 0 h hh
    simp only [hg₀, zero_mul, add_zero, sub_zero] at hzero
    refine ⟨hzero.1, hzero.2.trans ?_⟩
    have hsmall := mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ 3 * K ^ 2 * (h : ℝ) * p.1 ^ 2)
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (6 * K ^ 2 * h)) (sq_nonneg p.1)]

end GimleLean.Probability
