/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianIncrements
public import GimleLean.Probability.DampedMoments
public import GimleLean.Probability.EulerMoments
public import GimleLean.Probability.StoppedTransfer

/-!
# Local error for a dissipative drift and multiplicative noise

Consider dX = −(X + u(X)) dt + X dB. The split reference first takes
the nonlinear drift step, then applies the exact damped multiplier. The
ordinary Euler step uses the same Gaussian increment. On the comparison interval,
both estimates use secant slopes in [0,K]. The local error bound also uses
a bound on |u|, h ≤ 1 and 3h(1 + K) ≤ 1. The crossing bound requires
measurable u with u(0) = 0 and h(1 + K) ≤ 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace GimleLean.Probability

open Stepped

/-- Apply the nonlinear part before the exact linear stochastic flow. -/
noncomputable def splitStep (u : ℝ → ℝ) (h : ℝ≥0) (x d : ℝ) : ℝ :=
  (x - (h : ℝ) * u x) * dampedFactor h d

/-- The unmodified Euler step, with drift −(x + u x) and diffusion x. -/
noncomputable def driftEuler (u : ℝ → ℝ) (h : ℝ≥0) (x d : ℝ) : ℝ :=
  x - (h : ℝ) * (x + u x) + x * d

private theorem factor_gap (h : ℝ≥0) :
    Integrable (fun d => 1 - dampedFactor h d) (gaussianReal 0 h) ∧
    Integrable (fun d => (1 - dampedFactor h d) ^ 2) (gaussianReal 0 h) ∧
    (∫ d, 1 - dampedFactor h d ∂gaussianReal 0 h) = 1 - Real.exp (-(h : ℝ)) ∧
    (∫ d, (1 - dampedFactor h d) ^ 2 ∂gaussianReal 0 h) ≤ (h : ℝ) := by
  obtain ⟨hi, hi₂, hm, hv⟩ := dampedFactor_moments h
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 h) := integrable_const _
  have hid (d : ℝ) : (1 - dampedFactor h d) ^ 2 =
      1 - 2 * dampedFactor h d + dampedFactor h d ^ 2 := by ring
  refine ⟨hc.sub hi, ?_, ?_, ?_⟩
  · simp only [hid]
    exact (hc.sub (hi.const_mul 2)).add hi₂
  · rw [integral_sub hc hi, hm, integral_const, probReal_univ, one_smul]
  · simp only [hid]
    rw [integral_add (hc.sub' (hi.const_mul 2)) hi₂, integral_sub hc (hi.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul, hm, hv]
    linarith [Real.one_sub_le_exp_neg (h : ℝ)]

private theorem sq_pair (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  linarith [sq_nonneg (a - b)]

/-- The split defect is x times the multiplier defect plus a correction
from the nonlinear drift. These two terms use the same increment. -/
theorem split_defect_moments (x a : ℝ) {h : ℝ≥0} (hh : h ≤ 1) :
    let R := fun d => x * dampedDefect h d + ((h : ℝ) * a) * (1 - dampedFactor h d)
    Integrable R (gaussianReal 0 h) ∧
      Integrable (fun d => R d ^ 2) (gaussianReal 0 h) ∧
      (∫ d, R d ∂gaussianReal 0 h) ^ 2 ≤ 2 * (h : ℝ) ^ 3 * (x ^ 2 + a ^ 2) ∧
      (∫ d, R d ^ 2 ∂gaussianReal 0 h) ≤ 2 * (h : ℝ) ^ 2 * (x ^ 2 + a ^ 2) := by
  intro R
  obtain ⟨hi, hi₂, hm, hv⟩ := dampedDefect_moments hh
  obtain ⟨hj, hj₂, hn, hw⟩ := factor_gap h
  rw [NNReal.coe_one, one_mul] at hm
  have ht : (h : ℝ) ≤ 1 := by exact_mod_cast hh
  have h₂ : (h : ℝ) ^ 2 ≤ h := by nlinarith [h.coe_nonneg]
  have hg : (1 - Real.exp (-(h : ℝ))) ^ 2 ≤ h := by
    refine le_trans ?_ h₂
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr h.coe_nonneg))) (by linarith [Real.one_sub_le_exp_neg (h : ℝ)]) 2
  let U := fun d => 2 * (x ^ 2 * dampedDefect h d ^ 2)
  let V := fun d => 2 * (((h : ℝ) * a) ^ 2 * (1 - dampedFactor h d) ^ 2)
  have hu : Integrable U (gaussianReal 0 h) := (hi₂.const_mul _).const_mul _
  have hv' : Integrable V (gaussianReal 0 h) := (hj₂.const_mul _).const_mul _
  have hb (d) : R d ^ 2 ≤ U d + V d := by
    unfold R U V
    simpa only [mul_pow] using sq_pair (x * dampedDefect h d)
      (((h : ℝ) * a) * (1 - dampedFactor h d))
  have hr : Integrable R (gaussianReal 0 h) := (hi.const_mul x).add (hj.const_mul _)
  have hr₂ : Integrable (fun d => R d ^ 2) (gaussianReal 0 h) := by
    refine (hu.add hv').mono' (by have hmR := hr.aestronglyMeasurable; fun_prop) (ae_of_all _ fun d => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hb d
  refine ⟨hr, hr₂, ?_, ?_⟩
  · unfold R
    rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,
      integral_const_mul, hn]
    refine (sq_pair _ _).trans ?_
    simp only [mul_pow]
    linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg x),
      mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (h : ℝ) ^ 2 * a ^ 2)]
  · refine (integral_mono hr₂ (hu.fun_add hv') hb).trans ?_
    rw [integral_add hu hv']
    simp only [U, V, integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg x),
      mul_le_mul_of_nonneg_left (hw.trans ht) (sq_nonneg ((h : ℝ) * a))]

/-- Secants of u on the open interval (−b,b) have slopes in [0,K].
The value of u anywhere else is irrelevant to this condition. -/
def SlopesOn (u : ℝ → ℝ) (b K : ℝ) : Prop :=
  ∀ x y, |x| < b → |y| < b → ∃ m : ℝ, 0 ≤ m ∧ m ≤ K ∧ u x - u y = m * (x - y)

variable {u : ℝ → ℝ} {K b M : ℝ} {h : ℝ≥0}

/-- Local dissipativity keeps the amplification independent of the slope
bound. Increasing K changes the mesh restriction. -/
theorem split_euler_moment (hs : SlopesOn u b K) (hu : ∀ x, |x| < b → |u x| ≤ M)
    (hh : h ≤ 1) (hsmall : 3 * (h : ℝ) * (1 + K) ≤ 1) :
    LocalComparison (gaussianReal 0 h) (splitStep u h) (driftEuler u h)
      b 3 (8 * (b ^ 2 + M ^ 2)) h := by
  intro x y hx hy
  obtain ⟨m, hm, hK, heq⟩ := hs x y hx hy
  have ha : 3 * (h : ℝ) * (1 + m) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hK 1) (by positivity)).trans hsmall
  have hc : 2 * (x - y) * (-(1 + m) * (x - y)) +
      3 * (h : ℝ) * (-(1 + m) * (x - y)) ^ 2 + 3 * (x - y) ^ 2 ≤ 2 * (x - y) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (1 + m) * (x - y) ^ 2),
      mul_nonneg hm (sq_nonneg (x - y))]
  obtain ⟨hi, hi₂, hb, hv⟩ := split_defect_moments x (u x) hh
  have he := (gaussian_twoMoment h).euler_error_moment (shock := id) (by simp)
    (lam := 1) (D := 2) (C := 2) (w := x ^ 2 + u x ^ 2)
    (by positivity) zero_le_one (by norm_num) hc hi hi₂ (hb.trans_eq (by ring)) hv
  have hid (d : ℝ) : splitStep u h x d - driftEuler u h y d =
      x - y + -(1 + m) * (x - y) * (h : ℝ) + (x - y) * d +
      (x * dampedDefect h d + ((h : ℝ) * u x) * (1 - dampedFactor h d)) := by
    unfold splitStep driftEuler dampedDefect
    rw [show u x = u y + m * (x - y) by linarith]
    ring
  simp only [hid]
  refine ⟨he.1, he.2.trans ?_⟩
  have hb' := add_le_add (sq_le_sq.mpr (hx.le.trans (le_abs_self b)))
    (sq_le_sq.mpr ((hu x hx).trans (le_abs_self M)))
  linarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg (h : ℝ))]

/-- A prefix bound for the actual Euler scheme. The coefficient check is
restricted to safe starting states, so large jumps pose no extra condition. -/
theorem drift_euler_breach (hs : SlopesOn u b K) (hu : u 0 = 0)
    (hm : Measurable u) (hsmall : (h : ℝ) * (1 + K) ≤ 1) {r : ℝ}
    (hr : 0 < r) (hrb : r ≤ b) (n : ℕ) :
    BreachWithin (driftEuler u h) 1 (gaussianReal 0 h) n
      (fun x => |x| < r) (1 / r ^ 2) := by
  have hlaw := gaussian_twoMoment h
  have hstep (x : ℝ) (hx : |x| < r) :
      (∀ d, id (driftEuler u h x d) = x - (h : ℝ) * (x + u x) + x * d) ∧
      Integrable (fun d => x * d) (gaussianReal 0 h) ∧
      Integrable (fun d => (x * d) ^ 2) (gaussianReal 0 h) ∧
      (∫ d, x * d ∂gaussianReal 0 h) = 0 ∧
      (x - (h : ℝ) * (x + u x)) ^ 2 + (∫ d, (x * d) ^ 2 ∂gaussianReal 0 h) ≤
        1 * x ^ 2 + 0 := by
    refine ⟨fun _ => rfl, hlaw.integrable_id.const_mul _, ?_, ?_, ?_⟩
    · simp only [mul_pow]
      exact hlaw.integrable_sq.const_mul _
    · rw [integral_const_mul, hlaw.mean, mul_zero]
    · obtain ⟨m, hm', hK, heq⟩ := hs x 0 (hx.trans_le hrb) (by rw [abs_zero]; exact hr.trans_le hrb)
      rw [hu, sub_zero, sub_zero] at heq
      simp only [mul_pow, integral_const_mul, hlaw.second, heq]
      have ht : (h : ℝ) * (1 + m) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (add_le_add_right hK 1) h.coe_nonneg).trans hsmall
      linarith [mul_le_mul_of_nonneg_right ht
        (by positivity : 0 ≤ (h : ℝ) * (1 + m) * x ^ 2),
        show 0 ≤ (h : ℝ) * m * x ^ 2 by positivity]
  simpa using error_breach_of_centered (f := driftEuler u h) (law := gaussianReal 0 h)
    (err := id) (ρ := 1) (β := 0) (by unfold driftEuler; fun_prop) measurable_id
    le_rfl le_rfl hr (fun x => x - (h : ℝ) * (x + u x)) (fun x d => x * d) hstep 1 n

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B Y : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- A first-exit certificate depends only on the steps from safe states.
This includes the step crossing the boundary. -/
theorem Stepped.BreachWithin.of_eq_on_safe {D S : Type*} [MeasurableSpace D]
    {f g : S → D → S} {law : Measure D} {x₀ : S} {safe : S → Prop} {n : ℕ} {q : ℝ}
    (h : BreachWithin f x₀ law n safe q)
    (he : ∀ x, safe x → ∀ d, g x d = f x d) :
    BreachWithin g x₀ law n safe q := by
  refine ⟨h.1, h.2.1, (measure_mono ?_).trans h.2.2⟩
  rintro d ⟨k, hk, hhit⟩
  by_contra hn
  have hs (i : ℕ) (hi : i ≤ n) : safe (run f x₀ d i) :=
    Classical.byContradiction fun hbad => hn ⟨i, hi, hbad⟩
  have ha (j : ℕ) (hj : j ≤ n) : run g x₀ d j = run f x₀ d j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      rw [run_succ, ih hj', he _ (hs _ hj'), run_succ]
  rw [ha k hk] at hhit
  exact hhit (hs k hk)

/-- The secant criterion converts a reference approximation into a continuous
crossing bound. The numerical step may have any implementation realizing
the Euler identity inside the box. The split path need only be accurate on safe prefixes. -/
theorem split_euler_safety {u : ℝ → ℝ} {K M : ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) (hb : 0 < b)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hs : SlopesOn u b K) (hu : ∀ x, |x| < b → |u x| ≤ M)
    (hz : u 0 = 0) (hm : Measurable u)
    (approx : ℝ≥0 → ℝ → ℝ → ℝ)
    (happrox : ∀ h, Measurable (fun p : ℝ × ℝ => approx h p.1 p.2))
    (hstep : ∀ h x, |x| < b → ∀ d, approx h x d = driftEuler u h x d)
    (hpath : ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      let h := T / (n : ℝ≥0)
      let X := run (splitStep u h) 1 (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω)
      (∀ k ≤ n, |X k| < b) → ∀ k ≤ n, |Y (k • h) ω - X k| ≤ δ) :
    P {ω | ∃ t ≤ T, b ≤ |Y t ω|} ≤ ENNReal.ofReal (1 / b ^ 2) := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)
  have he : ∀ᶠ n : ℕ in atTop,
      3 * ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) * (1 + K) ≤ 1 := by
    have hh := (ht.const_mul 3).mul_const (1 + K)
    rw [mul_zero, zero_mul] at hh
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using hh.eventually (ge_mem_nhds zero_lt_one)
  refine stopped_grid_transfer (Y := Y) (T := T) (L := 3) (C := 8 * (b ^ 2 + M ^ 2))
    (q := fun r => 1 / r ^ 2) hb hc
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hb.ne'))
    (by norm_num) (by positivity) (splitStep u) approx 1 (gaussianReal 0) _
    (brownian_increment_law hB) ?_ happrox hpath ?_ ?_
  · intro h
    unfold splitStep dampedFactor geometricFactor
    fun_prop
  · filter_upwards [he, ht.eventually (ge_mem_nhds zero_lt_one)] with n hn ht'
    intro h x y hx hy
    simp only [hstep h y hy]
    have h₁ : h ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      simpa only [h, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_one] using ht'
    exact split_euler_moment hs hu h₁ hn x y hx hy
  · intro r hr hrb
    apply Eventually.frequently
    filter_upwards [he] with n hn
    let h := T / (n : ℝ≥0)
    exact (drift_euler_breach (h := h) hs hz hm (by linarith) hr hrb.le n).of_eq_on_safe
      (fun x hx => hstep h x (hx.trans hrb))

end Transfer

end GimleLean.Probability
