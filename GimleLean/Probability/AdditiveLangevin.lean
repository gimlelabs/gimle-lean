/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.AdditiveEuler
public import GimleLean.Probability.BrownianIncrements
public import GimleLean.Probability.SteppedTransfer

/-!
# A zero-start Langevin equation with a specified driver

The drift is linear and the noise is additive. An integrating factor
constructs the solution for each continuous driving path. Euler approximations
driven by the increments of that very path give uniqueness and the crossing
bound. No stochastic integral is needed for constant volatility.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace GimleLean.Probability

variable {θ σ b : ℝ} {w x : ℝ≥0 → ℝ}

/-- The pathwise equation with additive forcing σ(w(t) − w(0)). -/
def SolvesOU (θ σ : ℝ) (w x : ℝ≥0 → ℝ) : Prop :=
  Continuous x ∧ ∀ t : ℝ≥0, x t = σ * (w t - w 0) -
    ∫ u in (0 : ℝ)..(t : ℝ), θ * x u.toNNReal

/-- Response to a unit-amplitude driving signal. -/
noncomputable def ouResponse (θ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (w t - w 0) - θ * (Real.exp (-θ * t) *
    ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (θ * u) * (w u.toNNReal - w 0))

/-- The derivative of the weighted primitive gives the response. Multiplying
by σ solves the Langevin equation for any continuous driver. -/
theorem ouResponse_solves (hw : Continuous w) (θ σ : ℝ) :
    SolvesOU θ σ w (fun t => σ * ouResponse θ w t) := by
  let f := fun u : ℝ => Real.exp (θ * u) * (w u.toNNReal - w 0)
  let A := fun t : ℝ => Real.exp (-θ * t) * ∫ u in (0 : ℝ)..t, f u
  have hf : Continuous f := by unfold f; fun_prop
  have hd (t : ℝ) : HasDerivAt A ((w t.toNNReal - w 0) - θ * A t) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have he := ((hasDerivAt_id' t).const_mul (-θ)).exp
    convert he.mul hi using 1
    unfold A
    change _ = _ + Real.exp (-θ * t) * (Real.exp (θ * t) * (w t.toNNReal - w 0))
    rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    ring
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hc : Continuous (ouResponse θ w) :=
    (hw.sub continuous_const).sub (continuous_const.mul (hA.comp NNReal.continuous_coe))
  refine ⟨continuous_const.mul hc, fun t => ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg hA.continuousOn
    (f' := fun u : ℝ => ouResponse θ w u.toNNReal)
    (fun u hu => by
      change HasDerivAt A ((w u.toNNReal - w 0) - θ * A (u.toNNReal : ℝ)) u
      rw [Real.coe_toNNReal u hu.1.le]
      exact hd u)
    ((hc.comp continuous_real_toNNReal).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    he, show A 0 = 0 by simp [A]]
  change σ * ((w t - w 0) - θ * A t) = _
  ring

private theorem linear_short_step (hθ : 0 ≤ θ) :
    ∀ M : ℝ, ∃ K : ℝ, ∀ a b h : ℝ, |a| ≤ M → |b| ≤ M → 0 ≤ h → h * K ≤ 1 →
      |(a - h * (θ * a)) - (b - h * (θ * b))| ≤ |a - b| := by
  refine fun _ => ⟨θ, fun a b h _ _ hh hsmall => ?_⟩
  rw [show (a - h * (θ * a)) - (b - h * (θ * b)) = (1 - h * θ) * (a - b) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hsmall)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (mul_nonneg hh hθ))

/-- Euler limits on the same input give pathwise uniqueness. -/
theorem solvesOU_iff (hw : Continuous w) (hθ : 0 ≤ θ) :
    SolvesOU θ σ w x ↔ x = fun t => σ * ouResponse θ w t := by
  have hlim {y : ℝ≥0 → ℝ} (hy : SolvesOU θ σ w y) (t : ℝ≥0) :=
    additive_euler_limit (f := fun z => θ * z) (w := fun s => σ * w s) (x := y)
      (by fun_prop) ⟨hy.1, fun s => by rw [hy.2 s, mul_sub]⟩ (linear_short_step hθ) t
  constructor
  · intro hx
    exact funext fun t => tendsto_nhds_unique (hlim hx t) (hlim (ouResponse_solves hw θ σ) t)
  · rintro rfl
    exact ouResponse_solves hw θ σ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B X : ℝ≥0 → Ω → ℝ}

/-- One full-measure set of Brownian paths admits unique global solutions. -/
theorem ou_existsUnique (hB : IsBrownianReal B P) (hθ : 0 ≤ θ) (σ : ℝ) :
    ∀ᵐ ω ∂P, ∃! x, SolvesOU θ σ (fun t => B t ω) x := by
  filter_upwards [hB.cont] with ω hw
  exact ⟨_, ouResponse_solves hw θ σ, fun _ hx => (solvesOU_iff hw hθ).mp hx⟩

private theorem unit_response (hw : Continuous w) (θ : ℝ) :
    Continuous (ouResponse θ w) ∧ ∀ t : ℝ≥0, ouResponse θ w t = (w t - w 0) -
      ∫ u in (0 : ℝ)..(t : ℝ), θ * ouResponse θ w u.toNNReal := by
  simpa only [SolvesOU, one_mul] using ouResponse_solves hw θ 1

private theorem unit_crossing (hB : IsBrownianReal B P) (hθ : 0 ≤ θ)
    (T : ℝ≥0) (hb : 0 < b) :
    let hit := {ω | ∃ t ≤ T, b ≤ |ouResponse θ (fun s => B s ω) t|}
    NullMeasurableSet hit P ∧ P hit ≤ ENNReal.ofReal ((T : ℝ) / b ^ 2) := by
  let U := fun t ω => ouResponse θ (fun s => B s ω) t
  let step := fun (h : ℝ≥0) (y d : ℝ) => y - (h : ℝ) * (θ * y) + d
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => |U t ω|) :=
    hB.cont.mono fun _ hw => (unit_response hw θ).1.abs
  have hm (t : ℝ≥0) : AEMeasurable (U t) P := by
    let Y := fun (n : ℕ) (ω : Ω) =>
      let h := t / (n : ℝ≥0)
      Stepped.run (step h) 0 (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) n
    refine aemeasurable_of_tendsto_metrizable_ae' (f := Y) (fun n => ?_) ?_
    · let h := t / (n : ℝ≥0)
      exact (Stepped.measurable_run (f := step h) (by unfold step; fun_prop) 0 n).comp_aemeasurable
        (brownian_increment_law hB h).aemeasurable
    · exact hB.cont.mono fun _ hw => additive_euler_limit (f := fun z => θ * z)
        (by fun_prop) (unit_response hw θ) (linear_short_step hθ) t
  refine ⟨nullMeasurableSet_hit (Y := fun t ω => |U t ω|) hc
    (fun t => continuous_abs.measurable.comp_aemeasurable (hm t)), ?_⟩
  refine transfer_of_approximate_breachWithin (Y := fun t ω => |U t ω|) (T := T)
    (q := fun r => (T : ℝ) / r ^ 2) hb hc
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hb.ne'))
    step 0 abs (gaussianReal 0) _ (brownian_increment_law hB) ?_ ?_
  · intro r _ hrb
    filter_upwards [hB.cont] with ω hw
    filter_upwards [additive_euler_approx (f := fun z => θ * z) (by fun_prop)
      (unit_response hw θ) (linear_short_step hθ) T (half_pos (sub_pos.mpr hrb))] with n hn
    intro h A _ k hk
    exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans (hn k hk))
  · intro r hr _ ε hε
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).mul_const θ
    rw [zero_mul] at hlim
    apply Filter.Eventually.frequently
    filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually_lt_const zero_lt_one]
      with n hn hsmall
    let h := T / (n : ℝ≥0)
    have hh : (h : ℝ) * θ ≤ 1 := by
      simpa only [h, NNReal.coe_div, NNReal.coe_natCast] using hsmall.le
    have hlocal (y : ℝ) (_ : |y| < r) : |y - (h : ℝ) * (θ * y)| ≤ |y| := by
      rw [show y - (h : ℝ) * (θ * y) = (1 - (h : ℝ) * θ) * y by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hh)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (mul_nonneg h.coe_nonneg hθ))
    have hu := nonexpanding_breach (g := fun y => y - (h : ℝ) * (θ * y))
      (Stepped.gaussian_twoMoment h) (by fun_prop) hlocal hr n 0
    have heq : (n : ℝ) * (h : ℝ) = T := by
      simp only [h, NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    rw [heq, zero_pow (by decide : 2 ≠ 0), zero_add] at hu
    exact hu.mono (le_add_of_nonneg_right hε.le)

/-- Scaling the unit response gives a bound for any signed volatility. -/
theorem ou_path_safety (hB : IsBrownianReal B P) (hθ : 0 ≤ θ) (σ : ℝ)
    (T : ℝ≥0) (hb : 0 < b) :
    let hit := {ω | ∃ t ≤ T, b ≤ |σ * ouResponse θ (fun s => B s ω) t|}
    NullMeasurableSet hit P ∧ P hit ≤ ENNReal.ofReal (σ ^ 2 * T / b ^ 2) := by
  by_cases hσ : σ = 0
  · simp [hσ, hb.not_ge]
  have hpos := abs_pos.mpr hσ
  have he : {ω | ∃ t ≤ T, b ≤ |σ * ouResponse θ (fun s => B s ω) t|} =
      {ω | ∃ t ≤ T, b / |σ| ≤ |ouResponse θ (fun s => B s ω) t|} := by
    ext ω
    simp only [mem_ofPred_eq, abs_mul, div_le_iff₀' hpos]
  have eq : (T : ℝ) / (b / |σ|) ^ 2 = σ ^ 2 * T / b ^ 2 := by
    rw [div_pow, sq_abs, div_div_eq_mul_div, mul_comm]
  simpa only [he, eq] using unit_crossing hB hθ T (div_pos hb hpos)

/-- A solution agrees with the scaled response on a single full-measure
set for all times. This transports the entire crossing event. -/
theorem ou_safety_of_solution (hB : IsBrownianReal B P) (hθ : 0 ≤ θ)
    (hs : ∀ᵐ ω ∂P, SolvesOU θ σ (fun t => B t ω) (fun t => X t ω))
    (T : ℝ≥0) (hb : 0 < b) :
    let hit := {ω | ∃ t ≤ T, b ≤ |X t ω|}
    NullMeasurableSet hit P ∧ P hit ≤ ENNReal.ofReal (σ ^ 2 * T / b ^ 2) := by
  have heq : {ω | ∃ t ≤ T, b ≤ |X t ω|} =ᵐ[P]
      {ω | ∃ t ≤ T, b ≤ |σ * ouResponse θ (fun s => B s ω) t|} := by
    filter_upwards [hB.cont, hs] with ω hw hx
    have ht (t : ℝ≥0) : X t ω = σ * ouResponse θ (fun s => B s ω) t :=
      congrFun ((solvesOU_iff hw hθ).mp hx) t
    simp only [ht]
  obtain ⟨hm, hp⟩ := ou_path_safety hB hθ σ T hb
  exact ⟨hm.congr heq.symm, (measure_congr heq).trans_le hp⟩

end GimleLean.Probability
