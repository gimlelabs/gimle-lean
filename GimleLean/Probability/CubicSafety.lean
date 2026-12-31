/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianIncrements
public import GimleLean.Probability.CubicEuler
public import GimleLean.Probability.SteppedTransfer

/-!
# Continuous safety for the cubic diffusion

Starting from zero, the equation dX = −X³ dt + dB has a pathwise unique
continuous solution for almost every Brownian path. By time T its probability
of reaching radius b is at most T/b². The Euler approximation and the solution
use the same Brownian increments. The finite proof controls the drift of the
square only before exit. No bound on moments of the unrestricted Euler
approximation is used.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GimleLean.Probability

/-- At step size h with h r² ≤ 2 the noiseless cubic step moves no further
from zero inside radius r. The stopped square pays at most h per step. -/
theorem cubic_euler_breach {h : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hsmall : (h : ℝ) * r ^ 2 ≤ 2) (n : ℕ) :
    Stepped.BreachWithin (fun x d : ℝ => x - (h : ℝ) * x ^ 3 + d) 0
      (gaussianReal 0 h) n (fun x => |x| < r) (n * (h : ℝ) / r ^ 2) := by
  have hlocal (x : ℝ) (hx : |x| < r) : |x - (h : ℝ) * x ^ 3| ≤ |x| := by
    have hx₂ : x ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (hx.le.trans (le_abs_self r))
    have hup := (mul_le_mul_of_nonneg_left hx₂ h.coe_nonneg).trans hsmall
    have hlow := mul_nonneg h.coe_nonneg (sq_nonneg x)
    rw [show x - (h : ℝ) * x ^ 3 = x * (1 - (h : ℝ) * x ^ 2) by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (abs_le.mpr ⟨by linarith, by linarith⟩)
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using
    nonexpanding_breach (g := fun x => x - (h : ℝ) * x ^ 3)
      (Stepped.gaussian_twoMoment h) (by fun_prop) hlocal hr n 0

/-- Each fixed lower radius admits the same T/r² certificate on every
sufficiently fine grid. -/
theorem cubic_grid_breach (T : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, let h := T / (n : ℝ≥0)
      Stepped.BreachWithin (fun x d : ℝ => x - (h : ℝ) * x ^ 3 + d) 0
        (gaussianReal 0 h) n (fun x => |x| < r) ((T : ℝ) / r ^ 2) := by
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).mul_const (r ^ 2)
  rw [zero_mul] at hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 2)] with n hn hsmall
  have hh : ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) * r ^ 2 ≤ 2 := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    exact hsmall.le
  have h := cubic_euler_breach hr hh n
  have heq : (n : ℝ) * ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) = T := by
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ (by positivity)]
  rw [heq] at h
  exact h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B X : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- Assemble the pathwise solutions for any Brownian driver. Each coordinate
is almost everywhere measurable for any choice of version. -/
theorem exists_cubic_process (hB : IsBrownianReal B P) :
    ∃ X : ℝ≥0 → Ω → ℝ, ∀ᵐ ω ∂P, SolvesCubic (fun t => B t ω) (fun t => X t ω) := by
  classical
  let path (ω : Ω) : ℝ≥0 → ℝ :=
    if h : Continuous (fun t => B t ω) then (exists_solvesCubic h).choose else 0
  refine ⟨fun t ω => path ω t, ?_⟩
  filter_upwards [hB.cont] with ω hw
  change SolvesCubic _ (path ω)
  rw [show path ω = _ from dite_eq_left hw]
  exact (exists_solvesCubic hw).choose_spec

/-- The Brownian input law and convergence at the last mark give almost
everywhere measurable solution coordinates, even for an arbitrary version. -/
theorem cubic_aemeasurable (hB : IsBrownianReal B P)
    (hs : ∀ᵐ ω ∂P, SolvesCubic (fun t => B t ω) (fun t => X t ω)) (t : ℝ≥0) :
    AEMeasurable (X t) P := by
  let Y := fun (n : ℕ) (ω : Ω) =>
    let h := t / (n : ℝ≥0)
    Stepped.run (fun y d : ℝ => y - (h : ℝ) * y ^ 3 + d) 0
      (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) n
  refine aemeasurable_of_tendsto_metrizable_ae' (f := Y) (fun n => ?_)
    (hs.mono fun _ h => cubic_euler_limit h t)
  let h := t / (n : ℝ≥0)
  exact (Stepped.measurable_run (f := fun y d : ℝ => y - (h : ℝ) * y ^ 3 + d)
    (by fun_prop) 0 n).comp_aemeasurable (brownian_increment_law hB h).aemeasurable

/-- For the nonlinear diffusion dX = −X³ dt + dB from zero, the event of
touching either barrier by time T is null measurable and has probability
at most T/b². -/
theorem cubic_safety (hB : IsBrownianReal B P)
    (hs : ∀ᵐ ω ∂P, SolvesCubic (fun t => B t ω) (fun t => X t ω))
    (T : ℝ≥0) (hb : 0 < b) :
    let hit := {ω | ∃ t ≤ T, b ≤ |X t ω|}
    NullMeasurableSet hit P ∧ P hit ≤ ENNReal.ofReal ((T : ℝ) / b ^ 2) := by
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => |X t ω|) := hs.mono fun _ h => h.1.abs
  refine ⟨nullMeasurableSet_hit (Y := fun t ω => |X t ω|) hc
    (fun t => continuous_abs.measurable.comp_aemeasurable (cubic_aemeasurable hB hs t)), ?_⟩
  refine transfer_of_approximate_breachWithin (Y := fun t ω => |X t ω|) (T := T)
    (q := fun r => (T : ℝ) / r ^ 2) hb hc
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hb.ne'))
    (fun h x d => x - (h : ℝ) * x ^ 3 + d) 0 abs (gaussianReal 0) _
    (brownian_increment_law hB) ?_ ?_
  · intro r _ hrb
    filter_upwards [hs] with ω hw
    filter_upwards [cubic_euler_approx hw T (half_pos (sub_pos.mpr hrb))] with n hn
    intro h A _ k hk
    exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans (hn k hk))
  · intro r hr _ ε hε
    exact (cubic_grid_breach T hr).frequently.mono fun _ hn =>
      hn.mono (le_add_of_nonneg_right hε.le)

end GimleLean.Probability
