/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.DampedEuler

/-!
# Crossing bounds for a damped exponential

For G(t) = exp(B(t) − 3t/2), the Euler estimate gives a bound independent
of the horizon. An increasing union over integer horizons gives the
corresponding bound on the half-line for any process with such estimates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace GimleLean.Probability

open Stepped

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- The exact trajectory is almost surely continuous. -/
theorem damped_continuous (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (fun t => dampedPath B t ω) := by
  filter_upwards [hB.cont] with ω hw
  unfold dampedPath dampedFactor geometricFactor
  fun_prop

/-- For sufficiently many steps the mesh is at most one, as needed
for the prefix estimate. -/
theorem eventually_small_grid (T : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) ≤ 1 := by
  simp only [NNReal.coe_div, NNReal.coe_natCast]
  exact (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually
    (ge_mem_nhds zero_lt_one)

/-- The exact process has a null-measurable crossing event. -/
theorem damped_hit_nullMeasurable (hB : IsBrownianReal B P) (T : ℝ≥0) (b : ℝ) :
    NullMeasurableSet {ω | ∃ t ≤ T, b ≤ |dampedPath B t ω|} P := by
  refine nullMeasurableSet_hit (Y := fun t ω => |dampedPath B t ω|)
    ((damped_continuous hB).mono fun _ h => h.abs) ?_
  intro t
  have hm : Measurable (fun x => |dampedFactor t x|) := by
    unfold dampedFactor geometricFactor
    fun_prop
  exact hm.comp_aemeasurable (hB.toIsPreBrownianReal.aemeasurable t)

/-- Continuous monitoring, including a touch between grid marks. -/
theorem damped_safety (hB : IsBrownianReal B P) (T : ℝ≥0) (hb : 0 < b) :
    P {ω | ∃ t ≤ T, b ≤ |dampedPath B t ω|} ≤
      ENNReal.ofReal (1 / b ^ 2) := by
  refine grid_transfer_of_stochastic_error (T := T)
    (q := fun r => 1 / r ^ 2) hb (damped_continuous hB)
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hb.ne'))
    (fun _ _ _ => by positivity) (fun n ω k =>
      let h := T / (n : ℝ≥0)
      run (fun x d => x + -x * (h : ℝ) + x * d) 1
        (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k) ?_ ?_
  · intro r hr _
    apply Eventually.frequently
    filter_upwards [eventually_small_grid T] with n hn
    apply (damped_breach (gaussian_twoMoment _) hn hr n).measure_le (brownian_increment_law hB (T / n))
    exact ae_of_all _ fun _ ⟨k, hk, hhit⟩ => ⟨k, hk, not_lt.mpr hhit⟩
  · intro δ hδ
    exact ⟨_, tendsto_const_div_atTop_nhds_zero_nat (dampedGridCost T / δ ^ 2),
      damped_grid_error hB T hδ⟩

/-- A horizon-independent bound also controls an eventual hit on the
whole half-line. The event is the increasing union over integer horizons. -/
theorem hit_ever_of_uniform_bound {Y : ℝ≥0 → Ω → ℝ} {q : ℝ≥0∞}
    (hm : ∀ T : ℝ≥0, NullMeasurableSet {ω | ∃ t ≤ T, b ≤ Y t ω} P)
    (hu : ∀ T : ℝ≥0, P {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ q) :
    NullMeasurableSet {ω | ∃ t, b ≤ Y t ω} P ∧ P {ω | ∃ t, b ≤ Y t ω} ≤ q := by
  let hit (n : ℕ) := {ω | ∃ t ≤ (n : ℝ≥0), b ≤ Y t ω}
  have hmono : Monotone hit := by
    rintro m n hmn ω ⟨t, ht, h⟩
    exact ⟨t, ht.trans (Nat.cast_le.mpr hmn), h⟩
  have he : {ω | ∃ t, b ≤ Y t ω} = ⋃ n, hit n := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, t, hn, ht⟩
    · rintro ⟨n, t, _, ht⟩
      exact ⟨t, ht⟩
  rw [he, hmono.measure_iUnion]
  exact ⟨.iUnion fun n => hm n, iSup_le fun n => hu n⟩

end GimleLean.Probability
