/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.Contraction
public import GimleLean.Probability.GridTransfer

/-!
# From a stepped certificate to a continuous crossing bound

A model supplies a coupling separately for each mesh. The law of its input sequence
must be the full product law used by the discrete proof. Matching single-time
marginals alone cannot transport an event about several observations.

It suffices for the monitored output at each grid point to be bounded above by
the score on the discrete state. Thus the state can include auxiliary variables,
and paths on different meshes need no common input sequence. Numerical schemes
can use the approximate variant, which allows a vanishing one-sided error.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GimleLean.Probability

open Stepped

variable {Ω S D : Type*} [MeasurableSpace Ω] [MeasurableSpace D] {P : Measure Ω}

/-- Pull a bound on a finite run back to any event that forces a breach of that run
almost surely. This uses the joint input law and also bounds outer measure. -/
theorem Stepped.BreachWithin.measure_le {f : S → D → S} {x₀ : S} {law : Measure D}
    {n : ℕ} {safe : S → Prop} {q : ℝ} {input : Ω → ℕ → D} {event : Set Ω}
    (h : BreachWithin f x₀ law n safe q) (hlaw : HasLaw input (pathMeasure law) P)
    (hforces : ∀ᵐ ω ∂P, ω ∈ event → ∃ k ≤ n, ¬ safe (run f x₀ (input ω) k)) :
    P event ≤ ENNReal.ofReal q := by
  let bad := {d : ℕ → D | ∃ k ≤ n, ¬ safe (run f x₀ d k)}
  calc
    P event ≤ P (input ⁻¹' bad) := measure_mono_ae hforces
    _ ≤ P.map input bad := Measure.le_map_apply hlaw.aemeasurable bad
    _ = pathMeasure law bad := by rw [hlaw.map_eq]
    _ ≤ ENNReal.ofReal q := h.2.2

/-- A coupled numerical scheme can certify a continuous crossing bound. For
each lower radius, on almost every path and all sufficiently fine meshes,
only a run that stays below that radius needs a one-sided error bound.
The finite certificates may hold on a subsequence and carry vanishing slack.
Each input sequence has the full product law for its own spacing. -/
theorem transfer_of_approximate_breachWithin {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b : ℝ}
    {q : ℝ → ℝ} (hb : 0 < b) (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hq : ContinuousAt q b)
    (step : ℝ≥0 → S → D → S) (x₀ : S) (score : S → ℝ)
    (law : ℝ≥0 → Measure D) (input : ℝ≥0 → Ω → ℕ → D)
    (hlaw : ∀ h, HasLaw (input h) (pathMeasure (law h)) P)
    (happrox : ∀ r : ℝ, 0 < r → r < b → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      let h := T / (n : ℝ≥0)
      let A := fun k => score (run (step h) x₀ (input h ω) k)
      (∀ k ≤ n, A k < r) → ∀ k ≤ n, Y (k • h) ω ≤ A k + (b - r) / 2)
    (hbreach : ∀ r : ℝ, 0 < r → r < b → ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      BreachWithin (step (T / n)) x₀ (law (T / n)) n (fun x => score x < r) (q r + ε)) :
    P {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ ENNReal.ofReal (q b) := by
  refine grid_transfer_of_approximation hb hc hq
    (fun n ω k => score (run (step (T / n)) x₀ (input (T / n) ω) k)) (fun _ _ => ∅) ?_ ?_
  · intro r hr hrb
    filter_upwards [happrox r hr hrb] with ω hw
    filter_upwards [hw] with n hn
    exact fun _ => hn
  · intro r hr hrb ε hε
    refine (hbreach r hr hrb ε hε).mono fun n hn => ?_
    rw [measure_empty, add_zero]
    apply hn.measure_le (hlaw (T / n))
    exact ae_of_all _ fun _ ⟨k, hk, hit⟩ => ⟨k, hk, not_lt.mpr hit⟩

/-- A family of stepped breach bounds implies a continuous-time bound including
touches of the barrier. For each spacing, the entire input sequence has the
product law. Score domination is needed only through the last sample.
The risk bound must be continuous at the requested positive threshold. -/
theorem transfer_of_breachWithin {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b : ℝ} {q : ℝ → ℝ}
    (hb : 0 < b) (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hq : ContinuousAt q b)
    (step : ℝ≥0 → S → D → S) (x₀ : S) (score : S → ℝ)
    (law : ℝ≥0 → Measure D) (input : ℝ≥0 → Ω → ℕ → D)
    (hlaw : ∀ h, HasLaw (input h) (pathMeasure (law h)) P)
    (hbound : ∀ n : ℕ, 0 < n → ∀ᵐ ω ∂P, ∀ k ≤ n,
      Y (k • (T / n)) ω ≤ score (run (step (T / n)) x₀ (input (T / n) ω) k))
    (hbreach : ∀ r : ℝ, 0 < r → r < b → ∀ n : ℕ, 0 < n →
      BreachWithin (step (T / n)) x₀ (law (T / n)) n (fun x => score x < r) (q r)) :
    P {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ ENNReal.ofReal (q b) := by
  apply grid_transfer hb hc hq
  intro r hr hrb n hn
  apply (hbreach r hr hrb n hn).measure_le (hlaw (T / n))
  filter_upwards [hbound n hn] with ω hω
  rintro ⟨k, hk, hit⟩
  exact ⟨k, hk, not_lt.mpr (hit.trans (hω k hk))⟩

/-- A continuous process with exact scalar contractive transitions has a uniform
exit bound. Its grid innovations may have any centred law with second moment at
most `rate * h`, independently repeated on each fixed mesh of spacing `h`. -/
theorem contraction_safety {X : ℝ≥0 → Ω → ℝ} {x₀ rate b : ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (h₀ : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (a : ℝ≥0 → ℝ) (law : ℝ≥0 → Measure ℝ) (ha : ∀ h, |a h| ≤ 1)
    (hlaw : ∀ h : ℝ≥0, HasLaw (fun ω (k : ℕ) =>
      X ((k + 1) • h) ω - a h * X (k • h) ω) (pathMeasure (law h)) P)
    (hv : ∀ h : ℝ≥0, ∃ v, TwoMomentLaw (law h) v ∧ v ≤ rate * h)
    (T : ℝ≥0) (hb : 0 < b) :
    P {ω | ∃ t ≤ T, b ≤ |X t ω|} ≤ ENNReal.ofReal ((x₀ ^ 2 + rate * T) / b ^ 2) := by
  refine transfer_of_breachWithin (Y := fun t ω => |X t ω|) (T := T)
    (q := fun r => (x₀ ^ 2 + rate * T) / r ^ 2) hb
    (hc.mono fun _ h => h.abs) (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero _ hb.ne')) (fun h x d => a h * x + d) x₀ abs law _ hlaw ?_ ?_
  · intro n _
    filter_upwards [h₀] with ω hx
    intro k hk
    clear hk
    generalize T / (n : ℝ≥0) = h
    suffices heq : run (fun x d => a h * x + d) x₀
        (fun i : ℕ => X ((i + 1) • h) ω - a h * X (i • h) ω) k = X (k • h) ω by
      exact le_of_eq (congrArg abs heq.symm)
    induction k with
    | zero => simp [hx]
    | succ k ih => rw [run_succ, ih, add_sub_cancel]
  · intro r hr _ n hn
    obtain ⟨v, hmoment, hrate⟩ := hv (T / n)
    refine (contraction_breach hmoment (ha _) hr n x₀).mono ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg r)
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg n)).trans ?_)
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_left_comm, mul_div_cancel₀ _ (by positivity)]

end GimleLean.Probability
