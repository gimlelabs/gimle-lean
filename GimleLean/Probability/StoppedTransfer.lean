/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.StochasticError

/-!
# A stopped comparison on a bounded state domain

A reference scheme and a numerical scheme share the same inputs. Freeze
both registers at their first exit from the open box. This includes the
step that causes exit, even with arbitrarily large overshoot. Local second
moments suffice for a maximal error bound on that stopped pair.

On a safe numerical prefix, a small stopped error keeps the reference
inside the box too. The comparison can therefore be used with a reference
that approximates a continuous process only on such prefixes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace GimleLean.Probability

namespace Stepped

variable {D : Type*} {f g : ℝ → D → ℝ} {b r δ : ℝ}

/-- The pair stops at the first mark where either absolute value reaches b. -/
noncomputable def stoppedPair (b : ℝ) (f g : ℝ → D → ℝ) :
    ℝ × ℝ → D → ℝ × ℝ :=
  stopped (fun p d => (f p.1 d, g p.2 d))
    (fun p => ENNReal.ofReal (max |p.1| |p.2|)) (ENNReal.ofReal b)

/-- A safe numerical prefix and an accurate stopped pair imply that
both *unstopped* registers are still inside the comparison domain. -/
theorem stopped_pair_agrees (hb : 0 < b) (hgap : r + δ ≤ b)
    {x₀ : ℝ} {d : ℕ → D} {n : ℕ}
    (hy : ∀ k ≤ n, |run g x₀ d k| < r)
    (he : ∀ k ≤ n, let p := run (stoppedPair b f g) (x₀, x₀) d k
      |p.1 - p.2| < δ) :
    ∀ k ≤ n, |run f x₀ d k| < b ∧ |run f x₀ d k - run g x₀ d k| < δ := by
  have hd : 0 < δ := (abs_nonneg _).trans_lt (he 0 (Nat.zero_le _))
  have ha (k : ℕ) (hk : k ≤ n) :
      run (stoppedPair b f g) (x₀, x₀) d k = (run f x₀ d k, run g x₀ d k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have h := he k hk'
      dsimp only at h
      rw [ih hk'] at h
      have hx : |run f x₀ d k| < b := by
        have htri := abs_sub_abs_le_abs_sub (run f x₀ d k) (run g x₀ d k)
        linarith [hy k hk']
      have hm : max |run f x₀ d k| |run g x₀ d k| < b :=
        max_lt hx ((hy k hk').trans_le (by linarith))
      rw [run_succ, ih hk', run_succ, run_succ]
      unfold stoppedPair
      rw [stopped_of_not_le (h := not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hm))
        (V := fun p : ℝ × ℝ => ENNReal.ofReal (max |p.1| |p.2|))
        (x := (run f x₀ d k, run g x₀ d k))]
  intro k hk
  have h := he k hk
  dsimp only at h
  rw [ha k hk] at h
  refine ⟨?_, h⟩
  have htri := abs_sub_abs_le_abs_sub (run f x₀ d k) (run g x₀ d k)
  linarith [hy k hk]

/-- A local mean-square estimate, required only strictly inside the box. -/
def LocalComparison [MeasurableSpace D] (law : Measure D) (f g : ℝ → D → ℝ)
    (b L C h : ℝ) : Prop :=
  ∀ x y, |x| < b → |y| < b →
    Integrable (fun d => (f x d - g y d) ^ 2) law ∧
    (∫ d, (f x d - g y d) ^ 2 ∂law) ≤ (1 + L * h) * (x - y) ^ 2 + C * h ^ 2

/-- An explicit O(1/n) error probability through the exit mark. No growth
or integrability assumption is needed on either transition outside the box. -/
theorem stopped_pair_error [MeasurableSpace D] {law : Measure D} [IsProbabilityMeasure law]
    (hf : Measurable (fun p : ℝ × D => f p.1 p.2))
    (hg : Measurable (fun p : ℝ × D => g p.1 p.2))
    {L C T : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hT : 0 ≤ T) (hb : 0 < b)
    (x₀ : ℝ) (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hloc : LocalComparison law f g b L C (T / n)) :
    BreachWithin (stoppedPair b f g) (x₀, x₀) law n (fun p => |p.1 - p.2| < δ)
      (C * T ^ 2 * Real.exp (L * T) / δ ^ 2 / n) := by
  let h := T / n
  let V := fun p : ℝ × ℝ => ENNReal.ofReal (max |p.1| |p.2|)
  have hh : 0 ≤ h := by unfold h; positivity
  have hm : Measurable (fun p : (ℝ × ℝ) × D => stoppedPair b f g p.1 p.2) :=
    measurable_stopped ((hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (hg.comp (measurable_fst.snd.prodMk measurable_snd)))
      (show Measurable V by unfold V; fun_prop) _
  have hρ : 1 ≤ 1 + L * h := le_add_of_nonneg_right (by positivity)
  have hβ : 0 ≤ C * h ^ 2 := by positivity
  refine BreachWithin.mono (sq_drift_cost_le hL hC hT hδ hn) ?_
  have hinit : (fun p : ℝ × ℝ => p.1 - p.2) (x₀, x₀) = 0 := sub_self _
  rw [← hinit]
  refine error_breach_of_sq_drift (law := law) (f := stoppedPair b f g) (err := fun p => p.1 - p.2) hm (by fun_prop)
    hρ hβ hδ ?_ (x₀, x₀) n
  intro p _
  by_cases hv : ENNReal.ofReal b ≤ ENNReal.ofReal (max |p.1| |p.2|)
  · unfold stoppedPair
    simp only [stopped_of_le (V := fun q : ℝ × ℝ => ENNReal.ofReal (max |q.1| |q.2|))
      (x := p) hv]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    exact (le_mul_of_one_le_left (sq_nonneg _) hρ).trans (le_add_of_nonneg_right hβ)
  · have hs := (ENNReal.ofReal_lt_ofReal_iff hb).mp (lt_of_not_ge hv)
    unfold stoppedPair
    simp only [stopped_of_not_le (V := fun q : ℝ × ℝ => ENNReal.ofReal (max |q.1| |q.2|))
      (x := p) hv]
    exact hloc p.1 p.2 (max_lt_iff.mp hs).1 (max_lt_iff.mp hs).2

end Stepped

open Stepped

/-- Transfer a numerical prefix certificate through a stopped coupling.
The comparison hypothesis can be restricted to sufficiently fine grids.
Only paths where the reference stays in the box need pathwise accuracy. -/
theorem stopped_grid_transfer {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b L C : ℝ} {q : ℝ → ℝ}
    (hb : 0 < b) (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hq : ContinuousAt q b) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (ref approx : ℝ≥0 → ℝ → D → ℝ) (x₀ : ℝ) (law : ℝ≥0 → Measure D)
    (input : ℝ≥0 → Ω → ℕ → D) (hlaw : ∀ h, HasLaw (input h) (pathMeasure (law h)) P)
    (hf : ∀ h, Measurable (fun p : ℝ × D => ref h p.1 p.2))
    (hg : ∀ h, Measurable (fun p : ℝ × D => approx h p.1 p.2))
    (hpath : ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      let h := T / (n : ℝ≥0)
      let X := run (ref h) x₀ (input h ω)
      (∀ k ≤ n, |X k| < b) → ∀ k ≤ n, |Y (k • h) ω - X k| ≤ δ)
    (hloc : ∀ᶠ n : ℕ in atTop, let h := T / (n : ℝ≥0)
      LocalComparison (law h) (ref h) (approx h) b L C h)
    (hcert : ∀ r : ℝ, 0 < r → r < b → ∃ᶠ n : ℕ in atTop, let h := T / (n : ℝ≥0)
      BreachWithin (approx h) x₀ (law h) n (fun x => |x| < r) (q r)) :
    P {ω | ∃ t ≤ T, b ≤ |Y t ω|} ≤ ENNReal.ofReal (q b) := by
  let A (n : ℕ) (ω : Ω) :=
    let h := T / (n : ℝ≥0)
    run (approx h) x₀ (input h ω)
  let pair (n : ℕ) (ω : Ω) :=
    let h := T / (n : ℝ≥0)
    run (stoppedPair b (ref h) (approx h)) (x₀, x₀) (input h ω)
  refine grid_transfer_of_approximation (Y := fun t ω => |Y t ω|) (T := T) hb
    (hc.mono fun _ h => h.abs) hq (fun n ω k => |A n ω k|)
    (fun r n => {ω | ∃ k ≤ n, (b - r) / 4 ≤ |(pair n ω k).1 - (pair n ω k).2|}) ?_ ?_
  · intro r hr hrb
    filter_upwards [hpath ((b - r) / 4) (by linarith)] with ω hw
    filter_upwards [hw] with n hn
    intro hgood hsafe
    let h := T / (n : ℝ≥0)
    have ha := stopped_pair_agrees (f := ref h) (g := approx h) (δ := (b - r) / 4)
      (x₀ := x₀) (d := input h ω) (n := n) hb (by linarith) hsafe
      (fun k hk => lt_of_not_ge fun hge => hgood ⟨k, hk, hge⟩)
    intro k hk
    have hu := abs_sub_le (Y (k • h) ω) (run (ref h) x₀ (input h ω) k) (A n ω k)
    have hv := abs_sub_abs_le_abs_sub (Y (k • h) ω) (A n ω k)
    have he : |run (ref h) x₀ (input h ω) k - A n ω k| < (b - r) / 4 := (ha k hk).2
    have hp : |Y (k • h) ω - run (ref h) x₀ (input h ω) k| ≤ (b - r) / 4 :=
      hn (fun i hi => (ha i hi).1) k hk
    change |Y (k • h) ω| ≤ |A n ω k| + (b - r) / 2
    linarith
  · intro r hr hrb ε hε
    let δ := (b - r) / 4
    have hδ : 0 < δ := by unfold δ; linarith
    have hcost := (tendsto_const_div_atTop_nhds_zero_nat
      (C * (T : ℝ) ^ 2 * Real.exp (L * T) / δ ^ 2)).eventually_lt_const hε
    refine ((hcert r hr hrb).and_eventually
      (hloc.and ((eventually_gt_atTop (0 : ℕ)).and hcost))).mono ?_
    rintro n ⟨hn, hu, hn₀, hsmall⟩
    let h := T / (n : ℝ≥0)
    have : IsProbabilityMeasure (law h) := hn.1
    have he := stopped_pair_error (law := law h) (hf h) (hg h) hL hC T.coe_nonneg
      hb x₀ hδ hn₀ (by simpa only [NNReal.coe_div, NNReal.coe_natCast] using hu)
    rw [ENNReal.ofReal_add hn.2.1 hε.le]
    refine add_le_add (hn.measure_le (hlaw h) ?_)
      ((he.measure_le (hlaw h) ?_).trans (ENNReal.ofReal_le_ofReal hsmall.le))
    · exact ae_of_all _ fun _ ⟨k, hk, hh⟩ => ⟨k, hk, not_lt.mpr hh⟩
    · exact ae_of_all _ fun _ ⟨k, hk, hh⟩ => ⟨k, hk, not_lt.mpr hh⟩

end GimleLean.Probability
