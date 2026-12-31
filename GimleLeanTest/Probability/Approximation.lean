module

public import GimleLean.Probability.SteppedTransfer

/-! Only safe runs need an error estimate. Both the error tolerance and the
mass of exceptional paths decay as 1/n. A subsequence of certificates suffices. -/

@[expose] public section

namespace GimleLeanTest.Probability.Approximation

open Filter MeasureTheory GimleLean.Probability
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

example {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b : ℝ} {q : ℝ → ℝ} (hb : 0 < b)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hq : ContinuousAt q b)
    (A : ℕ → Ω → ℕ → ℝ) (bad : ℕ → Set Ω)
    (herr : ∀ r : ℝ, 0 < r → r < b → ∀ n : ℕ, 0 < n → ∀ ω ∉ bad n,
      (∀ k ≤ n, A n ω k < r) → ∀ k ≤ n,
      Y (k • (T / n)) ω ≤ A n ω k + 1 / n)
    (hbad : ∀ n : ℕ, 0 < n → P (bad n) ≤ ENNReal.ofReal (1 / n))
    (hgrid : ∀ r : ℝ, 0 < r → r < b → ∃ᶠ n : ℕ in atTop,
      P {ω | ∃ k ≤ n, r ≤ A n ω k} ≤ ENNReal.ofReal (q r))
    (hpos : ∀ r, 0 < r → r < b → 0 ≤ q r) :
    P {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ ENNReal.ofReal (q b) := by
  refine grid_transfer_of_approximation hb hc hq A (fun _ => bad) ?_ ?_
  · intro r hr hrb
    apply ae_of_all
    intro ω
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const
        (half_pos (sub_pos.mpr hrb))] with n hn hsmall
    intro hout hsafe k hk
    exact (herr r hr hrb n hn ω hout hsafe k hk).trans (add_le_add le_rfl hsmall.le)
  · intro r hr hrb ε hε
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hε
    refine ((hgrid r hr hrb).and_eventually
      ((eventually_gt_atTop (0 : ℕ)).and hsmall)).mono ?_
    rintro n ⟨hcert, hn, he⟩
    rw [ENNReal.ofReal_add (hpos r hr hrb) hε.le]
    exact add_le_add hcert
      ((hbad n hn).trans (ENNReal.ofReal_le_ofReal he.le))

/--
info: 'GimleLean.Probability.grid_transfer_of_approximation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grid_transfer_of_approximation

/--
info: 'GimleLean.Probability.transfer_of_approximate_breachWithin'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms transfer_of_approximate_breachWithin

/--
info: 'GimleLean.Probability.nonexpanding_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms nonexpanding_breach

end GimleLeanTest.Probability.Approximation
