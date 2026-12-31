module

public import GimleLean.Probability.SteppedTransfer

/-! The threshold must be approached from below. A continuous path can touch
one at the midpoint and miss it on every odd grid. -/

@[expose] public section

namespace GimleLeanTest.Probability.SteppedTransfer

open Filter MeasureTheory GimleLean.Probability
open scoped NNReal

/-- A deterministic path with an isolated maximum. -/
noncomputable def tent (t : ℝ≥0) : ℝ := 1 - |2 * (t : ℝ) - 1|

example : Continuous tent := by unfold tent; fun_prop

example : ∃ t : ℝ≥0, t ≤ 1 ∧ 1 ≤ tent t :=
  ⟨1 / 2, by norm_num, by norm_num [tent]⟩

/-- Arbitrarily fine odd grids do not see the exact touch. -/
theorem missed_touch (m k : ℕ) :
    tent (k • ((1 : ℝ≥0) / ((2 * m + 1 : ℕ) : ℝ≥0))) < 1 := by
  have hn : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  apply sub_lt_self
  apply abs_pos.mpr
  rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
    NNReal.coe_natCast, ← mul_assoc, ← mul_div_assoc, mul_one]
  intro hz
  have heq := (div_eq_iff hn.ne').mp (sub_eq_zero.mp hz)
  rw [one_mul] at heq
  have : 2 * k = 2 * m + 1 := by exact_mod_cast heq
  omega

/-- A proof on dyadic grids alone suffices, even if it pays an additional
probability of 1/m at refinement level m. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b : ℝ} {q : ℝ → ℝ} (hb : 0 < b)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hq : ContinuousAt q b)
    (hdyadic : ∀ r : ℝ, 0 < r → r < b → ∀ m : ℕ, 0 < m →
      P {ω | ∃ k ≤ 2 ^ m, r ≤ Y (k • (T / ((2 ^ m : ℕ) : ℝ≥0))) ω} ≤
        ENNReal.ofReal (q r + 1 / m)) :
    P {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ ENNReal.ofReal (q b) := by
  apply grid_transfer_of_frequently hb hc hq
  intro r hr hrb ε hε
  apply frequently_atTop.mpr
  intro n
  obtain ⟨m, hm, hmn, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_ge_atTop n).and
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hε))).exists
  exact ⟨2 ^ m, hmn.trans m.lt_two_pow_self.le, (hdyadic r hr hrb m hm).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hsmall.le))⟩

/--
info: 'GimleLean.Probability.grid_transfer_of_frequently'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grid_transfer_of_frequently

/--
info: 'GimleLean.Probability.grid_transfer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grid_transfer

/--
info: 'GimleLean.Probability.nullMeasurableSet_hit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms nullMeasurableSet_hit

/--
info: 'GimleLean.Probability.Stepped.BreachWithin.measure_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Stepped.BreachWithin.measure_le

/--
info: 'GimleLean.Probability.transfer_of_breachWithin'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms transfer_of_breachWithin

/--
info: 'GimleLean.Probability.contraction_breach'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contraction_breach

/--
info: 'GimleLean.Probability.contraction_safety'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contraction_safety

end GimleLeanTest.Probability.SteppedTransfer
