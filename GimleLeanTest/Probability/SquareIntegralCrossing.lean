module

public import GimleLean.Probability.SquareIntegralCrossing

/-! The continuous compensated square at unit time. -/

@[expose] public section

namespace GimleLeanTest.Probability.SquareIntegralCrossing

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

open scoped ENNReal

example (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    P {ω | ∃ t ≤ (1 : ℝ≥0), 2 ≤ |B t ω ^ 2 - (t : ℝ)|} ≤ ENNReal.ofReal (1 / 2) := by
  have he := compensated_square_crossing hB hm 1 (b := 2) (by norm_num)
  norm_num at he ⊢
  exact he

example (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    {Y : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hv : ∀ t, Y t =ᵐ[P] ⇑(itoIntegral hB.toIsPreBrownianReal
      (brownianIntegrand hB.toIsPreBrownianReal t))) :
    let hit := {ω | ∃ t ≤ (1 : ℝ≥0), 1 ≤ |Y t ω|}
    NullMeasurableSet hit P ∧ P hit ≤ ENNReal.ofReal (1 / 2) := by
  have he := brownian_integral_crossing hB hm hc hv 1 (b := 1) zero_lt_one
  norm_num at he ⊢
  exact he

/--
info: 'GimleLean.Probability.brownian_increment_square_stats'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_increment_square_stats

/--
info: 'GimleLean.Probability.compensated_square_crossing'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms compensated_square_crossing

/--
info: 'GimleLean.Probability.square_integral_crossing'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms square_integral_crossing

/--
info: 'GimleLean.Probability.brownian_integral_crossing'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms brownian_integral_crossing

end GimleLeanTest.Probability.SquareIntegralCrossing
