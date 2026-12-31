module

public import GimleLean.Probability.TimeEnergy

/-! Freezing a drift with no time elapsed and with zero drift. -/

@[expose] public section

namespace GimleLeanTest.Probability.TimeEnergy

open MeasureTheory GimleLean.Probability
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

example (H : ℝ≥0 → Ω → ℝ) (hm : Measurable fun p : ℝ × Ω => H p.1.toNNReal p.2)
    (c : Ω → ℝ) (hc : MemLp c 2 P) :
    MemLp (fun ω => (∫ u in Set.Ioc (0 : ℝ) 0, H u.toNNReal ω) - c ω * 0) 2 P :=
  (time_energy_sub_random_le (H := H) hm 0 (by simp) hc).1

/-- The frozen value may depend on the same outcome as the drift.
No independence assumption is needed. -/
example (H : ℝ≥0 → Ω → ℝ) (hm : Measurable fun p : ℝ × Ω => H p.1.toNNReal p.2)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞)
    (h₀ : MemLp (H 0) 2 P) :
    (∫⁻ ω, ‖(∫ u in Set.Ioc (0 : ℝ) 1, H u.toNNReal ω) - H 0 ω‖ₑ ^ 2 ∂P) ≤
      ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖H u.toNNReal ω - H 0 ω‖ₑ ^ 2) ∂P := by
  simpa using (time_energy_sub_random_le (H := H) hm 1 (by simpa using hE) h₀).2

/-- The factor two from the horizon remains when freezing at one. -/
example (H : ℝ≥0 → Ω → ℝ) (hm : Measurable fun p : ℝ × Ω => H p.1.toNNReal p.2)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) 2, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞) :
    (∫⁻ ω, ‖(∫ u in Set.Ioc (0 : ℝ) 2, H u.toNNReal ω) - 2‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) 2, ‖H u.toNNReal ω - 1‖ₑ ^ 2) ∂P := by
  simpa using (time_energy_sub_le (H := H) hm 2 (by simpa using hE) 1).2

/-- With zero drift and a unit frozen value the squared error is one
on the unit interval, attaining the bound. -/
example :
    (∫⁻ _ω, ‖(∫ _u in Set.Ioc (0 : ℝ) 1, (0 : ℝ)) - 1 * (1 : ℝ)‖ₑ ^ 2 ∂P) =
      (1 : ℝ≥0∞) * ∫⁻ _ω, (∫⁻ _u in Set.Ioc (0 : ℝ) 1, ‖(0 : ℝ) - 1‖ₑ ^ 2) ∂P := by
  simp [Real.volume_Ioc]

/--
info: 'GimleLean.Probability.time_energy_sub_random_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms time_energy_sub_random_le

/--
info: 'GimleLean.Probability.time_energy_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms time_energy_sub_le

end GimleLeanTest.Probability.TimeEnergy
