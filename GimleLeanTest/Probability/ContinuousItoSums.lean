module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import GimleLean.Probability.ContinuousItoSums

/-! Approximation of continuous adapted processes. -/

@[expose] public section

namespace GimleLeanTest.Probability.ContinuousItoSums

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A delayed, bounded Brownian observation uses the past at half the time. -/
example (hB : IsBrownianReal B P) (T : ℝ≥0) (hm : ∀ t, Measurable (B t)) :
    ∃ X : itoSpace B P, ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      ⇑(X.val s) =ᵐ[P] fun ω => Real.sin (B (s.toNNReal / 2) ω) := by
  let H := fun t ω => Real.sin (B (t / 2) ω)
  have hp (t : ℝ≥0) : Measurable[brownianPast B t] (H t) :=
    Real.continuous_sin.measurable.comp
      (brownianPast_eval B (div_le_self zero_le (by norm_num)))
  have hc : ∀ᵐ ω ∂P, Continuous fun t => H t ω :=
    hB.cont.mono fun _ h => Real.continuous_sin.comp (h.comp (continuous_id.div_const _))
  obtain ⟨X, hx, _⟩ := bounded_ito_approximation hB.toIsPreBrownianReal T hp
    (fun _ => Real.continuous_sin.measurable.comp (hm _)) hc (fun _ _ => Real.abs_sin_le_one _)
  refine ⟨X, ?_⟩
  filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem measurableSet_Ioc] with s he hs
  simpa only [onHorizon, Set.indicator_of_mem hs] using he

/-- A bounded weight can depend on the entire observed past. -/
example (hB : IsPreBrownianReal B P) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (hp : ∀ t, Measurable[brownianPast B t] (H t))
    (hm : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => H t ω)
    (hb : ∀ t ω, |H t ω| ≤ 1) :
    ∃ X : itoSpace B P, ∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P]
      (Set.Ioc (0 : ℝ) T).indicator (fun u => H u.toNNReal) s := by
  obtain ⟨X, hX, _⟩ := bounded_ito_approximation hB T hp hm hc hb
  exact ⟨X, hX⟩

/-- No square-integrable maximum or second moment at every grid mark is needed. -/
example (hB : IsPreBrownianReal B P) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (hp : ∀ t, Measurable[brownianPast B t] (H t))
    (hm : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, Continuous fun t => H t ω)
    (hE : Integrable (fun p : ℝ × Ω => (onHorizon T H p.1 p.2) ^ 2) (volume.prod P)) :
    ∃ X : itoSpace B P, ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => itoSum B (dyadicTime T (r n))
        (fun i => H (dyadicTime T (r n) i)) (2 ^ r n) ω) atTop (𝓝 (itoIntegral hB X ω)) := by
  obtain ⟨X, hX, _⟩ := continuous_ito_approximable hB T hp hm hc hE
  exact ⟨X, exists_tendsto_ito_sums hB T hp hm hc hE hX⟩

/--
info: 'GimleLean.Probability.itoSpace_dominated_limit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoSpace_dominated_limit

/--
info: 'GimleLean.Probability.itoDyadicStep_integral'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoDyadicStep_integral

/--
info: 'GimleLean.Probability.itoDyadicStep_sample'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoDyadicStep_sample

/--
info: 'GimleLean.Probability.bounded_ito_approximation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bounded_ito_approximation

/--
info: 'GimleLean.Probability.continuous_ito_approximable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_ito_approximable

/--
info: 'GimleLean.Probability.itoSpace_ext'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms itoSpace_ext

/--
info: 'GimleLean.Probability.exists_tendsto_ito_sums'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_tendsto_ito_sums

end GimleLeanTest.Probability.ContinuousItoSums
