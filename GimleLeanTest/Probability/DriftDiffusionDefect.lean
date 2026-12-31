module

public import GimleLean.Probability.DriftDiffusionDefect
import GimleLean.Probability.ExponentialIto

/-! Local Euler errors at equilibrium and for a linear diffusion. -/

@[expose] public section

namespace GimleLeanTest.Probability.DriftDiffusionDefect

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

variable {X : ℝ≥0 → Ω → ℝ} {x : ℝ}

example (hB : IsBrownianReal B P) (hm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2)
    (h : ℝ≥0) (hh : 32 * (h : ℝ) ≤ 1) :
    let R := fun ω => dampedPath B h ω - (1 - (h : ℝ) + (B h ω - B 0 ω))
    (∫ ω, R ω ∂P) ^ 2 ≤ 32 * (h : ℝ) ^ 3 ∧ (∫ ω, R ω ^ 2 ∂P) ≤ 128 * (h : ℝ) ^ 2 := by
  have hs : IsDriftDiffusionSolution hB.toIsPreBrownianReal (fun a => -a) id 1
      (dampedPath B) := by
    refine ⟨?_, ?_, damped_ito hB hm⟩
    · unfold dampedPath dampedFactor geometricFactor
      fun_prop
    · intro t
      simpa only [processEnergy, eNorm_neg] using damped_energy hB.toIsPreBrownianReal hm t
  have he := drift_diffusion_defect_moments hB.toIsPreBrownianReal (K := 1) zero_le_one
    (by intros a b; rw [neg_sub_neg, abs_sub_comm b a, one_mul]) (by intros; simp) hs h
    (by exact_mod_cast (show (h : ℝ) ≤ 1 by linarith)) (by simpa using hh)
  norm_num [sub_eq_add_neg] at he ⊢
  constructor
  · exact he.2.2.1.trans_eq (by ring)
  · exact he.2.2.2.trans_eq (by ring)

example (hB : IsPreBrownianReal B P)
    (hs : IsDriftDiffusionSolution hB id id 0 X)
    (h : ℝ≥0) (hh : 32 * (h : ℝ) ≤ 1) : (∫ ω, X h ω ^ 2 ∂P) ≤ 0 := by
  have he := drift_diffusion_defect_moments hB (K := 1) zero_le_one
    (by intros; simp) (by intros; simp) hs h
    (by exact_mod_cast (show (h : ℝ) ≤ 1 by linarith)) (by simpa using hh)
  simpa using he.2.2.2

example (hB : IsPreBrownianReal B P)
    (hm : Measurable fun p : ℝ≥0 × Ω => X p.1 p.2)
    (hs : ∀ t, ∃ U : itoSpace B P, (∀ᵐ s : ℝ, ⇑(U.val s) =ᵐ[P] onHorizon t X s) ∧
      X t =ᵐ[P] fun ω => x + itoIntegral hB U ω)
    (h : ℝ≥0) (hh : 4 * (h : ℝ) ≤ 1) :
    (∫ ω, (X h ω - (x + x * B h ω)) ^ 2 ∂P) ≤ 4 * x ^ 2 * (h : ℝ) ^ 2 := by
  have he := diffusion_defect_moments hB (g := id) (K := 1) hm hs zero_le_one
    (by intros; simp) h (by simpa using hh)
  simpa using he.2.2.2

/--
info: 'GimleLean.Probability.ito_energy'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ito_energy

/--
info: 'GimleLean.Probability.ito_frozen_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ito_frozen_moments

/--
info: 'GimleLean.Probability.diffusion_defect_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms diffusion_defect_moments

/--
info: 'GimleLean.Probability.drift_diffusion_defect_moments'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms drift_diffusion_defect_moments

end GimleLeanTest.Probability.DriftDiffusionDefect
