module

public import GimleLean.Probability.MaximalEulerError
import GimleLean.Probability.ExponentialIto

/-! Maximal inequalities for coupled Euler approximations. -/

@[expose] public section

namespace GimleLeanTest.Probability.MaximalEulerError

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

open scoped ENNReal

example [IsProbabilityMeasure P] {Z ξ : ℕ → Ω → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hi : iIndepFun ξ P) (hm : ∀ k, Measurable (ξ k))
    (hl : ∀ k, HasLaw (ξ k) ν P)
    (hz : ∀ᵐ ω ∂P, Z 0 ω = 0 ∧ ∀ k, Z (k + 1) ω = Z k ω) (n : ℕ) :
    P {ω | ∃ k ≤ n, 1 ≤ Z k ω ^ 2} = 0 := by
  have he := iid_maximal_bound (F := fun x _ => x) (V := fun x => x ^ 2)
    (ρ := 1) hi hm hl (by fun_prop) (by fun_prop) (fun _ => sq_nonneg _) le_rfl
    (by intro x _; simp) hz (b := 1) zero_lt_one n
  exact nonpos_iff_eq_zero.mp (by simpa using he)

/-- Damped exponential driven by independent copies of one Brownian path. -/
example {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
    (hB : IsBrownianReal B P) (hm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2)
    {ξ : ℕ → Λ → Ω} (hi : iIndepFun ξ μ) (hξ : ∀ i, Measurable (ξ i))
    (hl : ∀ i, HasLaw (ξ i) P μ) {h : ℝ≥0} (hh : 32 * (h : ℝ) ≤ 1)
    {Z : ℕ → Λ → ℝ × ℝ} (hz : ∀ᵐ ω ∂μ, Z 0 ω = (1, 1) ∧ ∀ k, Z (k + 1) ω =
      ((Z k ω).1 * dampedPath B h (ξ k ω), (Z k ω).2 + (-(Z k ω).2) * (h : ℝ) +
        (Z k ω).2 * (B h (ξ k ω) - B 0 (ξ k ω))))
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    μ {ω | ∃ k ≤ n, δ ≤ |(Z k ω).1 - (Z k ω).2|} ≤
      ENNReal.ofReal (Real.exp (23 * ((n : ℝ) * h)) * (416 * h) / δ ^ 2) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hs (x : ℝ) : IsDriftDiffusionSolution hB.toIsPreBrownianReal
      (fun a => -a) id x (fun s ω => x * dampedPath B s ω) := by
    refine ⟨?_, ?_, damped_solution hB hm x⟩
    · unfold dampedPath dampedFactor geometricFactor
      fun_prop
    intro t
    have he := damped_energy hB.toIsPreBrownianReal hm t
    simp only [processEnergy, eNorm_neg, eNorm_mul, mul_pow]
    simp_rw [lintegral_const_mul' _ _ (by finiteness : ‖x‖ₑ ^ 2 ≠ ∞)]
    finiteness
  have hd (t : ℝ≥0) : Measurable (B t) := hm.comp (measurable_const.prodMk measurable_id)
  have he : Measurable (dampedPath B h) := by
    have := hd h
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  have ha := drift_diffusion_euler_maximal hB.toIsPreBrownianReal (K := 1) zero_le_one
    (by intros a b; rw [neg_sub_neg, abs_sub_comm b a, one_mul]) (by intros; simp)
    (by simp) rfl hs h (by exact_mod_cast (show (h : ℝ) ≤ 1 by linarith)) (by simpa using hh)
    (ref := fun x ω => x * dampedPath B h ω) (shock := fun ω => B h ω - B 0 ω)
    (measurable_fst.mul (he.comp measurable_snd)) ((hd h).sub (hd 0))
    (fun x => IdentDistrib.refl (((measurable_const.mul he).prodMk
      ((hd h).sub (hd 0))).aemeasurable)) hi hξ hl hz hδ n
  norm_num at ha
  exact ha

/--
info: 'GimleLean.Probability.iid_maximal_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms iid_maximal_bound

/--
info: 'GimleLean.Probability.lipschitz_euler_moment'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lipschitz_euler_moment

/--
info: 'GimleLean.Probability.drift_diffusion_euler_moment'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms drift_diffusion_euler_moment

/--
info: 'GimleLean.Probability.coupled_maximal_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coupled_maximal_error

/--
info: 'GimleLean.Probability.drift_diffusion_euler_maximal'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms drift_diffusion_euler_maximal

/--
info: 'GimleLean.Probability.lipschitz_euler_maximal'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lipschitz_euler_maximal

end GimleLeanTest.Probability.MaximalEulerError
