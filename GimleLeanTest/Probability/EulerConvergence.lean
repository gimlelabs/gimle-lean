module

public import GimleLean.Probability.EulerConvergence

/-! A vanishing approximation implies a continuous crossing bound. -/

@[expose] public section

namespace GimleLeanTest.Probability.EulerConvergence

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

open scoped ENNReal

/-- Use independent copies of the original path space at each resolution. -/
example {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
    (hB : IsPreBrownianReal B P) (hb : ∀ t, Measurable (B t))
    {X : ℝ → ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable fun p : ℝ × Ω => X p.1 t p.2)
    (hs : ∀ x, IsDriftDiffusionSolution hB (fun a => -a) id x (X x))
    {Y : ℝ≥0 → Λ → ℝ} {A : ℕ → Λ → ℕ → ℝ} {T : ℝ≥0}
    {ξ : ℕ → ℕ → Λ → Ω} (hi : ∀ n, iIndepFun (ξ n) μ)
    (hξ : ∀ n i, Measurable (ξ n i)) (hl : ∀ n i, HasLaw (ξ n i) P μ)
    (hz : ∀ n : ℕ, let h := T / (n : ℝ≥0)
      ∀ᵐ ω ∂μ, (Y ((0 : ℕ) • h : ℝ≥0) ω, A n ω 0) = (1, 1) ∧ ∀ k : ℕ,
        (Y ((k + 1) • h) ω, A n ω (k + 1)) =
          (X (Y (k • h) ω) h (ξ n k ω), A n ω k + (-(A n ω k)) * (h : ℝ) +
            A n ω k * (B h (ξ n k ω) - B 0 (ξ n k ω))))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => μ {ω | ∃ k ≤ n, δ ≤ |Y (k • (T / n)) ω - A n ω k|})
      atTop (𝓝 0) := by
  refine drift_diffusion_euler_convergence (D := Ω) (x₀ := 1) hB (K := 1) zero_le_one
    (by intros a b; rw [neg_sub_neg, abs_sub_comm b a, one_mul]) (by intros; simp)
    (by simp) rfl hs ?_ δ hδ
  refine Eventually.of_forall fun n => ?_
  let h := T / (n : ℝ≥0)
  refine ⟨P, fun x ω => X x h ω, fun ω => B h ω - B 0 ω, ξ n,
    fun k ω => (Y (k • h) ω, A n ω k), (hB.hasLaw_eval 0).isProbabilityMeasure, hm h,
    (hb h).sub (hb 0), ?_, hi n, hξ n, hl n, hz n, ae_of_all _ fun _ _ _ => rfl⟩
  intro x
  have hx : Measurable (X x h) := (hm h).comp (measurable_const.prodMk measurable_id)
  exact IdentDistrib.refl (hx.prodMk ((hb h).sub (hb 0))).aemeasurable

example {T : ℝ≥0} {Y : ℝ≥0 → Ω → ℝ} {A : ℕ → Ω → ℕ → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω)
    (ha : ∀ n ω k, |A n ω k| ≤ 0)
    (he : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n : ℕ => P {ω | ∃ k ≤ n, δ ≤ |Y (k • (T / n)) ω - A n ω k|}) atTop (𝓝 0)) :
    P {ω | ∃ t ≤ T, 2 ≤ |Y t ω|} = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [← ENNReal.ofReal_zero]
  refine continuous_safety_of_maximal_error (T := T) (q := fun _ => 0)
    (b := 2) (by norm_num) hc continuousAt_const (by intros; exact le_rfl) A ?_ he
  intro r hr hrb
  exact Eventually.frequently (Eventually.of_forall fun n => by
    have hz : {ω | ∃ k ≤ n, r ≤ |A n ω k|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      rintro ⟨k, _, hk⟩
      exact (not_le.mpr hr) (hk.trans (ha n ω k))
    simp [hz])

/--
info: 'GimleLean.Probability.drift_diffusion_euler_convergence'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms drift_diffusion_euler_convergence

/--
info: 'GimleLean.Probability.continuous_safety_of_maximal_error'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_safety_of_maximal_error

end GimleLeanTest.Probability.EulerConvergence
