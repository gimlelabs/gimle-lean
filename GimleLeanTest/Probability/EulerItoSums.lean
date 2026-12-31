module

public import GimleLean.Probability.EulerItoSums

/-! Drift sums and exact endpoint identities. -/

@[expose] public section

namespace GimleLeanTest.Probability.EulerItoSums

open MeasureTheory ProbabilityTheory GimleLean.Probability Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Summing elapsed time against time gives half the squared horizon. -/
example (T : ℝ≥0) :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (2 ^ k),
      (dyadicTime T k i : ℝ) * ((T : ℝ) / 2 ^ k)) atTop (𝓝 ((T : ℝ) ^ 2 / 2)) := by
  have h := tendsto_drift_sums NNReal.continuous_coe T
  rw [← intervalIntegral.integral_of_le T.coe_nonneg] at h
  have he : (∫ u in (0 : ℝ)..(T : ℝ), (u.toNNReal : ℝ)) = (T : ℝ) ^ 2 / 2 := by
    calc
      _ = ∫ u in (0 : ℝ)..(T : ℝ), u := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le T.coe_nonneg]
        intro u hu
        exact Real.coe_toNNReal _ hu.1
      _ = _ := by simp [integral_id]
  rw [he] at h
  exact h

/-- With unit drift and unit noise, the exact finite sums telescope. -/
example (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    ∃ X : itoSpace B P, (∀ᵐ s : ℝ, ⇑(X.val s) =ᵐ[P] onHorizon T (fun _ _ => 1) s) ∧
      ∀ᵐ ω ∂P, (T : ℝ) + (B T ω - B 0 ω) = (T : ℝ) + itoIntegral hB X ω := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Y := fun ω => (T : ℝ) + (B T ω - B 0 ω)
  have he : (∫⁻ _ : Ω, (∫⁻ _ in Set.Ioc (0 : ℝ) T, ‖(1 : ℝ)‖ₑ ^ 2) ∂P) ≠ ⊤ := by
    simp [Real.volume_Ioc]
  have hl : TendstoInMeasure P (fun (n : ℕ) ω =>
      let h := T / (n : ℝ≥0)
      (0 : ℝ) + ∑ i ∈ Finset.range n, (1 * (h : ℝ) +
        1 * (B ((i + 1) • h) ω - B (i • h) ω))) atTop Y := by
    apply tendstoInMeasure_iff_norm.mpr
    intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let h := T / (n : ℝ≥0)
    have ht : n • h = T := by
      rw [nsmul_eq_mul]
      exact mul_div_cancel₀ _ (by positivity)
    have hs (ω : Ω) := Finset.sum_range_sub (fun i => B (i • h) ω) n
    have hu : (n : ℝ) * (h : ℝ) = T := by exact_mod_cast (nsmul_eq_mul n h).symm.trans ht
    have hsum (ω : Ω) : (0 : ℝ) + ∑ i ∈ Finset.range n, (1 * (h : ℝ) +
        1 * (B ((i + 1) • h) ω - B (i • h) ω)) = Y ω := by
      simp only [zero_add, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
      rw [nsmul_eq_mul, hu, hs, ht, zero_smul]
    change 0 = P {ω | δ ≤ ‖((0 : ℝ) + ∑ i ∈ Finset.range n, (1 * (h : ℝ) +
      1 * (B ((i + 1) • h) ω - B (i • h) ω))) - Y ω‖}
    simp only [hsum, sub_self, norm_zero, hδ.not_ge, Set.ofPred_false, measure_empty]
  obtain ⟨X, hx, hi⟩ := ito_of_euler_sums (A := fun _ _ => 1) (H := fun _ _ => 1)
    (x := 0) hB (fun _ => measurable_const) measurable_const
    (ae_of_all _ fun _ => continuous_const) he (ae_of_all _ fun _ => continuous_const) hl
  exact ⟨X, hx, by simpa [Y, Real.volume_real_Ioc] using hi⟩

/--
info: 'GimleLean.Probability.tendsto_drift_sums'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_drift_sums

/--
info: 'GimleLean.Probability.integrable_onHorizon_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integrable_onHorizon_sq

/--
info: 'GimleLean.Probability.ito_of_euler_sums'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ito_of_euler_sums

end GimleLeanTest.Probability.EulerItoSums
