/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.ItoIntegral
public import GimleLean.Probability.WeightedVariation
public import Mathlib.Order.Interval.Set.Union

/-! # Dyadic step integrands for adapted weights -/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {H : ℝ≥0 → Ω → ℝ} (T : ℝ≥0)
  (hp : ∀ t, Measurable[brownianPast B t] (H t)) (hi : ∀ t, MemLp (H t) 2 P)

/-- Hold the left endpoint value until the next mark, and zero off (0,T]. -/
noncomputable def itoDyadicStep (k : ℕ) : itoSpace B P :=
  ∑ i : Fin (2 ^ k), (⟨dyadicTime T k i, dyadicTime T k (i.val + 1),
    dyadicTime_mono T k (Nat.le_succ i), H (dyadicTime T k i), hp _, hi _⟩ :
      ItoInterval B P).integrand

/-- The integral of each step function is the corresponding finite left sum. -/
theorem itoDyadicStep_integral (hB : IsPreBrownianReal B P) (k : ℕ) :
    ⇑(itoIntegral hB (itoDyadicStep T hp hi k)) =ᵐ[P]
      itoSum B (dyadicTime T k) (fun i => H (dyadicTime T k i)) (2 ^ k) := by
  have hm : ∀ i < 2 ^ k, Measurable[brownianPast B (dyadicTime T k i)]
      (H (dyadicTime T k i)) := fun _ _ => hp _
  have hn : ∀ i < 2 ^ k, MemLp (H (dyadicTime T k i)) 2 P := fun _ _ => hi _
  have he := itoIntegral_grid hB (dyadicTime_mono T k) hm hn
  unfold itoDyadicStep
  rw [he]
  exact (itoSum_moments hB (dyadicTime_mono T k) hm hn).1.coeFn_toLp

/-- At almost every time the representative uses a mark at most one mesh
width away. The value outside the integration interval is zero. -/
theorem itoDyadicStep_sample (k : ℕ) :
    ∀ᵐ s : ℝ, ∃ u : ℝ≥0, dist (u : ℝ) (s.toNNReal : ℝ) ≤ (T : ℝ) / 2 ^ k ∧
      ⇑((itoDyadicStep T hp hi k).val s) =ᵐ[P]
        (Set.Ioc (0 : ℝ) T).indicator (fun _ => H u) s := by
  let t (i : ℕ) : ℝ := dyadicTime T k i
  let J (i : Fin (2 ^ k)) := Set.Ioc (t i) (t (i.val + 1))
  let V (i : Fin (2 ^ k)) := (hi (dyadicTime T k i)).toLp _
  have he : ⇑(itoDyadicStep T hp hi k).val =ᵐ[volume]
      fun s => ∑ i, (J i).indicator (fun _ => V i) s := by
    unfold itoDyadicStep
    rw [Submodule.coe_sum]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have hcell (i : Fin (2 ^ k)) :
        ⇑(indicatorConstLp (μ := volume) 2 (show MeasurableSet (J i) from measurableSet_Ioc)
          (by simp [J, Real.volume_Ioc]) (V i)) =ᵐ[volume] (J i).indicator (fun _ => V i) :=
      indicatorConstLp_coeFn
    filter_upwards [ae_all_iff.mpr hcell] with s h
    exact Finset.sum_congr rfl fun i _ => h i
  filter_upwards [he] with s hs
  rw [hs]
  have hm : Monotone t := fun _ _ h => NNReal.coe_le_coe.mpr (dyadicTime_mono T k h)
  by_cases h : s ∈ Set.Ioc (0 : ℝ) T
  · have h' : s ∈ Set.Ioc (t 0) (t (2 ^ k)) := by simpa [t] using h
    obtain ⟨i, hcell⟩ := Set.mem_iUnion.mp (Ioc_subset_biUnion_Ioc (2 ^ k) t h')
    obtain ⟨hin, hcell⟩ := Set.mem_iUnion.mp hcell
    let a : Fin (2 ^ k) := ⟨i, Finset.mem_range.mp hin⟩
    refine ⟨dyadicTime T k i, ?_, ?_⟩
    · rw [Real.coe_toNNReal _ h.1.le, dist_comm, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hcell.1.le)]
      apply (sub_le_sub hcell.2 (le_refl (t i))).trans
      simp [t, dyadicTime, add_mul]
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),
        Set.indicator_of_mem (show s ∈ J a from hcell), Set.indicator_of_mem h]
      · exact (hi _).coeFn_toLp
      intro j _ hj
      apply Set.indicator_of_notMem
      intro hj'
      rcases lt_or_gt_of_ne (show j.val ≠ i from fun e => hj (Fin.ext e)) with hlt | hgt
      · exact hcell.1.not_ge (hj'.2.trans (hm hlt))
      · exact hj'.1.not_ge (hcell.2.trans (hm hgt))
  · refine ⟨s.toNNReal, by rw [dist_self]; positivity, ?_⟩
    rw [Set.indicator_of_notMem h, Finset.sum_eq_zero]
    · exact Lp.coeFn_zero _ _ _
    intro i _
    apply Set.indicator_of_notMem
    intro hcell
    apply h
    have hu := hcell.2.trans (hm i.isLt)
    exact ⟨lt_of_le_of_lt (NNReal.coe_nonneg _) hcell.1, by simpa [t] using hu⟩

end GimleLean.Probability
