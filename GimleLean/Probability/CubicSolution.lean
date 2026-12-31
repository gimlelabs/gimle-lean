/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import GimleLean.Analysis.ScalarComparison
import Mathlib.Analysis.ODE.ExistUnique

/-!
# A cubic drift with continuous additive forcing

For a fixed continuous driving path, write the solution as the increment of the
driver minus the accumulated cubic drift. The latter solves an ordinary differential
equation. On each compact time interval a bound on the driver traps this integral.
Comparison makes the solutions agree on overlapping intervals.
-/

@[expose] public section

open Set
open scoped NNReal Topology

namespace GimleLean.Probability

/-- The zero-start equation with drift `-x³` and additive driving path `w`.
Only the drift is integrated. -/
def SolvesCubic (w x : ℝ≥0 → ℝ) : Prop :=
  Continuous x ∧ ∀ t : ℝ≥0,
    x t = (w t - w 0) - (∫ u in (0 : ℝ)..(t : ℝ), (x u.toNNReal) ^ 3)

open GimleLean.Analysis.ScalarBarrier
open GimleLean.Analysis.ScalarComparison

/-- On a compact interval the primitive solves a forced scalar ODE. -/
private def CubicPrimitive (g y : ℝ → ℝ) (T : ℝ) : Prop :=
  y 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt y ((g t - y t) ^ 3) (Icc 0 T) t

/-- Clamp the argument of the cube to `[-R,R]` so that Picard's bound works
over the whole requested time interval. -/
private theorem clipped_solution {g : ℝ → ℝ} (hg : Continuous g) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ y : ℝ → ℝ, y 0 = 0 ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt y ((min (max (g t - y t) (-R)) R) ^ 3) (Icc 0 T) t := by
  let c := fun t x => min (max (g t - x) (-R)) R
  have hc (t x : ℝ) : c t x ∈ Icc (-R) R :=
    ⟨le_min (le_max_right _ _) (neg_le_self hR), min_le_right _ _⟩
  have hL (t : ℝ) : LipschitzWith 1 (c t) := by
    have h : LipschitzWith 1 (fun x : ℝ => g t - x) := by
      simpa using (LipschitzWith.const (α := ℝ) (g t)).sub LipschitzWith.id
    exact (h.max_const (-R)).min_const R
  have hp : ContDiffOn ℝ 1 (fun z : ℝ => z ^ 3) (Icc (-R) R) := by fun_prop
  obtain ⟨K, hK⟩ := hp.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  let L : ℝ≥0 := ⟨R ^ 3, pow_nonneg hR _⟩
  let a : ℝ≥0 := ⟨L * T, mul_nonneg L.coe_nonneg hT⟩
  have hf : IsPicardLindelof (fun t x => c t x ^ 3) (⟨0, le_rfl, hT⟩ : Icc 0 T)
      0 a 0 L K := by
    constructor
    · intro t _
      simpa only [mul_one, Function.comp_def] using
        hK.comp ((hL t).lipschitzOnWith (s := Metric.closedBall 0 a)) (fun x _ => hc t x)
    · intro x _
      unfold c
      fun_prop
    · intro t _ x _
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hc t x)) _
    · simp only [sub_zero, NNReal.coe_zero, max_eq_left hT]
      exact le_rfl
  exact hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- The unclipped equation holds because the primitive cannot leave the
barriers `±M` when `|g| < M`. -/
private theorem primitive_exists {g : ℝ → ℝ} (hg : Continuous g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ y, CubicPrimitive g y T := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc 0 T))
  let M := B + 1
  have hgM (t : ℝ) (ht : t ∈ Icc 0 T) : |g t| < M := by
    rw [← Real.norm_eq_abs]
    exact (hB t ht).trans_lt (lt_add_one _)
  have hM : 0 < M := (abs_nonneg _).trans_lt (hgM 0 ⟨le_rfl, hT⟩)
  obtain ⟨y, hy, hd⟩ := clipped_solution hg hT (show 0 ≤ 2 * M by positivity)
  have unclamp (t : ℝ) (ht : t ∈ Icc 0 T) (hu : |y t| ≤ M) :
      min (max (g t - y t) (-(2 * M))) (2 * M) = g t - y t := by
    have h := abs_lt.mp (hgM t ht)
    have h' := abs_le.mp hu
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  have upper := sublevel_of_boundary_derivative y _ 0 T M hd (by rw [hy]; exact hM.le) (by
    intro t ht he
    have ht' := Ico_subset_Icc_self ht
    rw [unclamp t ht' (by rw [he, abs_of_pos hM])]
    exact (show Odd 3 from ⟨1, rfl⟩).pow_neg
      (sub_neg.mpr ((abs_lt.mp (hgM t ht')).2.trans_eq he.symm)))
  have lower := sublevel_of_boundary_derivative (fun t => -y t) _ 0 T M
    (fun t ht => (hd t ht).neg) (by rw [hy, neg_zero]; exact hM.le) (by
      intro t ht he
      have ht' := Ico_subset_Icc_self ht
      have he' : y t = -M := neg_eq_iff_eq_neg.mp he
      rw [unclamp t ht' (by rw [he', abs_neg, abs_of_pos hM])]
      exact neg_neg_of_pos (pow_pos (sub_pos.mpr
        (he'.trans_lt (abs_lt.mp (hgM t ht')).1)) _))
  refine ⟨y, hy, fun t ht => ?_⟩
  have h := hd t ht
  rw [unclamp t ht (abs_le.mpr ⟨neg_le.mp (lower t ht), upper t ht⟩)] at h
  exact h

/-- The right-hand side is decreasing in the unknown primitive. -/
private theorem primitive_le {g y z : ℝ → ℝ} {T : ℝ}
    (hy : CubicPrimitive g y T) (hz : CubicPrimitive g z T) :
    ∀ t ∈ Icc 0 T, y t ≤ z t := by
  have h := nonnegative_of_derivative (fun t => z t - y t)
    (fun t => (g t - z t) ^ 3 - (g t - y t) ^ 3) 0 T
    (fun t ht => (hz.2 t ht).sub (hy.2 t ht)) (by simp [hz.1, hy.1]) (by
      intro t _ hle
      exact sub_nonneg.mpr ((show Odd 3 from ⟨1, rfl⟩).pow_le_pow.mpr
        (sub_le_sub_left (sub_nonpos.mp hle) _)))
  exact fun t ht => sub_nonneg.mp (h t ht)

/-- Restricting a longer solution gives the shorter solution throughout its interval. -/
private theorem primitive_agree {g y z : ℝ → ℝ} {S T : ℝ}
    (hy : CubicPrimitive g y S) (hz : CubicPrimitive g z T) (hST : S ≤ T) :
    EqOn y z (Icc 0 S) := by
  have hz' : CubicPrimitive g z S := by
    have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
    exact ⟨hz.1, fun t ht => (hz.2 t (hsub ht)).mono hsub⟩
  exact fun t ht => le_antisymm (primitive_le hy hz' t ht) (primitive_le hz' hy t ht)

/-- Every continuous driving path admits a global solution of the cubic equation. -/
theorem exists_solvesCubic {w : ℝ≥0 → ℝ} (hw : Continuous w) : ∃ x, SolvesCubic w x := by
  let g := fun t : ℝ => w t.toNNReal - w 0
  have hg : Continuous g := (hw.comp continuous_real_toNNReal).sub continuous_const
  choose y hy using fun T : ℝ≥0 => primitive_exists hg T.coe_nonneg
  let z := fun t : ℝ≥0 => y t t
  have hmatch (T : ℝ≥0) : EqOn z (y T ∘ NNReal.toReal) (Iic T) := by
    intro t ht
    exact primitive_agree (hy t) (hy T) (NNReal.coe_le_coe.mpr ht) ⟨t.coe_nonneg, le_rfl⟩
  have hcy (T : ℝ≥0) : ContinuousOn (y T) (Icc 0 (T : ℝ)) :=
    fun u hu => ((hy T).2 u hu).continuousWithinAt
  have hcz : Continuous z := by
    have h (T : ℝ≥0) : ContinuousOn z (Iic T) := by
      exact ((hcy T).comp NNReal.continuous_coe.continuousOn
        (fun u hu => ⟨u.coe_nonneg, NNReal.coe_le_coe.mpr hu⟩)).congr (hmatch T)
    exact continuous_iff_continuousAt.mpr fun t =>
      (h (t + 1)).continuousAt (Iic_mem_nhds (lt_add_one _))
  refine ⟨fun t => (w t - w 0) - z t, (hw.sub continuous_const).sub hcz, fun t => ?_⟩
  have hI : (∫ u in (0 : ℝ)..(t : ℝ), (g u - y t u) ^ 3) = y t t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg (hcy t)
      (f' := fun u => (g u - y t u) ^ 3)
      (fun u hu => ((hy t).2 u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
      (ContinuousOn.intervalIntegrable_of_Icc t.coe_nonneg
        ((hg.continuousOn.sub (hcy t)).pow 3))
    rwa [(hy t).1, sub_zero] at h
  change w t - w 0 - y t t = _
  rw [← hI]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.coe_nonneg] at hu
  have hu' : u.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal u hu.1]; exact hu.2)
  have he : z u.toNNReal = y t u := by
    rw [hmatch t hu', Function.comp_apply, Real.coe_toNNReal u hu.1]
  dsimp only [g]
  rw [he]

end GimleLean.Probability
