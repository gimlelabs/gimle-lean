/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.GaussianFourthMoment
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Brownian quadratic variation on deterministic grids

The expectation is elapsed time. The variance depends only on the sum of
the squared interval widths. Repeated marks are allowed throughout.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*}

/-- Sum of squared increments over the first n intervals. -/
def quadraticSum (B : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (B (t (i + 1)) ω - B (t i) ω) ^ 2

variable [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B P) {t : ℕ → ℝ≥0} {n : ℕ}

section
include hB

/-- Mean, variance and square integrability of a squared Brownian increment. -/
theorem brownian_increment_square_stats {s u : ℝ≥0} (hs : s ≤ u) :
    let X := fun ω => (B u ω - B s ω) ^ 2
    MemLp X 2 P ∧ (∫ ω, X ω ∂P) = (u : ℝ) - s ∧
      Var[X; P] = 2 * ((u : ℝ) - s) ^ 2 := by
  intro X
  have law := hB.hasLaw_sub u s
  have := law.isProbabilityMeasure
  have hg : HasGaussianLaw (B u - B s) P := hB.isGaussianProcess.hasGaussianLaw_sub
  have hw : (nndist (u : ℝ) (s : ℝ) : ℝ) = (u : ℝ) - s := by
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs))]
  have hi : MemLp X 2 P := by
    have h₄ : MemLp (B u - B s) ((4 : ℕ) : ENNReal) P := hg.memLp (by norm_num)
    apply (memLp_two_iff_integrable_sq (hg.memLp_two.aestronglyMeasurable.pow 2)).2
    refine (h₄.integrable_norm_pow (by decide : 4 ≠ 0)).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.pow_apply, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4), ← pow_mul,
      Pi.sub_apply, Nat.reduceMul]
  have he : (∫ ω, X ω ∂P) = (u : ℝ) - s := by
    have h := variance_eq_sub hg.memLp_two
    erw [law.variance_eq, variance_id_gaussianReal, law.integral_eq,
      integral_id_gaussianReal, hw, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
    exact h.symm
  refine ⟨hi, he, ?_⟩
  have h4 := law.integral_comp
    (show AEStronglyMeasurable (fun x : ℝ => x ^ 4) (gaussianReal 0 (nndist (u : ℝ) (s : ℝ)))
      from (by fun_prop : Measurable (fun x : ℝ => x ^ 4)).aestronglyMeasurable)
  erw [Stepped.gaussian_fourth_moment, hw] at h4
  rw [variance_eq_sub hi, he]
  change (∫ ω, ((B u - B s) ω ^ 2) ^ 2 ∂P) - _ = _
  simp only [← pow_mul, Nat.reduceMul]
  simp only [Function.comp_apply] at h4
  rw [h4]
  ring

/-- The realised sum is square integrable and unbiased for elapsed time. -/
theorem quadraticSum_moments (ht : Monotone t) (n : ℕ) :
    MemLp (quadraticSum B t n) 2 P ∧
      (∫ ω, quadraticSum B t n ω ∂P) = (t n : ℝ) - t 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hs (i : ℕ) := brownian_increment_square_stats hB (ht (Nat.le_succ i))
  refine ⟨memLp_finsetSum _ (fun i _ => (hs i).1), ?_⟩
  unfold quadraticSum
  rw [integral_finsetSum]
  · exact (Finset.sum_congr rfl fun i _ => (hs i).2.1).trans
      (Finset.sum_range_sub (fun i => (t i : ℝ)) n)
  · exact fun i _ => (hs i).1.integrable (by norm_num)

/-- The exact mean-square error on any deterministic nondecreasing grid. -/
theorem quadraticSum_error (ht : Monotone t) (n : ℕ) :
    (∫ ω, (quadraticSum B t n ω - ((t n : ℝ) - t 0)) ^ 2 ∂P) =
      2 * ∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X := fun i ω => (B (t (i + 1)) ω - B (t i) ω) ^ 2
  have hs (i : ℕ) := brownian_increment_square_stats hB (ht (Nat.le_succ i))
  have hind : Set.Pairwise ↑(Finset.range n) (fun i j => IndepFun (X i) (X j) P) := by
    intro i _ j _ hij
    have hm : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
    exact ((hB.hasIndepIncrements.nat ht).indepFun hij).comp hm hm
  obtain ⟨hi, he⟩ := quadraticSum_moments hB ht n
  have hv := variance_eq_integral hi.aemeasurable
  rw [he] at hv
  have hx : quadraticSum B t n = ∑ i ∈ Finset.range n, X i := by
    funext ω
    simp [quadraticSum, X]
  rw [← hv, hx, IndepFun.variance_sum (fun i _ => (hs i).1) hind, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hs i).2.2

omit hB in
/-- Summable mean-square errors imply almost sure convergence. No independence
between successive approximations is needed. -/
theorem ae_tendsto_of_summable_meanSquare {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hi : ∀ k, MemLp (X k - Y) 2 P)
    (hs : Summable (fun k => ∫ ω, (X k ω - Y ω) ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω)) := by
  have habs (x : ℝ) : |x ^ 2| = x ^ 2 := abs_of_nonneg (sq_nonneg x)
  let F := fun k ω => (X k ω - Y ω) ^ 2
  have he (k : ℕ) : eLpNorm (F k) 1 P = ENNReal.ofReal (∫ ω, F k ω ∂P) := by
    have h : Integrable (F k) P := (hi k).integrable_sq
    rw [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm h]
    simp only [F, Real.norm_eq_abs, habs]
  have hsum : (∑' k, eLpNorm (F k) 1 P) ≠ ⊤ := by
    simp_rw [he]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hsum] with ω hw
  have h := hw.tendsto_atTop_zero.sqrt
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [F, Real.norm_eq_abs, habs, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.dist_eq] using h

variable {v : ℕ → ℕ → ℝ≥0} {m : ℕ → ℕ} {a b : ℝ≥0}

/-- Mean-square convergence as the mesh tends to zero. The grids need
neither equal spacing nor nesting. -/
theorem quadraticSum_tendsto_meanSquare (ht : ∀ k, Monotone (v k))
    (ha : ∀ k, v k 0 = a) (hb : ∀ k, v k (m k) = b)
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hw : ∀ k, ∀ i < m k, (v k (i + 1) : ℝ) - v k i ≤ δ k) :
    Tendsto (fun k => ∫ ω, (quadraticSum B (v k) (m k) ω - ((b : ℝ) - a)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hl := (hd.mul_const ((b : ℝ) - a)).const_mul 2
  rw [zero_mul, mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun k => integral_nonneg fun ω => sq_nonneg _) ?_
  intro k
  have he := quadraticSum_error hB (ht k) (m k)
  rw [ha, hb] at he
  dsimp only
  rw [he]
  have hsum := Finset.sum_range_sub (fun i => (v k i : ℝ)) (m k)
  rw [ha, hb] at hsum
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hw k i (Finset.mem_range.mp hi))
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht k (Nat.le_succ i))))

/-- Vanishing mesh is also necessary for mean-square convergence. A mesh
bound may be chosen separately for each partition. -/
theorem quadraticSum_tendsto_meanSquare_iff (ht : ∀ k, Monotone (v k))
    (ha : ∀ k, v k 0 = a) (hb : ∀ k, v k (m k) = b) :
    Tendsto (fun k => ∫ ω, (quadraticSum B (v k) (m k) ω - ((b : ℝ) - a)) ^ 2 ∂P)
      atTop (𝓝 0) ↔
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ k, ∀ i < m k, (v k (i + 1) : ℝ) - v k i ≤ δ k := by
  constructor
  · intro hl
    have h := (hl.div_const 2).sqrt
    rw [zero_div, Real.sqrt_zero] at h
    refine ⟨_, h, ?_⟩
    intro k i hi
    have he := quadraticSum_error hB (ht k) (m k)
    rw [ha, hb] at he
    rw [he, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j =>
      ((v k (j + 1) : ℝ) - v k j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hi))
  · rintro ⟨δ, hd, hw⟩
    exact quadraticSum_tendsto_meanSquare hB ht ha hb hd hw

/-- Almost sure convergence on any sequence of deterministic grids with
summable sums of squared widths. -/
theorem quadraticSum_tendsto_ae (ht : ∀ k, Monotone (v k))
    (ha : ∀ k, v k 0 = a) (hb : ∀ k, v k (m k) = b)
    (hs : Summable (fun k => ∑ i ∈ Finset.range (m k),
      ((v k (i + 1) : ℝ) - v k i) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun k => quadraticSum B (v k) (m k) ω) atTop (𝓝 ((b : ℝ) - a)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine ae_tendsto_of_summable_meanSquare (X := fun k => quadraticSum B (v k) (m k))
    (Y := fun _ => (b : ℝ) - a)
    (fun k => (quadraticSum_moments hB (ht k) (m k)).1.sub (memLp_const _)) ?_
  refine (hs.mul_left 2).congr fun k => ?_
  have h := quadraticSum_error hB (ht k) (m k)
  rw [ha, hb] at h
  exact h.symm

end

/-- At level k, the marks up to index 2^k partition [0,T] uniformly. -/
noncomputable def dyadicTime (T : ℝ≥0) (k i : ℕ) : ℝ≥0 := i * (T / 2 ^ k)

theorem dyadicTime_mono (T : ℝ≥0) (k : ℕ) : Monotone (dyadicTime T k) :=
  fun _ _ h => mul_le_mul_left (Nat.cast_le.mpr h) _

@[simp] theorem dyadicTime_zero (T : ℝ≥0) (k : ℕ) : dyadicTime T k 0 = 0 := by
  simp [dyadicTime]

@[simp] theorem dyadicTime_end (T : ℝ≥0) (k : ℕ) : dyadicTime T k (2 ^ k) = T := by
  simp [dyadicTime, mul_div_cancel₀]

/-- Squared widths on the dyadic grid form a geometric sequence in the level. -/
theorem dyadicTime_sum_sq (T : ℝ≥0) (k : ℕ) :
    (∑ i ∈ Finset.range (2 ^ k),
      ((dyadicTime T k (i + 1) : ℝ) - dyadicTime T k i) ^ 2) =
      (T : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k := by
  have he (i : ℕ) : (dyadicTime T k (i + 1) : ℝ) - dyadicTime T k i =
      (T : ℝ) / 2 ^ k := by simp [dyadicTime, add_mul]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow (1 : ℝ) 2 k, one_pow]
  push_cast
  field_simp

include hB

/-- Exact error at each dyadic level, including the zero horizon. -/
theorem quadraticSum_dyadic_error (T : ℝ≥0) (k : ℕ) :
    (∫ ω, (quadraticSum B (dyadicTime T k) (2 ^ k) ω - (T : ℝ)) ^ 2 ∂P) =
      2 * ((T : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) := by
  simpa only [dyadicTime_end, dyadicTime_zero, NNReal.coe_zero, sub_zero, dyadicTime_sum_sq]
    using quadraticSum_error hB (dyadicTime_mono T k) (2 ^ k)

/-- For each fixed T the dyadic quadratic sums converge to T almost surely. -/
theorem quadraticSum_dyadic_ae (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => quadraticSum B (dyadicTime T k) (2 ^ k) ω)
      atTop (𝓝 (T : ℝ)) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((T : ℝ) ^ 2)
  simpa only [NNReal.coe_zero, sub_zero] using quadraticSum_tendsto_ae hB
    (dyadicTime_mono T) (dyadicTime_zero T) (dyadicTime_end T)
    (hs.congr fun k => (dyadicTime_sum_sq T k).symm)

end GimleLean.Probability
