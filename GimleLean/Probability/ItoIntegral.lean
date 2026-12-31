/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianInterval
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Brownian integral by L² completion

The domain is the closed real span in L²(dt; L²(P)) of the elementary
adapted intervals. Equality in this space ignores null sets in time and
probability. Pairwise covariance determines the norm of every finite linear
combination, so no common partition needs to be chosen.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The L² closure of the elementary integrands for the raw Brownian past. -/
noncomputable def itoSpace (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    Submodule ℝ (Lp (Lp ℝ 2 P) 2 (volume : Measure ℝ)) :=
  (Submodule.span ℝ (Set.range (ItoInterval.step (B := B) (P := P)))).topologicalClosure

variable {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

instance : CompleteSpace (itoSpace B P) := by
  unfold itoSpace
  infer_instance

/-- An elementary interval viewed in the closed space of integrands. -/
noncomputable def ItoInterval.integrand (I : ItoInterval B P) : itoSpace B P :=
  ⟨I.step, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self I))⟩

/-- Finite linear combinations of intervals are dense in the domain. -/
theorem denseRange_itoIntervals :
    DenseRange (Finsupp.linearCombination ℝ (ItoInterval.integrand (B := B) (P := P))) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  have he : Subtype.val ∘ Finsupp.linearCombination ℝ (ItoInterval.integrand (B := B) (P := P)) =
      ⇑(Finsupp.linearCombination ℝ ItoInterval.step) := by
    funext c
    simp [Finsupp.linearCombination_apply, Finsupp.sum, ItoInterval.integrand]
  rw [he, ← LinearMap.coe_range, Finsupp.range_linearCombination]
  exact x.property

/-- The isometry for finite linear combinations of possibly overlapping intervals. -/
theorem norm_sum_itoIncrements (hB : IsPreBrownianReal B P) (c : ItoInterval B P →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (fun I : ItoInterval B P => I.increment hB) c‖ =
      ‖Finsupp.linearCombination ℝ ItoInterval.integrand c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, ItoInterval.inner_increment_eq_step]
  rfl

/-- The Brownian integral of an L² limit of elementary adapted integrands.
It is a linear isometry into L²(P). -/
noncomputable def itoIntegral (hB : IsPreBrownianReal B P) : itoSpace B P →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (Finsupp.linearCombination ℝ (fun I : ItoInterval B P => I.increment hB)).extendOfIsometry
    denseRange_itoIntervals (norm_sum_itoIncrements hB)

/-- On one interval the integral is the weight times the Brownian increment. -/
theorem itoIntegral_interval (hB : IsPreBrownianReal B P) (I : ItoInterval B P) :
    itoIntegral hB I.integrand = I.increment hB := by
  have he := LinearMap.extendOfIsometry_eq
    (Finsupp.linearCombination ℝ (fun J : ItoInterval B P => J.increment hB))
    denseRange_itoIntervals (norm_sum_itoIncrements hB) (Finsupp.single I 1)
  unfold itoIntegral
  simpa only [Finsupp.linearCombination_single, one_smul] using he

/-- The values on single intervals determine the isometry uniquely. -/
theorem itoIntegral_unique (hB : IsPreBrownianReal B P)
    (L : itoSpace B P →ₗᵢ[ℝ] Lp ℝ 2 P)
    (h : ∀ I : ItoInterval B P, L I.integrand = I.increment hB) :
    itoIntegral hB = L := by
  apply LinearMap.extendOfIsometry_unique _ denseRange_itoIntervals (norm_sum_itoIncrements hB)
  apply LinearMap.ext
  intro c
  simp [Finsupp.linearCombination_apply, Finsupp.sum, h]

/-- Convergence of integrands in L²(dt; L²(P)) suffices for convergence
of the stochastic integrals in L²(P). -/
theorem tendsto_itoIntegral (hB : IsPreBrownianReal B P)
    {ι : Type*} {l : Filter ι} {f : ι → itoSpace B P} {x : itoSpace B P}
    (h : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => itoIntegral hB (f i)) l (𝓝 (itoIntegral hB x)) :=
  ((itoIntegral hB).continuous.tendsto x).comp h

/-- Every square-integrable integrand in this domain has a centred integral. -/
theorem integral_itoIntegral (hB : IsPreBrownianReal B P) (x : itoSpace B P) :
    (∫ ω, itoIntegral hB x ω ∂P) = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let one : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) (1 : ℝ)
  have he (f : Lp ℝ 2 P) : inner ℝ one f = ∫ ω, f ω ∂P := by
    simpa only [Measure.restrict_univ] using
      L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top P _) f
  have hz (I : ItoInterval B P) : inner ℝ one (I.increment hB) = 0 := by
    rw [he]
    refine Eq.trans (integral_congr_ae (weighted_increment_sq hB I.le I.past I.square).1.coeFn_toLp)
      (weighted_increment_mean hB I.le I.past (I.square.integrable (by norm_num)))
  rw [← he]
  refine denseRange_itoIntervals.induction_on x (isClosed_eq ?_ continuous_const) ?_
  · exact continuous_const.inner (itoIntegral hB).continuous
  · intro c
    simp [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, real_inner_smul_right,
      itoIntegral_interval, hz]

/-- Recover the finite-grid construction, including repeated times. -/
theorem itoIntegral_grid (hB : IsPreBrownianReal B P) {t : ℕ → ℝ≥0}
    {H : ℕ → Ω → ℝ} {n : ℕ} (ht : Monotone t)
    (hm : ∀ i < n, Measurable[brownianPast B (t i)] (H i))
    (hi : ∀ i < n, MemLp (H i) 2 P) :
    let I := fun i : Fin n => (⟨t i, t (i.val + 1), ht (Nat.le_succ i), H i,
      hm i i.isLt, hi i i.isLt⟩ : ItoInterval B P)
    itoIntegral hB (∑ i, (I i).integrand) = itoSumL2 hB ht hm hi := by
  intro I
  rw [map_sum]
  simp_rw [itoIntegral_interval]
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  refine EventuallyEq.trans ?_ (itoSum_moments hB ht hm hi).1.coeFn_toLp.symm
  have he (i : Fin n) : ⇑((I i).increment hB) =ᵐ[P]
      fun ω => H i ω * (B (t (i.val + 1)) ω - B (t i) ω) :=
    (weighted_increment_sq hB (I i).le (I i).past (I i).square).1.coeFn_toLp
  filter_upwards [ae_all_iff.mpr he] with ω hw
  simp only [hw, itoSum]
  exact Fin.sum_univ_eq_sum_range (fun i => H i ω * (B (t (i + 1)) ω - B (t i) ω)) n

/-- Two approximations that become indistinguishable in L² have the same
limiting integral, even if they use different partitions. -/
theorem itoIntegral_limit_eq (hB : IsPreBrownianReal B P) {f g : ℕ → itoSpace B P}
    {X Y : Lp ℝ 2 P} (hd : Tendsto (fun n => dist (f n) (g n)) atTop (𝓝 0))
    (hx : Tendsto (fun n => itoIntegral hB (f n)) atTop (𝓝 X))
    (hy : Tendsto (fun n => itoIntegral hB (g n)) atTop (𝓝 Y)) :
    X = Y := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (hx.dist hy)
  simp only [(itoIntegral hB).isometry.dist_eq]
  exact hd

/-- Every Cauchy sequence in the domain yields a convergent sequence of integrals. -/
theorem exists_itoIntegral_limit (hB : IsPreBrownianReal B P) {f : ℕ → itoSpace B P}
    (hf : CauchySeq f) : ∃ X : Lp ℝ 2 P,
      Tendsto (fun n => itoIntegral hB (f n)) atTop (𝓝 X) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hf
  exact ⟨itoIntegral hB x, tendsto_itoIntegral hB hx⟩

/-- Itô isometry in integral form for the entire closed domain. -/
theorem itoIntegral_isometry (hB : IsPreBrownianReal B P) (x : itoSpace B P) :
    (∫ ω, (itoIntegral hB x ω) ^ 2 ∂P) = ∫ t : ℝ, ‖x.val t‖ ^ 2 := by
  calc
    _ = ‖itoIntegral hB x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [Real.inner_apply, sq]
    _ = ‖x.val‖ ^ 2 := by rw [LinearIsometry.norm_map]; rfl
    _ = _ := by rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [real_inner_self_eq_norm_sq]

end GimleLean.Probability
