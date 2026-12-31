/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.BrownianIntegrand
public import GimleLean.Probability.BrownianVariation

/-!
# The compensated Brownian square

Split the square increment pathwise into a left sum and a quadratic sum.
On dyadic grids both sums have summable mean-square errors, so one can
take their limits on the same full-measure set for a fixed horizon.
-/

@[expose] public section

namespace GimleLean.Probability

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*}

/-- Discrete square identity. This is purely algebraic and holds on every path. -/
theorem square_increment_sum (B : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    2 * itoSum B t (fun i => B (t i)) n ω + quadraticSum B t n ω =
      B (t n) ω ^ 2 - B (t 0) ω ^ 2 := by
  unfold itoSum quadraticSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_range_sub (fun i => B (t i) ω ^ 2)]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B P)

/-- Almost sure convergence of the actual left sums, on arbitrary deterministic
partitions with summable sums of squared widths. -/
theorem brownianLeftSum_tendsto_ae {v : ℕ → ℕ → ℝ≥0} {m : ℕ → ℕ} {T : ℝ≥0}
    (ht : ∀ k, Monotone (v k)) (ha : ∀ k, v k 0 = 0) (hb : ∀ k, v k (m k) = T)
    (hs : Summable (fun k => ∑ i ∈ Finset.range (m k),
      ((v k (i + 1) : ℝ) - v k i) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun k => itoSum B (v k) (fun i => B (v k i)) (m k) ω)
      atTop (𝓝 (itoIntegral hB (brownianIntegrand hB T) ω)) := by
  let X := fun k => itoSum B (v k) (fun i => B (v k i)) (m k)
  let Y := itoIntegral hB (brownianIntegrand hB T)
  have hi (k : ℕ) : MemLp (X k) 2 P :=
    (itoSum_moments hB (ht k) (H := fun i => B (v k i)) (n := m k)
      (fun _ _ => brownianPast_eval B le_rfl)
      (fun _ _ => (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)).1
  refine ae_tendsto_of_summable_meanSquare (X := X) (Y := ⇑Y)
    (fun k => (hi k).sub (Lp.memLp Y)) ?_
  refine (hs.div_const 2).congr fun k => ?_
  rw [← brownianLeftSum_error hB (ht k) (ha k) (hb k), dist_comm, dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  have he : ⇑(brownianLeftSum hB (ht k) (m k)) =ᵐ[P] X k := (hi k).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (brownianLeftSum hB (ht k) (m k)) Y, he] with ω hw hx
  change inner ℝ ((brownianLeftSum hB (ht k) (m k) - Y) ω)
    ((brownianLeftSum hB (ht k) (m k) - Y) ω) = _
  rw [Real.inner_apply, hw, Pi.sub_apply, hx, sq]

/-- At each fixed time T the Itô integral of Brownian motion is half
the compensated square, almost surely. -/
theorem brownian_square_ito (T : ℝ≥0) :
    ∀ᵐ ω ∂P, itoIntegral hB (brownianIntegrand hB T) ω =
      (B T ω ^ 2 - (T : ℝ)) / 2 := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((T : ℝ) ^ 2)
  have hl := brownianLeftSum_tendsto_ae hB (dyadicTime_mono T) (dyadicTime_zero T)
    (dyadicTime_end T) (hs.congr fun k => (dyadicTime_sum_sq T k).symm)
  filter_upwards [hl, quadraticSum_dyadic_ae hB T, hB.eval_zero_ae_eq_zero] with ω hi hq h₀
  have he := (hi.const_mul 2).add hq
  have ht : Tendsto (fun _ : ℕ => B T ω ^ 2) atTop
      (𝓝 (2 * itoIntegral hB (brownianIntegrand hB T) ω + (T : ℝ))) := by
    refine he.congr' (Eventually.of_forall fun k => ?_)
    simpa [h₀] using square_increment_sum B (dyadicTime T k) (2 ^ k) ω
  have h := tendsto_nhds_unique ht tendsto_const_nhds
  linarith

/-- Half the compensated square supplies a continuous version of the integral. -/
theorem brownian_square_ito_version (h : IsBrownianReal B P) :
    (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => (B t ω ^ 2 - (t : ℝ)) / 2)) ∧
    ∀ t, (fun ω => (B t ω ^ 2 - (t : ℝ)) / 2) =ᵐ[P]
      ⇑(itoIntegral h.toIsPreBrownianReal (brownianIntegrand h.toIsPreBrownianReal t)) := by
  refine ⟨?_, fun t => (brownian_square_ito h.toIsPreBrownianReal t).mono fun _ he => he.symm⟩
  filter_upwards [h.cont] with ω hw
  exact ((hw.pow 2).sub NNReal.continuous_coe).div_const 2

/-- For any almost surely continuous version X, the identity holds
simultaneously for all times outside one null set. -/
theorem brownian_square_ito_all (h : IsBrownianReal B P) {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hv : ∀ t, X t =ᵐ[P] ⇑(itoIntegral h.toIsPreBrownianReal
      (brownianIntegrand h.toIsPreBrownianReal t))) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = (B t ω ^ 2 - (t : ℝ)) / 2 := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  obtain ⟨hb, he⟩ := brownian_square_ito_version h
  have hd : ∀ᵐ ω ∂P, ∀ n : ℕ, X (u n) ω = (B (u n) ω ^ 2 - (u n : ℝ)) / 2 :=
    ae_all_iff.mpr fun n => (hv (u n)).trans (he (u n)).symm
  filter_upwards [hc, hb, hd] with ω hx hy hz
  exact congrFun (hu.equalizer hx hy (funext hz))

end GimleLean.Probability
