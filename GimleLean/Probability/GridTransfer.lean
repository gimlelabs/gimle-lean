/- Copyright (c) 2026 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# From uniform grids to a continuous path

At any level strictly below a hit, continuity makes the hit visible on every
sufficiently fine grid. The starting resolution can depend on the path. Taking
the increasing union over these starting resolutions gives a measure bound
without assuming that the grids are nested. Sending the lower level up to the
threshold includes paths that only touch it.

A numerical scheme can supply a one-sided error bound and a probability
budget for paths on which it fails. Exact samples are a special case.
The measure bound holds for arbitrary measures, with coordinate measurability
needed only for `nullMeasurableSet_hit`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GimleLean.Probability

/-- Every strict exceedance on a continuous path is seen on all fine enough grids. -/
private theorem eventually_grid_hit {f : ℝ≥0 → ℝ} {t T : ℝ≥0} {r : ℝ}
    (hf : Continuous f) (ht : t ≤ T) (hr : r < f t) :
    ∀ᶠ n : ℕ in atTop, ∃ k ≤ n, r ≤ f (k • (T / (n : ℝ≥0))) := by
  by_cases hT : T = 0
  · have ht0 : t = 0 := le_antisymm (ht.trans_eq hT) zero_le
    exact Eventually.of_forall fun n => ⟨0, Nat.zero_le n, by simpa [ht0] using hr.le⟩
  let a := (t : ℝ) / (T : ℝ)
  have ha : 0 ≤ a := div_nonneg t.coe_nonneg T.coe_nonneg
  have hp : (0 : ℝ) < T := NNReal.coe_pos.mpr (lt_of_le_of_ne zero_le (Ne.symm hT))
  have ha' : a ≤ 1 := (div_le_one hp).mpr (NNReal.coe_le_coe.mpr ht)
  let k := fun n : ℕ => ⌊a * n⌋₊
  have hk (n : ℕ) : k n ≤ n := by
    have hu : a * (n : ℝ) ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) ha'
    exact (Nat.floor_mono hu).trans_eq (Nat.floor_natCast n)
  have hlim : Tendsto (fun n : ℕ => k n • (T / (n : ℝ≥0))) atTop (𝓝 t) := by
    have h := ((tendsto_nat_floor_mul_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (T : ℝ)
    have hcancel : a * (T : ℝ) = t := div_mul_cancel₀ _ hp.ne'
    rw [hcancel] at h
    apply NNReal.tendsto_coe.mp
    simpa only [k, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      Function.comp_apply, div_mul_eq_mul_div, mul_div_assoc] using h
  filter_upwards [((hf.tendsto t).comp hlim).eventually_const_lt hr] with n hn
  exact ⟨k n, hk n, hn.le⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {b : ℝ}

/-- Transfer an approximate monitor to a continuous crossing bound. At each
lower level `r`, charge exceptional paths to `bad r n` together with the
probability of a discrete breach on the *same* grid. Outside this set the
monitor may underestimate the true score by half the gap to the target.
This one-sided check is needed only on safe runs and eventually on almost
every path. The grid where it starts to hold can depend on that path. -/
theorem grid_transfer_of_approximation {q : ℝ → ℝ} (hb : 0 < b)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hq : ContinuousAt q b)
    (A : ℕ → Ω → ℕ → ℝ) (bad : ℝ → ℕ → Set Ω)
    (happrox : ∀ r : ℝ, 0 < r → r < b → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ω ∉ bad r n → (∀ k ≤ n, A n ω k < r) → ∀ k ≤ n,
        Y (k • (T / (n : ℝ≥0))) ω ≤ A n ω k + (b - r) / 2)
    (hgrid : ∀ r : ℝ, 0 < r → r < b → ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      P {ω | ∃ k ≤ n, r ≤ A n ω k} + P (bad r n) ≤ ENNReal.ofReal (q r + ε)) :
    P {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ ENNReal.ofReal (q b) := by
  obtain ⟨u, _, hub, hu⟩ := exists_seq_strictMono_tendsto b
  have hlim := (hq.tendsto.comp hu).add ((tendsto_const_nhds (x := b)).sub hu)
  rw [sub_self, add_zero] at hlim
  apply ge_of_tendsto (ENNReal.tendsto_ofReal hlim)
  filter_upwards [hu.eventually_const_lt hb] with i hi
  let event := fun n : ℕ => {ω | ∃ k ≤ n, u i ≤ A n ω k} ∪ bad (u i) n
  let tail := fun m : ℕ => {ω | ∀ n ≥ m, ω ∈ event n}
  have hmono : Monotone tail := fun _ _ h _ hw n hn => hw n (h.trans hn)
  have hsub : {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ᵐ[P] ⋃ m, tail m := by
    filter_upwards [hc, happrox (u i) hi (hub i)] with ω hω happ
    rintro ⟨t, ht, hbt⟩
    have hgap : u i + (b - u i) / 2 < Y t ω := by linarith [hub i]
    apply mem_iUnion.mpr
    apply eventually_atTop.mp
    filter_upwards [eventually_grid_hit hω ht hgap, happ] with n hit hgood
    obtain ⟨k, hk, hhit⟩ := hit
    by_cases hbad : ω ∈ bad (u i) n
    · exact Or.inr hbad
    left
    by_contra hsafe
    have hs : ∀ j ≤ n, A n ω j < u i := fun j hj =>
      lt_of_not_ge fun h => hsafe ⟨j, hj, h⟩
    exact (not_lt_of_ge (hhit.trans (hgood hbad hs k hk))) (add_lt_add_left (hs k hk) _)
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun m => ?_
  obtain ⟨n, hn, hbound⟩ := frequently_atTop.mp
    (hgrid (u i) hi (hub i) (b - u i) (sub_pos.mpr (hub i))) m
  have hle : P (tail m) ≤ P (event n) := measure_mono fun _ hw => hw n hn
  exact hle.trans ((measure_union_le _ _).trans hbound)

/-- A bound at positive levels below the target, with arbitrarily small positive slack,
only needs to hold on arbitrarily fine grids. The grids may depend on the level and slack. -/
theorem grid_transfer_of_frequently {q : ℝ → ℝ} (hb : 0 < b)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hq : ContinuousAt q b)
    (hgrid : ∀ r : ℝ, 0 < r → r < b → ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      P {ω | ∃ k ≤ n, r ≤ Y (k • (T / (n : ℝ≥0))) ω} ≤ ENNReal.ofReal (q r + ε)) :
    P {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ ENNReal.ofReal (q b) := by
  refine grid_transfer_of_approximation hb hc hq
    (fun n ω k => Y (k • (T / (n : ℝ≥0))) ω) (fun _ _ => ∅) ?_ ?_
  · intro r _ hrb
    exact ae_of_all _ fun _ => Eventually.of_forall fun _ _ _ _ _ =>
      le_add_of_nonneg_right (half_pos (sub_pos.mpr hrb)).le
  · intro r hr hrb ε hε
    simpa only [measure_empty, add_zero] using hgrid r hr hrb ε hε

/-- The measure of paths hitting a closed threshold by time T is bounded by the
continuous limit of uniform grid bounds at strictly smaller positive levels. -/
theorem grid_transfer {q : ℝ → ℝ} (hb : 0 < b)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hq : ContinuousAt q b)
    (hgrid : ∀ r : ℝ, 0 < r → r < b → ∀ n : ℕ, 0 < n →
      P {ω | ∃ k ≤ n, r ≤ Y (k • (T / (n : ℝ≥0))) ω} ≤ ENNReal.ofReal (q r)) :
    P {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ ENNReal.ofReal (q b) := by
  apply grid_transfer_of_frequently hb hc hq
  intro r hr hrb ε hε
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (hgrid r hr hrb n hn).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le))

/-- Almost everywhere measurable coordinates suffice for null measurability of a hit. -/
theorem nullMeasurableSet_hit (hc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hm : ∀ t, AEMeasurable (Y t) P) :
    NullMeasurableSet {ω | ∃ t ≤ T, b ≤ Y t ω} P := by
  obtain ⟨u, _, hub, hu⟩ := exists_seq_strictMono_tendsto b
  let hits := ⋂ i : ℕ, ⋃ n : ℕ, ⋃ k ≤ n,
    (Y (k • (T / (n : ℝ≥0)))) ⁻¹' Ici (u i)
  have hmeas : NullMeasurableSet hits P :=
    .iInter fun _ => .iUnion fun _ => .iUnion fun _ => .iUnion fun _ =>
      (hm _).nullMeasurableSet_preimage measurableSet_Ici
  apply hmeas.congr
  filter_upwards [hc] with ω hω
  simp only [hits, mem_iInter, mem_iUnion, mem_preimage, mem_Ici]
  constructor
  · intro h
    obtain ⟨t, ht, hmax⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
      (nonempty_Icc.mpr zero_le) hω.continuousOn
    refine ⟨t, ht.2, le_of_tendsto hu (Eventually.of_forall fun i => ?_)⟩
    obtain ⟨n, k, hk, hi⟩ := h i
    refine hi.trans (hmax ⟨zero_le, ?_⟩)
    by_cases hn : n = 0
    · simp [hn]
    rw [nsmul_eq_mul]
    have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) zero_le).trans_eq
      (mul_div_cancel₀ _ hn')
  · rintro ⟨t, ht, hbt⟩ i
    obtain ⟨n, k, hk, hi⟩ := (eventually_grid_hit hω ht ((hub i).trans_le hbt)).exists
    exact ⟨n, k, hk, hi⟩

end GimleLean.Probability
