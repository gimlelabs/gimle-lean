/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.Streams.Window
public import MathlibExt.RingTheory.MvPowerSeries.ExponentialColeHopf

/-! # Exact finite windows for exponential Cole–Hopf series

Atlas supplies the formal exponential heat series and its Cole–Hopf transform.
These rational functions are the finite coefficient interface used to check a
proposed inverse table in the kernel. The table producer is not trusted: its
output must satisfy `WindowIdentity` on the entire requested grid.
-/

@[expose] public section

namespace GimleLean.Streams.ColeHopfWindow

open GimleLean.Streams GimleLean.Streams.Lowering

/-- Raw exponential-sum moment `Σ cᵢ aᵢʲ`. -/
def expSum (terms : List (ℚ × ℚ)) (j : ℕ) : ℚ :=
  (terms.map fun term => term.1 * term.2 ^ j).sum

/-- Differentiate a finite exponential profile with respect to space. -/
def shifted (terms : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  terms.map fun term => (term.1 * term.2, term.2)

/-- The heat-series coefficient at a degree vector, computed in rational arithmetic. -/
def heatCoeff (ν : ℚ) (terms : List (ℚ × ℚ)) (k : Degrees 2) : ℚ :=
  ν ^ k 0 * expSum terms (k 1 + 2 * k 0) /
    (((k 0).factorial : ℚ) * ((k 1).factorial : ℚ))

/-- The same finite profile in Atlas's `Finset` representation. Indices retain
duplicate terms, unlike converting the list itself to a set. -/
noncomputable def atlasHeat (ν : ℚ) (terms : List (ℚ × ℚ)) : Stream 2 :=
  MvPowerSeries.ColeHopf.exponentialHeatMoment
    (Finset.univ : Finset (Fin terms.length))
    (fun i => (terms[i]).1) (fun i => (terms[i]).2) ν 0

private theorem sum_fin_get (terms : List (ℚ × ℚ)) (f : ℚ × ℚ → ℚ) :
    (∑ i : Fin terms.length, f terms[i]) = (terms.map f).sum := by
  induction terms with
  | nil => simp
  | cons head tail ih => simp [Fin.sum_univ_succ]

/-- The kernel-computable coefficient is Atlas's exponential heat coefficient. -/
theorem coeff_atlasHeat (ν : ℚ) (terms : List (ℚ × ℚ)) (k : Degrees 2) :
    MvPowerSeries.coeff k.toIndex (atlasHeat ν terms) = heatCoeff ν terms k := by
  simp [atlasHeat, heatCoeff, expSum,
    MvPowerSeries.ColeHopf.exponentialHeatMoment,
    MvPowerSeries.ColeHopf.coeff_exponentialSeries₂]
  calc
    (∑ i : Fin terms.length,
      (terms[i]).1 * ((ν * (terms[i]).2 ^ 2) ^ k 0 * (terms[i]).2 ^ k 1 /
        (((k 0).factorial : ℚ) * ((k 1).factorial : ℚ)))) =
        ∑ i : Fin terms.length,
          (ν ^ k 0 / (((k 0).factorial : ℚ) * ((k 1).factorial : ℚ))) *
            ((terms[i]).1 * (terms[i]).2 ^ (k 1 + 2 * k 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_pow, pow_add, pow_mul]
      ring
    _ = (ν ^ k 0 / (((k 0).factorial : ℚ) * ((k 1).factorial : ℚ))) *
        (terms.map fun term => term.1 * term.2 ^ (k 1 + 2 * k 0)).sum := by
      rw [← Finset.mul_sum]
      exact congrArg (fun z : ℚ =>
        (ν ^ k 0 / (((k 0).factorial : ℚ) * ((k 1).factorial : ℚ))) * z)
        (sum_fin_get terms (fun term => term.1 * term.2 ^ (k 1 + 2 * k 0)))
    _ = _ := by ring

/-- Atlas's first spatial heat moment, retaining the original index set. -/
noncomputable def atlasHeatDx (ν : ℚ) (terms : List (ℚ × ℚ)) : Stream 2 :=
  MvPowerSeries.ColeHopf.exponentialHeatMoment
    (Finset.univ : Finset (Fin terms.length))
    (fun i => (terms[i]).1 * (terms[i]).2) (fun i => (terms[i]).2) ν 0

/-- Spatial differentiation shifts each finite exponential term's weight. -/
theorem pderiv_atlasHeat (ν : ℚ) (terms : List (ℚ × ℚ)) :
    MvPowerSeries.pderiv 1 (atlasHeat ν terms) = atlasHeatDx ν terms := by
  unfold atlasHeat atlasHeatDx
  rw [MvPowerSeries.ColeHopf.pderiv_one_exponentialHeatMoment]
  simp [MvPowerSeries.ColeHopf.exponentialHeatMoment]

/-- The spatial derivative's coefficients are the shifted rational table. -/
theorem coeff_atlasHeatDx (ν : ℚ) (terms : List (ℚ × ℚ)) (k : Degrees 2) :
    MvPowerSeries.coeff k.toIndex (atlasHeatDx ν terms) =
      heatCoeff ν (shifted terms) k := by
  simp [atlasHeatDx, heatCoeff, expSum, shifted,
    MvPowerSeries.ColeHopf.exponentialHeatMoment]
  simp only [← map_mul, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.ColeHopf.coeff_exponentialSeries₂]
  calc
    (∑ i : Fin terms.length,
      ((terms[i]).1 * (terms[i]).2) *
        ((ν * (terms[i]).2 ^ 2) ^ k 0 * (terms[i]).2 ^ k 1 /
          (((k 0).factorial : ℚ) * ((k 1).factorial : ℚ)))) =
        ∑ i : Fin terms.length,
          (ν ^ k 0 / (((k 0).factorial : ℚ) * ((k 1).factorial : ℚ))) *
            (((terms[i]).1 * (terms[i]).2) *
              (terms[i]).2 ^ (k 1 + 2 * k 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_pow, pow_add, pow_mul]
      ring
    _ = (ν ^ k 0 / (((k 0).factorial : ℚ) * ((k 1).factorial : ℚ))) *
        (terms.map fun term => (term.1 * term.2) *
          term.2 ^ (k 1 + 2 * k 0)).sum := by
      rw [← Finset.mul_sum]
      exact congrArg (fun z : ℚ =>
        (ν ^ k 0 / (((k 0).factorial : ℚ) * ((k 1).factorial : ℚ))) * z)
        (sum_fin_get terms (fun term => (term.1 * term.2) *
          term.2 ^ (k 1 + 2 * k 0)))
    _ = _ := by
      simp only [Function.comp_def]
      ring

/-- A proposed table is the inverse heat series through every index below `N`. -/
abbrev WindowIdentity (ν : ℚ) (terms : List (ℚ × ℚ))
    (N : Fin 2 → ℕ) (Q : Degrees 2 → ℚ) : Prop :=
  ∀ k ∈ grid 2 (fun i => N i - 1),
    ((grid 2 k).map fun a => heatCoeff ν terms a * Q (k - a)).sum =
      if k = 0 then 1 else 0

private theorem toIndex_zero : (0 : Degrees 2).toIndex = 0 := by
  ext i
  rfl

private theorem toIndex_eq_zero (k : Degrees 2) : k.toIndex = 0 ↔ k = 0 := by
  constructor
  · intro h
    exact Degrees.toIndex_injective (h.trans toIndex_zero.symm)
  · rintro rfl
    exact toIndex_zero

private theorem coe_toIndex (k : Degrees 2) : ⇑(k.toIndex) = k :=
  funext (Degrees.toIndex_apply k)

theorem constantCoeff_atlasHeat (ν : ℚ) (terms : List (ℚ × ℚ)) :
    MvPowerSeries.constantCoeff (atlasHeat ν terms) = expSum terms 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← toIndex_zero,
    coeff_atlasHeat]
  simp [heatCoeff]

/-- A table passing the finite rational identity is Atlas's formal inverse
on the requested window. -/
theorem coeff_inv_atlasHeat_window {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : expSum terms 0 ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q) :
    ∀ k ∈ grid 2 (fun i => N i - 1),
      MvPowerSeries.coeff k.toIndex (atlasHeat ν terms)⁻¹ = Q k := by
  intro k hk
  have hc : MvPowerSeries.constantCoeff (atlasHeat ν terms) ≠ 0 := by
    rw [constantCoeff_atlasHeat]
    exact c0
  have below : Below N k.toIndex := by
    intro i
    have := (mem_grid _ k).mp hk i
    have := hN i
    simp only [Degrees.toIndex_apply]
    omega
  refine coeff_inv_window (atlasHeat ν terms) hc N (fun β => Q ⇑β) ?_ k.toIndex below
  intro α hα
  have h := identity ⇑α (by
    rw [mem_grid]
    intro i
    have := hα i
    have := hN i
    omega)
  rw [← toIndex_coe α, sum_antidiagonal (⇑α)
    (fun p q => MvPowerSeries.coeff p (atlasHeat ν terms) * Q ⇑q)]
  simp only [toIndex_eq_zero]
  rw [← h]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [coeff_atlasHeat, coe_toIndex]

private theorem mem_grid_of_le {N : Fin 2 → ℕ} {k : Degrees 2}
    (hk : k ∈ grid 2 (fun i => N i - 1)) (a : Degrees 2) :
    k - a ∈ grid 2 (fun i => N i - 1) := by
  rw [mem_grid] at hk ⊢
  intro i
  have := hk i
  simp only [Pi.sub_apply]
  omega

/-- Atlas's formal Cole–Hopf quotient of the finite heat profile. -/
noncomputable def atlasFront (ν : ℚ) (terms : List (ℚ × ℚ)) : Stream 2 :=
  MvPowerSeries.coleHopf ν 1 (atlasHeat ν terms)

/-- The Cole–Hopf front coefficient from a checked inverse table. -/
def frontWindow (ν : ℚ) (terms : List (ℚ × ℚ))
    (Q : Degrees 2 → ℚ) (k : Degrees 2) : ℚ :=
  -2 * ν * ((grid 2 k).map fun a => heatCoeff ν (shifted terms) a * Q (k - a)).sum

/-- A checked inverse table yields every requested coefficient of Atlas's
formal Cole–Hopf front. -/
theorem coeff_atlasFront_window {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : expSum terms 0 ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q) :
    ∀ k ∈ grid 2 (fun i => N i - 1),
      MvPowerSeries.coeff k.toIndex (atlasFront ν terms) =
        frontWindow ν terms Q k := by
  intro k hk
  simp only [atlasFront, MvPowerSeries.coleHopf]
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_mul,
    sum_antidiagonal k (fun p q =>
      MvPowerSeries.coeff p (MvPowerSeries.pderiv 1 (atlasHeat ν terms)) *
        MvPowerSeries.coeff q (atlasHeat ν terms)⁻¹)]
  unfold frontWindow
  congr 1
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [pderiv_atlasHeat, coeff_atlasHeatDx,
    coeff_inv_atlasHeat_window c0 hN identity (k - a) (mem_grid_of_le hk a)]

/-- The absolute contribution of all nonconstant window terms on a box. -/
def windowSpread (ν : ℚ) (terms : List (ℚ × ℚ)) (Q : Degrees 2 → ℚ)
    (b : Box 2) (N : Fin 2 → ℕ) : ℚ :=
  ((grid 2 fun i => N i - 1).map fun k =>
    if k = 0 then 0 else |frontWindow ν terms Q k| * ∏ i, b.radius i ^ k i).sum

/-- The rational front-window polynomial evaluated at a rational point. -/
def frontValue (ν : ℚ) (terms : List (ℚ × ℚ)) (Q : Degrees 2 → ℚ)
    (N : Fin 2 → ℕ) (p : Fin 2 → ℚ) : ℚ :=
  ((grid 2 fun i => N i - 1).map fun k =>
    frontWindow ν terms Q k * ∏ i, p i ^ k i).sum

/-- The rational spread is the absolute nonconstant part of Atlas's window. -/
theorem windowSpread_eq {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : expSum terms 0 ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q) (b : Box 2) :
    (∑ α ∈ window N, (if α = 0 then (0 : ℝ) else
      |((MvPowerSeries.coeff α (atlasFront ν terms) : ℚ) : ℝ)| *
        ∏ i, ((b.radius i : ℚ) : ℝ) ^ α i)) =
      ((windowSpread ν terms Q b N : ℚ) : ℝ) := by
  rw [sum_window_eq_grid N hN]
  unfold windowSpread
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  simp only [Function.comp, coeff_atlasFront_window c0 hN identity k hk,
    toIndex_eq_zero, Degrees.toIndex_apply]
  split_ifs <;> push_cast <;> rfl

/-- The checked rational polynomial equals Atlas's finite window field. -/
theorem frontValue_eq {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : expSum terms 0 ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q)
    (p : Fin 2 → ℚ) :
    windowField .ogf N (atlasFront ν terms) (fun i => (p i : ℝ)) =
      ((frontValue ν terms Q N p : ℚ) : ℝ) := by
  rw [windowField_rat, sum_window_eq_grid N hN]
  unfold frontValue
  congr 2
  refine List.map_congr_left fun k hk => ?_
  rw [coeff_atlasFront_window c0 hN identity k hk]
  simp only [Degrees.toIndex_apply]

theorem frontWindow_zero_eq {ν : ℚ} {terms : List (ℚ × ℚ)}
    (c0 : expSum terms 0 ≠ 0) {N : Fin 2 → ℕ} (hN : ∀ i, 0 < N i)
    {Q : Degrees 2 → ℚ} (identity : WindowIdentity ν terms N Q) :
    MvPowerSeries.coeff 0 (atlasFront ν terms) = frontWindow ν terms Q 0 := by
  rw [← toIndex_zero]
  exact coeff_atlasFront_window c0 hN identity 0
    ((mem_grid _ 0).mpr fun i => Nat.zero_le _)

end GimleLean.Streams.ColeHopfWindow
