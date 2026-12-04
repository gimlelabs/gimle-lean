/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.Analysis.ForwardSublevel
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Topology.Order.ProjIcc

/-!
# Trapping a field in the sublevel set of a quadratic

Two storage functions on `ℝⁿ` with a sup-norm box about a centre that contains
the sublevel `{V ≤ C}`:

* `Trapping`: a weighted sum of squares `V(x) = Σ wᵢ (xᵢ − cᵢ)²`, `wᵢ > 0`, with
  `C ≤ wᵢ R²`;
* `LocalTrapping`: a quadratic form `V(x) = (x − c)ᵀ P (x − c)` with `P`
  symmetric and `P ≽ λ I`, `λ > 0`, with `C ≤ λ R²`; the diagonal ball
  `λ Σ (xᵢ − cᵢ)²` it dominates is a `Trapping` (`LocalTrapping.ball`).

Each carries a rate `α > 0` and an inner level `C' < C` for the differential
inequality `V' ≤ α (C' − V)`, where `V'` along a field `F` is `rate F`. The chain
rule along any coordinatewise differentiable curve is `energy_hasDerivWithinAt`.

A `Trapping` also clamps each coordinate to its box. The clamped field of a
`C¹` field is bounded and globally Lipschitz, so Picard–Lindelöf gives a
solution on every `[t₀, t₀ + m]` (`clamped_solution_on`), unique there
(`clamped_unique_on`).

The last section applies `GimleLean.Analysis.ForwardSublevel` to the two
quadratics: both are differentiable, their sublevels are compact, and at a point
with `V = C` the orbital derivative is at most `α (C' − C) < 0`. Let `F` be `C¹`
and `V(x₀) ≤ C`. For a `Trapping` whose decrease `V' ≤ α (C' − V)` holds
everywhere, a forward solution from `x₀` exists (`weighted_exists_solution`). For
a `LocalTrapping` whose decrease holds on the sublevel, every forward solution
from `x₀` stays in `{V ≤ C}` (`quadratic_invariant`), one exists
(`quadratic_exists_solution`), and it is unique on the half-line
(`quadratic_unique`).
-/

@[expose] public section

namespace GimleLean.Nonlinear

/-! ## The trapping data -/

/-- A weighted sum of squares `V = Σ wᵢ (xᵢ − cᵢ)²`, the rate `α` and inner level
`C'` of its differential inequality, the level `C` trapped, and the sup-norm
radius `R` about the centre that contains `{V ≤ C}`: `C ≤ wᵢ R²` for every `i`. -/
structure Trapping (n : Nat) where
  weights : Fin n → ℝ
  centre : Fin n → ℝ
  alpha : ℝ
  inner : ℝ
  bound : ℝ
  radius : ℝ
  weights_pos : ∀ i, 0 < weights i
  alpha_pos : 0 < alpha
  margin : inner < bound
  radius_nonneg : 0 ≤ radius
  covers : ∀ i, bound ≤ weights i * radius ^ 2

namespace Trapping

variable {n : Nat} (T : Trapping n)

/-- `V(x) = Σ wᵢ (xᵢ − cᵢ)²`. -/
noncomputable def energy (x : Fin n → ℝ) : ℝ := ∑ i, T.weights i * (x i - T.centre i) ^ 2

/-- `V'` along a field: `Σ 2 wᵢ (xᵢ − cᵢ) Fᵢ(x)`. -/
noncomputable def rate (F : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, 2 * T.weights i * (x i - T.centre i) * F x i

/-- The sup-norm box of radius `R` about the centre. -/
noncomputable def box : Set (Fin n → ℝ) := Metric.closedBall T.centre T.radius

theorem energy_nonneg (x : Fin n → ℝ) : 0 ≤ T.energy x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (T.weights_pos i).le (sq_nonneg _)

theorem mem_box_of_energy {x : Fin n → ℝ} (h : T.energy x ≤ T.bound) : x ∈ T.box := by
  rw [box, Metric.mem_closedBall, dist_pi_le_iff T.radius_nonneg]
  intro i
  rw [Real.dist_eq, abs_le]
  have term : T.weights i * (x i - T.centre i) ^ 2 ≤ T.energy x :=
    Finset.single_le_sum (f := fun j => T.weights j * (x j - T.centre j) ^ 2)
      (fun j _ => mul_nonneg (T.weights_pos j).le (sq_nonneg _)) (Finset.mem_univ i)
  have sq : (x i - T.centre i) ^ 2 ≤ T.radius ^ 2 :=
    le_of_mul_le_mul_left (term.trans (h.trans (T.covers i))) (T.weights_pos i)
  exact abs_le_of_sq_le_sq' sq T.radius_nonneg

/-- The chain rule for `V` along any differentiable signal. -/
theorem energy_hasDerivWithinAt (state : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (s : Set ℝ) (t : ℝ)
    (derivative : ∀ i, HasDerivWithinAt (fun t => state t i) (v i) s t) :
    HasDerivWithinAt (fun t => T.energy (state t))
      (∑ i, 2 * T.weights i * (state t i - T.centre i) * v i) s t := by
  have d := HasDerivWithinAt.sum (u := Finset.univ)
    (A := fun i s => T.weights i * (state s i - T.centre i) ^ 2)
    (A' := fun i => T.weights i * (↑(2 : ℕ) * (state t i - T.centre i) ^ (2 - 1) * v i))
    (fun i _ => (((derivative i).sub_const (T.centre i)).pow 2).const_mul (T.weights i))
  refine (d.congr (fun s _ => ?_) ?_).congr_deriv ?_
  · simp [energy, Finset.sum_apply]
  · simp [energy, Finset.sum_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    norm_num
    ring


/-! ## The clamped field: bounded and globally Lipschitz -/

/-- Each coordinate projected onto the box's interval; the identity on the box. -/
noncomputable def clamp (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (Set.projIcc (T.centre i - T.radius) (T.centre i + T.radius)
    (by linarith [T.radius_nonneg]) (x i) : ℝ)

theorem clamp_mem_box (x : Fin n → ℝ) : T.clamp x ∈ T.box := by
  rw [box, Metric.mem_closedBall, dist_pi_le_iff T.radius_nonneg]
  intro i
  rw [Real.dist_eq, abs_le]
  obtain ⟨lo, hi⟩ := Set.mem_Icc.mp (Set.projIcc (T.centre i - T.radius) (T.centre i + T.radius)
    (by linarith [T.radius_nonneg]) (x i)).2
  simp only [clamp]
  constructor <;> linarith

theorem clamp_of_mem_box {x : Fin n → ℝ} (h : x ∈ T.box) : T.clamp x = x := by
  rw [box, Metric.mem_closedBall, dist_pi_le_iff T.radius_nonneg] at h
  funext i
  have hi := abs_le.mp ((Real.dist_eq _ _) ▸ h i)
  have inside : x i ∈ Set.Icc (T.centre i - T.radius) (T.centre i + T.radius) :=
    ⟨by linarith, by linarith⟩
  simp [clamp, Set.projIcc_of_mem _ inside]

theorem clamp_lipschitz : LipschitzWith 1 T.clamp := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  calc dist (T.clamp x i) (T.clamp y i) ≤ dist (x i) (y i) := by
        have := (LipschitzWith.projIcc (a := T.centre i - T.radius)
          (b := T.centre i + T.radius) (by linarith [T.radius_nonneg])).dist_le_mul (x i) (y i)
        simpa [clamp, Subtype.dist_eq] using this
    _ ≤ dist x y := dist_le_pi_dist x y i

/-- The field read through the clamp: the true field on the box. -/
noncomputable def clamped (F : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ := F (T.clamp x)

theorem clamped_of_mem_box (F : (Fin n → ℝ) → Fin n → ℝ) {x : Fin n → ℝ} (h : x ∈ T.box) :
    T.clamped F x = F x := by
  simp [clamped, T.clamp_of_mem_box h]

theorem rate_clamped_of_mem_box (F : (Fin n → ℝ) → Fin n → ℝ) {x : Fin n → ℝ} (h : x ∈ T.box) :
    T.rate (T.clamped F) x = T.rate F x := by
  simp only [rate, T.clamped_of_mem_box F h]

theorem field_lipschitz (F : (Fin n → ℝ) → Fin n → ℝ) (smooth : ContDiff ℝ 1 F) :
    ∃ K : NNReal, LipschitzOnWith K F T.box :=
  smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)

theorem clamped_lipschitz (F : (Fin n → ℝ) → Fin n → ℝ) (smooth : ContDiff ℝ 1 F) :
    ∃ K : NNReal, LipschitzWith K (T.clamped F) := by
  obtain ⟨K, hK⟩ := T.field_lipschitz F smooth
  refine ⟨K * 1, ?_⟩
  rw [← lipschitzOnWith_univ]
  exact hK.comp T.clamp_lipschitz.lipschitzOnWith (fun x _ => T.clamp_mem_box x)

theorem clamped_bound (F : (Fin n → ℝ) → Fin n → ℝ) (smooth : ContDiff ℝ 1 F) :
    ∃ L : ℝ, ∀ x, ‖T.clamped F x‖ ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall T.centre T.radius).exists_bound_of_continuousOn
    smooth.continuous.continuousOn
  exact ⟨L, fun x => hL _ (T.clamp_mem_box x)⟩

/-! ## Existence and uniqueness on every `[t₀, t₀ + m]` -/

/-- Picard–Lindelöf for the clamped field on `[t₀, t₀ + m]`, from `x₀`. -/
theorem clamped_solution_on (F : (Fin n → ℝ) → Fin n → ℝ) (smooth : ContDiff ℝ 1 F)
    (t₀ : ℝ) (x₀ : Fin n → ℝ) (m : ℕ) : ∃ α : ℝ → Fin n → ℝ, α t₀ = x₀ ∧
      ∀ t ∈ Set.Icc t₀ (t₀ + m),
        HasDerivWithinAt α (T.clamped F (α t)) (Set.Icc t₀ (t₀ + m)) t := by
  obtain ⟨K, hK⟩ := T.clamped_lipschitz F smooth
  obtain ⟨L, hL⟩ := T.clamped_bound F smooth
  let L' : NNReal := ⟨max L 0, le_max_right _ _⟩
  let a : NNReal := L' * m
  have endpoint : t₀ ≤ t₀ + m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have pl : IsPicardLindelof (fun _ => T.clamped F) (tmin := t₀) (tmax := t₀ + m)
      ⟨t₀, le_rfl, endpoint⟩ x₀ a 0 L' K := by
    refine IsPicardLindelof.of_time_independent (fun x _ => (hL x).trans (le_max_left _ _))
      hK.lipschitzOnWith ?_
    simp only [a, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_zero, sub_zero,
      add_sub_cancel_left, sub_self]
    rw [max_eq_left (Nat.cast_nonneg m)]
  obtain ⟨α, h0, hd⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h0, hd⟩

private theorem Icc_mem_nhdsWithin_Ici_of_lt {a c t b : ℝ} (ha : a ≤ c) (hb : t < b) :
    Set.Icc a b ∈ nhdsWithin t (Set.Ici c) := by
  apply Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici c) (Iio_mem_nhds hb))
  intro s hs
  exact ⟨ha.trans hs.1, hs.2.le⟩

/-- Two solutions of the clamped field from the same point agree on `[t₀, b]`. -/
theorem clamped_unique_on (F : (Fin n → ℝ) → Fin n → ℝ) (smooth : ContDiff ℝ 1 F) (t₀ b : ℝ)
    (α β : ℝ → (Fin n → ℝ))
    (hα : ∀ t ∈ Set.Icc t₀ b, HasDerivWithinAt α (T.clamped F (α t)) (Set.Icc t₀ b) t)
    (hβ : ∀ t ∈ Set.Icc t₀ b, HasDerivWithinAt β (T.clamped F (β t)) (Set.Icc t₀ b) t)
    (h0 : α t₀ = β t₀) : Set.EqOn α β (Set.Icc t₀ b) := by
  obtain ⟨K, hK⟩ := T.clamped_lipschitz F smooth
  refine ODE_solution_unique (v := fun _ => T.clamped F) (fun _ => hK) ?_ ?_ ?_ ?_ h0
  · exact fun t ht => (hα t ht).continuousWithinAt
  · intro t ht
    exact (hα t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_of_lt ht.1 ht.2)
  · exact fun t ht => (hβ t ht).continuousWithinAt
  · intro t ht
    exact (hβ t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_of_lt ht.1 ht.2)

end Trapping

/-! ## The data -/

/-- A quadratic `V = (x − c)ᵀ P (x − c)` with `P` symmetric and `P ≽ lower · I`,
the rate `α` and inner level `C'` of its differential inequality on the set, the
level `C` trapped, and a sup-norm radius `R` about the centre with `C ≤ lower · R²`,
so that `{V ≤ C}` lies in the box of radius `R`. -/
structure LocalTrapping (n : Nat) where
  matrix : Fin n → Fin n → ℝ
  centre : Fin n → ℝ
  alpha : ℝ
  inner : ℝ
  bound : ℝ
  radius : ℝ
  lower : ℝ
  symm : ∀ i j, matrix i j = matrix j i
  lower_pos : 0 < lower
  coercive : ∀ y : Fin n → ℝ, lower * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, matrix i j * y i * y j
  alpha_pos : 0 < alpha
  margin : inner < bound
  radius_nonneg : 0 ≤ radius
  covers : bound ≤ lower * radius ^ 2

namespace LocalTrapping

variable {n : Nat} (L : LocalTrapping n)

/-- `V(x) = Σᵢ Σⱼ Pᵢⱼ (xᵢ − cᵢ)(xⱼ − cⱼ)`. -/
noncomputable def energy (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, L.matrix i j * (x i - L.centre i) * (x j - L.centre j)

/-- `V'` along a field: `Σᵢ 2 (P (x − c))ᵢ Fᵢ(x)`. -/
noncomputable def rate (F : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (2 * ∑ j, L.matrix i j * (x j - L.centre j)) * F x i

/-- The diagonal ball `lower · Σ (xᵢ − cᵢ)²` the quadratic dominates, as a
`Trapping`: its box and clamp are reused. -/
noncomputable def ball : Trapping n where
  weights := fun _ => L.lower
  centre := L.centre
  alpha := L.alpha
  inner := L.inner
  bound := L.bound
  radius := L.radius
  weights_pos := fun _ => L.lower_pos
  alpha_pos := L.alpha_pos
  margin := L.margin
  radius_nonneg := L.radius_nonneg
  covers := fun _ => L.covers

theorem ball_energy_le (x : Fin n → ℝ) : L.ball.energy x ≤ L.energy x := by
  have h := L.coercive (fun i => x i - L.centre i)
  simp only [ball, Trapping.energy, energy]
  rw [Finset.mul_sum] at h
  exact h

theorem energy_nonneg (x : Fin n → ℝ) : 0 ≤ L.energy x :=
  (L.ball.energy_nonneg x).trans (L.ball_energy_le x)

theorem mem_box_of_energy {x : Fin n → ℝ} (h : L.energy x ≤ L.bound) : x ∈ L.ball.box :=
  L.ball.mem_box_of_energy ((L.ball_energy_le x).trans h)

/-! ## The chain rule -/

/-- The chain rule for `V` along any differentiable signal; the symmetry of `P`
folds the two halves of the product rule into one sum. -/
theorem energy_hasDerivWithinAt (state : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (s : Set ℝ) (t : ℝ)
    (derivative : ∀ i, HasDerivWithinAt (fun t => state t i) (v i) s t) :
    HasDerivWithinAt (fun t => L.energy (state t))
      (∑ i, (2 * ∑ j, L.matrix i j * (state t j - L.centre j)) * v i) s t := by
  have inner (i : Fin n) : HasDerivWithinAt
      (fun s => ∑ j, L.matrix i j * (state s i - L.centre i) * (state s j - L.centre j))
      (∑ j, L.matrix i j * (v i * (state t j - L.centre j) + (state t i - L.centre i) * v j))
      s t := by
    have d := HasDerivWithinAt.sum (u := Finset.univ)
      (A := fun j s => L.matrix i j * (state s i - L.centre i) * (state s j - L.centre j))
      (A' := fun j => L.matrix i j * (v i * (state t j - L.centre j) + (state t i - L.centre i) * v j))
      (fun j _ => by
        have h := (((derivative i).sub_const (L.centre i)).const_mul (L.matrix i j)).mul
          ((derivative j).sub_const (L.centre j))
        exact h.congr_deriv (by ring))
    refine (d.congr (fun s _ => ?_) ?_)
    · simp [Finset.sum_apply]
    · simp [Finset.sum_apply]
  have d := HasDerivWithinAt.sum (u := Finset.univ)
    (A := fun i s => ∑ j, L.matrix i j * (state s i - L.centre i) * (state s j - L.centre j))
    (A' := fun i => ∑ j, L.matrix i j * (v i * (state t j - L.centre j) + (state t i - L.centre i) * v j))
    (fun i _ => inner i)
  refine (d.congr (fun s _ => ?_) ?_).congr_deriv ?_
  · simp [energy, Finset.sum_apply]
  · simp [energy, Finset.sum_apply]
  · -- Σᵢ Σⱼ Pᵢⱼ (vᵢ yⱼ + yᵢ vⱼ) = Σᵢ (2 Σⱼ Pᵢⱼ yⱼ) vᵢ, by symmetry of `P`.
    have swap : (∑ i, ∑ j, L.matrix i j * ((state t i - L.centre i) * v j)) =
        ∑ i, ∑ j, L.matrix i j * ((state t j - L.centre j) * v i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [L.symm j i]
    calc (∑ i, ∑ j, L.matrix i j * (v i * (state t j - L.centre j) + (state t i - L.centre i) * v j))
        = (∑ i, ∑ j, L.matrix i j * ((state t j - L.centre j) * v i))
          + ∑ i, ∑ j, L.matrix i j * ((state t i - L.centre i) * v j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 2 * ∑ i, ∑ j, L.matrix i j * ((state t j - L.centre j) * v i) := by
          rw [swap]; ring
      _ = ∑ i, (2 * ∑ j, L.matrix i j * (state t j - L.centre j)) * v i := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring

theorem rate_clamped_of_mem_box (F : (Fin n → ℝ) → Fin n → ℝ) {x : Fin n → ℝ} (h : x ∈ L.ball.box) :
    L.rate (L.ball.clamped F) x = L.rate F x := by
  simp only [rate, L.ball.clamped_of_mem_box F h]

/-! ## The decrease on the set -/

/-- The decrease hypothesis, on the set only. -/
def Decreases (F : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ x, L.energy x ≤ L.bound → L.rate F x ≤ L.alpha * (L.inner - L.energy x)

end LocalTrapping

end GimleLean.Nonlinear

namespace GimleLean.Analysis.QuadraticTrapping

open Set
open GimleLean.Nonlinear

variable {n : ℕ}

/-! ## A weighted sum of squares -/

section Weighted

variable (T : Trapping n)

theorem weighted_differentiable : Differentiable ℝ T.energy := by
  unfold Trapping.energy
  fun_prop

/-- The orbital derivative of `V` in direction `v` is `Σ 2 wᵢ (xᵢ − cᵢ) vᵢ`. -/
theorem weighted_fderiv (y v : Fin n → ℝ) :
    fderiv ℝ T.energy y v = ∑ i, 2 * T.weights i * (y i - T.centre i) * v i :=
  ForwardSublevel.fderiv_apply_eq_of_chain
    (fun y v => ∑ i, 2 * T.weights i * (y i - T.centre i) * v i) (weighted_differentiable T)
    (fun state v t h => T.energy_hasDerivWithinAt state v univ t h) y v

theorem weighted_compact : IsCompact {y | T.energy y ≤ T.bound} :=
  (show IsCompact T.box from isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_le (weighted_differentiable T).continuous continuous_const)
    fun _ h => T.mem_box_of_energy h

/-- Under the decrease, the orbital derivative is negative where `V = C`. -/
theorem weighted_boundary (F : (Fin n → ℝ) → Fin n → ℝ)
    (decrease : ∀ x, T.rate F x ≤ T.alpha * (T.inner - T.energy x)) :
    ∀ y, T.energy y = T.bound → fderiv ℝ T.energy y (F y) < 0 := by
  intro y contact
  have h := decrease y
  rw [contact] at h
  have := mul_pos T.alpha_pos (sub_pos.mpr T.margin)
  rw [weighted_fderiv]
  change T.rate F y < 0
  linarith

/-- A `C¹` field satisfying the decrease has a forward solution from every point
of the sublevel `{V ≤ C}`. -/
theorem weighted_exists_solution (F : (Fin n → ℝ) → Fin n → ℝ) (smooth : ContDiff ℝ 1 F)
    (decrease : ∀ x, T.rate F x ≤ T.alpha * (T.inner - T.energy x))
    (start : ℝ) (x₀ : Fin n → ℝ) (initial : T.energy x₀ ≤ T.bound) :
    ∃ x : ℝ → Fin n → ℝ, x start = x₀ ∧
      ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => x t i) (F (x t) i) (Ici start) t := by
  obtain ⟨x, h0, -, derivative⟩ := ForwardSublevel.exists_solution smooth.locallyLipschitz
    (weighted_differentiable T) (weighted_compact T) (weighted_boundary T F decrease) start x₀
    initial
  exact ⟨x, h0, derivative⟩

end Weighted

/-! ## A quadratic form, with the decrease on the sublevel only -/

section Quadratic

variable (L : LocalTrapping n)

theorem quadratic_differentiable : Differentiable ℝ L.energy := by
  unfold LocalTrapping.energy
  fun_prop

/-- The orbital derivative of `V` in direction `v` is `Σᵢ 2 (P (x − c))ᵢ vᵢ`. -/
theorem quadratic_fderiv (y v : Fin n → ℝ) :
    fderiv ℝ L.energy y v = ∑ i, (2 * ∑ j, L.matrix i j * (y j - L.centre j)) * v i :=
  ForwardSublevel.fderiv_apply_eq_of_chain
    (fun y v => ∑ i, (2 * ∑ j, L.matrix i j * (y j - L.centre j)) * v i)
    (quadratic_differentiable L) (fun state v t h => L.energy_hasDerivWithinAt state v univ t h)
    y v

theorem quadratic_compact : IsCompact {y | L.energy y ≤ L.bound} :=
  (show IsCompact L.ball.box from isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_le (quadratic_differentiable L).continuous continuous_const)
    fun _ h => L.mem_box_of_energy h

/-- Under the decrease on the set, the orbital derivative is negative where `V = C`. -/
theorem quadratic_boundary (F : (Fin n → ℝ) → Fin n → ℝ) (decrease : L.Decreases F) :
    ∀ y, L.energy y = L.bound → fderiv ℝ L.energy y (F y) < 0 := by
  intro y contact
  have h := decrease y contact.le
  rw [contact] at h
  have := mul_pos L.alpha_pos (sub_pos.mpr L.margin)
  rw [quadratic_fderiv]
  change L.rate F y < 0
  linarith

/-- Every forward solution from inside the level keeps `V ≤ C`. -/
theorem quadratic_invariant (F : (Fin n → ℝ) → Fin n → ℝ) (decrease : L.Decreases F)
    (start : ℝ) (x : ℝ → Fin n → ℝ)
    (derivative : ∀ t ∈ Ici start, ∀ i,
      HasDerivWithinAt (fun t => x t i) (F (x t) i) (Ici start) t)
    (initial : L.energy (x start) ≤ L.bound) : ∀ t ∈ Ici start, L.energy (x t) ≤ L.bound :=
  ForwardSublevel.invariant (quadratic_differentiable L) (quadratic_boundary L F decrease) start
    x derivative initial

/-- A `C¹` field with the decrease on the set has a forward solution from every
point of the sublevel `{V ≤ C}`. -/
theorem quadratic_exists_solution (F : (Fin n → ℝ) → Fin n → ℝ) (smooth : ContDiff ℝ 1 F)
    (decrease : L.Decreases F) (start : ℝ) (x₀ : Fin n → ℝ) (initial : L.energy x₀ ≤ L.bound) :
    ∃ x : ℝ → Fin n → ℝ, x start = x₀ ∧
      ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => x t i) (F (x t) i) (Ici start) t := by
  obtain ⟨x, h0, -, derivative⟩ := ForwardSublevel.exists_solution smooth.locallyLipschitz
    (quadratic_differentiable L) (quadratic_compact L) (quadratic_boundary L F decrease) start x₀
    initial
  exact ⟨x, h0, derivative⟩

/-- Two forward solutions of a `C¹` field with the decrease on the set, from the
same point of `{V ≤ C}`, agree on the half-line. -/
theorem quadratic_unique (F : (Fin n → ℝ) → Fin n → ℝ) (smooth : ContDiff ℝ 1 F)
    (decrease : L.Decreases F) (start : ℝ) {x y : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => x t i) (F (x t) i) (Ici start) t)
    (hy : ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => y t i) (F (y t) i) (Ici start) t)
    (initial : x start = y start) (inside : L.energy (x start) ≤ L.bound) :
    EqOn x y (Ici start) :=
  ForwardSublevel.unique smooth.locallyLipschitz (quadratic_differentiable L)
    (quadratic_compact L) (quadratic_boundary L F decrease) start hx hy initial inside

end Quadratic

end GimleLean.Analysis.QuadraticTrapping
