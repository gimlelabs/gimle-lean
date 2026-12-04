/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.ExistUnique
public import MathlibExt.Analysis.ODE.CompactSublevel
public import MathlibExt.Analysis.ODE.LyapunovStability

/-!
# Sublevel sets on a forward half-line

The statements are about curves `x : ℝ → ℝⁿ` whose coordinates have
derivatives within the forward half-line `[start, ∞)`, the shape of a forward
initial-value problem.

* A scalar inequality `V' ≤ −γ V` on `[start, ∞)` gives
  `V(t) ≤ V(start) e^{−γ (t − start)}` (`decay`), and `V' ≤ α (C − V)` keeps an
  initial bound `V ≤ C` (`sublevel`). This is Atlas's
  `le_exp_mul_of_hasDerivWithinAt_Ici`, shifted from time zero to `start`.
* For a differentiable `V`, the orbital derivative `fderiv ℝ V y v` can be read
  off a chain rule along curves (`fderiv_apply_eq_of_chain`).
* Let `V` be differentiable, with `fderiv ℝ V y (F y) < 0` wherever `V y = C`.
  Every forward solution of `x' = F x` that starts in `{V ≤ C}` stays there
  (`invariant`, from Atlas's `mapsTo_sublevel_of_boundary_deriv_neg`). If in
  addition `F` is locally Lipschitz and `{V ≤ C}` is compact, a forward solution
  exists from every point of the sublevel (`exists_solution`, from Atlas's
  `exists_forward_solution_of_compact_sublevel`), and it is unique on the
  half-line (`unique`): both solutions stay in the compact sublevel, where `F`
  is Lipschitz (`unique_of_mem`).

No sign condition is asked where `V < C`. The strict inequality on the level set
is what keeps the sublevel invariant; a nonstrict one does not suffice in general.
-/

@[expose] public section

namespace GimleLean.Analysis.ForwardSublevel

open Set

/-! ## Scalar rules -/

/-- A differential inequality `V' ≤ −γ V` on `[start, ∞)` gives exponential
decay from `start`. For `γ = 0` this is monotone decrease. -/
theorem decay (start : ℝ) (value rate : ℝ → ℝ) (gamma : ℝ)
    (derivative : ∀ t ∈ Ici start, HasDerivWithinAt value (rate t) (Ici start) t)
    (decrease : ∀ t ∈ Ici start, rate t ≤ -gamma * value t) :
    ∀ t ∈ Ici start, value t ≤ value start * Real.exp (-gamma * (t - start)) := by
  intro t ht
  have forward : 0 ≤ t - start := sub_nonneg.mpr ht
  have later (s : ℝ) (hs : 0 ≤ s) : s + start ∈ Ici start := by
    simpa using hs
  have shifted (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun s => value (s + start)) (rate (s + start)) (Ici 0) s := by
    have inner : HasDerivWithinAt (fun s : ℝ => s + start) 1 (Ici 0) s :=
      ((hasDerivAt_id s).add_const start).hasDerivWithinAt
    have h := (derivative (s + start) (later s hs)).scomp s inner (fun r hr => later r hr)
    rw [one_smul] at h
    exact h
  have h := le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => value (s + start))
    (u' := fun s => rate (s + start)) (a := gamma) shifted
    (fun s hs => decrease (s + start) (later s hs)) forward
  simpa [mul_comm] using h

/-- A differential inequality `V' ≤ α (C − V)` keeps an initial bound `V ≤ C`
on `[start, ∞)`: the excess `V − C` decays from a nonpositive start. -/
theorem sublevel (start : ℝ) (value rate : ℝ → ℝ) (alpha bound : ℝ)
    (derivative : ∀ t ∈ Ici start, HasDerivWithinAt value (rate t) (Ici start) t)
    (decrease : ∀ t ∈ Ici start, rate t ≤ alpha * (bound - value t))
    (initial : value start ≤ bound) :
    ∀ t ∈ Ici start, value t ≤ bound := by
  intro t ht
  have h := decay start (fun t => value t - bound) rate alpha
    (fun t ht => (derivative t ht).sub_const bound)
    (fun t ht => (decrease t ht).trans (le_of_eq (by ring))) t ht
  have atStart : (value start - bound) * Real.exp (-alpha * (t - start)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr initial) (Real.exp_pos _).le
  linarith

/-! ## Orbital derivatives -/

/-- For `V` differentiable at `y`, `fderiv ℝ V y v` is the derivative of `V`
along the line through `y` in direction `v`. -/
theorem fderiv_apply_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {y v : E} {d : ℝ} (hV : DifferentiableAt ℝ V y)
    (line : HasDerivAt (fun t : ℝ => V (y + t • v)) d 0) : fderiv ℝ V y v = d := by
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hV' : HasFDerivAt V (fderiv ℝ V y) (y + (0 : ℝ) • v) := by
    simpa using hV.hasFDerivAt
  exact (hV'.comp_hasDerivAt (0 : ℝ) hl).unique line

/-- A chain rule along every coordinatewise differentiable curve, with derivative
`D (x t) v` for velocity `v`, identifies the Fréchet derivative of a
differentiable `V`: `fderiv ℝ V y v = D y v`. -/
theorem fderiv_apply_eq_of_chain {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    (D : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (hV : Differentiable ℝ V)
    (chain : ∀ (state : ℝ → Fin n → ℝ) (v : Fin n → ℝ) (t : ℝ),
      (∀ i, HasDerivWithinAt (fun t => state t i) (v i) univ t) →
      HasDerivWithinAt (fun t => V (state t)) (D (state t) v) univ t)
    (y v : Fin n → ℝ) : fderiv ℝ V y v = D y v := by
  apply fderiv_apply_eq_of_hasDerivAt (hV y)
  have coordinate (i : Fin n) :
      HasDerivWithinAt (fun t : ℝ => (y + t • v) i) (v i) univ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (y i)
    refine HasDerivAt.hasDerivWithinAt ?_
    simpa using h
  have h := chain (fun t => y + t • v) v 0 coordinate
  rw [hasDerivWithinAt_univ] at h
  simpa using h

/-! ## Invariance, existence and uniqueness of forward solutions -/

variable {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ} {C : ℝ}

/-- Strict decrease on the level set `V = C` keeps every forward solution that
starts in `{V ≤ C}` inside it. -/
theorem invariant (hV : Differentiable ℝ V)
    (boundary : ∀ y, V y = C → fderiv ℝ V y (F y) < 0) (start : ℝ) (x : ℝ → Fin n → ℝ)
    (derivative : ∀ t ∈ Ici start, ∀ i,
      HasDerivWithinAt (fun t => x t i) (F (x t) i) (Ici start) t)
    (initial : V (x start) ≤ C) : ∀ t ∈ Ici start, V (x t) ≤ C := by
  intro t ht
  have curve : IsIntegralCurveOn x (fun _ => F) (Icc start t) := fun s hs =>
    (hasDerivWithinAt_pi.mpr (derivative s hs.1)).mono Icc_subset_Ici_self
  exact MathlibExt.Analysis.ODE.mapsTo_sublevel_of_boundary_deriv_neg hV boundary curve initial
    ⟨ht, le_rfl⟩

/-- A locally Lipschitz field with strict decrease on the level set of a compact
sublevel has a forward solution from every point of that sublevel, and the
solution stays in it. -/
theorem exists_solution (hF : LocallyLipschitz F) (hV : Differentiable ℝ V)
    (compact : IsCompact {y | V y ≤ C}) (boundary : ∀ y, V y = C → fderiv ℝ V y (F y) < 0)
    (start : ℝ) (x₀ : Fin n → ℝ) (initial : V x₀ ≤ C) :
    ∃ x : ℝ → Fin n → ℝ, x start = x₀ ∧ (∀ t ∈ Ici start, V (x t) ≤ C) ∧
      ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => x t i) (F (x t) i) (Ici start) t := by
  obtain ⟨x, h0, inside, derivative⟩ :=
    MathlibExt.Analysis.ODE.exists_forward_solution_of_compact_sublevel hF hV compact start
      initial boundary
  exact ⟨x, h0, inside, fun t ht i => (hasDerivAt_pi.mp (derivative t ht) i).hasDerivWithinAt⟩

/-- Two forward solutions of a locally Lipschitz field from the same point agree
on the half-line if both stay in one compact set. -/
theorem unique_of_mem (hF : LocallyLipschitz F) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (start : ℝ) {x y : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => x t i) (F (x t) i) (Ici start) t)
    (hy : ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => y t i) (F (y t) i) (Ici start) t)
    (xK : ∀ t ∈ Ici start, x t ∈ K) (yK : ∀ t ∈ Ici start, y t ∈ K)
    (initial : x start = y start) : EqOn x y (Ici start) := by
  obtain ⟨L, hL⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  have vec (z : ℝ → Fin n → ℝ)
      (hz : ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => z t i) (F (z t) i) (Ici start) t)
      (s : ℝ) (hs : s ∈ Ici start) : HasDerivWithinAt z (F (z s)) (Ici start) s :=
    hasDerivWithinAt_pi.mpr (hz s hs)
  intro t ht
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => K)
    (a := start) (b := t) (fun _ _ => hL) ?_ ?_ ?_ ?_ ?_ ?_ initial ⟨ht, le_rfl⟩
  · exact fun s hs => (vec x hx s hs.1).continuousWithinAt.mono fun r hr => hr.1
  · exact fun s hs => (vec x hx s hs.1).mono fun r hr => hs.1.trans hr
  · exact fun s hs => xK s hs.1
  · exact fun s hs => (vec y hy s hs.1).continuousWithinAt.mono fun r hr => hr.1
  · exact fun s hs => (vec y hy s hs.1).mono fun r hr => hs.1.trans hr
  · exact fun s hs => yK s hs.1

/-- Forward uniqueness from a compact invariant sublevel: two forward solutions
from the same point of `{V ≤ C}` agree on the half-line. -/
theorem unique (hF : LocallyLipschitz F) (hV : Differentiable ℝ V)
    (compact : IsCompact {y | V y ≤ C}) (boundary : ∀ y, V y = C → fderiv ℝ V y (F y) < 0)
    (start : ℝ) {x y : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => x t i) (F (x t) i) (Ici start) t)
    (hy : ∀ t ∈ Ici start, ∀ i, HasDerivWithinAt (fun t => y t i) (F (y t) i) (Ici start) t)
    (initial : x start = y start) (inside : V (x start) ≤ C) : EqOn x y (Ici start) :=
  unique_of_mem hF compact start hx hy (invariant hV boundary start x hx inside)
    (invariant hV boundary start y hy (initial ▸ inside)) initial

end GimleLean.Analysis.ForwardSublevel
