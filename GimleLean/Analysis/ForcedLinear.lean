/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.ExistUnique
public import MathlibExt.Analysis.ODE.Duhamel

/-!
# Forced linear equations in `ℝⁿ`

For a linear map `L` on `ℝⁿ` and a forcing `f`, consider `x' = L x + f(t)`.

* A continuous forcing has a global solution from every initial value
  (`exists_solution`). This is Atlas's variation-of-constants theorem
  `duhamel_variation_of_constants`.
* A forcing continuous only on the forward half-line `[start, ∞)` has a solution
  there, with derivatives within the half-line (`exists_solution_on`): the
  forcing is frozen at its start value for earlier times.
* Two solutions with the same forcing and initial value agree on the forward
  half-line (`unique_on`): their difference solves `w' = L w` from zero, and `L`
  is Lipschitz.

Values before `start` are not constrained by the half-line statements.
-/

@[expose] public section

namespace GimleLean.Analysis.ForcedLinear

/-- Every continuous forcing has a global solution for every initial state. -/
theorem exists_solution {n : Nat} (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (forcing : ℝ → Fin n → ℝ) (continuous : Continuous forcing)
    (start : ℝ) (initial : Fin n → ℝ) :
    ∃ state : ℝ → Fin n → ℝ, state start = initial ∧
      ∀ t, HasDerivAt state (L (state t) + forcing t) t := by
  obtain ⟨state, hstart, -, hderiv, -⟩ :=
    MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants L forcing start initial
      continuous
  exact ⟨state, hstart, hderiv⟩

/-- A forcing continuous on the forward half-line has a solution there from any
initial value: the forcing is frozen at its start value for earlier times, which
makes it continuous on the whole line without changing it on the domain. -/
theorem exists_solution_on {n : Nat} (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (forcing : ℝ → Fin n → ℝ) (start : ℝ) (continuous : ContinuousOn forcing (Set.Ici start))
    (initial : Fin n → ℝ) :
    ∃ state : ℝ → Fin n → ℝ, state start = initial ∧
      ∀ t ∈ Set.Ici start, ∀ i, HasDerivWithinAt (fun t => state t i)
        ((L (state t) + forcing t) i) (Set.Ici start) t := by
  have frozen : Continuous fun t => forcing (max t start) :=
    continuous.comp_continuous (continuous_id.max continuous_const)
      (fun t => le_max_right t start)
  obtain ⟨state, hstart, hderiv⟩ := exists_solution L _ frozen start initial
  refine ⟨state, hstart, fun t ht i => ?_⟩
  have h := ((hasDerivAt_pi.mp (hderiv t)) i).hasDerivWithinAt (s := Set.Ici start)
  rwa [max_eq_left (Set.mem_Ici.1 ht)] at h

/-- The same input and initial value give the same state on the forward domain. -/
theorem unique_on {n : Nat} (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (forcing : ℝ → Fin n → ℝ) (start : ℝ) (x y : ℝ → Fin n → ℝ)
    (initial : x start = y start)
    (hx : ∀ t ∈ Set.Ici start, ∀ i, HasDerivWithinAt (fun t => x t i)
      ((L (x t) + forcing t) i) (Set.Ici start) t)
    (hy : ∀ t ∈ Set.Ici start, ∀ i, HasDerivWithinAt (fun t => y t i)
      ((L (y t) + forcing t) i) (Set.Ici start) t) :
    Set.EqOn x y (Set.Ici start) := by
  have difference : ∀ t ∈ Set.Ici start,
      HasDerivWithinAt (fun t => x t - y t) (L (x t - y t)) (Set.Ici start) t := by
    intro t ht
    have h := (hasDerivWithinAt_pi.mpr (hx t ht)).sub (hasDerivWithinAt_pi.mpr (hy t ht))
    convert! h using 1
    simp [map_sub]
  have zero : ∀ t ∈ Set.Ici start,
      HasDerivWithinAt (fun _ => (0 : Fin n → ℝ)) (L 0) (Set.Ici start) t := by
    intro t _
    simpa using hasDerivWithinAt_const t (Set.Ici start) (0 : Fin n → ℝ)
  intro t ht
  have equal : Set.EqOn (fun t => x t - y t) (fun _ => 0) (Set.Icc start t) :=
    ODE_solution_unique (v := fun _ z => L z) (fun _ => L.lipschitzWith)
      (fun u hu => (difference u hu.1).continuousWithinAt.mono (fun _ hv => hv.1))
      (fun u hu => (difference u hu.1).mono (fun _ hv => le_trans hu.1 hv))
      (fun u hu => (zero u hu.1).continuousWithinAt.mono (fun _ hv => hv.1))
      (fun u hu => (zero u hu.1).mono (fun _ hv => le_trans hu.1 hv))
      (by simp [initial])
  exact sub_eq_zero.mp (equal ⟨ht, le_rfl⟩)

end GimleLean.Analysis.ForcedLinear
