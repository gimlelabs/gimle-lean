/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.Analysis.ForcedLinear

/-!
# Autonomous linear equations in `ℝⁿ`

For a continuous linear map `L` on `ℝⁿ`, consider `x' = L x`.

* A rational matrix `a` acts on `ℝⁿ` by exact real row sums (`rationalOperator`).
* The operator exponential `t ↦ exp ((t - start) • L) initial` is a solution
  for every real time (`solution`, `solution_hasDerivAt`), with no
  diagonalization or eigenvalue hypothesis. Its derivative is Atlas's
  variation-of-constants theorem `duhamel_variation_of_constants` with zero
  forcing.
* Hence every initial value has a solution on the forward half-line
  `[start, ∞)` (`exists_solution`), and two solutions with the same initial
  value agree there (`unique_on`, the zero-forcing case of
  `ForcedLinear.unique_on`).

Values before `start` are not constrained by the half-line statements.
-/

@[expose] public section

namespace GimleLean.Analysis.AutonomousLinear

/-- A rational matrix acts continuously by exact real row sums. -/
noncomputable def rationalOperator {n : Nat} (a : Fin n → Fin n → ℚ) :
    (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
  ContinuousLinearMap.pi (fun i => ∑ j, (a i j : ℝ) • ContinuousLinearMap.proj j)

@[simp] theorem rationalOperator_apply {n : Nat} (a : Fin n → Fin n → ℚ)
    (x : Fin n → ℝ) (i : Fin n) :
    rationalOperator a x i = ∑ j, (a i j : ℝ) * x j := by
  simp [rationalOperator]

/-- The operator exponential gives a trajectory for every real time. -/
noncomputable def solution {n : Nat} (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (start : ℝ) (initial : Fin n → ℝ) : ℝ → Fin n → ℝ :=
  fun t => NormedSpace.exp ((t - start) • L) initial

@[simp] theorem solution_initial {n : Nat} (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (start : ℝ) (initial : Fin n → ℝ) : solution L start initial start = initial := by
  simp [solution, NormedSpace.exp_zero]

/-- No diagonalization or eigenvalue hypothesis is needed: this is Atlas's
variation-of-constants formula with zero forcing. -/
theorem solution_hasDerivAt {n : Nat} (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (start : ℝ) (initial : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (solution L start initial) (L (solution L start initial t)) t := by
  obtain ⟨x, -, formula, deriv, -⟩ :=
    MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants L 0 start initial
      continuous_const
  have eq : x = solution L start initial := funext fun s => by simp [formula s, solution]
  simpa [eq] using deriv t

/-- A global linear solution satisfies the forward coordinate-derivative relation. -/
theorem exists_solution {n : Nat} (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (start : ℝ) (initial : Fin n → ℝ) :
    ∃ state : ℝ → Fin n → ℝ, state start = initial ∧
      ∀ t ∈ Set.Ici start, ∀ i,
        HasDerivWithinAt (fun t => state t i) (L (state t) i) (Set.Ici start) t := by
  refine ⟨solution L start initial, solution_initial L start initial, ?_⟩
  intro t _ i
  exact ((hasDerivAt_pi.mp (solution_hasDerivAt L start initial t)) i).hasDerivWithinAt

/-- Uniqueness is restricted to the forward half-line. Values before the initial
instant are not constrained by the within-domain derivative assumptions. -/
theorem unique_on {n : Nat} (L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (start : ℝ)
    (x y : ℝ → Fin n → ℝ) (initial : x start = y start)
    (hx : ∀ t ∈ Set.Ici start, ∀ i,
      HasDerivWithinAt (fun t => x t i) (L (x t) i) (Set.Ici start) t)
    (hy : ∀ t ∈ Set.Ici start, ∀ i,
      HasDerivWithinAt (fun t => y t i) (L (y t) i) (Set.Ici start) t) :
    Set.EqOn x y (Set.Ici start) :=
  GimleLean.Analysis.ForcedLinear.unique_on L 0 start x y initial (by simpa using hx)
    (by simpa using hy)

end GimleLean.Analysis.AutonomousLinear
