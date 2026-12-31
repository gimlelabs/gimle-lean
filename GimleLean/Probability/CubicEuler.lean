/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import GimleLean.Probability.AdditiveEuler
public import GimleLean.Probability.CubicSolution

/-!
# Pathwise Euler approximation for additive forcing and cubic drift

Fix a solution on a finite interval. On a box containing its range with a unit
to spare, sufficiently short Euler steps do not increase distances. Uniform
continuity of the drift along the solution controls the error made by replacing
each integral by its left rectangle. The driving increments cancel exactly.

The required grid resolution can depend on the path. This result gives no
uniform moment bound on the numerical iterates.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace GimleLean.Probability

/-- The cubic drift step cannot stretch the gap inside a fixed box when the step is small. -/
theorem cubic_step_nonexpanding {a b M h : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hh : 0 ≤ h) (hsmall : h * (3 * M ^ 2) ≤ 1) :
    |(a - h * a ^ 3) - (b - h * b ^ 3)| ≤ |a - b| := by
  have ha₂ := sq_le_sq.mpr (ha.trans (le_abs_self M))
  have hb₂ := sq_le_sq.mpr (hb.trans (le_abs_self M))
  have hlo : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith only [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have hhi : a ^ 2 + a * b + b ^ 2 ≤ 3 * M ^ 2 := by
    nlinarith only [sq_nonneg (a - b), ha₂, hb₂]
  have hpos := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hhi hh).trans hsmall)
  rw [show (a - h * a ^ 3) - (b - h * b ^ 3) =
      (a - b) * (1 - h * (a ^ 2 + a * b + b ^ 2)) by ring,
    abs_mul, abs_of_nonneg hpos]
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (mul_nonneg hh hlo))

variable {w x : ℝ≥0 → ℝ}

/-- For every solution of the cubic integral equation, explicit Euler iteration
using the same driving increments converges uniformly over all grid marks up to T. -/
theorem cubic_euler_approx (hs : SolvesCubic w x) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, let h := T / (n : ℝ≥0)
      ∀ k ≤ n, |x (k • h) - Stepped.run (fun y d : ℝ => y - (h : ℝ) * y ^ 3 + d) 0
        (fun i : ℕ => w ((i + 1) • h) - w (i • h)) k| ≤ δ := by
  exact additive_euler_approx (f := fun x => x ^ 3) (by fun_prop) hs
    (fun M => ⟨3 * M ^ 2, fun _ _ _ => cubic_step_nonexpanding⟩) T hδ

/-- At the final mark the numerical states converge to the solution value.
This identifies each coordinate using only increments up to that time. -/
theorem cubic_euler_limit (hs : SolvesCubic w x) (t : ℝ≥0) :
    Tendsto (fun n : ℕ =>
      let h := t / (n : ℝ≥0)
      Stepped.run (fun y d : ℝ => y - (h : ℝ) * y ^ 3 + d) 0
        (fun i : ℕ => w ((i + 1) • h) - w (i • h)) n) atTop (𝓝 (x t)) := by
  exact additive_euler_limit (f := fun x => x ^ 3) (by fun_prop) hs
    (fun M => ⟨3 * M ^ 2, fun _ _ _ => cubic_step_nonexpanding⟩) t

/-- Euler limits identify the unique solution for each continuous driving path. -/
theorem existsUnique_solvesCubic (hw : Continuous w) : ∃! x, SolvesCubic w x := by
  obtain ⟨x, hx⟩ := exists_solvesCubic hw
  refine ⟨x, hx, fun y hy => funext fun t => ?_⟩
  exact tendsto_nhds_unique (cubic_euler_limit hy t) (cubic_euler_limit hx t)

end GimleLean.Probability
