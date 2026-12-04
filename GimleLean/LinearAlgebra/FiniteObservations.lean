/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import MathlibExt.LinearAlgebra.FiniteObservations

/-! # Distinguishing indices for finite linear observations

Atlas proves that two initialized linear systems with fixed linear readouts have
the same output at every time exactly when their outputs agree at the indices
below the sum of their dimensions (`Matrix.observation_prefix_iff_all`). That
proof, and the definition `Matrix.observation`, are reused from Atlas and are not
repeated here.

This module adds the contrapositive that Atlas does not state: two systems whose
outputs differ at some time already differ at an index below the sum of their
dimensions. The statement is over any field. It concerns outputs for the given
initial vectors and readouts; it is not state-space conjugacy and gives no bound
on unobserved coordinates.
-/

@[expose] public section

namespace GimleLean.LinearAlgebra.FiniteObservations

open Matrix

/-- Any unequal output has a distinguishing index strictly below total dimension. -/
theorem observation_distinguishing_index {K : Type*} [Field K] {d₁ d₂ : ℕ}
    (A₁ : Matrix (Fin d₁) (Fin d₁) K) (x₁ c₁ : Fin d₁ → K)
    (A₂ : Matrix (Fin d₂) (Fin d₂) K) (x₂ c₂ : Fin d₂ → K)
    (h : ∃ n : ℕ, observation A₁ x₁ c₁ n ≠ observation A₂ x₂ c₂ n) :
    ∃ n < d₁ + d₂, observation A₁ x₁ c₁ n ≠ observation A₂ x₂ c₂ n := by
  contrapose! h
  exact (observation_prefix_iff_all A₁ x₁ c₁ A₂ x₂ c₂).mp h

end GimleLean.LinearAlgebra.FiniteObservations
