/- Copyright (c) 2025 Gimle Labs. Released under the MIT license; see LICENSE. -/

module

public import GimleLean.PDE.GalerkinFamily
public import GimleLean.Streams.Torus

/-!
# The Galerkin family's coupling is the torus cosine coupling

`Streams.Torus.cosineCoupling` restates, over `ℚ`, the ordered-pair coupling
`Family.coefficient` of the cosine Galerkin family (`GimleLean.PDE.GalerkinFamily`),
and `Torus.transport_eq_cosine` says that the exponential-basis transport of
the vorticity agrees with it on even data up to the change to cosine
amplitudes. This module closes the loop: the real coupling of the family is the
cast of the rational coupling of the torus, definitionally in each of its three
factors (`cross`, `lam` and `S` are the same integer definitions in both).
-/

@[expose] public section

namespace GimleLean.PDE.GalerkinFamily

open GimleLean.Streams

/-- `Family.coefficient` is the cast of `Torus.cosineCoupling`. -/
theorem coefficient_eq_cosineCoupling (p q k : Wave) :
    coefficient p q k = ((Torus.cosineCoupling p q k : ℚ) : ℝ) := by
  rw [coefficient, Torus.cosineCoupling,
    show cross p q = Torus.cross p q from rfl, show lam p = Torus.lam p from rfl,
    show S p q k = Torus.S p q k from rfl]
  push_cast
  ring

#print axioms coefficient_eq_cosineCoupling

end GimleLean.PDE.GalerkinFamily
