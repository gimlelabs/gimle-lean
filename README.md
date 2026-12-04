# Gimle Lean

Gimle Lean is a Lean 4 library of reusable mathematics in analysis, partial
differential equations, formal power series, probability, finance, and linear
algebra. It builds on Mathlib and [Atlas](https://github.com/facebookresearch/atlas-lean).
The library contains mathematical statements and examples, not application
circuits or checker code. It is an independent package; its contents are not
necessarily part of Atlas.

## Use the library

Install [elan](https://lean-lang.org/install/) and use Lean
`leanprover/lean4:v4.36.0`. In a Lake project with the same toolchain, add:

```toml
[[require]]
name = "gimle_lean"
git = "https://github.com/gimlelabs/gimle-lean.git"
rev = "v0.1.0"
```

Then run `lake update` and import the modules you need, for example:

```lean
import GimleLean.Analysis.ErrorEnvelope
import GimleLean.Streams.ColeHopf

#check GimleLean.Analysis.ErrorEnvelope.homogeneous_comparison
```

The `v0.1.0` tag pins the first tested release. For later versions, use a
tested release tag or commit.
The package pins Atlas to a public revision in [lakefile.toml](lakefile.toml);
Mathlib and Physlib follow Atlas's Lake manifest. A consuming project must use
compatible dependency revisions.

## What's included

- **Analysis and ODEs:** [error envelopes](GimleLean/Analysis/ErrorEnvelope.lean),
  [scalar comparison](GimleLean/Analysis/ScalarComparison.lean),
  [quadratic trapping](GimleLean/Analysis/QuadraticTrapping.lean), and
  [exponential polynomials](GimleLean/Analysis/ExpPolynomial.lean).
- **Formal streams and PDEs:** [coefficient streams](GimleLean/Streams/Core.lean),
  [heat evolution](GimleLean/Streams/Heat.lean),
  [Cole–Hopf](GimleLean/Streams/ColeHopf.lean),
  [Fourier and Euler solutions](GimleLean/Streams/EulerSolution.lean), and
  [Galerkin families](GimleLean/PDE/GalerkinFamily.lean).
- **Probability and finance:** [stepped systems](GimleLean/Probability/Stepped.lean)
  and [pathwise hedging](GimleLean/Finance/PathwiseHedging.lean).
- **Linear algebra:** [rational quadratic forms](GimleLean/LinearAlgebra/RationalQuadraticForm.lean),
  [LDLᵀ certificates](GimleLean/LinearAlgebra/RationalLDL.lean), and
  [Bernstein matrix forms](GimleLean/LinearAlgebra/BernsteinMatrix.lean).
- **Worked mathematics:** [heat](GimleLean/Examples/ExpHeat.lean),
  [Burgers fronts](GimleLean/Examples/BurgersFront.lean), and
  [three-mode Euler streams](GimleLean/Examples/EulerThreeMode.lean).

The modules document their statements and assumptions. Import `GimleLean` to
load the whole library, or import individual modules for a smaller dependency
surface.

## Verify

Run `lake build` to build the library and the `GimleLeanTest` regression suite.
The tests include axiom reports for exported results; the allowed axioms are
Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The same build
runs in GitHub Actions.

## Provenance and license

This library collects mathematical formalizations developed by Gimle Labs and
extracted from earlier Gimle projects. Library modules carry their original copyright
notices; the library is released under the [MIT license](LICENSE).
