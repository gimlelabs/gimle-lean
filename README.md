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
- **Probability and finance:** [stepped systems](GimleLean/Probability/Stepped.lean),
  [continuous crossing bounds](GimleLean/Probability/GridTransfer.lean),
  [Euler error estimates](GimleLean/Probability/EulerMoments.lean),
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

## From grid observations to a continuous crossing bound

These modules were added after `v0.1.0`. To try them in this checkout, run
`lake build GimleLeanTest.Probability.CubicSafety`.

Suppose a continuous path reaches a level `b > 0` by time `T`. A grid can
miss the peak, but every sufficiently fine uniform grid detects a crossing
of each fixed lower level `0 < r < b`. [GridTransfer](GimleLean/Probability/GridTransfer.lean)
uses this observation to pass probability bounds to the limit as `r`
approaches `b`. [SteppedTransfer](GimleLean/Probability/SteppedTransfer.lean)
requires the joint law of the inputs on each grid. Matching the individual
marginals alone does not determine the crossing probability.

For a numerical approximation, [StoppedTransfer](GimleLean/Probability/StoppedTransfer.lean)
freezes the reference and numerical states together at the first exit of
either state from a bounded interval. The local second-moment estimates
must cover the step that crosses the boundary, including any overshoot.
The [regressions](GimleLeanTest/Probability/StoppedTransfer.lean) include a
path that exits and immediately returns.

Given a continuous solution from zero with additive forcing and continuous
drift, [Euler approximation](GimleLean/Probability/AdditiveEuler.lean)
converges uniformly at grid marks on each finite horizon if sufficiently
short drift steps are nonexpanding on each bounded interval. The [Langevin proof](GimleLean/Probability/AdditiveLangevin.lean)
constructs the unique solution of `dX = −θX dt + σ dB` from zero with the
specified Brownian driver for `θ ≥ 0`. It bounds the probability of reaching
either barrier `±b` by time `T` by `σ²T/b²` for `b > 0`. The
[example](GimleLeanTest/Probability/AdditiveLangevin.lean) proves that for
`θ = 1` and `σ = 1/2` the path stays strictly inside `(−1,1)` through time one
with probability at least `3/4`.

The same Euler argument applies to a nonlinear drift. Given a standard
Brownian motion `B`, the equation
`dX = −X³ dt + dB` with `X₀ = 0` has a continuous solution satisfying
`P(∃ t ∈ [0,T], |Xₜ| ≥ b) ≤ T/b²` for `b > 0`.
The [proof](GimleLean/Probability/CubicSafety.lean) uses pathwise Euler
approximation and bounds the drift of the squared state before exit.
The [worked example](GimleLeanTest/Probability/CubicSafety.lean) gives a
bound of `1/4` for reaching either `−2` or `2` by time one.

## Verify

Run `lake build` to build the library and the `GimleLeanTest` regression suite.
The tests include axiom reports for exported results; the allowed axioms are
Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The same build
runs in GitHub Actions.

## Provenance and license

This library collects mathematical formalizations developed by Gimle Labs and
extracted from earlier Gimle projects. Library modules carry their original copyright
notices; the library is released under the [MIT license](LICENSE).
