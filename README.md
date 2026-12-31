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

## Brownian step integrals

The [finite Itô isometry](GimleLean/Probability/BrownianStep.lean) applies
to square-integrable weights chosen from the Brownian path up to each
left endpoint. On a deterministic nondecreasing grid, the sum of weighted
increments has mean zero and second moment `∑ᵢ E[Hᵢ²] (tᵢ₊₁ − tᵢ)`.
Splitting an interval while keeping its weight fixed preserves the sum
pathwise. On a common grid, replacing each weight by the difference of two
weights gives the exact squared L² distance between the sums.

In the [examples](GimleLeanTest/Probability/BrownianStep.lean), the sum
`B₀(B₁ − B₀) + B₁(B₂ − B₁) + B₂(B₃ − B₂)` has second moment three.

The [Brownian integral](GimleLean/Probability/ItoIntegral.lean) extends
these sums by continuity to the closed span of elementary adapted
integrands in L²(dt; L²(P)). Each elementary integrand is a random weight
on a deterministic interval, measurable for the raw Brownian past at
its start. The [covariance formula](GimleLean/Probability/BrownianInterval.lean)
multiplies the overlap length by the expected product of the weights.
This handles unrelated grids. The values on elementary intervals determine
the linear isometry into L²(P) uniquely.
All integrals in this domain have mean zero.

### Continuous adapted integrands

Suppose `H` is measurable at each time, uses only the Brownian past,
has almost surely continuous paths and has finite integrated second
moment on `[0,T]`. The [dyadic left sums](GimleLean/Probability/ContinuousItoSums.lean)
converge in probability to the Itô integral. A deterministic subsequence
converges almost surely. The proof first clips the weights and then
refines the grid, so it needs no second moment bound on the path maximum.

Suppose in addition that `H` is jointly measurable and the drift has
almost surely continuous paths. At each fixed horizon the
[Euler sum theorem](GimleLean/Probability/EulerItoSums.lean) identifies
a limit in probability of uniform drift and noise sums with the initial
value plus the ordinary drift integral and the Itô integral.

### How should we sample Brownian motion?

For [Brownian motion as the integrand](GimleLean/Probability/BrownianIntegrand.lean),
the integral of `Bₜ` against `dBₜ` from zero to `T` has second moment `T²/2`.
On a deterministic partition with `n > 0` intervals, the mean-square error
of the left-endpoint sum is exactly

```text
½ ∑ᵢ Δtᵢ² = T²/(2n) + ½ ∑ᵢ (Δtᵢ − T/n)².
```

Equal spacing uniquely minimizes this error among those left sums.
For example, two equal steps on the unit interval give mean-square error
`1/4`. The [tests](GimleLeanTest/Probability/BrownianIntegrand.lean)
also cover repeated times and the empty partition.

### Quadratic variation and the compensated square

On a deterministic partition of `[0,T]`, write `Q = ∑ᵢ (ΔBᵢ)²`.
The [quadratic variation proof](GimleLean/Probability/BrownianVariation.lean)
gives `E[Q] = T` and `E[(Q − T)²] = 2 ∑ᵢ Δtᵢ²`. Thus the sums converge
to `T` in mean square exactly when the largest interval shrinks to zero.
The grids may be uneven or nonnested, and observation times may repeat.
If the sums of squared widths are summable across the sequence, convergence
also holds almost surely. Dyadic partitions satisfy this condition.

At a fixed horizon, the left sums and quadratic sums converge together
along dyadic grids. The [square identity](GimleLean/Probability/BrownianSquare.lean)
follows by telescoping the change in `B²` on each grid.

```text
∫₀ᵀ Bₜ dBₜ = (B_T² − T) / 2   almost surely.
```

For Brownian motion with almost surely continuous paths, the right side
defines a continuous version. For any such version of the integral, one
exceptional null set suffices for all times. The
[examples](GimleLeanTest/Probability/BrownianSquare.lean) include evaluation
at a path-dependent time and convergence on nonnested deterministic grids.

For Brownian motion with measurable coordinates, the
[continuous crossing bound](GimleLean/Probability/SquareIntegralCrossing.lean)
controls the probability that |B(t)² − t| reaches b by time T. The bound is
2T²/b² for b > 0. For any continuous version of the integral of B against
itself, the probability of reaching absolute value a > 0 is therefore at
most T²/(2a²). At T = a = 1 this gives one half.

### Itô's formula and the product rule

Fix a horizon `T` and use the dyadic subdivisions of `[0,T]`. For a real
Brownian motion with almost surely continuous paths, on a single event
of probability one the [chain rule](GimleLean/Probability/BrownianIto.lean)
holds for every twice continuously differentiable function `f`.

```text
lim Σ f′(B(tᵢ)) ΔBᵢ = f(B(T)) − f(0) − ½ ∫₀ᵀ f″(B(s)) ds.
```

The [weighted variation](GimleLean/Probability/WeightedVariation.lean)
argument allows two different intermediate points in each interval.
It gives the [covariation](GimleLean/Probability/BrownianProduct.lean)
of `f(B)` and `g(B)` as the time integral of `f′(B) g′(B)` for C¹ functions.
For C² functions both left sums in the product rule converge individually.
For example, the [product of B and B²](GimleLeanTest/Probability/BrownianProduct.lean)
has correction `2 ∫₀ᵀ B(s) ds`.

The pathwise formula includes [all polynomials](GimleLeanTest/Probability/BrownianIto.lean)
without growth restrictions. When `f′` is globally K-Lipschitz, the
[L² theorem](GimleLean/Probability/BrownianItoL2.lean) identifies the stochastic
term with the Itô integral of the L² limit `H` of the step integrands.
For almost every time `s`, `H(s)` equals `f′(B(s))` on `(0,T]` and zero
elsewhere, almost surely. The squared L² distance from the level `k`
step integrand to `H` is at most `K² T² / 2ᵏ`. The
[cosine example](GimleLeanTest/Probability/BrownianItoL2.lean) uses `f = sin`.

### Local Euler error

For a scalar solution started at x, `ito_frozen_moments` identifies the exact
mean-square error of freezing the stochastic integrand. The driftless theorem
`diffusion_defect_moments` assumes joint measurability of g(X), an Itô
representation at each time and a Lipschitz bound relative to x. The
error is centred and its second moment is at most 4 K² g(x)² h² for 4 K² h ≤ 1.

With drift f and diffusion g both K-Lipschitz, `drift_diffusion_defect_moments`
bounds the squared bias by 16 K² h³ (f(x)² + g(x)²) and the second moment by
64 K² h² (f(x)² + g(x)²) when h ≤ 1 and 32 K² h ≤ 1. This uses a common
Brownian increment, finite drift energy and an Itô representation at each time.

### From one step to a whole grid

`drift_diffusion_euler_maximal` bounds the probability that any of the first
n steps has absolute error at least δ. Both coefficients must vanish at zero.
Under the same small-step restrictions, the bound is

```text
exp((2K + 19K² + 2) n h) · 416 K⁴ h x₀² / δ².
```

The driving inputs within each grid are independent. Each input must preserve
the joint law of the endpoint and its Brownian increment at every deterministic
starting value. Given a coupling to the same target process on every sufficiently
fine uniform grid of fixed duration, `drift_diffusion_euler_convergence` gives
convergence of the maximum grid error in probability.
`continuous_safety_of_maximal_error` passes crossing estimates at lower levels
on arbitrarily fine grids to a continuous path. Continuity of the probability
bound at the barrier allows a touch between observations.

## Uneven observations of an Ornstein–Uhlenbeck process

For a centred Gaussian process with the zero-start Ornstein–Uhlenbeck
covariance, subtract the previous observation multiplied by `exp(−θh)`,
where `θ > 0` is the mean-reversion rate and `h` is the time between
observations. The [innovations](GimleLean/Probability/OUInnovations.lean)
are independent Gaussians on any deterministic nondecreasing grid. Their
variances are `σ²(1 − exp(−2θh))/(2θ)`, including zero for repeated times.
The [Gaussian argument](GimleLean/Probability/GaussianInnovations.lean)
allows deterministic coefficients that vary by observation index, subject
to the stated mean and covariance recurrences.

With almost surely continuous paths, the probability of reaching either
barrier `±b` by time `T` is at most `σ²T/b²` for `b > 0`.
The [proof](GimleLean/Probability/OUSafety.lean) constructs an example
by rescaling a time-changed Brownian motion. This gives the OU law without
identifying the input as the Brownian driver in the Langevin equation.
The [tests](GimleLeanTest/Probability/OUSafety.lean) include observations
at square times, repeated times, zero volatility and a zero horizon.

## Two functions of Brownian motion

For a standard Brownian motion `B`, the probability of reaching either
barrier `±b` by time `T` has the following upper bounds for `b > 0`.

| Path | Upper bound |
| --- | --- |
| [Compensated square](GimleLean/Probability/FeedbackEuler.lean) `B(t)² − t` | `2T²/b²` |
| [Exponential](GimleLean/Probability/GeometricCrossing.lean) `exp(σ B(t) − σ²t/2)` | `exp(σ²T)/b²` |

For the compensated square, subtracting the left sum `∑ 2B(tᵢ) ΔBᵢ`
from the target gives the sum of squared increments minus elapsed time.
The [fourth-moment calculation](GimleLean/Probability/WeightedSquareError.lean)
also controls sums of centred squares with weights chosen before each
increment. If the weights have absolute value at most `M` before the first
error crossing, the probability bound scales by `M²`. With unit weights,
the [example](GimleLeanTest/Probability/BrownianCrossings.lean) bounds the
probability of an absolute error of at least one anywhere on a 200-step
grid over one time unit by `1/100`.

For a jointly measurable drift with finite expected square energy, the
[drift estimate](GimleLean/Probability/TimeEnergy.lean) bounds the mean
squared error of holding the drift fixed by the horizon times its integrated
mean squared deviation. The frozen value may be random. Using the initial
observation requires checking its square integrability separately, since
the time integral excludes zero.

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

## Exponential diffusions

For a jointly measurable real Brownian motion, the
[exponential identities](GimleLean/Probability/ExponentialIto.lean)
hold almost surely at each fixed time for every real initial value `x`.

- `x exp(σB(t) − σ²t/2)` solves `dX = σX dB` for any real `σ`.
- `x exp(B(t) − 3t/2)` solves `dX = −X dt + X dB`.

The driving process in each integral is the same `B` as in the formula.
The proof also covers a multiplier starting at one almost surely
with continuous time derivative. It may depend on the Brownian path, provided the resulting noise
coefficient is adapted, jointly measurable and of finite energy.
The [examples](GimleLeanTest/Probability/ExponentialIto.lean) cover
negative volatility, a negative initial state and zero volatility.

## One bound for all times

For a standard Brownian motion `B`, put `G(t) = exp(B(t) − 3t/2)` and
`X(t) = G(t) / √(1 + 2 ∫₀ᵗ G(s)² ds)`. The [split approximation](GimleLean/Probability/CubicNoise.lean)
first applies the cubic drift step and then multiplies by the exponential
increment. Comparing it with Euler up to first exit gives a crossing bound
of `1/b²` for any positive level `b`, independent of the horizon.

The [all-time proof](GimleLean/Probability/CubicNoiseSafety.lean) takes the
increasing union of the crossing events over integer horizons. In particular,
with probability at least `15/16`, the path stays strictly between zero and
four for every nonnegative time. The [example](GimleLeanTest/Probability/CubicNoiseSafety.lean)
also checks that strict safety at level one fails at time zero.

For a Brownian version with measurable coordinates and every path continuous,
the [integral equation](GimleLean/Probability/CubicIto.lean) proves that
this same positive process solves `dX = (−X − X³) dt + X dB` from one.
The identity holds almost surely at each fixed time. Both coefficients
have finite integrated second moments on each finite interval. The
[example](GimleLeanTest/Probability/CubicIto.lean) checks that subtracting
the initial value and accumulated drift leaves a square-integrable
random variable of mean zero.

## Verify

Run `lake build` to build the library and the `GimleLeanTest` regression suite.
The tests include axiom reports for exported results; the allowed axioms are
Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The same build
runs in GitHub Actions.

## Provenance and license

This library collects mathematical formalizations developed by Gimle Labs and
extracted from earlier Gimle projects. Library modules carry their original copyright
notices; the library is released under the [MIT license](LICENSE).
