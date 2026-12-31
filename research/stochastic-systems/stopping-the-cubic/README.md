# How likely is a noisy system to reach four?

[Research Note](https://gimlelabs.com/research-notes/stopping-the-cubic/) ·
[Annotated Lean notebook](FirstExitNotebook.lean) ·
[Checked reader](https://notebooks.gimlelabs.com/stochastic-systems/FirstExitNotebook.html)

Starting at one, consider the Itô equation driven by standard Brownian motion

$$
dX_t=-(X_t+X_t^3)\,dt+X_t\,dB_t.
$$

We construct a solution whose probability of ever reaching $b>1$ is
exactly $S(1)/S(b)$, where

$$
S(x)=\int_0^x u^2e^{u^2}\,du.
$$

At four this is about one in 27 million, and the proof places it between
one in 29 million and **one in 26 million**. Otherwise the solution stays
strictly between zero and four at every nonnegative time. Touching the
boundary counts as reaching it. There is no claim of uniqueness.

An earlier version of this project proved only the bound $1/16$. That
argument is kept as the first step, since it needs less about the equation.

## Read the argument

1. At step length $1/200$, the Euler inputs $4.01$ and $-0.87$ give
   $1,5,0$. The stopped comparison retains five. This is a deterministic
   test, separate from the independent Gaussian inputs used for probabilities.
2. [The square estimate](Crossing/SplitEuler.lean) bounds the probability
   that any Euler mark in a finite prefix has magnitude at least $r$ by
   $1/r^2$ for $0<r\le4$ and $h\le1/49$. Euler can change sign.
3. [The stopped transfer](Crossing/StoppedTransfer.lean) compares two
   schemes started together with the same increments. Keep the first
   exit mark of either one, including overshoot. Local moments suffice.
   For $h=T/n\le 1/147$ the chance that the stopped gap reaches $\delta>0$
   by tick $n>0$ is at most $32896 T^2 e^{3T}/(n\delta^2)$.
   This estimate may exceed one. It bounds a gap **between two grid schemes**.
4. [The solution](Crossing/CubicNoise.lean) is a damped exponential times
   a positive factor. Its integral equation holds almost surely at each
   fixed time. [Split convergence](Crossing/CubicSplit.lean) controls
   the second gap at all grid marks on compact intervals along almost every
   path. [Continuity and increasing horizons](Crossing/CubicNoiseSafety.lean)
   yield one event over the whole half-line.
5. [The scale function](Crossing/ScaleStep.lean) has zero drift along the
   equation. One split step changes its average by at most a constant
   times $h^{3/2}$, uniformly over starting states between zero and $r$.
6. [The stopped split chain](Crossing/ScaleCrossing.lean) then bounds the
   discrete crossing probability from both sides.
   [The limit](Crossing/ScaleProbability.lean) in the mesh, the horizon and
   the outer level gives the exact probability.
   [Derivative comparisons](Crossing/ScaleValue.lean) bound its value at four.

## Check the project

Run these commands from this folder with Lean 4.36.0 available through Elan.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The first build needs the public Atlas and Mathlib dependencies pinned in
the manifest. [Checks.lean](Checks.lean) includes the step-size endpoints
and an initial boundary hit. [Audit.lean](Audit.lean) checks every project
module for extra axioms and reports the dependencies of all eleven notebook
theorems. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The supporting mathematics is adapted from Gimle Lean, revision
`93c093742266423efedd6db3b1da9267d8aafd1a`, under the MIT license.
The included modules use project-local imports. Only the nonexpansion
inequality is needed from the additive cubic approximation. The notebook
defines its example through the scalar recurrence and requires no separate
Gimle package. Copyright 2025-2026 Gimle Labs.

To refresh the native saved record from the repository root, follow the
gallery environment setup and run
`python -m scripts.recheck --no-runs --only FirstExitNotebook`.
