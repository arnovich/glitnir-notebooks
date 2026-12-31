# Damping and linear systems

[Scalar decay](examples/basics/ScalarDecay.lean) uses Mathlib to check a bound on a decaying quantity.
[The Fibonacci stream](examples/circuits/LinearCircuitFibonacci.lean) and
[Jordan chains](examples/circuits/LinearCircuitJordan.lean) use [Atlas](https://github.com/facebookresearch/atlas-lean)
to extend a finite comparison to every time step.

Run these commands from this folder with Lean installed through Elan.

```sh
lake exe cache get
lake build
```

Expect a `sorry` warning in ScalarDecay. The false claim `energy_above_floor`
is deliberately admitted so the reader can compare it with a checked claim.
