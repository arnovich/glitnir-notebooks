# Can one missing bit defeat every production schedule?

Open [MissingBitNotebook.lean](MissingBitNotebook.lean) for the annotated
argument. The final theorem is `MissingBit.Notebook.one_missing_bit`.

A metabolite must remain between 0.8 and 1.2 throughout [4,7]. Demand
either stays at zero or rises once. Its possible amplitude and arrival time,
every coefficient and the initial state can all be known. Only the occurrence
of the step is hidden.

- One continuous rule reading the metabolite keeps it in range from time 3
  through time 25. The proof covers every measurable demand in [0,1.01].
- Given the future, a time schedule reproduces that feedback trajectory.
- No single schedule keeps both histories in range on [4,7].

Both types of input obey a production ceiling of 14.4. The comparison
concerns this four-state mathematical model with exact state feedback.
It gives no guarantee for delayed or noisy measurements.

## Check the proof

The project uses Lean 4.36.0 and pins Mathlib and its dependencies.
From the directory containing this file, run

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

[Checks.lean](Checks.lean) includes endpoint cases, a nonintegral arrival,
and instances of both removal laws. [Audit.lean](Audit.lean) checks the
transitive axiom dependencies of the project's theorems, including private
helpers, against `propext`, `Classical.choice` and `Quot.sound`.

## Read the proof

- [Model](MissingBit/Model.lean) and [Inputs](MissingBit/Inputs.lean)
  specify the equations, parameter ranges, data and two histories.
- [Comparison](MissingBit/Comparison.lean) proves bounds directly
  from integral increments, including for discontinuous demand.
- [Picard](MissingBit/Picard.lean), [Regularity](MissingBit/Regularity.lean),
  [Existence](MissingBit/Existence.lean) and [Physical](MissingBit/Physical.lean)
  construct solutions and derive the bounds needed for uniqueness.
- [Regulation](MissingBit/Regulation.lean) proves the deadline.
  [Solutions](MissingBit/Solutions.lean) gives uniqueness and exact replay.
- [Upstream](MissingBit/Upstream.lean) proves that a common input fixes
  the first three coordinates. [Gap](MissingBit/Gap.lean) bounds the
  remaining rate difference. [MissingBit](MissingBit.lean) integrates it
  to obtain the contradiction.
