# A feedback loop with a load that can arrive at any time

Open [SAIFResources.lean](SAIFResources.lean) for the annotated argument.
Its theorem `SAIF.Notebook.any_switch` starts with a real switch time
in [0,100]. It gives a solution, uniqueness on the positive-denominator
domain, an output ceiling of 2.6, a controller pool ceiling of 8,
a supply rate bound of 4 and integral bounds of 261.2 and 420.
The endpoints are included. These estimates give no settling time.

## Check the proof

Use Lean 4.36.0. The manifest pins Mathlib and its dependencies.
In the extracted directory, run

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The build includes endpoint checks in `Checks.lean`. The audit checks
the transitive axiom dependencies of the project's theorems against
`propext`, `Classical.choice` and `Quot.sound`.

## Read the argument

- [Model](SAIF/Model.lean) defines the five equations, physical bounds and switch.
- [Switch](SAIF/Switch.lean) joins the solutions and proves uniqueness.
- [Bounds](SAIF/Bounds.lean) bounds the occupied sites and a combination of all five variables.
- [Pool](SAIF/Pool.lean) and [Peak](SAIF/Peak.lean) control the controller sum and unbound output.
- [Budgets](SAIF/Budgets.lean) integrates two inequalities through the switch.
- [Resources](SAIF/Resources.lean) gives the existence and budget theorem.
