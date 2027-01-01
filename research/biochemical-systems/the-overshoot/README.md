# Can feedback make up a shortage without overshooting?

A feedback loop holds the free amount of a molecule at a target. New binding sites take
some of it up. The loop restores the amount, and on the way it always passes the target.
See [the annotated Lean notebook](OvershootNotebook.lean).

A precursor makes the output, and two controller species that remove each other in pairs
set its production. Their difference stores the running output error. The loop starts at
rest, and a fixed number of empty sites appears at time zero. All rates are positive.

## Results

- With production proportional to the first controller species, every choice of rates,
  gain and number of sites gives exactly one motion. No amount is ever negative.
- In each of these motions the output falls below target and at some time is above it.
- The same holds for any demand that takes a bounded total amount, once the output is below
  target, and for any production law that rises with the first species and falls with the
  second.
- It also holds if production is limited, as long as the limit is enough to hold the target.
- For proportional production, the area above target catches up with the area below it at
  arbitrarily late times, up to any chosen error.
- With a constant supply the same sites never lift the output above target. The area below it
  is at most the amount held by the sites at target, divided by the loss rate.

## Proof map

1. [Barrier](Rebound/Barrier.lean) collects comparison facts for functions of time.
2. [Overshoot](Rebound/Overshoot.lean) holds the main argument. If the output never passed
   the target, the stored error would stay below its resting value. Production would then stay too
   high, and output plus bound output would grow without limit. The same file compares the areas.
3. [Global](Rebound/Global.lean) gives existence and uniqueness for all later times.
4. [Binding](Rebound/Binding.lean) adds the binding sites and treats the constant supply.
5. [Laws](Rebound/Laws.lean) checks the proportional and the limited production laws, and
   [Statements](Rebound/Statements.lean) puts the results in the form used in the notebook.

## Limits

The loop starts at rest and its controller species are lost only by removing each other.
The sAIF projects next to this one also let them decay, which this proof does not cover.
There is no bound on the height or the time of the overshoot, and no claim that the loop
settles. In simulations with a high gain it keeps oscillating. The area comparison is proved
only for production that depends on the first controller species alone. The curves in the
research note are numerical simulations.

## Background

The controller is due to [Briat, Gupta and Khammash](https://arxiv.org/abs/1410.6064). In linear
control it is well known that a loop that stores the error and then settles must overshoot after a shortage.
The closest nonlinear result we found is by
[Cappelletti, Gupta and Khammash](https://arxiv.org/abs/1910.05531), who study the long-run
behavior of related networks under disturbances. We have not found an earlier proof that every
tuning of this loop overshoots from rest without assuming that it settles.

## Check the proof

Run these commands from this folder with Lean 4.36.0 available through Elan.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The first build needs the public Atlas and Mathlib dependencies pinned in the
manifest. Atlas supplies the existence theorem for the equation of motion.
[Checks](Checks.lean) applies the results to the rates used in the research note's figure.
[Audit](Audit.lean) checks every theorem in the eight project modules for dependencies
outside `propext`, `Classical.choice` and `Quot.sound`.
