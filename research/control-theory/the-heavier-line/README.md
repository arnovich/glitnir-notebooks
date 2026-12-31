# A stronger line can stop a grid from settling

Four equal power lines carry a load from a source to a sink through two
junctions. Raising the capacity of any one of them can make it impossible for
the grid to settle. See [the annotated Lean notebook](GridNotebook.lean).

Phases follow the swing equation with any positive inertias and damping. A line
of capacity k carries k sin(difference of phases). The grid settles if every phase
difference converges. The original lines have capacity one.

## Results

- Every start has exactly one motion for all later times.
- The equal grid carries at most 2 with all phases locked, and attains it.
- Changing any one line, up or down, lowers that limit.
- If one line has capacity 2 or more, the limit is at most 1.9.
- For 0 ≤ P < 2 the equal grid returns to its locked state after every small
  enough disturbance.
- If the load is not carried by a locked state, no motion settles.
- So for 1.9 < P < 2 the equal grid settles from nearby starts, and each grid
  with one line at capacity 2 or more settles from no start at all.

## Proof map

1. [Capacity](Upgrade/Capacity.lean) treats the balance of power at the
   junctions. The phase differences along the two routes have the same sum. This
   prevents all lines from reaching their best angle after a change.
2. [Motion](Upgrade/Motion.lean) proves existence and uniqueness. An energy
   estimate and damping give settling. If the phase differences converge,
   the limiting flows balance, which rules out loads above the limit.

## Limits

The network has four nodes and equal lines before the change. The window from
1.9 to 2 is not the widest possible. Settling of the equal grid is local, with
no estimate of how large a disturbance may be. Nothing is claimed about the
stronger grid at loads of 1.9 or below. The model has no voltage dynamics, line
losses or protective equipment.

## Background

[Witthaut and Timme](https://doi.org/10.1088/1367-2630/14/8/083036) showed that
adding or strengthening lines can destroy the locked state of such networks, and
[their later work](https://arxiv.org/abs/1305.2060) studies the failures that
follow from single added links. The effect is related to Braess's paradox. We have
not found an earlier proof that covers every line of such a network and
rules out settling from every start.

## Check the proof

Run these commands from this folder with Lean 4.36.0 available through Elan.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The first build needs the public Atlas and Mathlib dependencies pinned in the
manifest. Atlas supplies the existence theorem for the equation of motion.
[Checks](Checks.lean) applies the results at load 1.95. [Audit](Audit.lean)
checks every theorem in the four project modules for dependencies outside
`propext`, `Classical.choice` and `Quot.sound`.
