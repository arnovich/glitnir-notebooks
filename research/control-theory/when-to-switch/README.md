# How long must a system stay before it can switch?

Two modes each return to rest. Alternating between them too quickly can make the
state grow without bound. This project finds the exact shortest safe stay.
See [the annotated Lean notebook](SwitchNotebook.lean).

In the first mode u′ = Kv − u and v′ = −v, with a push K ≥ 0. In the second
the roles of u and v are exchanged. A schedule lists how long each stay
lasts. The modes alternate and the state is continuous at every switch.

## Results

- Each mode settles on its own for every K.
- For K ≤ 2 no schedule moves the state further from rest than its start.
- For K > 2 there is one T > 0 with sinh T = KT/2. If every stay lasts at
  least T, the state is no further from rest at any switch than at the start.
  If the system switches every τ < T, an explicit start grows without bound.
- For K = 3, T lies strictly between 1.62 and 1.63.
- If every stay lasts at least τ > T, the distance from rest decays at rate
  1 − arsinh(Kτ/2)/τ in elapsed time, up to a fixed factor. The stays may
  have different lengths.

## Proof map

1. [One regime](Switching/Regime.lean) solves a mode exactly. A stay of
   length t is a shear by Kt followed by a contraction by exp(−t). The
   largest stretch of a shear by 2 sinh α is exp α.
2. [Schedules](Switching/Schedule.lean) multiplies these bounds over all stays.
   The worst direction repeats under constant switching, so the bound is
   attained. Continuity at the crossing gives the equation for T.

## Limits

Between switches the state may be further from rest than at the start, even
when every stay is long enough. Below T only constant switching is shown to
fail, and only from some starts. The two modes decay at the same rate and have
pushes of the same strength. There is no noise or delay.

## Background

[Tripathi and Agarwal](https://arxiv.org/abs/2109.04201) give sufficient stays
for planar pairs of this kind. We have not found this exact threshold stated
before. The argument is elementary, and we make no claim of priority.

## Check the proof

Use Lean 4.36.0 and the included Mathlib manifest. Run from this directory.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

[Checks](Checks.lean) applies the results at concrete values, including a
schedule of zero-length stays. [Audit](Audit.lean) checks every theorem in the
four project modules for dependencies outside `propext`, `Classical.choice`
and `Quot.sound`.
