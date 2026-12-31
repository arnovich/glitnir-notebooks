# How late can one noisy reading still help?

**One comparison suffices.** Choose the two production schedules and one
reading time before learning whether demand will rise. A low metabolite
reading selects one continuation. Every other reading selects the other.
The guarantee holds continuously from the chosen deadline through time 25.

Open [OneBitNotebook.lean](OneBitNotebook.lean) for the argument.
The main theorems are `OneBit.Notebook.tracking_from_four`,
`OneBit.Notebook.tracking_from_three` and `OneBit.Notebook.one_bit_iff`.

## What is known and what is hidden?

The four [model equations and parameter ranges](MissingBit/Model.lean)
are those of [the original proof](MissingBitNotebook.lean). Two histories
share the same plant, initial state and potential step. Demand either
stays at zero or rises once at a real time τ in [1,2] to an amplitude
α in [0.9405,1.01]. The removal coefficient ranges continuously from 0
(linear) to 0.05 (saturating). The target is 0.8 ≤ M(t) ≤ 1.2 for
every real t in [H,25]. These are statements about this mathematical model.

No shared production schedule can meet even the shorter target [4,7].
For a single observation, each schedule must stay in [0,14.4] and
both must agree before the observation. The proof uses the integral
equations to show that the state at T is independent of the continuation.
It constructs a unique reply and trajectory on [0,25] even when an error
is large enough to give a wrong answer.

## A schedule and a single comparison

1. Produce zero before time s and 14.4 from s until the reading time T.
2. Receive the single bit M(T) + e < c, with arbitrary absolute error
   |e| ≤ δ. A true reply keeps production at 14.4.
3. On a false reply, including a tie, stop at T and restart at rate 9 at H.

The following [fixed thresholds](OneBit/Examples.lean) work across the
entire family. Pick one row and one T in its closed interval in advance.
Every row identifies the correct history and achieves the target. Timing
of the commands is exact and the errors include both endpoints.

| Track from H | Start s | Reading time T | Threshold c | Error δ |
|---:|---:|---:|---:|---:|
| 4 | 0 | [3.39,3.425] | 1.34 | 0.27 |
| 4 | 0 | 3.42 | 1.332 | 0.28 |
| 4 | 0 | 3.42 | 1.337 | 0.285 |
| 4 | 1 | [3.44,3.48] | 1.275 | 0.24 |
| 4 | 2 | [3.6,3.62] | 1.13 | 0.18 |
| 4 | 2.44 | [3.746,3.75] | 1.042 | 0.14 |
| 4 | 2.47 | [3.756,3.76] | 1.037 | 0.14 |
| 3 | 1.44 | [2.705,2.71] | 1.078 | 0.11 |
| 3 | 1.47 | [2.722,2.724] | 1.072 | 0.115 |

**Calibration.** Given the exact plant and initial state, start production
at time zero and predict the no-demand reading U under rate 14.4.
Set c = U − δ before knowing α, τ, occurrence or error. This gives
δ = 1/3 at T = 3.42 and δ = 0.336 at T = 3.43 for H = 4. For H = 3 it
gives δ = 0.20 at T = 2.45. At the most negative error the unloaded
reading ties. For T = 3.43 and T = 2.45,
setting the nominal c to U − δ − 0.00025 instead allows a further
absolute threshold error up to 0.00025, including any rounding error.
The guarantee applies if the total threshold error meets that tolerance.

## What no single reading can achieve

For H ≤ 4 and δ ≥ 0, fix a pair of schedules. Every history needs a successful
continuation. Given that, one binary observation suffices precisely if
the true reading gap exceeds 2δ. At equality the two errors can force
the same reading. Above that separation, a midpoint comparison suffices
with suitable schedule labels. If each labelled schedule succeeds on its
assigned history, the strict-comparison threshold must exceed the loaded
reading plus δ and be at most the unloaded reading minus δ.

The [necessary limits](OneBitLimits.lean) even allow arbitrary deterministic
binary decisions. The pair of schedules and decision may depend on all
known data including α and τ. For the time bounds, T is fixed across the
family. For the last column, T can also depend on those data.

| H | Necessary common T | Necessary error at early times | Necessary error at any time |
|---:|---:|---:|---:|
| 4 | 2 < T < 3.90 | δ < 0.3535 if T ≤ 3.43 | δ < 0.366 |
| 3 | 2 < T < 2.935 | δ < 0.2119 if T ≤ 2.45 | δ < 0.2895 |

The time limits apply even with perfect measurements. The error limits
apply to nonnegative radii guaranteed across the whole family. The
optimal time and radius over all schedules remain open. The tables give
different plans and strict exclusions, with a gap between them.

## Check the proof

Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
are pinned. From the directory containing this file, run

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The build includes [the original checks](Checks.lean), [positive cases](OneBitChecks.lean)
and [exclusions](TestLimits.lean). The separate [audit](Audit.lean) checks
transitive axiom dependencies of all project theorems, including private
helpers, against `propext`, `Classical.choice` and `Quot.sound`.

## Proof guide

- [Plan](OneBit/Plan.lean) and [Decision](OneBit/Decision.lean) implement
  the two schedules and prove that the reading cannot depend on the future.
- [Loaded](OneBit/Loaded.lean) gives time for enzyme production to work.
  [Unloaded](OneBit/Unloaded.lean) controls residual enzyme during the pause.
- [Window](OneBit/Window.lean) and [Guarantee](OneBit/Guarantee.lean) reduce
  sufficient inequalities for whole time intervals to rational arithmetic.
- [Separation](OneBit/Separation.lean), [Calibration](OneBit/Calibration.lean)
  and [Precision](OneBit/Precision.lean) estimate the gap and allocate error.
- [Trial](OneBitLimits/Decision.lean) defines the larger policy class.
  [Combined](OneBit/Combined.lean) places the explicit policies in it and
  gives the exact fixed-pair criterion and threshold interval.
- [SharpDeadline](OneBitLimits/SharpDeadline.lean) bounds the time left to
  change enzyme supply. [Radius](OneBitLimits/Radius.lean) limits the
  achievable gap by both elapsed and remaining time.
