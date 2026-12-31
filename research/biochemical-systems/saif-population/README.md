# One in eight or seven in eight?

Start with the [annotated notebook](PopulationNotebook.lean). Two populations
of eight equal-weight members have the same reporter mean and variance.
Only one member of the first population and seven of the second have free
output in the closed interval [1.8, 2.2] at the same observation time.
The two populations obey the same deterministic, dimensionless equations
with a single change in binding capacity from zero to two. Only the time of
the change varies.

The plotted offset is the reading minus its threshold. The proof uses
the opposite sign for its score. At the chosen time a nonnegative score
means the free output is in range. The threshold is defined by a model
trajectory, with no numerical calibration or physical time conversion.

## Reading the main result

1. `decision_window` and `classify` show how one observation can decide
   membership on a particular window of switch times.
2. `attainable_offset` gives every offset between −0.0175 and 0.0175.
   `one_or_seven` proves that both counts occur with exactly equal reporter
   means and population variances. See [the construction](Population/Reporter.lean)
   for the two groups of members in each population.
3. `reporter_extremes` uses known bounds on individual offsets. `noisy_scores`
   uses a known gap and a calibrated score at T for each possible switch time. `reference_test`
   gives a separate sufficient test with an unloaded comparison.
4. `population_limit` treats mixtures with arbitrary positive weights and
   any fixed finite query budget. It does not impose a common clearance.
   `stopping_rule` and `moment_threshold` explain how extra information
   changes the answer.

The [longer note](NOTE.md) gives the analysis and references. In the
notebook, bound output is written as b and the crossing time as c. In
the note they are c and θ respectively. The [boundary checks](PopulationChecks.lean)
include `bright_eight`, which verifies the same eight-member example and
its measurement error test.

## Interpret the results

Every trajectory starts at zero and follows the [same five equations](SAIF/Model.lean). The sole heterogeneous parameter is the switch time. The query asks for the fraction whose free level lies in the closed interval [1.8,2.2]. Population expectations are exact unless explicit error bounds are stated.

* **An arbitrary finite list.** An exact common record can have two explanations whose fractions differ by almost one. This includes deterministic adaptive queries, with each probe continuous in switch time for every given past record. The result is a worst case over records for a fixed number of questions. With no fixed limit on the rounds, exact agreement of two progressively narrower ramp averages determines the fraction on each constructed example.
* **A specified record.** For the eight-member and ten-member examples the endpoints of the allowed fractions are attained. For known reporter calibration at three switch times, one noisy mean gives an exact compatibility test for any proposed fraction or count. With just an unloaded reference, a bulk mean can suffice to guarantee at least 90% in band under the stated measurement and timing conditions.
* **Noisy individual scores.** A known upper bound on the density of switch times can replace a strict clearance. One average of individually transformed scores gives a quantitative error bound. Even the whole measured terminal score distribution can leave some ambiguity.
* **A restricted population.** A known finite grid of possible switch times, a bound on the number of possible times or known clearance can change the answer. Each positive result specifies its own observations and assumptions.

## Locate the statements

Unqualified results below use the `Population` namespace. Every theorem whose argument is a `Crossing l c T` can use the same instance supplied by `crossing_exists`. In these statements `c` denotes a switch time at the classification boundary.

| Question | Lean definitions and proofs |
|---|---|
| Are the trajectories well defined? | [SAIF.resources_at](SAIF/Resources.lean), [path_valid and path_eq](Population/Crossing.lean) |
| Where does the crossing come from? | [strict_free](Population/Crossing.lean), [crossing_exists, Crossing.attainable and Crossing.label](Population/Family.lean) |
| What constitutes one population or query? | [Mix, Survey, Survey.answers and Survey.fixed](Population/Mixture.lean). A mix has positive weights summing to one. Repeated support locations are allowed. |
| Can earlier exact answers be preserved? | [Reserve.extend](Population/Correction.lean), [Reserve.resolve and adaptive](Population/Adaptive.lean) |
| Does the ambiguity require point masses? | [spread, spread_unit, spread_atomless, same_side and continuous_populations](Population/Intervals.lean). A uniform component is defined by a normalized integral. |
| Do late samples or second moments help uniformly? | [path_bound and reporter_moments](Population/Horizon.lean), [Crossing.fixed_list and Crossing.moments](Population/Family.lean) |
| What if the switch times belong to a known grid? | [known_grid and whole_mean](Population/Grid.lean) |
| How many terminal moments identify a law with at most K locations? | [Powers and bounded_support](Population/Powers.lean), [OddMoments.cancel](Population/Interpolation.lean), [OddMoments.points_exist](Population/Reflection.lean), [missing_moment](Population/Missing.lean) |
| Can eight or ten equal-weight members suffice for ambiguity? | [Empirical and grouped](Population/Counts.lean), [Crossing.exact_reporter](Population/Reporter.lean), [Crossing.exact_free_interval](Population/FreeBounds.lean) |
| What can a calibrated nonlinear summary establish? | [Crossing.score_distance](Population/Signal.lean), [Crossing.ramp_bounds, ramp_signal and ramp_exact](Population/Calibration.lean), [bright_eight](PopulationChecks.lean) |
| Which fractions and counts are possible given one noisy calibrated mean? | [Fits, Explains, Crossing.necessary, possible_mean, possible_count and at_threshold](Population/Feasibility.lean) |
| What can be done with a bulk mean alone and an unloaded reference? | [from_mean, mean_test and mean_test_attained](Population/Reference.lean), [consistent and near_cutoff](Population/ReferenceEdge.lean). The near-cutoff witness uses a separate window. |
| How much does timing matter at the threshold? | [Crossing.interior_margin and score_timing](Population/Timing.lean) |
| What if the switch times have a bounded density? | [Capped, fraction, Crossing.local_error, density_bound and noisy_example](Population/Density.lean) |
| Can the entire measured terminal distribution still hide a difference? | [roundScore, round_error, Crossing.indistinguishable and noisy_pair](Population/Rounding.lean) |
| Can a sequence of questions keep going until it identifies the fraction? | [Settles and stop_both](Population/Stopping.lean) |

## Reproduce the checks

Use Lean 4.36.0, Lake and the accompanying manifest. Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Starting in a fresh extraction in the directory containing this guide, use the commands below. Omit the cache download if the pinned dependencies and compiled cache are already available.

```sh
set -e
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake --wfail --no-cache build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
shasum -a 256 -c SHA256SUMS
```

[Audit](Audit.lean) checks every mathematical declaration in the project, including internal helpers. Its transitive axiom allowlist is `propext`, `Classical.choice` and `Quot.sound`. [Replay](Replay.lean) loads only the external base dependencies and rechecks the compiled mathematical declarations through Lean's kernel. It rejects unsafe or partial declarations and requires any repeated equation theorems to have identical proof values. The audit counts occurrences. Replay counts distinct names. These checks trust the installed toolchain and pinned dependencies and do not assess empirical applicability.

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` works too.
The command `lake env leanchecker --fresh PopulationChecks -v` provides
a further replay with the checker included in the Lean toolchain.

## Source and rights

The model and resource estimates also appear in the earlier
[sAIF Resources notebook](https://notebooks.gimlelabs.com/biochemical/SAIFResources.html).
All proofs needed here are included. No experimental data, third-party
images or external proof files are required. The gallery's MIT license
for these sources is reproduced below. The Lean toolchain and Mathlib
are obtained separately under their own licenses.

MIT License

Copyright (c) 2025-2026 Gimle Labs

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
