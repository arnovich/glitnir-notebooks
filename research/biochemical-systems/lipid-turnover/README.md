# Do different lipid trajectories mean different turnover?

Start with [the annotated Lean notebook](LipidTurnoverNotebook.lean). Two lipid classes can retain the same fraction of their old composition and draw from the same changing source, yet end up with different effective incoming blends. The notebook asks how strongly the recorded signals constrain this explanation.

## Reading the claims

PE stands for phosphatidylethanolamine and PG for phosphatidylglycerol. An interval runs from one sample to the next. The model equates the weight of the previous composition across PE and PG within an interval. This weight can change at the next interval. The continuous constructions below give a fit for each prescribed sequence of weights strictly between zero and one. Different choices can give different histories, gains and scales.

The timing ceiling D compares the two classes' weights per unit time for arrivals that survive to the endpoint, in both directions. The source ceiling H bounds the fold variation of each measured incoming coordinate within each interval. The unmeasured source remainder has no separate fold limit. The timing weights apply to the entire class. The error allowance is relative to each recorded signal. It is a simultaneous sensitivity assumption, without any statistical confidence interpretation.

| Notebook claim | Signals and assumptions | Result |
| --- | --- | --- |
| `endpoint`, `half_retained` | One illustrative marker, both pools start at 50% and retain half | Different timing yields 47.5% and 52.5%. |
| `same_series`, `separate_retention` | Palmitate A, all 120 signals, identical effective incoming blends | Equal retention fails at 5% error. Separate retentions can fit at 3.54%. |
| `twofold` | Same 120 signals, equal retention, common changing source | At 5% error D = H = 2 works. |
| `measured_cutoff`, `decision`, `one_percent` | Palmitate A only, ten labels, 0–3% error | Exact strict test. At 1% D = H = 2.24 fails and 2.25 works. |
| `sensitivity` | Palmitate A with exact readings, ten, nine and five labels | The bracket for a common ceiling shifts substantially when the faintest PG channel is omitted. |
| `six_exclusions` | Each series separately, ten or nine labels, 1% error | D = H = 1.5 fails on each panel. |
| `six_histories` | All 760 matched signals, exact readings, any fixed positive gains | A sufficiently large finite ceiling works for every series. Timing and source can vary by interval and series. |
| `coverage` | Exact palmitate A, hypothetical true PG coverage of at least 80% at minute 1 | The minute-one composition has weight at most 32.875% at minute 20. |

The fits assume positive gains fixed by label and class, a free scale for each class at each time, distinct nonoverlapping labels and an unmeasured remainder. Unless explicitly coupled, alternative fits can choose different gains. The first sampled composition is free in each series. Selective loss, remodeling, changing gains or unresolved species could change the conclusions. A share of the recorded signal is insufficient to establish a molecular coverage premise. The mathematical models test compatibility. They do not measure turnover or establish what process occurred.

## Verify the mathematics

With [Elan](https://lean-lang.org/install/) installed, extract a fresh copy. From the directory containing `lakefile.toml`, run

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake --wfail --fail-fast build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh LipidTurnoverChecks -v
```

The toolchain file and manifest pin Lean 4.36.0 and Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The first run may need network access and substantial disk space for the public dependencies. The cache step can be skipped with built dependencies. The build includes [boundary and rejection checks](LipidTurnoverChecks.lean). [Audit.lean](Audit.lean) lists the axioms of every notebook theorem and inspects all declarations in the 72 local proof and test modules, including private helpers. It rejects new axioms and transitive axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The final command runs fresh kernel replay.

The proof starts from the integer tables in the two [interval](LipidPanel/Rows.lean) and [continuous](LipidTiming/Rows.lean) libraries. The spreadsheet and Python are unnecessary for Lean. Checking that the constants match the deposition is a separate step.

## Credit and data selection

Stefan Pieter Hendrik van den Berg, Adja Zoumaro-Djayoon, Flora Yang and Gregory Bokinsky report the grouped relative LC–MS counts in [FEBS Letters 599 (2025), 667–681, Figure 3B](https://doi.org/10.1002/1873-3468.15092). The hypotheses in this notebook are separate mathematical questions. The paper does not need to assume them.

Gregory Bokinsky and Stefan van den Berg deposited [*Data and COPASI codes for van den Berg et al., 2024*, Figshare v1 (2025)](https://doi.org/10.6084/m9.figshare.27302661.v1). The [deposit metadata](https://api.datacite.org/dois/10.6084/m9.figshare.27302661.v1) list [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The selected and rescaled data here retain that attribution and licence. The original workbook and figures are excluded.

The input comes from `Source Data/Figure 3.xlsx` in [source ZIP 49994496](https://ndownloader.figshare.com/files/49994496). The following are worksheet row numbers. A and B label the two series in sheet order.

| Worksheet | A | B | Name used in the paper |
| --- | --- | --- | --- |
| `palmitate PL` | 6–11 | 16–21 | palmitate |
| `palmitoylate PL` | 6–12 | 16–20 | palmitoleate |
| `cisvaccenate PL` | 6–12 | 16–22 | cis-vaccenate |

We keep all 38 positive-time samples separately. We omit 17 negative-time and two zero-time rows, twelve paired labels containing 0:0 and two additional PE labels lacking a PG counterpart. Ten paired diacyl labels remain in each sample. Before any grouping by acyl position, we clear decimal places and divide by the greatest common divisor for each class and row. This preserves the recorded within-class ratios exactly. It confers no extra precision on the measurements.

## Optional data check and calculator

Use Python 3.12 and its standard library. Set `DATA` to the path of the original downloaded ZIP. Keep the ZIP intact.

```sh
python3.12 read_timing.py "$DATA"
python3.12 read_timing.py "$DATA" --json
python3.12 -m unittest -v test_timing
python3.12 timing.py "$DATA" --error 0.01 --timing 2.24 --source 2.24
python3.12 timing.py "$DATA" --error 0.01 --timing 2.25 --source 2.25
```

[The data check](read_timing.py) verifies the archive and workbook hashes, labels, times, all six signal tables in both libraries and the extra PG total in cell CL6. [The calculator](timing.py) compares exact fractions from palmitate A. The examples return `EXCLUDED` and `COMPATIBLE`. Decimal thresholds are rounded for display only. For the worksheet contrast, compare `(AE/AC)/(AQ/AO)` at rows 7 and 11. The numerator compares 16:0/16:0 with 14:0/17:1 in PE, the denominator in PG. The faint PG signal makes sensitivity to the panel especially important. The analogous ratio change in B is descriptive. Its threshold cannot be inferred by substituting that number.

The optional `--spread` argument adds an upper bound on the mean response of the ten measured PG labels relative to that of the unmeasured remainder. That bound assumes a complete PG total at CL6 on the same measurement scale and the same error allowance for each channel and the aggregate. See [the aggregate hypothesis](LipidTiming/Aggregate.lean). The sheet cannot establish these additional assumptions.

## Following the proof

* [The interval model](LipidPanel/Model.lean) and [the first palmitate comparison](LipidPanel/Single.lean) handle discrete mixtures and separate retained fractions.
* [Observation](LipidTiming/Observation.lean) proves that a change of row units leaves the measurement model unchanged. [Motion](LipidTiming/Motion.lean) connects the integrated rate to retention. [Flow](LipidTiming/Flow.lean) derives the endpoint identity from the differential equation.
* [Trade](LipidTiming/Trade.lean) and [Necessary](LipidTiming/Necessary.lean) bound the contributions from a common source. [Trajectory](LipidTiming/Trajectory.lean) and [History](LipidTiming/History.lean) build actual continuous solutions.
* [Sharp](LipidTiming/Sharp.lean) combines the lower bound and the construction. [Common](LipidTiming/Common.lean) proves the distinct 5% comparison. [Brackets](LipidTiming/Brackets.lean), [Practical](LipidTiming/Practical.lean) and [AllSeries](LipidTiming/AllSeries.lean) give the additional panel and series checks.
