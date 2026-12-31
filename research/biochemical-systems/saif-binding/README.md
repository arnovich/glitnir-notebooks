# How much binding can free output tolerate?

Start with the [annotated notebook](SAIFBindingNotebook.lean). It studies a
dimensionless sensor-based antithetic integral feedback (sAIF) model with a
single permanent increase in binding capacity. The five coordinates start
at zero. The test asks whether **free output stays in [1.8, 2.2] from the
switch through absolute time 100**. A stationary calculation gives a very
different answer.

For every real switch time τ in [14, 87], the admissible capacities form the
closed interval [0, C(τ)]. The threshold C decreases strictly and continuously.
It lies between 0.3467 and 0.3468 at time 14 and between 0.3435 and 0.3436
at time 87. The equilibrium threshold lies between 6.454420 and 6.454421.
It is between 18.6 and 18.8 times C(τ) over this whole range of switches.

At capacity 2, free output loses more than 31.25% at its unique post-switch minimum
while the sum of free and bound output is more than 6% higher. Both changes
use the switch value as baseline. The first lasting return to the band takes
between 2.7 and 2.9 time units from loading. Time spent below the band
is strictly between 2.6 and 2.9.

## Reproduce the proofs

Run these commands from the extracted `SAIFBinding` directory with Lean
managed by elan. The toolchain is Lean 4.36.0. The supplied manifest pins
Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and pins its
dependencies. Fetching the toolchain and the public package cache requires
a network connection on first use. All local proofs and numerical inputs
are included as source.

```sh
shasum -a 256 -c SHA256SUMS
export LEAN_NUM_THREADS=1
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh SAIFBindingChecks -v
```

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` also works.
The build includes [boundary and rejection checks](SAIFBindingChecks.lean).
The [audit](Audit.lean) lists the dependencies on axioms for each notebook
claim and checks all constants in the 76 proof and test modules, including
private helpers. It allows only `propext`, `Classical.choice` and `Quot.sound`.
The final command replays the imports in a fresh kernel. The numerical
inequalities use exact arithmetic and `decide +kernel`.

A clean build and replay can each take a substantial time. To limit the
number of concurrent jobs, use this loop before `lake --wfail build`.

```sh
for part in Model DecayStart Faces DecayCone Existence Invariant \
            Regularity Uniqueness Switch Capacity LoadOrder \
            DelayOrder Ball Tube Frame Coordinates Secant Vector \
            Join Jet Quintic Curve Clock Residual Enclosure Path \
            LocalTest LocalProof Turn Direction Segment Walk Routes \
            Assemble Profiles SharpPath SharpStartup Blend Strip \
            Rates Coverage Passage Runway Ranges Waiting \
            Observations BaseBand EdgeBand FivePercentBand Resolved \
            Threshold SmallLoad Delay LateStart EndpointData \
            EndpointTests Anchors LargeLoad Boundary Contact \
            Chronology WaitingExample LastSwitch Parabolic Flanks \
            Risk Onset Robust Signals Total Nested Equilibrium \
            LoadedWindow ExactRecovery
do
  lake --wfail build "+SAIF.$part" || exit 1
done
```

## Follow the argument

1. [Model](SAIF/Model.lean) defines the vector field and physical box.
   [Capacity](SAIF/Capacity.lean) proves existence and uniqueness on the
   positive-denominator domain. The two phases meet at the same state.
   Each has its own one-sided derivative at the switch.
2. [SharpPath](SAIF/SharpPath.lean) bounds the empty-start dynamics.
   [Waiting](SAIF/Waiting.lean) carries the resulting bounds to the switch.
   [LoadOrder](SAIF/LoadOrder.lean) and [DelayOrder](SAIF/DelayOrder.lean)
   compare trajectories at equal elapsed times. A separate differential
   inequality in [LargeLoad](SAIF/LargeLoad.lean) covers every capacity
   at least 0.36, without an upper cutoff.
3. [Boundary](SAIF/Boundary.lean), [Contact](SAIF/Contact.lean) and
   [Chronology](SAIF/Chronology.lean) establish the threshold, its single
   contact with the floor at equality, continuity and strict decrease.
   [LastSwitch](SAIF/LastSwitch.lean) brackets the final admissible time
   at capacity 0.345 strictly between 15.6 and 15.8.
4. [Onset](SAIF/Onset.lean) bounds depth and squared duration in terms
   of excess capacity up to capacity 0.36. [Total](SAIF/Total.lean)
   shows that the total rises throughout this deficit. For capacities
   from 1.9 through 2.1, [Robust](SAIF/Robust.lean) and
   [Signals](SAIF/Signals.lean) locate the unique minimum and compare
   both readings there. [ExactRecovery](SAIF/ExactRecovery.lean)
   sharpens the result at capacity 2 on that same trajectory.
5. [Equilibrium](SAIF/Equilibrium.lean) reduces the stationary equations
   to one scalar balance and gives a separate threshold.

### Why the bounds cover a continuum

[Blend](SAIF/Blend.lean) interpolates between reference curves at the
ends of a capacity interval. [Strip](SAIF/Strip.lean) bounds the error
in transformed coordinates. On each face of a moving box the proof
compares the possible outward velocities with the velocity of the face.
[Ball](SAIF/Ball.lean) justifies outward rounding. [Passage](SAIF/Passage.lean)
and [Runway](SAIF/Runway.lean) join the resulting time intervals. The
bounds hold between knots and for intermediate capacities. No accuracy
assumption about a numerical solver enters the theorem.

## Interpretation and background

These equations, parameter values and readouts define a mathematical
example with a hypothetical downstream binding load. The sum of free and bound output assigns equal weights. There
is no calibration to a reporter, a physical time unit or a biological
capacity. The finite-time and equilibrium results do not assert convergence.

For scientific context see [Filo et al., Cell Systems (2026)](https://doi.org/10.1016/j.cels.2025.101512)
and the [published correction](https://doi.org/10.1016/j.cels.2026.101592).
For the effect of a downstream load on an upstream system see
[Del Vecchio, Ninfa and Sontag, Molecular Systems Biology (2008)](https://doi.org/10.1038/msb4100204).
The proofs start from the equations in [Model](SAIF/Model.lean) and use no experimental data.
