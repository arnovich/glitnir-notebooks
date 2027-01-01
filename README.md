# Glitnir Notebooks

Example notebooks and research by Gimle. [Browse the gallery](https://notebooks.gimlelabs.com/).

## Short proofs

| Notebook | Lean file |
| --- | --- |
| [Why one flipped bit changes parity](https://notebooks.gimlelabs.com/basics/Parity.html) | [Parity.lean](examples/basics/examples/basics/Parity.lean) |
| [Reusing a fact](https://notebooks.gimlelabs.com/basics/Starter.html) | [Starter.lean](examples/basics/examples/basics/Starter.lean) |
| [Why insertion sort works](https://notebooks.gimlelabs.com/basics/InsertionSort.html) | [InsertionSort.lean](examples/basics/examples/basics/InsertionSort.lean) |
| [Staying within bounds](https://notebooks.gimlelabs.com/basics/ScalarDecay.html) | [ScalarDecay.lean](examples/linear-systems/examples/basics/ScalarDecay.lean) |

The first three notebooks share the [Basics project](examples/basics/) and use Lean alone.
*Staying within bounds* leaves one deliberately false claim unproved to show how it appears in the reader.

## Linear systems

These two notebooks and *Staying within bounds* share the [Linear systems project](examples/linear-systems/).

| Notebook | Lean file |
| --- | --- |
| [Two ways to get Fibonacci](https://notebooks.gimlelabs.com/circuits/LinearCircuitFibonacci.html) | [LinearCircuitFibonacci.lean](examples/linear-systems/examples/circuits/LinearCircuitFibonacci.lean) |
| [Comparing Jordan chains](https://notebooks.gimlelabs.com/circuits/LinearCircuitJordan.html) | [LinearCircuitJordan.lean](examples/linear-systems/examples/circuits/LinearCircuitJordan.lean) |

## Biochemical systems

| Notebook | Lean file | Project | Research Note |
| --- | --- | --- | --- |
| [Can feedback make up a shortage without overshooting?](https://notebooks.gimlelabs.com/biochemical/OvershootNotebook.html) | [OvershootNotebook.lean](research/biochemical-systems/the-overshoot/OvershootNotebook.lean) | [Overshoot](research/biochemical-systems/the-overshoot/) | [Read note](https://notebooks.gimlelabs.com/discoveries/the-overshoot/) |
| [How much supply does a fixed palmitoyl-CoA concentration hide?](https://notebooks.gimlelabs.com/biochemical/PalmitateNotebook.html) | [PalmitateNotebook.lean](research/biochemical-systems/palmitate/PalmitateNotebook.lean) | [Palmitate](research/biochemical-systems/palmitate/) | [Read note](https://gimlelabs.com/research-notes/palmitate/) |
| [Can one missing bit defeat every production schedule?](https://notebooks.gimlelabs.com/biochemical/MissingBitNotebook.html) | [MissingBitNotebook.lean](research/biochemical-systems/missing-bit/MissingBitNotebook.lean) | [Missing bit](research/biochemical-systems/missing-bit/) | [Read note](https://gimlelabs.com/research-notes/missing-bit/) |
| [How late can one noisy reading still help?](https://notebooks.gimlelabs.com/biochemical/OneBitNotebook.html) | [OneBitNotebook.lean](research/biochemical-systems/one-bit/OneBitNotebook.lean) | [One bit](research/biochemical-systems/one-bit/) | [Read note](https://gimlelabs.com/research-notes/one-bit/) |
| [How much binding can a feedback loop tolerate?](https://notebooks.gimlelabs.com/biochemical/SAIFBindingNotebook.html) | [SAIFBindingNotebook.lean](research/biochemical-systems/saif-binding/SAIFBindingNotebook.lean) | [sAIF binding](research/biochemical-systems/saif-binding/) | [Read note](https://gimlelabs.com/research-notes/saif-binding/) |
| [One in eight or seven in eight?](https://notebooks.gimlelabs.com/biochemical/PopulationNotebook.html) | [PopulationNotebook.lean](research/biochemical-systems/saif-population/PopulationNotebook.lean) | [Population](research/biochemical-systems/saif-population/) | [Read note](https://gimlelabs.com/research-notes/saif-population/) |
| [Do different lipid trajectories mean different turnover?](https://notebooks.gimlelabs.com/biochemical/LipidTurnoverNotebook.html) | [LipidTurnoverNotebook.lean](research/biochemical-systems/lipid-turnover/LipidTurnoverNotebook.lean) | [Lipid turnover](research/biochemical-systems/lipid-turnover/) | [Read note](https://gimlelabs.com/research-notes/lipid-turnover/) |
| [Can a feedback loop stay within budget?](https://notebooks.gimlelabs.com/biochemical/SAIFResources.html) | [SAIFResources.lean](research/biochemical-systems/saif-resources/SAIFResources.lean) | [sAIF resources](research/biochemical-systems/saif-resources/) | [Read note](https://gimlelabs.com/research-notes/saif-resources/) |

Each notebook builds independently. [How the projects share proofs](research/biochemical-systems/README.md) explains how the models relate.

## Navier–Stokes

The five notebooks share the [Periodic flow project](research/navier-stokes/).
Global regularity for arbitrary smooth data in three dimensions remains open.

| Notebook | Lean file | Research Note |
| --- | --- | --- |
| [Large flows that stay smooth](https://notebooks.gimlelabs.com/navier-stokes/ThreeWavesNotebook.html) | [ThreeWavesNotebook.lean](research/navier-stokes/PeriodicFlow/ThreeWavesNotebook.lean) | [Read note](https://gimlelabs.com/research-notes/three-waves/) |
| [How many corrections does a proof need?](https://notebooks.gimlelabs.com/navier-stokes/OrderGapNotebook.html) | [OrderGapNotebook.lean](research/navier-stokes/PeriodicFlow/OrderGapNotebook.lean) | [Read note](https://gimlelabs.com/research-notes/verification-orders/) |
| [A necessary condition for blowup](https://notebooks.gimlelabs.com/navier-stokes/TransferRatioNotebook.html) | [TransferRatioNotebook.lean](research/navier-stokes/PeriodicFlow/TransferRatioNotebook.lean) | [Read note](https://gimlelabs.com/research-notes/transfer-ratio/) |
| [A staircase through Fourier space](https://notebooks.gimlelabs.com/navier-stokes/OctaveStaircaseNotebook.html) | [OctaveStaircaseNotebook.lean](research/navier-stokes/PeriodicFlow/OctaveStaircaseNotebook.lean) | [Read note](https://gimlelabs.com/research-notes/octave-staircase/) |
| [How many outputs can one Fourier mode feed?](https://notebooks.gimlelabs.com/navier-stokes/CrowdedTransfersNotebook.html) | [CrowdedTransfersNotebook.lean](research/navier-stokes/PeriodicFlow/CrowdedTransfersNotebook.lean) | [Read note](https://gimlelabs.com/research-notes/crowded-transfers/) |

## Orbital mechanics

| Notebook | Lean file | Project | Research Note |
| --- | --- | --- | --- |
| [One orbit is the exact limit for two bursts](https://notebooks.gimlelabs.com/orbital-mechanics/FullOrbitNotebook.html) | [FullOrbitNotebook.lean](research/orbital-mechanics/full-orbit/FullOrbitNotebook.lean) | [Full orbit](research/orbital-mechanics/full-orbit/) | [Read note](https://gimlelabs.com/research-notes/full-orbit/) |
| [Can reversing two bursts let a planet escape?](https://notebooks.gimlelabs.com/orbital-mechanics/StellarWindNotebook.html) | [StellarWindNotebook.lean](research/orbital-mechanics/stellar-wind/StellarWindNotebook.lean) | [Stellar wind](research/orbital-mechanics/stellar-wind/) | [Read note](https://gimlelabs.com/research-notes/stellar-wind/) |

## Control theory

| Notebook | Lean file | Project | Research Note |
| --- | --- | --- | --- |
| [A stronger line can stop a grid from settling](https://notebooks.gimlelabs.com/control-theory/GridNotebook.html) | [GridNotebook.lean](research/control-theory/the-heavier-line/GridNotebook.lean) | [Heavier line](research/control-theory/the-heavier-line/) | [Read note](https://notebooks.gimlelabs.com/discoveries/the-heavier-line/) |
| [How long must a system stay before it can switch?](https://notebooks.gimlelabs.com/control-theory/SwitchNotebook.html) | [SwitchNotebook.lean](research/control-theory/when-to-switch/SwitchNotebook.lean) | [When to switch](research/control-theory/when-to-switch/) | [Read note](https://notebooks.gimlelabs.com/discoveries/when-to-switch/) |
| [The next mode rings](https://notebooks.gimlelabs.com/control-theory/SilentMoveNotebook.html) | [SilentMoveNotebook.lean](research/control-theory/the-next-mode/SilentMoveNotebook.lean) | [The next mode](research/control-theory/the-next-mode/) | [Read note](https://gimlelabs.com/research-notes/the-next-mode/) |
| [When can a stronger middle link make transfer worse?](https://notebooks.gimlelabs.com/control-theory/UnequalNotebook.html) | [UnequalNotebook.lean](research/control-theory/a-stronger-link/UnequalNotebook.lean) | [Stronger link](research/control-theory/a-stronger-link/) | [Read note](https://gimlelabs.com/research-notes/a-stronger-link/) |

## Ocean circulation

| Notebook | Lean file | Project | Research Note |
| --- | --- | --- | --- |
| [The same freshwater, in a different order](https://notebooks.gimlelabs.com/ocean-circulation/SaltNotebook.html) | [SaltNotebook.lean](research/ocean-circulation/same-freshwater/SaltNotebook.lean) | [Freshwater pulses](research/ocean-circulation/same-freshwater/) | [Read note](https://gimlelabs.com/research-notes/same-freshwater/) |

## Stochastic systems

| Notebook | Lean file | Project | Research Note |
| --- | --- | --- | --- |
| [How likely is a noisy system to reach four?](https://notebooks.gimlelabs.com/stochastic-systems/FirstExitNotebook.html) | [FirstExitNotebook.lean](research/stochastic-systems/stopping-the-cubic/FirstExitNotebook.lean) | [Stopping the cubic](research/stochastic-systems/stopping-the-cubic/) | [Read note](https://gimlelabs.com/research-notes/stopping-the-cubic/) |

## Walkthroughs

These are **unchecked** readings of Lean projects from `anthropics/formal-math`.
We compare the quoted statements against the pinned sources as text.
Glitnir has no proof checks for these projects.

| Walkthrough | Lean file | Proof map | Original project |
| --- | --- | --- | --- |
| [3SUM and shortest paths](https://notebooks.gimlelabs.com/walkthroughs/3sum-apsp/ThreeSumApspWalkthrough.html) | [ThreeSumApspWalkthrough.lean](walkthroughs/3sum-apsp/ThreeSumApspWalkthrough.lean) | [Map](https://notebooks.gimlelabs.com/walkthroughs/3sum-apsp/map.html) | [3sum-apsp](https://github.com/anthropics/formal-math/tree/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp) |
| [A proposed 3-SAT algorithm](https://notebooks.gimlelabs.com/walkthroughs/eth/EthWalkthrough.html) | [EthWalkthrough.lean](walkthroughs/eth/EthWalkthrough.lean) | [Map](https://notebooks.gimlelabs.com/walkthroughs/eth/map.html) | [eth](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth) |

See each walkthrough for attribution and licensing. The [ETH proof atlas](walkthroughs/eth/atlas.json)
groups the paper and Lean arguments into reading routes.

## Checking a notebook

Open the linked project folder in VS Code with Lean installed through Elan.
Each project pins Lean 4.36.0 and its dependencies. The project README gives
the build commands. The proofs compile independently of [Glitnir](https://glitnir.gimlelabs.com/).
For example, to check the three dependency-free notebooks from this checkout, run

```sh
cd examples/basics
lake build
```

To view the prose and saved results in VS Code, install [Glitnir Notebooks](https://marketplace.visualstudio.com/items?itemName=gimle.glitnirvs).

In a [Research Note](https://gimlelabs.com/research-notes/) reader, **Lean project**
opens the current project on `main`. **Lean file** opens the exact source used
for the saved checks. Use that file’s commit to reproduce the published edition.

See [gallery and verification instructions](AGENTS.md) and
[Glitnir’s coding agent setup](https://github.com/gimlelabs/glitnir/blob/main/docs/guide.md#coding-agents).

This repository is maintained by its authors and does not accept external contributions.
Licensed under the [MIT License](LICENSE).
