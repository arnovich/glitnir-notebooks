# Glitnir notebooks

Worked mathematical notebooks in Lean, presented with [Glitnir](https://glitnir.gimlelabs.com/).
The collection covers parity, proof by cases, insertion sort, scalar decay, linear systems, biochemical feedback, lipid synthesis and the Navier–Stokes equations.

Each notebook is a `.lean` file with Markdown prose in Lean comments. The
[notebook gallery](https://notebooks.gimlelabs.com/) brings together fifteen
notebooks with saved checks and two unchecked walkthroughs. Read the
explanations, explore the claim graphs or inspect the Lean source without
installing any software. The [biochemical](#biochemical-systems) and [Navier–Stokes](#navierstokes) notebooks also
accompany the [Gimle Research Notes](https://gimlelabs.com/research-notes/).
In a notebook opened from a Research Note, **Lean project** opens the full
project on GitHub and **Lean file ↗** opens the notebook’s `.lean` file.
Both links point to the same commit.

| Matching Fibonacci streams | Comparing Jordan chains |
| --- | --- |
| [![Fibonacci notebook preview](https://notebooks.gimlelabs.com/previews/LinearCircuitFibonacci.png)](https://notebooks.gimlelabs.com/circuits/LinearCircuitFibonacci.html) | [![Jordan notebook preview](https://notebooks.gimlelabs.com/previews/LinearCircuitJordan.png)](https://notebooks.gimlelabs.com/circuits/LinearCircuitJordan.html) |

## Getting started

Start with [Why one flipped bit changes parity](https://notebooks.gimlelabs.com/basics/Parity.html),
then try [Reusing facts in nested branches](https://notebooks.gimlelabs.com/basics/Starter.html).
Try [Why insertion sort is correct](https://notebooks.gimlelabs.com/basics/InsertionSort.html)
for a longer proof with two chains of lemmas.
These notebooks use the [Lean 4.36.0 project](examples/basics/) with no Lake package dependencies.
With Lean installed through Elan, run `cd examples/basics && lake build` from this
checkout. Open the `examples/basics` folder in VS Code to check a notebook and
explore its proof steps with [Glitnir Notebooks](https://marketplace.visualstudio.com/items?itemName=gimle.glitnirvs).

The [damping and linear systems project](examples/linear-systems/) uses Lean 4.36.0 and
[Atlas](https://github.com/facebookresearch/atlas-lean) with Mathlib. The
two linear systems notebooks use Atlas to extend a finite comparison to
every time step. ScalarDecay uses Mathlib and deliberately leaves one
false claim admitted to show how it differs from a checked proof.

To reproduce the three notebooks, run these commands from the repository root.

```sh
cd examples/linear-systems
lake exe cache get
lake build
```

Expect one warning for the deliberate `sorry` in ScalarDecay. All fifteen
notebooks build independently of Glitnir. Glitnir renders the notebooks and
records the results of proof checks.

For notebook authoring with agents, see
[Glitnir’s coding agent setup](https://github.com/gimlelabs/glitnir/blob/main/docs/guide.md#coding-agents).

## Examples

| Notebooks | Explore |
| --- | --- |
| [Parity](examples/basics/examples/basics/Parity.lean) | Prove that one flipped bit changes parity and see why two flips can go undetected |
| [Starter](examples/basics/examples/basics/Starter.lean) | Follow nested cases and see how a proof reuses facts |
| [Insertion sort](examples/basics/examples/basics/InsertionSort.lean) | Follow the separate proofs of sortedness and permutation |
| [ScalarDecay](examples/linear-systems/examples/basics/ScalarDecay.lean) | Basic claim and saved checking result |
| [Fibonacci](examples/linear-systems/examples/circuits/LinearCircuitFibonacci.lean), [Jordan](examples/linear-systems/examples/circuits/LinearCircuitJordan.lean) | Linear observations using Atlas |

Each [gallery entry](https://notebooks.gimlelabs.com/) links
to its rendered notebook and exact Lean source revision.

## Biochemical systems

[How much supply does a fixed palmitoyl-CoA concentration hide?](https://gimlelabs.com/research-notes/palmitate/)
compares a fixed donor concentration with a reserve that can run down.
The [Glitnir notebook](https://notebooks.gimlelabs.com/biochemical/PalmitateNotebook.html)
derives necessary bounds on replenishment and timing for 90% of the fixed model’s
ten-minute phospholipid production. Read the [Lean source](research/biochemical-systems/palmitate/PalmitateNotebook.lean)
or follow the [standalone project instructions](research/biochemical-systems/palmitate/README.md).

[Can one missing bit defeat every production schedule?](https://gimlelabs.com/research-notes/missing-bit/)
compares a fixed production schedule and a rule that reads the current metabolite level.
The [Glitnir notebook](https://gimlelabs.com/research-notes/missing-bit/notebook.html)
shows why the difference between two runs cannot stay small enough.
Read the [Lean source](research/biochemical-systems/missing-bit/MissingBitNotebook.lean) or check the proof with
the [standalone project](research/biochemical-systems/missing-bit/README.md).

[How late can one noisy reading still help?](https://gimlelabs.com/research-notes/one-bit/)
returns to the same model. A single comparison selects one of two schedules.
The [Glitnir notebook](https://gimlelabs.com/research-notes/one-bit/notebook.html)
proves when this works and bounds the measurement error that any such choice can tolerate.
Read the [Lean source](research/biochemical-systems/one-bit/OneBitNotebook.lean) or check the proof with
the [standalone project](research/biochemical-systems/one-bit/README.md).

[Can a feedback loop stay within budget no matter when the load arrives?](https://gimlelabs.com/research-notes/saif-resources/)
follows a five-variable model for 100 time units. The [Glitnir notebook](https://gimlelabs.com/research-notes/saif-resources/notebook.html)
derives two cumulative bounds for every switch time, including both endpoints.
Open the [Lean source](research/biochemical-systems/saif-resources/SAIFResources.lean) or follow the
[standalone project instructions](research/biochemical-systems/saif-resources/README.md) to check the proof with Lean and Mathlib.

## Navier–Stokes

Each notebook starts with a mathematical question. Expand a proof to read the
Lean, use the claim graph to trace dependencies, or open the source view.
The five results concern periodic flows and Fourier estimates. Global regularity
for arbitrary smooth data in three dimensions remains open.

| Result | Read online | Files |
| --- | --- | --- |
| [Large flows that stay smooth](https://gimlelabs.com/research-notes/three-waves/) | [Glitnir notebook](https://gimlelabs.com/research-notes/three-waves/notebook.html) | [Lean](research/navier-stokes/PeriodicFlow/ThreeWavesNotebook.lean) · [HTML](research/navier-stokes/html/ThreeWavesNotebook.html) |
| [How many corrections does a proof need?](https://gimlelabs.com/research-notes/verification-orders/) | [Glitnir notebook](https://gimlelabs.com/research-notes/verification-orders/notebook.html) | [Lean](research/navier-stokes/PeriodicFlow/OrderGapNotebook.lean) · [HTML](research/navier-stokes/html/OrderGapNotebook.html) |
| [A staircase through Fourier space](https://gimlelabs.com/research-notes/octave-staircase/) | [Glitnir notebook](https://gimlelabs.com/research-notes/octave-staircase/notebook.html) | [Lean](research/navier-stokes/PeriodicFlow/OctaveStaircaseNotebook.lean) · [HTML](research/navier-stokes/html/OctaveStaircaseNotebook.html) |
| [A necessary condition for blowup](https://gimlelabs.com/research-notes/transfer-ratio/) | [Glitnir notebook](https://gimlelabs.com/research-notes/transfer-ratio/notebook.html) | [Lean](research/navier-stokes/PeriodicFlow/TransferRatioNotebook.lean) · [HTML](research/navier-stokes/html/TransferRatioNotebook.html) |
| [How many Fourier transfers would a singularity require?](https://gimlelabs.com/research-notes/crowded-transfers/) | [Glitnir notebook](https://gimlelabs.com/research-notes/crowded-transfers/notebook.html) | [Lean](research/navier-stokes/PeriodicFlow/CrowdedTransfersNotebook.lean) · [HTML](research/navier-stokes/html/CrowdedTransfersNotebook.html) |

The HTML files open offline after download. All five notebooks share one
Lean project. To check them together, open the
[research project](research/navier-stokes/) in VS Code or run the following from this checkout.

```sh
cd research/navier-stokes
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The shared library uses Lean 4.36.0 and Mathlib. Glitnir reads the prose,
mathematics and saved checks alongside the Lean files. The proofs themselves
compile without Glitnir. For export instructions see [the project guide](research/navier-stokes/README.md).

## Walkthroughs

Guided readings of Lean formalizations by others, each with a clickable map of
how the proof fits together. They are **unchecked**: the projects use a Lean
version Glitnir does not check, so no claim has a checking result and nothing
was compiled. Each claim restates a theorem of the original word for word, and
a text check compares it with the original's source at the pinned commit.

| Walkthrough | Explains | Map |
| --- | --- | --- |
| [EthWalkthrough](walkthroughs/eth/EthWalkthrough.lean) | A $2^{o(n)}$-time algorithm for 3-SAT and the failure of ETH: the project [`eth`](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth) of `anthropics/formal-math` | [map](walkthroughs/eth/map.html) |
| [ThreeSumApspWalkthrough](walkthroughs/3sum-apsp/ThreeSumApspWalkthrough.lean) | Truly subquadratic 3SUM and truly subcubic APSP: the project [`3sum-apsp`](https://github.com/anthropics/formal-math/tree/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp) of `anthropics/formal-math` | [map](walkthroughs/3sum-apsp/map.html) |

The formalizations and papers belong to their authors; see each walkthrough's
opening for attribution and licences.

This repository is maintained by its authors and does not accept external contributions.
Licensed under the [MIT License](LICENSE).


The ETH/3SAT walkthrough includes the first curated proof atlas in
`walkthroughs/eth/atlas.json`. With an atlas-capable Glitnir runtime, its Graph view
offers Reading-first and Map-first exploration of separate paper and Lean routes.
Its 18 arguments include a deeper Lean branch from improved pieces through the
padded-to-counted conversion to the padding-machine execution lemma. Route
overview and Used by expose shared steps; argument links work in the preview and
HTML export. The added source notes distinguish counted transitions from
Turing-machine time.
The formalization remains unchecked by Glitnir; the atlas grants no proof status.
Validate the sidecar with the installed notebook skill’s `scripts/proof_atlas.py`
against `walkthroughs/eth/outline.json`, in addition to the existing walkthrough checks.
