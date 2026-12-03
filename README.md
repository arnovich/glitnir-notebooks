# Glitnir notebooks

Worked mathematical notebooks in Lean, presented with [Glitnir](https://glitnir.gimlelabs.com/).
The public gallery presents scalar decay and linear algebra through readable
explanations and saved checking results.

Each notebook is an ordinary `.lean` file, with Markdown prose in Lean comments.
The three independent examples can be read in the gallery or opened in Glitnir
to inspect their source and recorded claims. Saved observations are shown as
recorded; simulations are evidence.

In the [notebook gallery](https://notebooks.gimlelabs.com/) you can read the
three examples that build with public dependencies, without installing Lean
or Glitnir.

| Matching Fibonacci streams | Comparing Jordan chains |
| --- | --- |
| [![Fibonacci notebook preview](https://notebooks.gimlelabs.com/previews/LinearCircuitFibonacci.png)](https://notebooks.gimlelabs.com/circuits/LinearCircuitFibonacci.html) | [![Jordan notebook preview](https://notebooks.gimlelabs.com/previews/LinearCircuitJordan.png)](https://notebooks.gimlelabs.com/circuits/LinearCircuitJordan.html) |

## Getting started

Start with the [notebook gallery](https://notebooks.gimlelabs.com/). Its HTML
snapshots can be read without installing Lean or Glitnir. Saved results are
shown as recorded; viewing a page does not run a new proof check.

Glitnir is being prepared for a new public release at
`github.com/gimlelabs/glitnir`. The old Marketplace listing has been removed.
Until the new repository is live, read the saved notebook snapshots in the
gallery.

**Three notebooks have recorded checking results.** ScalarDecay, Fibonacci and
Jordan live in the independent [`public/`](public/) Lake project, alongside a
public [Atlas-lean](https://github.com/arnovich/atlas-lean) dependency. Its
Glitnir Lean dependency still points to the original, now-private repository,
so a fresh public Lake build cannot run until that pin is updated.
ScalarDecay intentionally includes one unproved claim. The Fibonacci and Jordan
notebooks prove matrix observation results, not compiled-circuit contracts.

ScalarDecay and Fibonacci also show Glitnir 0.2's optional `explain` tactic in
one proof step each. The authored explanation appears with the proof in Glitnir
0.2; it does not change Lean's theorem or Glitnir's independent claim status.
The saved gallery was exported with Glitnir backend release `v0.2.1`. The
public Lake project still pins the original extension source at `v0.2.0`.
Gallery builds and rechecks are paused until the new repository provides a
compatible Lean extension, walkthrough helper and reviewed backend release.

The existing gallery pages remain readable. Future automated builds and
rechecks will cover these examples after the public dependencies are repinned.

The two walkthroughs below use separate public formalizations. They are
readable independently, but their Lean project templates remain untested and
the walkthroughs are explicitly unchecked.

The Glitnir authoring skill will return with the new public release.

## Examples

| Notebooks | Explore |
| --- | --- |
| [ScalarDecay](public/examples/basics/ScalarDecay.lean) | Basic claim and saved checking result |
| [Fibonacci](public/examples/circuits/LinearCircuitFibonacci.lean), [Jordan](public/examples/circuits/LinearCircuitJordan.lean) | Linear observations using Atlas |

Each [gallery entry](https://notebooks.gimlelabs.com/) links
to its rendered notebook and exact Lean source revision.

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
