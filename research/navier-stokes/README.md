# Navier–Stokes on periodic flows

Each row links a notebook to the result to look for and the modules it imports.
The five notebooks share one Lean project. The full library is in [PeriodicFlow](PeriodicFlow/).

| Notebook | Main result | Supporting modules |
| --- | --- | --- |
| [Large flows that stay smooth](PeriodicFlow/ThreeWavesNotebook.lean) | `waves_global` | [MultiMargin](PeriodicFlow/MultiMargin.lean), [AxisSynthesis](PeriodicFlow/AxisSynthesis.lean) |
| [How many corrections does a proof need?](PeriodicFlow/OrderGapNotebook.lean) | `orders_exceed` | [OrderGain](PeriodicFlow/OrderGain.lean), [FullPhysical](PeriodicFlow/FullPhysical.lean), [ExactEstimator](PeriodicFlow/ExactEstimator.lean) |
| [A necessary condition for blowup](PeriodicFlow/TransferRatioNotebook.lean) | `ratio_no_middle` | [TransferFraction](PeriodicFlow/TransferFraction.lean), [LogExist](PeriodicFlow/LogExist.lean) |
| [A staircase through Fourier space](PeriodicFlow/OctaveStaircaseNotebook.lean) | `stair_hundred` | [TriadFixedStep](PeriodicFlow/TriadFixedStep.lean), [TriadStairWork](PeriodicFlow/TriadStairWork.lean), [TriadStairTime](PeriodicFlow/TriadStairTime.lean) |
| [Counting Fourier transfers](PeriodicFlow/CrowdedTransfersNotebook.lean) | `transfers_after_deletion` | [CrowdBarrier](PeriodicFlow/CrowdBarrier.lean), [CrowdLedger](PeriodicFlow/CrowdLedger.lean) |

[Checks.lean](Checks.lean) collects regression examples. [Audit.lean](Audit.lean)
prints the axioms used by the main results. The [offline readers](html/) pair
each notebook with the saved checks for its published revision.

## Check the project

Run these commands from this folder with Lean installed through Elan.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

[The counting notebook](PeriodicFlow/CrowdedTransfersNotebook.lean) follows the
proof from the work estimate through the continuation criterion and the
interval where high sources still supply large positive work after deletions.
[The regression examples](PeriodicFlow/CrowdedTransfersNotebookTest.lean)
specialize the criterion to zero allowance and check that one interval works
for every permitted deletion. After a successful Lean build, refresh just
this notebook from the repository root with
`python -m scripts.recheck --no-runs --only CrowdedTransfersNotebook`.

## Refreshing an export

Use the repository's [Python and Node setup](../../AGENTS.md#checks-and-gallery)
from the repository root. This edition uses the Glitnir 1.1.0 release wheel.
Refresh any changed proofs with Glitnir and commit the reviewed Lean inputs and
their matching saved results first. Keep local observations and environment
files out of version control. The export uses that commit for source links.

Choose a new output directory for each run. These commands render the five
notebooks from saved checks and test the gallery in Chromium.

```sh
mkdir -p .gallery-cache
python -m scripts.glitnir_release --tag v1.1.0 --output .gallery-cache/glitnir.txt
python -m pip install --require-hashes --only-binary=:all: -r .gallery-cache/glitnir.txt
python -m scripts.build_gallery --output .gallery-cache/flow \
  --only ThreeWavesNotebook --only OrderGapNotebook \
  --only TransferRatioNotebook --only OctaveStaircaseNotebook --only CrowdedTransfersNotebook
npm run gallery:check -- .gallery-cache/flow
node scripts/gallery/research.cjs .gallery-cache/flow
```

The last step writes the portable readers to `research/navier-stokes/html/`. Each links to
its Research Note, the shared Lean project and the notebook’s source file.
The project link follows `main` and the file link stays at the exported revision.
Review the saved status, equations, claim graph and full source in each reader
before publishing. Exporting alone does not rerun Lean.
