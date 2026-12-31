# Periodic flow

Open this folder as its own Lean project. The five `PeriodicFlow/*Notebook.lean`
files are the starting points. Each imports the supporting proofs it needs.
`Checks.lean` collects regression examples and `Audit.lean` prints the axioms
used by the main results. See the [notebook list and build commands](../../README.md#navierstokes).

## Counting Fourier transfers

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
Both GitHub links use the same commit. Review the saved status, equations,
claim graph and full source in each reader before publishing. Exporting alone
does not rerun Lean.
