# Public Glitnir notebooks

This repository contains twenty-seven saved notebooks and two unchecked walkthroughs.
Keep proprietary examples, certificates, provider packages and their saved
results in the private notebook repository. Do not copy them into this
repository, its workflows or release artifacts.

## Notebook sources

Keep each checked `.lean` source with its matching `.glitnir.json` record.
Parity, Starter and InsertionSort live under `examples/basics/examples/`. Run `lake build` from
`examples/basics/` after changing a Lean source or Lake pin. This project uses Lean
4.36.0 and has no Lake package dependencies.
The three notebooks under `examples/linear-systems/examples/` share a Lean 4.36.0 project pinned
to public Atlas and Mathlib. Run `lake build` in `examples/linear-systems/`. The only expected
admission is the teaching example `energy_above_floor` in ScalarDecay.
Use the public Glitnir wheel to refresh records from the repository root
with `python -m scripts.recheck --no-runs --only ScalarDecay LinearCircuitFibonacci LinearCircuitJordan`.
Keep the records alongside the source and exclude local input and observation files.

The biochemical notebooks use separate Lean 4.36 and Mathlib projects.
Run the checks in the [sAIF resources project](research/biochemical-systems/saif-resources/README.md),
[sAIF binding project](research/biochemical-systems/saif-binding/README.md),
[population project](research/biochemical-systems/saif-population/README.md),
[lipid turnover project](research/biochemical-systems/lipid-turnover/README.md),
[missing bit project](research/biochemical-systems/missing-bit/README.md),
[one reading project](research/biochemical-systems/one-bit/README.md) or
[palmitate project](research/biochemical-systems/palmitate/README.md) as appropriate. From the
repository root, refresh the saved results with
`python -m scripts.recheck --no-runs --only SAIFResources`,
`python -m scripts.recheck --no-runs --only SAIFBindingNotebook`,
`python -m scripts.recheck --no-runs --only PopulationNotebook`,
`python -m scripts.recheck --no-runs --only LipidTurnoverNotebook`,
`python -m scripts.recheck --no-runs --only MissingBitNotebook`,
`python -m scripts.recheck --no-runs --only OneBitNotebook` or
`python -m scripts.recheck --no-runs --only PalmitateNotebook`. Commit
the reviewed sources and saved results before exporting. Use the same
gallery checks as below, then refresh just the corresponding portable
reader with `node scripts/gallery/research.cjs .gallery-cache/release biochemical`,
`node scripts/gallery/research.cjs .gallery-cache/release saif-binding`,
`node scripts/gallery/research.cjs .gallery-cache/release saif-population`,
`node scripts/gallery/research.cjs .gallery-cache/release lipid-turnover`,
`node scripts/gallery/research.cjs .gallery-cache/release missing-bit`,
`node scripts/gallery/research.cjs .gallery-cache/release one-bit` or
`node scripts/gallery/research.cjs .gallery-cache/release palmitate`.

The five Navier–Stokes notebooks share the independent Mathlib project under
`research/navier-stokes/`. Keep its Lean and HTML editions together. Follow the
[research export instructions](research/navier-stokes/README.md) after checking the project
with `lake --wfail build` and `lake env lean -DwarningAsError=true Audit.lean`.

The [stellar wind project](research/orbital-mechanics/stellar-wind/README.md) uses Lean 4.36 and
Mathlib. Build the project and run its axiom audit before refreshing
the saved notebook from the root with
`python -m scripts.recheck --no-runs --only StellarWindNotebook`.
Review the eight declarations, their axiom dependencies and the project
fingerprint in the public boundary tests. Commit the sources and record
before running the gallery checks below. Refresh only the stellar reader
with `node scripts/gallery/research.cjs .gallery-cache/release stellar-wind`.

The [full orbit project](research/orbital-mechanics/full-orbit/README.md)
uses the same build and audit commands. Run
`python -m scripts.recheck --no-runs --only FullOrbitNotebook` and review
its eight claims and release fingerprint. After committing and checking
the gallery, export the reader with
`node scripts/gallery/research.cjs .gallery-cache/release full-orbit`.

The [Stronger link project](research/control-theory/a-stronger-link/README.md)
uses the same build and audit commands. Run
`python -m scripts.recheck --no-runs --only UnequalNotebook` and review
its 5 claims and release fingerprint. After committing and checking
the gallery, export the reader with
`node scripts/gallery/research.cjs .gallery-cache/release a-stronger-link`.

The [vibration project](research/control-theory/the-next-mode/README.md)
uses the same build and audit commands. Run
`python -m scripts.recheck --no-runs --only SilentMoveNotebook` and review
its 14 claims and release fingerprint. After committing and checking
the gallery, export the reader with
`node scripts/gallery/research.cjs .gallery-cache/release the-next-mode`.

The [Switching project](research/control-theory/when-to-switch/README.md)
uses the same build and audit commands. Run
`python -m scripts.recheck --no-runs --only SwitchNotebook` and review
its 7 claims and release fingerprint. After committing and checking
the gallery, export the reader with
`node scripts/gallery/research.cjs .gallery-cache/release when-to-switch`.

The [Heavier line project](research/control-theory/the-heavier-line/README.md)
uses Lean 4.36 and public Atlas. Build it without `--wfail`. Run
`python -m scripts.recheck --no-runs --only GridNotebook` and review
its 7 claims and release fingerprint. After committing and checking
the gallery, export the reader with
`node scripts/gallery/research.cjs .gallery-cache/release the-heavier-line`.

The [Overshoot project](research/biochemical-systems/the-overshoot/README.md)
uses Lean 4.36 and public Atlas. Build it without `--wfail`. Run
`python -m scripts.recheck --no-runs --only OvershootNotebook` and review
its 6 claims and release fingerprint. After committing and checking
the gallery, export the reader with
`node scripts/gallery/research.cjs .gallery-cache/release the-overshoot`.

The [Freshwater pulses project](research/ocean-circulation/same-freshwater/README.md)
uses the same build and audit commands. Run
`python -m scripts.recheck --no-runs --only SaltNotebook` and review
its 9 claims and release fingerprint. After committing and checking
the gallery, export the reader with
`node scripts/gallery/research.cjs .gallery-cache/release same-freshwater`.

The [first exit project](research/stochastic-systems/stopping-the-cubic/README.md)
uses Lean 4.36 and public Atlas. Build and audit it, then use
`python -m scripts.recheck --no-runs --only FirstExitNotebook` from the root.
Review the eleven claims and release fingerprint. Commit the sources and
record before exporting the gallery. Refresh just its portable reader with
`node scripts/gallery/research.cjs .gallery-cache/release stopping-the-cubic`.

Insertion sort includes reviewed display data in `InsertionSort.derivation.json`.
When its source changes, use **Show proof steps** or **Refresh** on
`insert_sorted` in Glitnir. Run `scripts.build_gallery` with
`--preview-derivation` pointing to the recorded notebook to review the update
locally. Regenerate the display data with
`scripts.build_gallery.insertion_derivation_preview` using the new source SHA.
Keep the raw observation file and its environment metadata out of the public
repository.

The walkthroughs under `walkthroughs/` explain external formalizations. They
are explicitly unchecked and have no Glitnir result file. Keep their source,
outline, maps and attribution together.

## Checks and gallery

Use a Python 3.12 virtual environment and the repository's existing Node setup.
Install the public wheel from the reviewed release and run the checks before
committing. If you already have Chromium, set `GALLERY_CHROMIUM_EXECUTABLE` to
its absolute path and skip the browser installation.

```sh
mkdir -p .gallery-cache
python3 -m scripts.glitnir_release --tag v1.1.0 --output .gallery-cache/glitnir.txt
python3 -m pip install --require-hashes --only-binary=:all: -r .gallery-cache/glitnir.txt -r scripts/gallery/requirements.txt
python3 -m pip install --require-hashes --only-binary=:all: -r scripts/recheck-requirements.txt
npm ci --ignore-scripts
npx playwright install chromium
python3 scripts/fetch_originals.py
python3 -m unittest discover -s tests -v
python3 scripts/check_bundles.py
npm test
```

The `Notebook gallery` workflow builds the public pages from the twenty-seven saved
notebook results and two walkthroughs. It must not fetch private dependencies
or publish a private source. The gallery's custom domain is
`notebooks.gimlelabs.com`; keep that domain on the public Pages repository.

## Glitnir release and deployment

Keep publication paused if the Lake pins, Glitnir release or walkthrough
helper are unavailable publicly or unreviewed. The current gallery uses
the public Glitnir v1.1.0 wheel for Lean 4.36.0. Keep
`GLITNIR_TAG` set to the reviewed release. Validate the public wheel against
its SHA256SUMS, check the pinned walkthrough helper and both source projects,
and run the full export and browser checks before switching versions.
Use a fresh output directory and a clean, committed revision of the source.

```sh
python3 scripts/check_walkthroughs.py
python3 -m scripts.build_gallery --output .gallery-cache/release
npm run gallery:check -- .gallery-cache/release
```

Use the Notebook gallery workflow for publication. The older navigation
workflow and separate Notebook recheck workflow remain paused. Keep the
Lean projects free of dependencies beyond Mathlib, Atlas and theirs.

For notebook authoring and rechecking, use Glitnir's `glitnir-notebooks` skill
as described in the README. Preserve source hashes, recorded results and the
distinction between a checked proof and simulation evidence.

## ETH walkthrough

The ETH/3SAT walkthrough includes a curated proof atlas in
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
