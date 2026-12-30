# Public Glitnir notebooks

This repository contains twelve saved notebooks and two unchecked walkthroughs.
Keep proprietary examples, certificates, provider packages and their saved
results in the private notebook repository. Do not copy them into this
repository, its workflows or release artifacts.

## Notebook sources

Keep each checked `.lean` source with its matching `.glitnir.json` record.
Parity, Starter and InsertionSort live under `lean436/examples/`. Run `lake build` from
`lean436/` after changing a Lean source or Lake pin. This project uses Lean
4.36.0 and has no Lake package dependencies.
The three notebooks under `public/examples/` share a Lean 4.36.0 project pinned
to public Atlas and Mathlib. Run `lake build` in `public/`. The only expected
admission is the teaching example `energy_above_floor` in ScalarDecay.
Use the public Glitnir wheel to refresh records from the repository root
with `python -m scripts.recheck --no-runs --only ScalarDecay LinearCircuitFibonacci LinearCircuitJordan`.
Keep the records alongside the source and exclude local input and observation files.

The biochemical notebook is an independent Lean 4.36 and Mathlib project.
Run the [project checks](biochemical/README.md) in `biochemical/`. Refresh
the saved results from the repository root with
`python -m scripts.recheck --no-runs --only SAIFResources`. Commit the
reviewed sources and saved results before exporting. Use the same gallery
checks as below and run
`node scripts/gallery/research.cjs .gallery-cache/release biochemical`
to refresh just the portable biochemical reader.

The five Navier–Stokes notebooks share the independent Mathlib project under
`research/`. Keep its Lean and HTML editions together. Follow the
[research export instructions](research/README.md) after checking the project
with `lake --wfail build` and `lake env lean -DwarningAsError=true Audit.lean`.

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

The `Notebook gallery` workflow builds the public pages from the twelve saved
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
Lean projects free of the retired private extension and its artifacts.

For notebook authoring and rechecking, use Glitnir's `glitnir-notebooks` skill
as described in the README. Preserve source hashes, recorded results and the
distinction between a checked proof and simulation evidence.
