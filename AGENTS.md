# Public Glitnir notebooks

This repository contains ten saved notebooks and two unchecked walkthroughs.
The original Glitnir Lake dependency is temporarily private during the release
transition. Keep proprietary examples, certificates, provider
packages and their saved results in the private notebook repository. Do not
copy them into this repository, its workflows or release artifacts.

## Notebook sources

Keep each checked `.lean` source with its matching `.glitnir.json` record.
Parity, Starter and InsertionSort live under `lean436/examples/`. Run `lake build` from
`lean436/` after changing a Lean source or Lake pin. This project uses Lean
4.36.0 and has no Lake package dependencies.
The three archived notebooks under `public/examples/` use a separate Lake
project. The paused Notebook recheck workflow is for that archived project.

The four Navier–Stokes notebooks share the independent Mathlib project under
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

Use Python 3.12 or newer and the repository's existing Node setup. Before
committing, run:

```sh
python3 -m pip install --require-hashes --only-binary=:all: -r scripts/gallery/requirements.txt
python3 -m pip install --require-hashes --only-binary=:all: -r scripts/recheck-requirements.txt
npm ci --ignore-scripts
python3 -m unittest discover -s tests -v
python3 scripts/check_bundles.py
npm test
```

The `Notebook gallery` workflow builds the public pages from the ten saved
notebook results and two walkthroughs. It must not fetch private dependencies
or publish a private source. The gallery's custom domain is
`notebooks.gimlelabs.com`; keep that domain on the public Pages repository.

## Glitnir release transition

The original `arnovich/glitnir` repository is private and its Marketplace
listing was removed. `gimlelabs/glitnir` is the planned new public release
source. Keep both gallery workflows disabled until a reviewed release exists,
the Lake dependency and manifest point to a compatible public commit, and the
pinned walkthrough helper is publicly available at a reviewed commit and hash.
Set the repository variable `GLITNIR_TAG` to that reviewed release tag before
re-enabling either workflow. Do not copy the old Glitnir history or artifacts
into this public repository to make a build pass.

For notebook authoring and rechecking, use Glitnir's `glitnir-notebooks` skill
as described in the README. Preserve source hashes, recorded results and the
distinction between a checked proof and simulation evidence.
