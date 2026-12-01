# Public Glitnir notebooks

This repository publishes three notebooks with public dependencies and two
unchecked walkthroughs. Keep proprietary examples, certificates, provider
packages and their saved results in the private notebook repository. Do not
copy them into this repository, its workflows or release artifacts.

## Notebook sources

The three checked notebooks live under `public/examples/`. Keep each `.lean`
source with its matching `.glitnir.json` record. The public Lake project is
under `public/`; do not add a private dependency to it. Run `lake build` from
`public/` after changing a Lean source or Lake pin.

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

The `Notebook gallery` workflow builds the public pages from the three saved
notebook results and two walkthroughs. It must not fetch private dependencies
or publish a private source. The gallery's custom domain is
`notebooks.gimlelabs.com`; keep that domain on the public Pages repository.

For notebook authoring and rechecking, use Glitnir's `glitnir-notebooks` skill
as described in the README. Preserve source hashes, recorded results and the
distinction between a checked proof and simulation evidence.
