# Discovery publishing

The public repository is [gimlelabs/glitnir-notebooks](https://github.com/gimlelabs/glitnir-notebooks).
The DNS-only CNAME for `notebooks.gimlelabs.com` points to `gimlelabs.github.io`.

Use the Notebook gallery workflow for a complete edition. Publish it before
the main site links to the new collection. The navigation-only workflow
cannot upgrade the older release artifact.

Each entry in scripts/gallery/research.cjs maps a notebook path to a slug.
Keep the title, summary, display order, PDF and project link in stories.json.
The matching stories/<slug>/body.html holds the article body, with TeX
rendered by KaTeX at build time. Keep figures in stories/assets and the PDF
beside the body. Only the public PDF and rendered page are copied per story.
Do not add private inputs, editable proof recordings or original archives.

Use relative paths from discoveries/<slug>/index.html, including proof cell
fragments. For the PDF, link to the public discovery URL, notebook path and
Lean project directly. Inspect links with pdfinfo -url. Keep originals in
the site archive.

Run the checks in AGENTS.md. The browser check covers the offline reader,
collection filters, mobile layout and the links between each story, notebook
and source. A preview with --only exports the selected stories and notebooks.
