"""Choose which notebooks a pull request needs rechecked.

Reads the changed paths (``git diff --name-only <base>...<head>``) and decides:

* ``all`` when a file that every notebook depends on changed: ``lean-toolchain``,
  ``lake-manifest.json``, ``lakefile.toml``, the gallery or recheck
  requirements, ``scripts/recheck.py``, this script or the workflow, or a
  ``.lean`` file under ``examples/`` that is no configured notebook;
* otherwise the sorted names of the notebooks whose ``.lean`` source changed,
  plus every notebook that imports one of them (transitively). A shared Lean
  source change in a research project selects all its notebooks;
* an empty list when nothing needs rechecking: results files
  (``*.glitnir.json``), docs and everything else do not.

Usage::

    git diff --name-only BASE...HEAD | python -m scripts.select_recheck

prints ``all``, or the space-separated names (an empty line for none).
Run it from the repository root; it reads ``lakefile.toml`` and the notebooks.
"""

import argparse
import json
import re
import sys
import tomllib
from collections.abc import Iterable
from pathlib import Path

from scripts.check_bundles import (
    FLOW_PROJECT,
    LINEAR_PROJECT,
    PUBLIC_NOTEBOOK_PROJECTS,
    RESEARCH_PROJECTS,
    RESEARCH_ROOTS,
    notebook_project_roots,
)

ALL = "all"

#: Changes that invalidate every notebook's saved results.
EVERYTHING = frozenset(
    {
        "lean-toolchain",
        "lake-manifest.json",
        "lakefile.toml",
        "scripts/gallery/requirements.txt",
        "scripts/glitnir_release.py",
        "scripts/recheck-requirements.txt",
        "scripts/recheck.py",
        "scripts/decision_refresh.py",
        "scripts/decision_source.lark",
        "scripts/select_recheck.py",
        "scripts/check_bundles.py",
        ".github/workflows/recheck.yml",
    }
)

_IMPORT = re.compile(r"^(?:public\s+)?import\s+(.+)$")


def notebook_sources(root: Path) -> dict[str, Path]:
    """Map each configured notebook's name to its source path, relative to ``root``."""
    sources: dict[str, Path] = {}
    for project in notebook_project_roots(root):
        if project.name in RESEARCH_PROJECTS:
            paths = RESEARCH_PROJECTS[project.name].notebooks
        else:
            config = tomllib.loads((project / "lakefile.toml").read_text())
            paths = tuple(
                Path(library.get("srcDir", ".")) / f"{library['name']}.lean"
                for library in config["lean_lib"]
                if library.get("srcDir") != "certificates"
            )
        for path in paths:
            if path.stem in sources:
                raise ValueError(f"Duplicate notebook name: {path.stem}")
            sources[path.stem] = project.relative_to(root.resolve()) / path
    return sources


def imported_modules(text: str) -> set[str]:
    """Return the module names in a notebook's leading ``import`` lines."""
    found: set[str] = set()
    for line in text.split("\n"):
        stripped = line.strip()
        if not found and stripped.startswith("/- ") and stripped.endswith("-/"):
            continue
        if stripped == "module" and not found:
            continue
        match = _IMPORT.match(stripped)
        if match:
            found.update(match.group(1).split("--")[0].split())
        elif stripped and not stripped.startswith("--"):
            break
    return found


def importers(root: Path, sources: dict[str, Path]) -> dict[str, set[str]]:
    """Map each notebook to the notebooks that import it directly.

    Research notebooks are individual modules inside the PeriodicFlow library.
    For other projects a module ``Name`` or ``Name.Sub`` is the library ``Name``.
    """
    result: dict[str, set[str]] = {name: set() for name in sources}
    research = {
        "PeriodicFlow." + name: name
        for name, source in sources.items()
        if source.is_relative_to(FLOW_PROJECT)
    }
    for name, source in sources.items():
        path = root / source
        if not path.is_file():
            continue
        for module in imported_modules(path.read_text(encoding="utf-8")):
            library = research.get(module, module.split(".")[0])
            if library in result and library != name:
                result[library].add(name)
    return result


def project_directory(root: Path, path: str) -> str:
    """Find the Lake project containing a repository-relative path."""
    for name in PUBLIC_NOTEBOOK_PROJECTS:
        if path.startswith(name + "/") and (root / name / "lakefile.toml").is_file():
            return name
    return "."


def select_notebooks(changed: Iterable[str], root: Path) -> str | list[str]:
    """Decide what a change set needs rechecked.

    Args:
        changed: Changed paths, relative to the repository root.
        root: The repository root, at the revision to be checked.

    Returns:
        ``"all"``, or the sorted notebook names (empty when none).
    """
    sources = notebook_sources(root)
    by_path = {source.as_posix(): name for name, source in sources.items()}
    selected: set[str] = set()
    projects: dict[str, set[str]] = {name: set() for name in PUBLIC_NOTEBOOK_PROJECTS}
    for name, source in sources.items():
        project = project_directory(root, source.as_posix())
        if project in projects:
            projects[project].add(name)
    pins = {"lean-toolchain", "lake-manifest.json", "lakefile.toml"}
    for path in changed:
        path = path.strip().removeprefix("./")
        project = project_directory(root, path)
        relative = path.removeprefix(project + "/")
        shared_source = path.endswith(".lean") and path not in by_path and (
            relative.startswith("examples/")
            or (project in RESEARCH_ROOTS and not relative.startswith(".lake/"))
        )
        if project in projects and (relative in pins or shared_source):
            selected.update(projects[project])
            continue
        if path in pins and any(projects.values()):
            selected.update(set(sources) - set().union(*projects.values()))
            continue
        if path in EVERYTHING:
            return ALL
        if path in by_path:
            selected.add(by_path[path])
        elif path.startswith("examples/") and path.endswith(".lean"):
            # A deleted, moved or helper source: no notebook to blame.
            return ALL
    imported_by = importers(root, sources)
    pending = list(selected)
    while pending:
        for dependent in imported_by[pending.pop()] - selected:
            selected.add(dependent)
            pending.append(dependent)
    return sorted(selected)


def recheck_matrix(
    selection: str, root: Path, public_only: bool = False
) -> dict[str, list[str]]:
    """Build the requested matrix. The archived recheck workflow only runs the Atlas project."""
    sources = notebook_sources(root)
    known = set(sources)
    names = known if selection == ALL else set(selection.split())
    if unknown := names - known:
        raise ValueError(f"Unknown notebooks: {', '.join(sorted(unknown))}")
    if public_only:
        names = {name for name in names if sources[name].is_relative_to(LINEAR_PROJECT)}
    return {"notebook": sorted(names)}


def main() -> int:
    """Print the selection or expand an explicit selection into a CI matrix."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--matrix", action="store_true")
    parser.add_argument("--project", metavar="NOTEBOOK")
    parser.add_argument("--public-only", action="store_true")
    parser.add_argument("--only", default="")
    args = parser.parse_args()
    if args.project:
        sources = notebook_sources(Path.cwd())
        if args.project not in sources:
            parser.error(f"Unknown notebook: {args.project}")
        print(project_directory(Path.cwd(), sources[args.project].as_posix()))
    elif args.matrix:
        try:
            print(json.dumps(recheck_matrix(args.only, Path.cwd(), args.public_only)))
        except ValueError as error:
            parser.error(str(error))
    else:
        selection = select_notebooks(sys.stdin.read().split("\n"), Path.cwd())
        print(selection if isinstance(selection, str) else " ".join(selection))
    return 0


if __name__ == "__main__":
    sys.exit(main())
