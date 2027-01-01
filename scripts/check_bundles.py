"""Validate the Lake notebook inventory, dependency pins and saved Glitnir results.

Every notebook needs a committed ``<Notebook>.glitnir.json`` whose recorded
source SHA-256 is that of the notebook's saved source. The results are read
with Glitnir's own record loader when the Glitnir backend is importable, and
otherwise checked structurally against the same format.

The walkthroughs under ``walkthroughs/`` are not notebooks of this Lake
project: they are never inventoried here, and the Lake configuration may not
name them. ``scripts/check_walkthroughs.py`` checks them.
"""

import argparse
import hashlib
import json
import re
import tempfile
import tomllib
from collections.abc import Iterable
from pathlib import Path
from typing import Any, NamedTuple

RESULTS_SUFFIX = ".glitnir.json"
#: Walkthroughs of other Lean projects: never notebooks of this Lake project.
WALKTHROUGHS = "walkthroughs"
_NOT_A_NOTEBOOK = (
    "{} is under walkthroughs/: walkthroughs are not notebooks of the root Lake "
    "project and are checked by scripts/check_walkthroughs.py"
)
FORMATS = ("glitnir.project-checks/v1", "glitnir.project-checks/v2")
MAX_RESULTS_BYTES = 16 * 1024 * 1024
# Opt-in proof libraries, such as AIFSafety: built on request, never notebooks.
CERTIFICATE_DIR = "certificates"
_SHA256 = re.compile(r"[0-9a-f]{64}")
_CLAIM_KEYS: dict[str, type] = {
    "name": str,
    "status": str,
    "axioms": list,
    "start_line": int,
    "end_line": int,
    "declaration_sha256": str,
    "prefix_sha256": str,
    "proposition_sha256": str,
}


class ResultsError(ValueError):
    """A notebook's saved results are missing, malformed or for other source."""


def _file(root: Path, relative: Path) -> Path:
    """Resolve an existing unlinked relative file inside the repository."""
    candidate = root / relative
    target = candidate.resolve()
    if (
        relative.is_absolute()
        or not target.is_relative_to(root)
        or not target.is_file()
    ):
        raise ValueError(f"Missing or escaping file: {relative}")
    if any(
        path.is_symlink()
        for path in (candidate, *candidate.parents)
        if path.is_relative_to(root) and path != root
    ):
        raise ValueError(f"Linked file or directory: {relative}")
    return target


def results_path(notebook: Path) -> Path:
    """Return where Glitnir saves a notebook's check results."""
    return notebook.with_suffix(RESULTS_SUFFIX)


def source_sha256(notebook: Path) -> str:
    """Hash the saved source as Glitnir does: UTF-8 with CRLF read as LF."""
    text = notebook.read_bytes().decode("utf-8").replace("\r\n", "\n")
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _glitnir_loader() -> Any:
    """Return Glitnir's record loader, or None when the backend is not installed."""
    try:
        from glitnir.notebook.check_records import load_records
    except ImportError:
        return None
    return load_records


def validator() -> str:
    """Name how results are validated in this Python environment."""
    return "Glitnir's record loader" if _glitnir_loader() else "structural checks"


def _structural(records: Any) -> str | None:
    """Return why ``records`` is not a Glitnir results file, or None."""
    if not isinstance(records, dict) or records.get("format") not in FORMATS:
        return f"not a Glitnir results file (expected format {FORMATS[-1]})"
    if not isinstance(records.get("source_sha256"), str):
        return "no recorded source SHA-256"
    environment = records.get("environment")
    if not isinstance(environment, dict) or not isinstance(
        environment.get("fingerprint"), str
    ):
        return "no recorded environment fingerprint"
    withheld = records.get("withheld")
    if withheld is not None and not (
        isinstance(withheld, dict)
        and type(withheld.get("from_line")) is int
        and isinstance(withheld.get("message"), str)
    ):
        return "malformed withheld section"
    claims = records.get("claims")
    if not isinstance(claims, list):
        return "no saved claims list"
    for claim in claims:
        if not isinstance(claim, dict) or not all(
            type(claim.get(key)) is kind for key, kind in _CLAIM_KEYS.items()
        ):
            return "malformed saved claim"
    for section in ("evidence", "decisions"):
        if not isinstance(records.get(section, {}), dict):
            return f"malformed {section} section"
    return None


def load_results(path: Path) -> dict[str, Any]:
    """Read one results file, refusing anything Glitnir would not load.

    Raises:
        ResultsError: the file is unreadable, too large or malformed.
    """
    try:
        data = path.read_bytes()
    except OSError as error:
        raise ResultsError(f"cannot be read: {error.strerror}") from None
    if len(data) > MAX_RESULTS_BYTES:
        raise ResultsError("larger than 16 MiB")
    try:
        records = json.loads(data)
    except (ValueError, RecursionError):
        raise ResultsError("not valid JSON") from None
    why = _structural(records)
    if why is not None:
        raise ResultsError(why)
    load_records = _glitnir_loader()
    if load_records is not None:
        # The loader reads only the sidecar of the notebook path it is given.
        with tempfile.TemporaryDirectory(prefix="glitnir-results-") as directory:
            copy = Path(directory) / f"Notebook{RESULTS_SUFFIX}"
            copy.write_bytes(data)
            if load_records(Path(directory) / "Notebook.lean") is None:
                raise ResultsError(
                    f"the installed Glitnir backend cannot load these "
                    f"{records['format']} results"
                )
    return records


def check_results(notebook: Path, path: Path | None = None) -> dict[str, Any]:
    """Validate saved results for ``notebook`` and return them.

    Args:
        notebook: The notebook whose saved source the results must match.
        path: The results file; the notebook's own sidecar when None.

    Raises:
        ResultsError: the results are missing, malformed or for other source.
    """
    path = results_path(notebook) if path is None else path
    if path.is_symlink() or not path.is_file():
        raise ResultsError("missing")
    records = load_results(path)
    if records["source_sha256"] != source_sha256(notebook):
        raise ResultsError(
            f"recorded for other source than {notebook.name}; "
            "check the saved notebook again"
        )
    return records


class ResearchProject(NamedTuple):
    """Reviewed library, exportable modules and exact Lake pins for one project."""

    library: str
    notebooks: tuple[Path, ...]
    pins: dict[str, str]
    supporting_libraries: tuple[str, ...] = ()
    supporting_roots: tuple[str, ...] = ()
    library_roots: bool = True
    checks: str = "Checks.lean"

    @property
    def libraries(self) -> tuple[str, ...]:
        """Source directories included in the reviewed project."""
        return (self.library, *self.supporting_libraries)

    @property
    def root_modules(self) -> tuple[str, ...]:
        """Lean sources outside the libraries, excluding the notebooks."""
        roots = (self.checks, "Audit.lean", *self.supporting_roots)
        if self.library_roots:
            roots += tuple(f"{name}.lean" for name in self.libraries)
        return roots


# These Lean 4.36 projects pin Mathlib or Atlas and every transitive Git URL
# and commit. Review both files together before updating these hashes.
RESEARCH_PROJECTS = {
    "the-overshoot": ResearchProject(
        "Rebound",
        (Path("OvershootNotebook.lean"),),
        {
            "lakefile.toml": "a2af94a68aeaf450b0685e2733bd9456cb83a9e0b163feb3be4a1d0c6acd8267",
            "lake-manifest.json": "2aacfdbd1f0eeca530e73ad5bd0bf89a919ce79dafe2c6e290d484be28a6b803",
        },
        library_roots=False,
    ),
    "when-to-switch": ResearchProject(
        "Switching",
        (Path("SwitchNotebook.lean"),),
        {
            "lakefile.toml": "fe22977769b38640155b8c7ba0a4f19fefe5e01ba6bf969d8642966f18b02ce7",
            "lake-manifest.json": "dd17b051eb10bc6da77d4b2445770021295d95aa41c62e08fb18cc515bb2f812",
        },
        library_roots=False,
    ),
    "the-heavier-line": ResearchProject(
        "Upgrade",
        (Path("GridNotebook.lean"),),
        {
            "lakefile.toml": "4678a001c97dd3132ead97f432033c6934a28f85bc8ffa5383581c9c2df11af6",
            "lake-manifest.json": "ee3f0ecb002a075792163e8575e84336604cdb622d6c9ade9fa21671e3926aa0",
        },
        library_roots=False,
    ),
    "a-stronger-link": ResearchProject(
        "Transfer",
        (Path("UnequalNotebook.lean"),),
        {
            "lakefile.toml": "1016b6fcc7b988ceeed9e4f299511ee0264ecbccdf0741ad7b811620a0fb40d1",
            "lake-manifest.json": "535fa743243b4a7c5818d67cddf344de28f6ced1369949976409135ee71037b8",
        },
        supporting_libraries=("Band", "Contrast", "Coupling", "Fast", "Pair", "Rigidity", "Strip", "Tilt"),
    ),
    "the-next-mode": ResearchProject(
        "SilentMove",
        (Path("SilentMoveNotebook.lean"),),
        {
            "lakefile.toml": "6e8051834443fe8e05fb4407ef4c68228ca3bbeb3a05af4761d932ae4de4b9a2",
            "lake-manifest.json": "9387c45c4cbcf99561032802ba1d46caa648254db6205761fb2325d5ede5107d",
        },
        supporting_roots=("TestCurve.lean", "TestDynamics.lean", "TestSharp.lean"),
        library_roots=False,
    ),
    "same-freshwater": ResearchProject(
        "SaltPulse",
        (Path("SaltNotebook.lean"),),
        {
            "lakefile.toml": "a7053e2f21dbdda780977788682d29e3d2a666a958dce84ba09ee7b3b16d47b3",
            "lake-manifest.json": "1d9f574fc884d28706833aa8a92eaf2781a0271cdca1eef66dca1ca4b2c3554c",
        },
        checks="SaltChecks.lean",
        library_roots=False,
    ),
    "stopping-the-cubic": ResearchProject(
        "Crossing",
        (Path("FirstExitNotebook.lean"),),
        {
            "lakefile.toml": "08fe853ee3abe810bf16847af9c48bde5d2af27d5b919f45486c285a40e99459",
            "lake-manifest.json": "afba27c3627c6c478e011e33b365d80454b320c0b4e6f7ae377436178f4e7365",
        },
        library_roots=False,
    ),
    "full-orbit": ResearchProject(
        "FullOrbit",
        (Path("FullOrbitNotebook.lean"),),
        {
            "lakefile.toml": "7677f4739e84021ebc75a03d77cdd647c7f2016d7a75a562bcc1eefd571db7d7",
            "lake-manifest.json": "d212b70fc78db8973d8b6d0c8443bd9ab0a2646f9e5359ce4b147491bb810f20",
        },
        supporting_libraries=("HalfOrbit", "LongWind", "OrbitLoss", "Wind"),
        supporting_roots=("FullOrbit.lean",),
        library_roots=False,
    ),
    "stellar-wind": ResearchProject(
        "HalfOrbit",
        (Path("StellarWindNotebook.lean"),),
        {
            "lakefile.toml": "79f957de12797fa1d3935901f4521129e8c788ba9e28f730516c533e93f2f0d1",
            "lake-manifest.json": "57e92765ab275dda470078ac877a7c4bd19dd9e6c29d2a5ef70a7311f4bc26ba",
        },
        supporting_libraries=("LongWind", "OrbitLoss", "Reversal", "Wind"),
        supporting_roots=("HalfOrbit.lean", "Reversal.lean", "HalfChecks.lean", "ReversalChecks.lean"),
        # Only the two results have umbrella modules. The other libraries supply individual files.
        library_roots=False,
    ),
    "navier-stokes": ResearchProject(
        "PeriodicFlow",
        (
            Path("PeriodicFlow/ThreeWavesNotebook.lean"),
            Path("PeriodicFlow/OrderGapNotebook.lean"),
            Path("PeriodicFlow/TransferRatioNotebook.lean"),
            Path("PeriodicFlow/OctaveStaircaseNotebook.lean"),
            Path("PeriodicFlow/CrowdedTransfersNotebook.lean"),
        ),
        {
            "lakefile.toml": "57b544c2a783f5d17a1af656672616cd5382debb98233e4e43cca718439dfd9f",
            "lake-manifest.json": "cdb4c7b128c6f6fb21ff83477ca4c0abd3995d5f14f253b687cece097e7d7634",
        },
    ),
    "saif-resources": ResearchProject(
        "SAIF",
        (Path("SAIFResources.lean"),),
        {
            "lakefile.toml": "e0832f9e0e3bac58582e916d8116d2ceed054fadaed98b83e042df334e5e4352",
            "lake-manifest.json": "34fe9f790242095c757bc9b0f66a0408e1f430968d06bf619adc95210675d470",
        },
    ),
    "saif-binding": ResearchProject(
        "SAIF",
        (Path("SAIFBindingNotebook.lean"),),
        {
            "lakefile.toml": "a7434bbddc20cc86c546252b0e533891d2f87f8ea83c4103843ed3c69456e50b",
            "lake-manifest.json": "4b111443b2affde8ebe4998855c5c8cf11091102bb774b07d76498e56fe39221",
        },
        library_roots=False,
        checks="SAIFBindingChecks.lean",
    ),
    "saif-population": ResearchProject(
        "Population",
        (Path("PopulationNotebook.lean"),),
        {
            "lakefile.toml": "7935edb1e873bafe2da8678d35227fc89cb9ee8e8aefc5398c81b027e72137ca",
            "lake-manifest.json": "247267e45b03394a9a746ae25795b7c3cfca82b3e3d7da21a952cfc97a2e9739",
        },
        supporting_libraries=("SAIF", "Readout", "Sampling"),
        supporting_roots=("SAIF.lean", "Replay.lean"),
        library_roots=False,
        checks="PopulationChecks.lean",
    ),
    "lipid-turnover": ResearchProject(
        "LipidTiming",
        (Path("LipidTurnoverNotebook.lean"),),
        {
            "lakefile.toml": "9b279c7128fa1c3e777be2c7d816b6365972aecd59527b3f18b80642d2f5f114",
            "lake-manifest.json": "0578c7df26da0d91a607a6bb0c33e9aab724a4d6b9f7c14db5495400f7d4079e",
        },
        supporting_libraries=("LipidPanel",),
        checks="LipidTurnoverChecks.lean",
    ),
    "missing-bit": ResearchProject(
        "MissingBit",
        (Path("MissingBitNotebook.lean"),),
        {
            "lakefile.toml": "58bdfb2f8f77553fe5d71cad28e51d038cc43964e26ee6dc9a68a9cbfecb6519",
            "lake-manifest.json": "f534a95d7c4cba587a0523a491cdfd3c06b061801b3b5a6f14877d0d8b651e73",
        },
    ),
    "palmitate": ResearchProject(
        "Bridge",
        (Path("PalmitateNotebook.lean"),),
        {
            "lakefile.toml": "3b07683572a9fdd4786234aac877e1802c5a76cf2eeff2d0e866ec49e97805c1",
            "lake-manifest.json": "a603648937cad4615f8c9581300f22986ffcb9a271b0a6259d4f4d08fbcf694a",
        },
        supporting_libraries=("Budget", "Turnover"),
        # The notebook imports individual modules directly.
        library_roots=False,
    ),
    "one-bit": ResearchProject(
        "OneBit",
        (Path("OneBitNotebook.lean"),),
        {
            "lakefile.toml": "915019537679b8d342fa18b4fce5aedd82a1360653fe4aab79483a0065bee40f",
            "lake-manifest.json": "26379df6d61548a4274fd9606a69b79ad1178f366a1025698956e9ff2d53fc7c",
        },
        supporting_libraries=("MissingBit", "OneBitLimits"),
        supporting_roots=("MissingBitNotebook.lean", "OneBitChecks.lean", "TestLimits.lean"),
    ),
}
PUBLIC_OWNERS = {"leanprover", "leanprover-community", "facebookresearch"}
BASICS_PROJECT = "examples/basics"
LINEAR_PROJECT = "examples/linear-systems"
FLOW_PROJECT = "research/navier-stokes"
RESEARCH_ROOTS = (
    FLOW_PROJECT,
    "research/ocean-circulation/same-freshwater",
    "research/control-theory/the-next-mode",
    "research/control-theory/a-stronger-link",
    "research/control-theory/when-to-switch",
    "research/control-theory/the-heavier-line",
    "research/orbital-mechanics/stellar-wind",
    "research/orbital-mechanics/full-orbit",
    "research/stochastic-systems/stopping-the-cubic",
    *(f"research/biochemical-systems/{name}" for name in RESEARCH_PROJECTS
      if name not in {"navier-stokes", "same-freshwater", "the-next-mode", "a-stronger-link",
                      "when-to-switch", "the-heavier-line", "stellar-wind", "full-orbit", "stopping-the-cubic"}),
)
PUBLIC_NOTEBOOK_PROJECTS = (LINEAR_PROJECT, BASICS_PROJECT, *RESEARCH_ROOTS)


def notebook_project_roots(directory: Path) -> list[Path]:
    """Return each configured notebook project in this checkout."""
    root = directory.resolve()
    candidates = [root, *(root / name for name in PUBLIC_NOTEBOOK_PROJECTS)]
    if any(project.resolve() != project for project in candidates):
        raise ValueError("Linked public notebook project")
    for name in RESEARCH_ROOTS:
        if (root / name).exists() and not (root / name / "lakefile.toml").is_file():
            raise ValueError(f"Missing {name} Lake configuration")
    projects = [project for project in candidates if (project / "lakefile.toml").is_file()]
    if not projects:
        raise ValueError("No notebook Lake project found")
    return projects


def notebook_project_root(root: Path, notebook: Path) -> Path:
    """Find the project owning a canonical notebook, without crossing the repo."""
    path = notebook.resolve()
    for project in reversed(notebook_project_roots(root)):
        if project.name in RESEARCH_PROJECTS:
            if path in (project / source for source in RESEARCH_PROJECTS[project.name].notebooks):
                return project
        elif path.is_relative_to(project / "examples"):
            return project
    raise ValueError(f"Notebook outside configured notebook directories: {notebook}")


def _research_notebook_paths(root: Path) -> list[Path]:
    """Keep the saved notebooks distinct from their supporting library and tests."""
    project = RESEARCH_PROJECTS[root.name]
    for name, digest in project.pins.items():
        if source_sha256(_file(root, Path(name))) != digest:
            raise ValueError(f"Unreviewed research dependency pins in {name}")
    if _file(root, Path("lean-toolchain")).read_text().strip() != "leanprover/lean4:v4.36.0":
        raise ValueError("Research notebooks require Lean 4.36.0")
    directories = {root / name for name in project.libraries}
    roots = project.root_modules
    for name in roots:
        _file(root, Path(name))
    notebooks = [_file(root, path) for path in project.notebooks]
    results = {results_path(path) for path in notebooks}
    for directory, subdirs, files in root.walk():
        if directory == root and ".lake" in subdirs:
            subdirs.remove(".lake")
        for name in files:
            path = directory / name
            if path.is_symlink():
                raise ValueError(f"Linked research input: {path}")
            if name.endswith(RESULTS_SUFFIX):
                if path not in results:
                    raise ValueError(f"Unexpected result in research inventory: {path}")
            elif name.endswith(".lean"):
                if path in notebooks or (directory == root and name in roots):
                    continue
                if directory not in directories or name.endswith("Notebook.lean"):
                    raise ValueError(f"Unexpected source in research inventory: {path}")
    return notebooks


def _project_notebook_paths(directory: Path) -> list[Path]:
    """Validate one Lake project's complete inventory and portable pins."""
    root = directory.resolve()
    if root.name in RESEARCH_PROJECTS:
        return _research_notebook_paths(root)
    config = tomllib.loads((root / "lakefile.toml").read_text())
    for require in config.get("require", []):
        if Path(require.get("path", ".")).parts[:1] == (WALKTHROUGHS,):
            raise ValueError(_NOT_A_NOTEBOOK.format(f"Lake dependency {require.get('name')}"))
    configured = {}
    certificates = set()
    for library in config["lean_lib"]:
        name = library["name"]
        if Path(library.get("srcDir", ".")).parts[:1] == (WALKTHROUGHS,):
            raise ValueError(_NOT_A_NOTEBOOK.format(f"Lake library {name}"))
        if name in configured or name in certificates:
            raise ValueError(f"Duplicate Lake library: {name}")
        source = _file(root, Path(library.get("srcDir", ".")) / f"{name}.lean")
        if library.get("srcDir") == CERTIFICATE_DIR:
            certificates.add(name)
        else:
            configured[name] = source
    if certificates & set(config["defaultTargets"]):
        raise ValueError("Certificate libraries must not be default targets")
    notebooks = [*root.glob("*.lean"), *root.glob("examples/*/*.lean")]
    if (
        not notebooks
        or len(notebooks) != len(configured)
        or {p.resolve() for p in notebooks} != set(configured.values())
        or set(config["defaultTargets"]) != set(configured)
    ):
        raise ValueError("Notebook inventory does not match Lake libraries and targets")
    manifest = json.loads((root / "lake-manifest.json").read_text())
    if manifest["packagesDir"] != ".lake/packages" or not all(
        package["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", package["rev"])
        for package in manifest["packages"]
    ):
        raise ValueError("Dependencies must use portable Git pins")
    if root.name == "basics" and (config.get("require") or manifest["packages"]):
        raise ValueError("The Lean 4.36 notebook project must remain dependency-free")
    if root.name == "linear-systems":
        for package in [*config.get("require", []), *manifest["packages"]]:
            url = package.get("url", package.get("git", ""))
            owner = re.match(r"https://github\.com/([^/]+)/", url)
            # Every other source needs review, whether or not it is public.
            if (owner[1] if owner else package.get("scope")) not in PUBLIC_OWNERS:
                raise ValueError("Public notebooks can require only the reviewed public dependencies")
    return sorted(configured.values())


def notebook_paths(directory: Path) -> list[Path]:
    """Validate every notebook project, preserving globally unique names."""
    projects = notebook_project_roots(directory)
    # Each project checks its own contents. Also cover the new grouping folders.
    for folder, subdirs, files in (directory.resolve() / "research").walk():
        subdirs[:] = [name for name in subdirs if name != ".lake" and folder / name not in projects]
        for name in files:
            if name.endswith((".lean", RESULTS_SUFFIX)):
                raise ValueError(f"Unexpected input outside a research project: {folder / name}")
    paths = [
        path
        for project in projects
        for path in _project_notebook_paths(project)
    ]
    names = [path.stem for path in paths]
    if len(names) != len(set(names)):
        raise ValueError("Duplicate notebook names across projects")
    return sorted(paths)


def check_bundles(
    directory: Path, only: Iterable[str] | None = None
) -> tuple[int, int]:
    """Return notebook and saved-claim counts only if the whole corpus is valid.

    Args:
        directory: The corpus root.
        only: Notebook names whose results are checked; every notebook when None.
            The Lake inventory and pins are always checked in full.

    Raises:
        ValueError: the inventory or pins are invalid, or results are missing
            or invalid; every notebook's problem is named in one message.
    """
    root = directory.resolve()
    paths = notebook_paths(root)
    if only is not None:
        names = set(only)
        unknown = names - {path.stem for path in paths}
        if unknown:
            raise ValueError(f"Unknown notebooks: {', '.join(sorted(unknown))}")
        paths = [path for path in paths if path.stem in names]
    claims = 0
    missing: list[str] = []
    invalid: list[str] = []
    for path in paths:
        relative = results_path(path).relative_to(root).as_posix()
        try:
            _file(root, results_path(path).relative_to(root))
        except ValueError:
            missing.append(relative)
            continue
        try:
            claims += len(check_results(path)["claims"])
        except ResultsError as error:
            invalid.append(f"{relative}: {error}")
    problems = []
    if missing:
        problems.append(
            f"missing Glitnir results for {len(missing)} of {len(paths)} notebooks "
            f"({', '.join(missing)}); check each saved notebook with Glitnir and "
            "commit its <Notebook>.glitnir.json"
        )
    if invalid:
        problems.append("invalid Glitnir results: " + "; ".join(invalid))
    if problems:
        raise ValueError(". ".join(problems))
    return len(paths), claims


def main() -> None:
    """Check a corpus root supplied on the command line or this repository."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory", nargs="?", type=Path, default=Path(__file__).resolve().parents[1]
    )
    args = parser.parse_args()
    try:
        notebooks, claims = check_bundles(args.directory)
    except (ValueError, KeyError, OSError) as error:
        parser.exit(1, f"Bundle check failed: {error}\n")
    print(
        f"{notebooks} notebooks with Glitnir results for their saved source "
        f"({claims} saved claims, validated with {validator()}); "
        "all dependency revisions pinned"
    )


if __name__ == "__main__":
    main()
