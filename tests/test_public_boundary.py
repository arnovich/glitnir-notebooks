"""Keep restricted notebooks out of the public gallery repository."""

import json
import tomllib
import unittest
from pathlib import Path

from scripts.build_gallery import inventory
from scripts.select_recheck import recheck_matrix, select_notebooks


ROOT = Path(__file__).resolve().parents[1]


class PublicBoundaryTests(unittest.TestCase):
    """The public checkout contains only independently buildable examples."""

    def test_restricted_corpus_is_absent(self) -> None:
        """Private proofs and recorded results cannot reappear in public main."""
        for path in (
            "examples",
            "certificates",
            "releases",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
        ):
            with self.subTest(path=path):
                self.assertFalse((ROOT / path).exists(), path)

    def test_public_examples_are_the_only_notebooks(self) -> None:
        """The three approved sources remain available to the gallery."""
        names = {path.stem for path in ROOT.glob("public/examples/*/*.lean")}
        self.assertEqual(
            names,
            {"ScalarDecay", "LinearCircuitFibonacci", "LinearCircuitJordan"},
        )

    def test_lean436_examples_are_the_only_new_notebooks(self) -> None:
        """Only the approved notebooks and their dependency-free pins are public."""
        project = ROOT / "lean436"
        self.assertEqual(
            {path.relative_to(project).as_posix() for path in project.glob("examples/*/*.lean")},
            {"examples/basics/Parity.lean", "examples/basics/Starter.lean"},
        )
        self.assertEqual(
            (project / "lean-toolchain").read_text().strip(), "leanprover/lean4:v4.36.0"
        )
        self.assertFalse(tomllib.loads((project / "lakefile.toml").read_text()).get("require"))
        self.assertEqual(json.loads((project / "lake-manifest.json").read_text())["packages"], [])

    def test_lean436_notebooks_are_checked_gallery_inputs(self) -> None:
        """Both saved bundles are exportable without entering the legacy recheck."""
        self.assertEqual(
            [path.stem for path in inventory(ROOT, only=["Parity", "Starter"])],
            ["Parity", "Starter"],
        )
        self.assertEqual(select_notebooks(["lean436/lean-toolchain"], ROOT), ["Parity", "Starter"])
        self.assertNotIn("Parity", recheck_matrix("all", ROOT, public_only=True)["notebook"])
