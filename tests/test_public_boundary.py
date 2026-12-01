"""Keep restricted notebooks out of the public gallery repository."""

import unittest
from pathlib import Path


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
