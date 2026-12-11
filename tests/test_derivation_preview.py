"""Keep optional gallery derivations bound to the exact checked notebook."""

import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts.build_gallery import insertion_derivation_preview


class DerivationPreviewTests(unittest.TestCase):
    def test_record_for_different_source_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "InsertionSort.lean"
            source.write_text("changed source")
            with patch("glitnir.notebook.proof_observations.load_observation", return_value={"source_sha256": "stale"}):
                with self.assertRaisesRegex(ValueError, "match.*source"):
                    insertion_derivation_preview(source, "expected")

    def test_only_the_selected_theorem_and_display_fields_are_exported(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "InsertionSort.lean"
            source.write_text("checked source")
            node = {
                "id": 0, "parent": None, "kind": "Lean.Parser.Tactic.induction",
                "declaration": "InsertionSort.insert_sorted", "text": "induction xs",
                "range": {"start": {"line": 50}}, "before": ["⊢ P"], "after": ["⊢ Q", "⊢ R"],
                "environment": "local recording data",
            }
            record = {"source_sha256": "expected", "status": "ready", "nodes": [
                node, dict(node, id=1, declaration="InsertionSort.insert_perm"),
                dict(node, id=2, kind="ident"),
            ]}
            with patch("glitnir.notebook.proof_observations.load_observation", return_value=record):
                with patch("glitnir.notebook.proof_observations.validate_observation", return_value=record):
                    result = insertion_derivation_preview(source, "expected")
            self.assertEqual(result["claim"], "InsertionSort.insert_sorted")
            self.assertEqual(result["steps"], [{
                "id": 0, "parent": None, "line": 50, "text": "induction xs",
                "branch": False, "before": ["⊢ P"], "after": ["⊢ Q", "⊢ R"],
            }])
