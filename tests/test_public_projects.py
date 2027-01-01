"""Public notebook checks must be independent of the restricted collection."""

import tempfile
import unittest
from pathlib import Path

from conftest import add_public_corpus, add_research_corpus, make_corpus

from scripts.build_gallery import inventory
from scripts.check_bundles import check_bundles, notebook_paths
from scripts.select_recheck import recheck_matrix, select_notebooks


class PublicProjectTests(unittest.TestCase):
    """Keep complete inventory coverage while routing each project separately."""

    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.private = make_corpus(self.root)
        self.public = add_public_corpus(self.root)

    def test_unregistered_research_inputs_are_rejected(self) -> None:
        """Moving a project must not leave a gap in the public inventory checks."""
        for relative in ("research/PeriodicFlow/Other.lean", "research/biochemical-systems/Other.glitnir.json"):
            with self.subTest(relative=relative):
                extra = self.root / relative
                extra.parent.mkdir(parents=True, exist_ok=True)
                extra.write_text("")
                with self.assertRaisesRegex(ValueError, "outside a research project"):
                    notebook_paths(self.root)
                extra.unlink()

    def test_linked_project_parent_is_rejected(self) -> None:
        """A category symlink could otherwise admit sources from outside the checkout."""
        (self.root / "research").symlink_to(self.root / "examples", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "Linked public notebook project"):
            notebook_paths(self.root)

    def test_gallery_publishes_only_public_project(self) -> None:
        """Validate both projects while selecting only reproducible gallery pages."""
        self.assertEqual(set(notebook_paths(self.root)), {self.private, self.public})
        self.assertEqual(check_bundles(self.root), (2, 2))
        self.assertEqual(inventory(self.root), [self.public])
        with self.assertRaisesRegex(ValueError, "Only public notebooks"):
            inventory(self.root, only=[self.private.stem])

    def test_public_pins_recheck_only_the_public_project(self) -> None:
        """Changing public dependencies must not launch private builds."""
        for path in (
            "examples/linear-systems/lakefile.toml",
            "examples/linear-systems/lake-manifest.json",
            "examples/linear-systems/lean-toolchain",
        ):
            with self.subTest(path=path):
                self.assertEqual(select_notebooks([path], self.root), ["PublicExample"])

    def test_public_source_is_selected(self) -> None:
        """A changed migrated notebook still receives a genuine recheck."""
        changed = self.public.relative_to(self.root).as_posix()
        self.assertEqual(select_notebooks([changed], self.root), ["PublicExample"])

    def test_nested_inventory_is_strict(self) -> None:
        """An unconfigured public notebook must fail the combined inventory."""
        self.public.with_name("Forgotten.lean").write_text("theorem t : True := trivial\n")
        with self.assertRaisesRegex(ValueError, "inventory"):
            notebook_paths(self.root)

    def test_names_must_be_unique_across_projects(self) -> None:
        """Shared names would make selection and gallery routes ambiguous."""
        config = self.root / "examples/linear-systems/lakefile.toml"
        config.write_text(config.read_text().replace("PublicExample", "Example"))
        self.public.rename(self.public.with_name("Example.lean"))
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            notebook_paths(self.root)

    def test_public_project_requires_reviewed_sources(self) -> None:
        """Neither a direct nor a transitive pin can add a dependency from another owner."""
        config = self.root / "examples/linear-systems/lakefile.toml"
        manifest = self.root / "examples/linear-systems/lake-manifest.json"
        for path, replacement in (
            (config, config.read_text() + '\n[[require]]\nname = "other"\n'),
            (config, config.read_text() + '\n[[require]]\nname = "other"\nscope = "example"\n'),
            (
                config,
                config.read_text()
                + '\n[[require]]\nname = "other"\ngit = "https://github.com/example/private.git"\n',
            ),
            (
                manifest,
                manifest.read_text().replace("leanprover-community/mathlib4", "example/private"),
            ),
            (
                manifest,
                manifest.read_text().replace(
                    "https://github.com/leanprover-community/mathlib4",
                    "https://example.com/leanprover-community/mathlib4",
                ),
            ),
        ):
            with self.subTest(path=path, replacement=replacement):
                original = path.read_text()
                self.assertNotEqual(original, replacement)
                path.write_text(replacement)
                with self.assertRaisesRegex(ValueError, "reviewed public dependencies"):
                    notebook_paths(self.root)
                path.write_text(original)

    def test_private_pins_do_not_invalidate_public_notebooks(self) -> None:
        """The two projects have independent dependency environments."""
        self.assertEqual(select_notebooks(["lake-manifest.json"], self.root), ["Example"])

    def test_biochemical_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Forbid extra notebooks, stray saved results and changes to either Lake pin."""
        for directory, library, notebook in (
            ("research/biochemical-systems/saif-resources", "SAIF", "SAIFResources.lean"),
            ("research/biochemical-systems/saif-population", "Population", "PopulationNotebook.lean"),
            ("research/biochemical-systems/lipid-turnover", "LipidTiming", "LipidTurnoverNotebook.lean"),
            ("research/biochemical-systems/saif-binding", "SAIF", "SAIFBindingNotebook.lean"),
            ("research/biochemical-systems/missing-bit", "MissingBit", "MissingBitNotebook.lean"),
            ("research/biochemical-systems/one-bit", "OneBit", "OneBitNotebook.lean"),
            ("research/biochemical-systems/palmitate", "Bridge", "PalmitateNotebook.lean"),
        ):
            with self.subTest(directory=directory):
                project = add_research_corpus(self.root, directory)
                self._check_inventory_guards(project, library, notebook)

    def _check_inventory_guards(self, project: Path, library: str, notebook: str) -> None:
        """Mutate a disposable copy of a standalone project."""
        for name in ("Other.lean", f"{library}/OtherNotebook.lean", f"{library}/Model.glitnir.json"):
            with self.subTest(name=name):
                extra = project / name
                extra.write_text("")
                with self.assertRaisesRegex(ValueError, "inventory"):
                    notebook_paths(self.root)
                extra.unlink()
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            with self.subTest(name=name):
                pin = project / name
                original = pin.read_text()
                # Atlas is pinned by commit in the Lake configuration.
                if name == "lakefile.toml":
                    modified = original.replace('rev = "', 'rev = "other-', 1)
                else:
                    modified = original.replace("4.36.0", "4.35.0")
                self.assertNotEqual(modified, original)
                pin.write_text(modified)
                with self.assertRaisesRegex(ValueError, "research|Research"):
                    notebook_paths(self.root)
                pin.write_text(original)
        source = project / notebook
        original = source.read_text()
        source.write_text(original + "-- edited\n")
        with self.assertRaisesRegex(ValueError, "other source"):
            inventory(self.root, only=[source.stem])
        source.write_text(original)

    def test_stronger_link_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Publish only the checked notebook from this control project."""
        project = add_research_corpus(self.root, "research/control-theory/a-stronger-link")
        self._check_inventory_guards(project, "Transfer", "UnequalNotebook.lean")

    def test_switching_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Publish only the checked notebook from this control project."""
        project = add_research_corpus(self.root, "research/control-theory/when-to-switch")
        self._check_inventory_guards(project, "Switching", "SwitchNotebook.lean")

    def test_grid_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Publish only the checked notebook from this control project."""
        project = add_research_corpus(self.root, "research/control-theory/the-heavier-line")
        self._check_inventory_guards(project, "Upgrade", "GridNotebook.lean")

    def test_overshoot_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Publish only the checked notebook from this biochemical project."""
        project = add_research_corpus(self.root, "research/biochemical-systems/the-overshoot")
        self._check_inventory_guards(project, "Rebound", "OvershootNotebook.lean")

    def test_next_mode_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Publish only the checked notebook from this control project."""
        project = add_research_corpus(self.root, "research/control-theory/the-next-mode")
        self._check_inventory_guards(project, "SilentMove", "SilentMoveNotebook.lean")

    def test_same_freshwater_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Publish only the checked notebook from the salinity project."""
        project = add_research_corpus(self.root, "research/ocean-circulation/same-freshwater")
        self._check_inventory_guards(project, "SaltPulse", "SaltNotebook.lean")

    def test_first_exit_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Only the monitored crossing notebook and its reviewed dependencies may ship."""
        project = add_research_corpus(self.root, "research/stochastic-systems/stopping-the-cubic")
        self._check_inventory_guards(project, "Crossing", "FirstExitNotebook.lean")

    def test_full_orbit_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Publish only the full orbit notebook from the standalone orbital project."""
        project = add_research_corpus(self.root, "research/orbital-mechanics/full-orbit")
        self._check_inventory_guards(project, "FullOrbit", "FullOrbitNotebook.lean")

    def test_stellar_inventory_requires_reviewed_sources_and_pins(self) -> None:
        """Publish only the stellar notebook from the standalone orbital project."""
        project = add_research_corpus(self.root, "research/orbital-mechanics/stellar-wind")
        self._check_inventory_guards(project, "HalfOrbit", "StellarWindNotebook.lean")

    def test_binding_project_requires_its_own_checks(self) -> None:
        """A generic checks file cannot replace the binding regression suite."""
        project = add_research_corpus(self.root, "research/biochemical-systems/saif-binding")
        (project / "SAIFBindingChecks.lean").rename(project / "Checks.lean")
        with self.assertRaisesRegex(ValueError, "SAIFBindingChecks"):
            notebook_paths(self.root)

    def test_research_imports_trigger_rechecks(self) -> None:
        """A fully qualified import follows the source notebook on updates."""
        project = add_research_corpus(self.root)
        importer = project / "PeriodicFlow/OrderGapNotebook.lean"
        importer.write_text("import PeriodicFlow.ThreeWavesNotebook\n" + importer.read_text())
        self.assertEqual(
            select_notebooks(["research/navier-stokes/PeriodicFlow/ThreeWavesNotebook.lean"], self.root),
            ["OrderGapNotebook", "ThreeWavesNotebook"],
        )

    def test_research_inventory_refuses_unapproved_notebooks(self) -> None:
        """A new notebook or a saved result on a support module needs review."""
        project = add_research_corpus(self.root)
        for name in ("OtherNotebook.lean", "MultiMargin.glitnir.json"):
            with self.subTest(name=name):
                extra = project / "PeriodicFlow" / name
                extra.write_text("")
                with self.assertRaisesRegex(ValueError, "inventory"):
                    inventory(self.root, only=["PublicExample"])
                extra.unlink()

    def test_research_requires_reviewed_dependency_pins(self) -> None:
        """Reject local overrides, unreviewed transitive dependencies and mismatched pins."""
        project = add_research_corpus(self.root)
        for file, old, new in (
            ("lakefile.toml", 'scope = "leanprover-community"', 'path = "../local"'),
            ("lake-manifest.json", "leanprover/lean4-cli", "private/lean4-cli"),
            ("lake-manifest.json", "fc4f59e5", "abcdef12"),
            ("lean-toolchain", "4.36.0", "4.35.0"),
        ):
            with self.subTest(file=file, replacement=new):
                pin = project / file
                original = pin.read_text()
                self.assertIn(old, original)
                pin.write_text(original.replace(old, new))
                with self.assertRaisesRegex(ValueError, "research|Research"):
                    notebook_paths(self.root)
                pin.write_text(original)

    def test_research_source_must_match_saved_results(self) -> None:
        """Editing a notebook invalidates its saved results, even in a shared library."""
        project = add_research_corpus(self.root)
        source = project / "PeriodicFlow/ThreeWavesNotebook.lean"
        source.write_text(source.read_text() + "-- edited\n")
        with self.assertRaisesRegex(ValueError, "other source"):
            inventory(self.root, only=[source.stem])
        source.with_suffix(".glitnir.json").unlink()
        with self.assertRaisesRegex(ValueError, "missing Glitnir results"):
            inventory(self.root)

    def test_gallery_keeps_existing_topic_routes(self) -> None:
        """A moved source retains its public page URL."""
        from unittest.mock import patch
        from scripts.build_gallery import prepare_notebook

        cache = self.root / "cache"
        cache.mkdir()
        with patch("scripts.build_gallery._saved_notebook") as saved:
            with patch("scripts.build_gallery.saved_snapshot", return_value={"views": []}):
                with patch("scripts.build_gallery._figures", return_value=[]):
                    entry = prepare_notebook(self.public, self.root, cache)
        self.assertEqual(entry["html"], "basics/PublicExample.html")
        self.assertEqual(entry["path"], "examples/linear-systems/examples/basics/PublicExample.lean")

    def test_public_ci_selects_only_reproducible_notebooks(self) -> None:
        """Public runners never fetch private dependencies for legacy snapshots."""
        self.assertEqual(
            recheck_matrix("all", self.root, public_only=True),
            {"notebook": ["PublicExample"]},
        )
        self.assertEqual(recheck_matrix("Example", self.root, public_only=True), {"notebook": []})
