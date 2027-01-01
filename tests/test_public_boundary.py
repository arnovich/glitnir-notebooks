"""Keep restricted notebooks out of the public gallery repository."""

import hashlib
import json
import tomllib
import unittest
from pathlib import Path

from scripts.build_gallery import inventory, notebook_hashes
from scripts.check_bundles import check_bundles
from scripts.select_recheck import imported_modules, recheck_matrix, select_notebooks


ROOT = Path(__file__).resolve().parents[1]
# Preserve the original project-relative release digests across directory moves.
BIOCHEMICAL = "research/biochemical-systems/"


class PublicBoundaryTests(unittest.TestCase):
    """The public checkout contains only independently buildable examples."""

    def test_restricted_corpus_is_absent(self) -> None:
        """Private proofs and recorded results cannot reappear in public main."""
        self.assertEqual(
            {p.name for p in (ROOT / "examples").iterdir() if not p.name.startswith(".")},
            {"basics", "linear-systems"},
        )
        for path in (
            "lean436/lakefile.toml", "public/lakefile.toml", "biochemical/lakefile.toml",
            "one-bit/lakefile.toml", "missing-bit/lakefile.toml", "palmitate/lakefile.toml",
            "certificates",
            "releases",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
        ):
            with self.subTest(path=path):
                self.assertFalse((ROOT / path).exists(), path)

    def test_public_example_sources_are_restricted(self) -> None:
        """Reject a private source or record dropped alongside the public projects."""
        for folder, subdirs, files in (ROOT / "examples").walk():
            if ".lake" in subdirs:
                subdirs.remove(".lake")
            for name in files:
                if name.endswith((".lean", ".glitnir.json")):
                    path = (folder / name).relative_to(ROOT)
                    self.assertEqual(len(path.parts), 5, path)
                    self.assertEqual(path.parts[2], "examples", path)

    def test_public_examples_are_the_only_notebooks(self) -> None:
        """The three approved sources remain available to the gallery."""
        names = {path.stem for path in ROOT.glob("examples/linear-systems/examples/*/*.lean")}
        self.assertEqual(
            names,
            {"ScalarDecay", "LinearCircuitFibonacci", "LinearCircuitJordan"},
        )

    def test_atlas_project_builds_without_the_glitnir_extension(self) -> None:
        """Keep the saved checks and presentation separate from Lean imports."""
        project = ROOT / "examples/linear-systems"
        self.assertEqual((project / "lean-toolchain").read_text().strip(), "leanprover/lean4:v4.36.0")
        config = tomllib.loads((project / "lakefile.toml").read_text())
        self.assertEqual({package["name"] for package in config["require"]}, {"atlas"})
        atlas = config["require"][0]
        self.assertEqual(atlas["git"].removesuffix(".git"), "https://github.com/facebookresearch/atlas-lean")
        packages = json.loads((project / "lake-manifest.json").read_text())["packages"]
        locked = next(p for p in packages if p["name"] == "atlas")
        self.assertEqual(locked["url"].removesuffix(".git"), atlas["git"].removesuffix(".git"))
        self.assertEqual(locked["rev"], atlas["rev"])
        hashes = notebook_hashes(ROOT)
        for pin in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            self.assertIn(f"examples/linear-systems/{pin}", hashes)
        for path in project.glob("examples/*/*.lean"):
            imports = imported_modules(path.read_text())
            self.assertTrue(imports)
            self.assertLessEqual({m.split(".")[0] for m in imports}, {"Mathlib", "MathlibExt"})

    def test_only_the_deliberately_false_scalar_claim_is_admitted(self) -> None:
        """Keep the one educational exception separate from all checked proofs."""
        expected = {"ScalarDecay": 4, "LinearCircuitFibonacci": 5, "LinearCircuitJordan": 10}
        claims = []
        for name, count in expected.items():
            (source,) = (ROOT / "examples/linear-systems/examples").glob(f"*/{name}.glitnir.json")
            saved = json.loads(source.read_text())["claims"]
            self.assertEqual(len(saved), count)
            self.assertEqual(len({claim["name"] for claim in saved}), count)
            self.assertTrue(all(c["name"].startswith(f"Notebook.{name}.") for c in saved))
            claims.extend(saved)
        self.assertEqual(
            [(c["name"], c["status"]) for c in claims if c["status"] != "checked"],
            [("Notebook.ScalarDecay.energy_above_floor", "admitted")],
        )
        for claim in claims:
            if claim["status"] == "checked":
                self.assertLessEqual(
                    {a["name"] for a in claim["axioms"]},
                    {"propext", "Classical.choice", "Quot.sound"},
                )

    def test_lean436_examples_are_dependency_free(self) -> None:
        """Only the approved notebooks and their dependency-free pins are public."""
        project = ROOT / "examples/basics"
        self.assertEqual(
            {path.relative_to(project).as_posix() for path in project.glob("examples/*/*.lean")},
            {
                "examples/basics/InsertionSort.lean",
                "examples/basics/Parity.lean",
                "examples/basics/Starter.lean",
            },
        )
        self.assertEqual(
            (project / "lean-toolchain").read_text().strip(), "leanprover/lean4:v4.36.0"
        )
        self.assertFalse(tomllib.loads((project / "lakefile.toml").read_text()).get("require"))
        self.assertEqual(json.loads((project / "lake-manifest.json").read_text())["packages"], [])

    def test_lean436_notebooks_are_checked_gallery_inputs(self) -> None:
        """The saved bundles are exportable without entering the legacy recheck."""
        names = ["InsertionSort", "Parity", "Starter"]
        self.assertEqual([path.stem for path in inventory(ROOT, only=names)], names)
        self.assertEqual(select_notebooks(["examples/basics/lean-toolchain"], ROOT), names)
        self.assertTrue(set(names).isdisjoint(recheck_matrix("all", ROOT, public_only=True)["notebook"]))

    def _checked_project(
        self, source: Path, *libraries: str, helpers: tuple[str, ...] = ()
    ) -> set[str]:
        """Check a standalone project and return its distinct saved claim names."""
        project = source.parent
        self.assertEqual(inventory(ROOT, only=[source.stem]), [source])
        results = source.with_suffix(".glitnir.json")
        record = json.loads(results.read_text())
        self.assertIsNone(record.get("withheld"))
        claims = record["claims"]
        self.assertTrue(claims)
        names = {claim["name"] for claim in claims}
        self.assertEqual(len(names), len(claims))
        self.assertEqual(check_bundles(ROOT, only=[source.stem]), (1, len(claims)))
        for claim in claims:
            self.assertEqual(claim["status"], "checked")
            self.assertLessEqual(
                {a["name"] for a in claim["axioms"]},
                {"propext", "Classical.choice", "Quot.sound"},
            )
        hashes = notebook_hashes(ROOT)
        self.assertIn(results.relative_to(ROOT).as_posix(), hashes)
        modules = {path for lib in libraries for path in (project / lib).glob("*.lean")}
        self.assertTrue(modules)
        sources = modules | set(project.glob("*.lean"))
        allowed = {*libraries, *helpers, source.stem, "Checks", "Mathlib", "Lean"}
        imports = set()
        for path in sources:
            for module in imported_modules(path.read_text()):
                self.assertIn(module.split(".")[0], allowed)
                if module.startswith(tuple(lib + "." for lib in libraries)):
                    imports.add(project / (module.replace(".", "/") + ".lean"))
        self.assertEqual(modules, imports)
        pins = {project / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")}
        for path in sources | pins:
            relative = path.relative_to(ROOT).as_posix()
            self.assertIn(relative, hashes)
            self.assertEqual(select_notebooks([relative], ROOT), [source.stem])
        return names

    def test_stronger_link_project_is_self_contained(self) -> None:
        """Check the dependencies and all 5 saved control results."""
        project = ROOT / "research/control-theory/a-stronger-link"
        source = project / "UnequalNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(
            source, "Transfer", "Pair", "Rigidity", "Tilt", "Strip", "Fast", "Coupling", "Contrast", "Band",
        )
        expected = {
            "drop", "matching", "window", "interval", "limit_value",
        }
        self.assertEqual(names, {"Chain.UnequalNotebook." + n for n in expected})

    def test_switching_project_is_self_contained(self) -> None:
        """Check the dependencies and all 7 saved switching results."""
        project = ROOT / "research/control-theory/when-to-switch"
        source = project / "SwitchNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(source, "Switching")
        expected = {
            "each_mode_settles", "run", "one_stay", "weak_push",
            "minimum_stay", "push_three", "decay",
        }
        self.assertEqual(names, {"Switching.Notebook." + n for n in expected})

    def test_grid_project_is_self_contained(self) -> None:
        """Check the dependencies and all 7 saved grid results."""
        project = ROOT / "research/control-theory/the-heavier-line"
        source = project / "GridNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(source, "Upgrade", helpers=("MathlibExt",))
        expected = {
            "motion", "equal_limit", "any_change", "heavier_limit",
            "settles", "never", "paradox",
        }
        self.assertEqual(names, {"Upgrade.Notebook." + n for n in expected})

    def test_overshoot_project_is_self_contained(self) -> None:
        """Check the dependencies and all 6 saved overshoot results."""
        project = ROOT / "research/biochemical-systems/the-overshoot"
        source = project / "OvershootNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(source, "Rebound", helpers=("MathlibExt",))
        expected = {
            "motion", "overshoots", "any_demand", "limited", "catches_up", "constant_supply",
        }
        self.assertEqual(names, {"Rebound.Notebook." + n for n in expected})

    def test_next_mode_project_is_self_contained(self) -> None:
        """Check the dependencies and all 14 saved control results."""
        project = ROOT / "research/control-theory/the-next-mode"
        source = project / "SilentMoveNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(
            source, "SilentMove",
            helpers=("TestCurve", "TestDynamics", "TestSharp"),
        )
        expected = {
            "motion", "deadline", "schedule", "loss", "forced_shape",
            "maximal_next", "measurement", "tradeoff", "third_mass", "one_percent",
            "bracket", "five_percent", "tradeoff_exact", "full_range",
        }
        self.assertEqual(names, {"SilentMove.Notebook." + n for n in expected})

    def test_same_freshwater_project_is_self_contained(self) -> None:
        """Check the dependencies and all 9 saved salinity results."""
        project = ROOT / "research/ocean-circulation/same-freshwater"
        source = project / "SaltNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(
            source, "SaltPulse",
            helpers=("SaltChecks",),
        )
        expected = {
            "equal_histograms", "symmetry", "equal_exposures",
            "opposite_limits", "unique_run", "sharp_thresholds",
            "nonempty_gap", "different_orders", "long_exposure",
        }
        self.assertEqual(names, {"SaltPulse.Notebook." + n for n in expected})

    def test_first_exit_project_is_self_contained(self) -> None:
        """The scalar updates and all-time event use only the public Atlas project."""
        project = ROOT / "research/stochastic-systems/stopping-the-cubic"
        source = project / "FirstExitNotebook.lean"
        names = self._checked_project(source, "Crossing", helpers=("MathlibExt",))
        expected = {
            "tick", "crossing_trace", "prefix_safety", "local_moment",
            "stopped_error", "solution", "continuous_safety", "balance",
            "exact_probability", "chance_of_four", "realized_safety",
        }
        self.assertEqual(names, {"FirstExit.Notebook." + n for n in expected})
        config = tomllib.loads((project / "lakefile.toml").read_text())
        self.assertEqual([p["name"] for p in config["require"]], ["atlas"])
        packages = json.loads((project / "lake-manifest.json").read_text())["packages"]
        atlas = next(p for p in packages if p["name"] == "atlas")
        self.assertEqual(atlas["url"], "https://github.com/facebookresearch/atlas-lean.git")
        self.assertEqual(atlas["rev"], config["require"][0]["rev"])

    def test_full_orbit_project_is_self_contained(self) -> None:
        """The threshold and obstruction have eight saved proofs."""
        project = ROOT / "research/orbital-mechanics/full-orbit"
        source = project / "FullOrbitNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(
            source, "OrbitLoss", "Wind", "LongWind", "HalfOrbit", "FullOrbit",
        )
        expected = {
            "solve", "intervals", "angle_bound", "comparison",
            "compress", "later", "competitors", "sharp",
        }
        self.assertEqual(names, {"FullOrbit.Notebook." + n for n in expected})

    def test_stellar_project_is_self_contained(self) -> None:
        """The half-period and escape comparisons have eight saved proofs."""
        project = ROOT / "research/orbital-mechanics/stellar-wind"
        source = project / "StellarWindNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(
            source, "OrbitLoss", "Wind", "LongWind", "HalfOrbit", "Reversal",
            helpers=("HalfChecks", "ReversalChecks"),
        )
        expected = {
            "solve", "compress", "legs", "schedule", "admissible",
            "short_first", "long_first", "reversal",
        }
        self.assertEqual(names, {"StellarWind.Notebook." + n for n in expected})

    def test_first_exit_release_matches_the_saved_check(self) -> None:
        """Bind the scalar updates, comparison, and full project pins to the checked reader."""
        inputs = "".join(
            f"{path.removeprefix('research/stochastic-systems/')} {digest}\n"
            for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/stochastic-systems/stopping-the-cubic/")
        )
        self.assertEqual(len(inputs.splitlines()), 38)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "261900829d842b034b28baa02ffde9d709b4df45ec4981e0364f7a967a60ebf6",
        )

    def test_full_orbit_release_matches_the_saved_check(self) -> None:
        """Bind the orbital proof libraries, top-level sources and pins to the saved checks."""
        inputs = "".join(
            f"{path.removeprefix('research/orbital-mechanics/')} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/orbital-mechanics/full-orbit/")
        )
        self.assertEqual(len(inputs.splitlines()), 150)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "8c991e0583be0877d1aba19e63a5889d6df9baa3bebf6bd33cb4b5b531efc931",
        )

    def test_stronger_link_release_matches_the_saved_check(self) -> None:
        """Bind the control proof libraries, top-level sources and pins to the saved checks."""
        inputs = "".join(
            f"{path.removeprefix('research/control-theory/')} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/control-theory/a-stronger-link/")
        )
        self.assertEqual(len(inputs.splitlines()), 99)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "19d0dbf8bba0397770b9f2f16056990c6efbcc0e521d4e87f9139d984bcabdfa",
        )

    def test_next_mode_release_matches_the_saved_check(self) -> None:
        """Bind the control proof libraries, top-level sources and pins to the saved checks."""
        inputs = "".join(
            f"{path.removeprefix('research/control-theory/')} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/control-theory/the-next-mode/")
        )
        self.assertEqual(len(inputs.splitlines()), 30)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "78b51d4c33dfaa5e80f8a4134927aef6c060744f1ab007c99e183b26efbcf3cb",
        )

    def test_switching_release_matches_the_saved_check(self) -> None:
        """Bind the switching proof library, top-level sources and pins to the saved checks."""
        inputs = "".join(
            f"{path.removeprefix('research/control-theory/')} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/control-theory/when-to-switch/")
        )
        self.assertEqual(len(inputs.splitlines()), 9)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "f9c593ec99e467d644d5b1fd6db92db050ef0caa53054d0e02c9a4425a98ba14",
        )

    def test_grid_release_matches_the_saved_check(self) -> None:
        """Bind the grid proof library, top-level sources and pins to the saved checks."""
        inputs = "".join(
            f"{path.removeprefix('research/control-theory/')} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/control-theory/the-heavier-line/")
        )
        self.assertEqual(len(inputs.splitlines()), 9)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "e4379b333f2d1b73ef77d397cb2614f2dc3355ca062e3d7260383e7a3396f06c",
        )

    def test_overshoot_release_matches_the_saved_check(self) -> None:
        """Bind the overshoot proof library, top-level sources and pins to the saved checks."""
        inputs = "".join(
            f"{path.removeprefix('research/biochemical-systems/')} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/biochemical-systems/the-overshoot/")
        )
        self.assertEqual(len(inputs.splitlines()), 13)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "6d6acaf6a793672635ab4a41238afca9a2ce5978fe7acae6e86374a7418a227c",
        )

    def test_same_freshwater_release_matches_the_saved_check(self) -> None:
        """Bind the salinity proof libraries, top-level sources and pins to the saved checks."""
        inputs = "".join(
            f"{path.removeprefix('research/ocean-circulation/')} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/ocean-circulation/same-freshwater/")
        )
        self.assertEqual(len(inputs.splitlines()), 22)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "86658f76c9e1aed90b46abc0a23a47c72fb1f8432dbcd2250418b41b16bec436",
        )

    def test_stellar_release_matches_the_saved_check(self) -> None:
        """Bind the orbital proof libraries, top-level sources and pins to the saved checks."""
        inputs = "".join(
            f"{path.removeprefix('research/orbital-mechanics/')} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/orbital-mechanics/stellar-wind/")
        )
        self.assertEqual(len(inputs.splitlines()), 80)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "65dec603edb7a37289db707f8c8c4e585f0707ded7e02fef728051475ff4ef5e",
        )

    def test_biochemical_project_is_self_contained(self) -> None:
        """The sAIF project keeps all six checked claims and its own dependencies."""
        names = self._checked_project(ROOT / "research/biochemical-systems/saif-resources/SAIFResources.lean", "SAIF")
        expected = {
            "output_balance", "combined_balance", "reduced_supply",
            "synthesis_balance", "loaded_rate", "any_switch",
        }
        self.assertEqual(names, {"SAIF.Notebook." + n for n in expected})

    def test_binding_project_is_self_contained(self) -> None:
        """Both SAIF libraries must recheck only their own notebook."""
        project = ROOT / "research/biochemical-systems/saif-binding"
        source = project / "SAIFBindingNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(source, "SAIF", helpers=("SAIFBindingChecks",))
        expected = {
            "binding", "capacity_limit", "unique_limit", "after_startup", "moving_edge",
            "all_load_times", "worked_example", "switch_pair", "near_onset", "above_switch",
            "five_percent_load", "opposed_at_two", "fixed_recovery", "stationary_reading",
            "stationary_capacity",
        }
        self.assertEqual(names, {"SAIF.Notebook." + n for n in expected})

    def test_population_project_is_self_contained(self) -> None:
        """Check the Population notebook against just its own proof libraries and tests."""
        project = ROOT / "research/biochemical-systems/saif-population"
        source = project / "PopulationNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(
            source, "Population", "Readout", "Sampling", "SAIF", helpers=("PopulationChecks",)
        )
        expected = {
            "offset_moments", "switched_model", "decision_window", "classify",
            "attainable_offset", "one_or_seven", "reporter_extremes", "noisy_scores",
            "direct_free", "reference_test", "population_limit", "stopping_rule",
            "moment_threshold",
        }
        self.assertEqual(names, {"Population." + n for n in expected})

    def test_lipid_project_is_self_contained(self) -> None:
        """Check the LipidTurnover notebook against just its own proof libraries and tests."""
        project = ROOT / "research/biochemical-systems/lipid-turnover"
        source = project / "LipidTurnoverNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(
            source, "LipidTiming", "LipidPanel", helpers=("LipidTurnoverChecks",)
        )
        expected = {
            "endpoint", "half_retained", "signal_window", "same_series",
            "separate_retention", "twofold", "joint_limit", "measured_cutoff", "decision",
            "one_percent", "sensitivity", "six_exclusions", "six_histories", "coverage",
        }
        self.assertEqual(names, {"LipidTurnover." + n for n in expected})

    def test_missing_bit_project_is_self_contained(self) -> None:
        """The second biochemical page has a separate checked project and inputs."""
        names = self._checked_project(ROOT / "research/biochemical-systems/missing-bit/MissingBitNotebook.lean", "MissingBit")
        expected = {"cancellation", "gap_budget", "back_to_metabolite", "one_missing_bit"}
        self.assertEqual(names, {"MissingBit.Notebook." + n for n in expected})

    def test_one_bit_project_is_self_contained(self) -> None:
        """Only the new notebook gets a page, with all eight proof checks."""
        project = ROOT / "research/biochemical-systems/one-bit"
        source = project / "OneBitNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(
            source, "OneBit", "OneBitLimits", "MissingBit",
            helpers=("MissingBitNotebook", "OneBitChecks", "TestLimits"),
        )
        expected = {
            "one_reading", "late_reading", "larger_error", "earlier_deadline",
            "calibrated_choices", "one_bit_iff", "tracking_from_four", "tracking_from_three",
        }
        self.assertEqual(names, {"OneBit.Notebook." + n for n in expected})

    def test_palmitate_project_is_self_contained(self) -> None:
        """Only the annotated comparison is shown, with every library included."""
        project = ROOT / "research/biochemical-systems/palmitate"
        source = project / "PalmitateNotebook.lean"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], [source])
        names = self._checked_project(source, "Bridge", "Budget", "Turnover")
        expected = {
            "solutions", "stock_balance", "fixed_output", "finite_gap", "no_additions",
            "net_binding", "shared_precursors", "required_use", "ninety_percent", "parity",
            "by_second_575", "quiet_prefix", "terminal_only",
        }
        self.assertEqual(names, {"Palmitate.Notebook." + n for n in expected})

    def test_missing_bit_release_matches_the_saved_check(self) -> None:
        """Bind every Lean helper and Lake pin to the reviewed saved results."""
        inputs = "".join(
            f"{path.removeprefix(BIOCHEMICAL)} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/biochemical-systems/missing-bit/")
        )
        self.assertEqual(len(inputs.splitlines()), 19)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "306c6480117290a6d7a310b98ee57128116855411b1abd102a7b2f0e08594ca1",
        )

    def test_one_bit_release_matches_the_saved_check(self) -> None:
        """Bind all three proof libraries, top-level sources and pins to the eight checks."""
        inputs = "".join(
            f"{path.removeprefix(BIOCHEMICAL)} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/biochemical-systems/one-bit/")
        )
        self.assertEqual(len(inputs.splitlines()), 54)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "055b8a8cfbbbc828b582311daff19bdb35c8b3d821f7f2ff4cd5d239466f5ca1",
        )

    def test_population_release_matches_the_saved_check(self) -> None:
        """Bind the model, proof modules, top-level sources and pins to the thirteen checks."""
        inputs = "".join(
            f"{path} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/biochemical-systems/saif-population/")
        )
        self.assertEqual(len(inputs.splitlines()), 63)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "2d1d7165d9adc61d862874792f872813a2ea20f1e4d8dfb1e7fa9ac8942e7377",
        )

    def test_lipid_release_matches_the_saved_check(self) -> None:
        """Bind the model, proof modules, top-level sources and pins to the fourteen checks."""
        inputs = "".join(
            f"{path} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/biochemical-systems/lipid-turnover/")
        )
        self.assertEqual(len(inputs.splitlines()), 77)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "1f4dbe2969e2136c971b17aa29517340a39576382169969f5462e961ddf6b62e",
        )

    def test_binding_release_matches_the_saved_check(self) -> None:
        """Bind the model, proof modules, top-level sources and pins to the fifteen checks."""
        inputs = "".join(
            f"{path} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/biochemical-systems/saif-binding/")
        )
        self.assertEqual(len(inputs.splitlines()), 81)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "5a961d5e5508148e5b61f708e368ff4ee055fd84bd3ba029b9c618147548a23f",
        )

    def test_palmitate_release_matches_the_saved_check(self) -> None:
        """Bind all three proof libraries, top-level sources and pins to the thirteen checks."""
        inputs = "".join(
            f"{path.removeprefix(BIOCHEMICAL)} {digest}\n" for path, digest in sorted(notebook_hashes(ROOT).items())
            if path.startswith("research/biochemical-systems/palmitate/")
        )
        self.assertEqual(len(inputs.splitlines()), 93)
        # Refresh only after rebuilding, auditing and rechecking the complete project.
        self.assertEqual(
            hashlib.sha256(inputs.encode()).hexdigest(),
            "41f3a5d7b1f23f3dd26aa7b9aa83422e79c59b1074f8273f87ac984f156ca062",
        )

    def test_research_notebooks_share_one_library(self) -> None:
        """Only approved modules get pages, while all proofs are gallery inputs."""
        names = [
            "CrowdedTransfersNotebook",
            "OctaveStaircaseNotebook",
            "OrderGapNotebook",
            "ThreeWavesNotebook",
            "TransferRatioNotebook",
        ]
        paths = [ROOT / f"research/navier-stokes/PeriodicFlow/{name}.lean" for name in names]
        project = ROOT / "research/navier-stokes"
        self.assertEqual([p for p in inventory(ROOT) if p.is_relative_to(project)], paths)
        self.assertEqual(check_bundles(ROOT, only=names), (5, 31))
        hashes = notebook_hashes(ROOT)
        for pin in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            self.assertIn(f"research/navier-stokes/{pin}", hashes)
        modules = set(project.glob("PeriodicFlow/*.lean"))
        imports = set()
        for path in modules | set(project.glob("*.lean")):
            self.assertIn(path.relative_to(ROOT).as_posix(), hashes)
            for module in imported_modules(path.read_text()):
                self.assertIn(module.split(".")[0], {"PeriodicFlow", "Mathlib", "Lean"})
                if module.startswith("PeriodicFlow."):
                    imports.add(project / (module.replace(".", "/") + ".lean"))
        self.assertEqual(modules, imports)
        for name in names:
            self.assertIn(f"research/navier-stokes/PeriodicFlow/{name}.glitnir.json", hashes)
        self.assertFalse(any(path.startswith("research/navier-stokes/.lake/") for path in hashes))

    def test_research_rechecks_are_separate_from_atlas_notebooks(self) -> None:
        """Shared Lean modules and pins invalidate only the research notebooks."""
        names = sorted(p.stem for p in ROOT.glob("research/navier-stokes/PeriodicFlow/*Notebook.lean"))
        for path in (
            "research/navier-stokes/lakefile.toml",
            "research/navier-stokes/lake-manifest.json",
            "research/navier-stokes/lean-toolchain",
            "research/navier-stokes/PeriodicFlow.lean",
            "research/navier-stokes/Checks.lean",
            "research/navier-stokes/PeriodicFlow/AxisSynthesis.lean",
        ):
            with self.subTest(path=path):
                self.assertEqual(select_notebooks([path], ROOT), names)
        source = "research/navier-stokes/PeriodicFlow/ThreeWavesNotebook"
        self.assertEqual(select_notebooks([source + ".lean"], ROOT), ["ThreeWavesNotebook"])
        self.assertEqual(select_notebooks([source + ".glitnir.json"], ROOT), [])
        self.assertTrue(set(names).issubset(recheck_matrix("all", ROOT)["notebook"]))
        self.assertEqual(
            recheck_matrix("all", ROOT, public_only=True)["notebook"],
            ["LinearCircuitFibonacci", "LinearCircuitJordan", "ScalarDecay"],
        )
