import Lean
import Checks

/-! Inspect transitive theorem dependencies in every project module. -/
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `SilentMove name || #[`SilentMoveNotebook, `Checks,
        `TestDynamics, `TestSharp, `TestCurve].contains name then
      modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          for dep in ← collectAxioms info.name do
            unless #[`Classical.choice, `propext, `Quot.sound].contains dep do
              throwError "Unexpected dependency {dep} in {info.name}"
          count := count + 1
  if modules != 25 then throwError "Expected 25 modules, got {modules}"
  if count == 0 then throwError "No theorems found"
  IO.println s!"Audited {count} theorems across {modules} modules."

#print axioms SilentMove.Notebook.deadline
#print axioms SilentMove.Notebook.schedule
#print axioms SilentMove.Notebook.loss
#print axioms SilentMove.Notebook.forced_shape
#print axioms SilentMove.Notebook.maximal_next
#print axioms SilentMove.Notebook.third_mass
#print axioms SilentMove.Notebook.one_percent
#print axioms SilentMove.Notebook.bracket
#print axioms SilentMove.Notebook.five_percent
#print axioms SilentMove.Notebook.tradeoff_exact
#print axioms SilentMove.Notebook.full_range
