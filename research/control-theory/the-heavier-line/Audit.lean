import Lean
import Checks

/-! Inspect transitive theorem dependencies in every project module. -/
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `Upgrade name || #[`GridNotebook, `Checks].contains name then
      modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          for dep in ← collectAxioms info.name do
            unless #[`Classical.choice, `propext, `Quot.sound].contains dep do
              throwError "Unexpected dependency {dep} in {info.name}"
          count := count + 1
  if modules != 4 then throwError "Expected 4 modules, got {modules}"
  if count == 0 then throwError "No theorems found"
  IO.println s!"Audited {count} theorems across {modules} modules."

#print axioms Upgrade.Notebook.motion
#print axioms Upgrade.Notebook.equal_limit
#print axioms Upgrade.Notebook.any_change
#print axioms Upgrade.Notebook.heavier_limit
#print axioms Upgrade.Notebook.settles
#print axioms Upgrade.Notebook.never
#print axioms Upgrade.Notebook.paradox
