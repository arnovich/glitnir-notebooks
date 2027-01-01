import Lean
import Checks

/-! Inspect transitive theorem dependencies in every project module. -/
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `Rebound name || #[`OvershootNotebook, `Checks].contains name then
      modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          for dep in ← collectAxioms info.name do
            unless #[`Classical.choice, `propext, `Quot.sound].contains dep do
              throwError "Unexpected dependency {dep} in {info.name}"
          count := count + 1
  if modules != 8 then throwError "Expected 8 modules, got {modules}"
  if count == 0 then throwError "No theorems found"
  IO.println s!"Audited {count} theorems across {modules} modules."

#print axioms Rebound.Notebook.motion
#print axioms Rebound.Notebook.overshoots
#print axioms Rebound.Notebook.any_demand
#print axioms Rebound.Notebook.limited
#print axioms Rebound.Notebook.catches_up
#print axioms Rebound.Notebook.constant_supply
