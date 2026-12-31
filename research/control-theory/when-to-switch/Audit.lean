import Lean
import Checks

/-! Inspect transitive theorem dependencies in every project module. -/
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `Switching name || #[`SwitchNotebook, `Checks].contains name then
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

#print axioms Switching.Notebook.each_mode_settles
#print axioms Switching.Notebook.run
#print axioms Switching.Notebook.one_stay
#print axioms Switching.Notebook.weak_push
#print axioms Switching.Notebook.minimum_stay
#print axioms Switching.Notebook.push_three
#print axioms Switching.Notebook.decay
