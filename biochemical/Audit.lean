import Checks
import Lean

/-! # Audit every theorem in the project, including private helpers -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut checked := 0
  let mut modules := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == `Checks || name == `SAIFResources || Name.isPrefixOf `SAIF name then
      modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          let axioms ← collectAxioms info.name
          for axiomName in axioms do
            unless #[`Classical.choice, `propext, `Quot.sound].contains axiomName do
              throwError "Disallowed dependency {axiomName} in {info.name}"
          checked := checked + 1
  if checked == 0 then throwError "No theorems to audit"
  IO.println s!"Audited {checked} theorems in {modules} modules."

#print axioms SAIF.resources_at
#print axioms SAIF.peak
#print axioms SAIF.Notebook.any_switch
