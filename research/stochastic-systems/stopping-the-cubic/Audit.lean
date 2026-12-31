import Lean
import Checks

/-! Inspect every theorem in the project, including private helpers. -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut count : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if #[`Crossing, `FirstExitNotebook, `Checks].any (fun root => Name.isPrefixOf root name) then
      modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          for dep in ← collectAxioms info.name do
            unless #[`Classical.choice, `propext, `Quot.sound].contains dep do
              throwError "Disallowed dependency {dep} in {info.name}"
          count := count + 1
  if modules != 33 then throwError "Expected 33 project modules, found {modules}"
  if count == 0 then throwError "Empty proof audit"
  IO.println s!"Audited {count} theorems across {modules} modules."

#print axioms FirstExit.Notebook.tick
#print axioms FirstExit.Notebook.crossing_trace
#print axioms FirstExit.Notebook.prefix_safety
#print axioms FirstExit.Notebook.local_moment
#print axioms FirstExit.Notebook.stopped_error
#print axioms FirstExit.Notebook.solution
#print axioms FirstExit.Notebook.continuous_safety
#print axioms FirstExit.Notebook.balance
#print axioms FirstExit.Notebook.exact_probability
#print axioms FirstExit.Notebook.chance_of_four
#print axioms FirstExit.Notebook.realized_safety
