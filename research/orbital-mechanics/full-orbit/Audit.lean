import Lean
import Checks

/-! Inspect every theorem in the project, including private helpers. -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut count : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if #[`HalfOrbit, `LongWind, `OrbitLoss, `Wind, `FullOrbit,
        `FullOrbitNotebook, `Checks].any (fun root => Name.isPrefixOf root name) then
      modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          for dep in ← collectAxioms info.name do
            unless #[`Classical.choice, `propext, `Quot.sound].contains dep do
              throwError "Disallowed dependency {dep} in {info.name}"
          count := count + 1
  if modules != 145 then throwError "Expected 145 project modules, found {modules}"
  if count == 0 then throwError "Empty proof audit"
  IO.println s!"Audited {count} theorems across {modules} modules."

#print axioms FullOrbit.Notebook.solve
#print axioms FullOrbit.Notebook.intervals
#print axioms FullOrbit.Notebook.angle_bound
#print axioms FullOrbit.Notebook.comparison
#print axioms FullOrbit.Notebook.compress
#print axioms FullOrbit.Notebook.later
#print axioms FullOrbit.Notebook.competitors
#print axioms FullOrbit.Notebook.sharp
