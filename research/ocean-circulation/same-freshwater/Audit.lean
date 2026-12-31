import Lean
import SaltChecks

/-! Audit theorem dependencies across the entire project. -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == `SaltChecks || name == `SaltNotebook || Name.isPrefixOf `SaltPulse name then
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
  if modules != 17 then throwError "Expected 17 modules, found {modules}"
  if checked == 0 then throwError "No theorems to audit"
  IO.println s!"Audited {checked} theorems in {modules} modules."

#print axioms SaltPulse.Notebook.equal_histograms
#print axioms SaltPulse.Notebook.symmetry
#print axioms SaltPulse.Notebook.equal_exposures
#print axioms SaltPulse.Notebook.opposite_limits
#print axioms SaltPulse.Notebook.unique_run
#print axioms SaltPulse.Notebook.sharp_thresholds
#print axioms SaltPulse.Notebook.nonempty_gap
#print axioms SaltPulse.Notebook.different_orders
#print axioms SaltPulse.Notebook.long_exposure
