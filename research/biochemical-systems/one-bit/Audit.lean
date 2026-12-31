import Lean
import OneBitChecks
import TestLimits

/-! # Audit every theorem in the project, including private helpers -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == `Checks || name == `MissingBitNotebook || Name.isPrefixOf `MissingBit name ||
        name == `OneBitChecks || name == `OneBitNotebook || name == `TestLimits ||
        Name.isPrefixOf `OneBit name || Name.isPrefixOf `OneBitLimits name then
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
  if modules != 49 then throwError "Expected 49 project modules, found {modules}"
  if checked == 0 then throwError "No theorems to audit"
  IO.println s!"Audited {checked} theorems in {modules} modules."

#print axioms MissingBit.well_posed
#print axioms MissingBit.physical_of_solution
#print axioms MissingBit.incompatible
#print axioms MissingBit.feedback_and_replay
#print axioms MissingBit.Notebook.one_missing_bit
#print axioms OneBit.Notebook.one_reading
#print axioms OneBit.Settings.guarantee
#print axioms OneBit.Notebook.late_reading
#print axioms OneBit.Notebook.larger_error
#print axioms OneBit.Notebook.earlier_deadline
#print axioms OneBit.Notebook.calibrated_choices
#print axioms OneBitLimits.Trial.threshold_iff
#print axioms OneBitLimits.limits
#print axioms OneBitLimits.limits_early
#print axioms OneBitLimits.radius
#print axioms OneBitLimits.radius_early
#print axioms OneBit.Success.feasible
#print axioms OneBit.strict_cutoff_iff
#print axioms OneBit.margin_four
#print axioms OneBit.margin_three
#print axioms OneBit.Notebook.one_bit_iff
#print axioms OneBit.Notebook.tracking_from_four
#print axioms OneBit.Notebook.tracking_from_three
