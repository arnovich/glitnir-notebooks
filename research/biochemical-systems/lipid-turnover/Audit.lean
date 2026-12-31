import Lean
import LipidTurnoverChecks

/-! # Check every imported project declaration, including private helpers -/

#print axioms LipidTurnover.endpoint
#print axioms LipidTurnover.half_retained
#print axioms LipidTurnover.signal_window
#print axioms LipidTurnover.same_series
#print axioms LipidTurnover.separate_retention
#print axioms LipidTurnover.twofold
#print axioms LipidTurnover.joint_limit
#print axioms LipidTurnover.measured_cutoff
#print axioms LipidTurnover.decision
#print axioms LipidTurnover.one_percent
#print axioms LipidTurnover.sensitivity
#print axioms LipidTurnover.six_exclusions
#print axioms LipidTurnover.six_histories
#print axioms LipidTurnover.coverage

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut helpers : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == `LipidTurnoverChecks || name == `LipidTurnoverNotebook ||
       Name.isPrefixOf `LipidPanel name || Name.isPrefixOf `LipidTiming name then
      modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          theorems := theorems + 1
        if info.name.toString.startsWith "_private." then helpers := helpers + 1
        let axioms ← collectAxioms info.name
        for axiomName in axioms do
          unless #[`Classical.choice, `propext, `Quot.sound].contains axiomName do
            throwError "Disallowed dependency {axiomName} in {info.name}"
        checked := checked + 1
  if modules != 72 then throwError "Expected 72 project modules, found {modules}"
  if theorems == 0 then throwError "No theorems to audit"
  if helpers == 0 then throwError "Private helpers missing"
  IO.println s!"Included {helpers} private constants"
  IO.println s!"Audited {checked} declarations including {theorems} theorems in {modules} modules."
