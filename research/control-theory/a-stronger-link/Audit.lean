import Lean
import Checks
import Pair
import Transfer

/-! # Check every theorem in the reader project for unapproved axioms -/
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut count : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if #[`Transfer, `Pair, `Rigidity, `Tilt, `Strip, `Fast, `Coupling, `Contrast, `Band,
        `UnequalNotebook, `Checks].any (fun root => Name.isPrefixOf root name) then
      modules := modules + 1
      for info in data.constants do
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          for dep in ← collectAxioms info.name do
            unless #[`Classical.choice, `propext, `Quot.sound].contains dep do
              throwError "Disallowed dependency {dep} in {info.name}"
          count := count + 1
  if modules != 94 then throwError "Expected 94 project modules, found {modules}"
  if count == 0 then throwError "Empty proof audit"
  IO.println s!"Audited {count} theorems across {modules} modules."

#print axioms Chain.unequal_gap
#print axioms Chain.high_iff
#print axioms Chain.asymmetric_sharp
#print axioms Chain.sharp_strip
#print axioms Chain.fast_rate
#print axioms Chain.fast_limit
#print axioms Chain.fast_strict
#print axioms Chain.coupling_lipschitz
#print axioms Chain.optimal_above
#print axioms Chain.optimal_compact
#print axioms Chain.optimal_strip
#print axioms Chain.exact_interval
#print axioms Chain.cut_lower
#print axioms Chain.stronger_is_worse
#print axioms Chain.Band.Scale.necessary
#print axioms Chain.Band.Scale.support_bound
#print axioms Chain.optimal_below
#print axioms Chain.off_band
#print axioms Chain.beyond
#print axioms Chain.interior_optimum
#print axioms Chain.UnequalNotebook.window
#print axioms Chain.UnequalNotebook.interval
