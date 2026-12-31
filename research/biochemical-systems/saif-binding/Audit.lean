import Lean
import SAIFBindingChecks

/-! Inspect the transitive axioms of every notebook statement.
This file is a diagnostic. No proof module imports it. -/

#print axioms SAIF.Notebook.binding
#print axioms SAIF.Notebook.capacity_limit
#print axioms SAIF.Notebook.unique_limit
#print axioms SAIF.Notebook.after_startup
#print axioms SAIF.Notebook.moving_edge
#print axioms SAIF.Notebook.all_load_times
#print axioms SAIF.Notebook.worked_example
#print axioms SAIF.Notebook.switch_pair
#print axioms SAIF.Notebook.near_onset
#print axioms SAIF.Notebook.above_switch
#print axioms SAIF.Notebook.five_percent_load
#print axioms SAIF.Notebook.opposed_at_two
#print axioms SAIF.Notebook.fixed_recovery
#print axioms SAIF.Notebook.stationary_reading
#print axioms SAIF.Notebook.stationary_capacity

/-! Inspect every local constant in the imported modules, including helpers.
Fail if any module is missing, any local axiom is declared or any dependency
lies outside the three standard axioms used here. -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let requested := #[
    `SAIF.Anchors, `SAIF.Assemble, `SAIF.Ball,
    `SAIF.BaseBand, `SAIF.Blend, `SAIF.Boundary,
    `SAIF.Capacity, `SAIF.Chronology, `SAIF.Clock,
    `SAIF.Contact, `SAIF.Coordinates, `SAIF.Coverage,
    `SAIF.Curve, `SAIF.DecayCone, `SAIF.DecayStart,
    `SAIF.Delay, `SAIF.DelayOrder, `SAIF.Direction,
    `SAIF.EdgeBand, `SAIF.Enclosure, `SAIF.EndpointData,
    `SAIF.EndpointTests, `SAIF.Equilibrium, `SAIF.ExactRecovery,
    `SAIF.Existence, `SAIF.Faces, `SAIF.FivePercentBand,
    `SAIF.Flanks, `SAIF.Frame, `SAIF.Invariant,
    `SAIF.Jet, `SAIF.Join, `SAIF.LargeLoad,
    `SAIF.LastSwitch, `SAIF.LateStart, `SAIF.LoadOrder,
    `SAIF.LoadedWindow, `SAIF.LocalProof, `SAIF.LocalTest,
    `SAIF.Model, `SAIF.Nested, `SAIF.Observations,
    `SAIF.Onset, `SAIF.Parabolic, `SAIF.Passage,
    `SAIF.Path, `SAIF.Profiles, `SAIF.Quintic,
    `SAIF.Ranges, `SAIF.Rates, `SAIF.Regularity,
    `SAIF.Residual, `SAIF.Resolved, `SAIF.Risk,
    `SAIF.Robust, `SAIF.Routes, `SAIF.Runway,
    `SAIF.Secant, `SAIF.Segment, `SAIF.SharpPath,
    `SAIF.SharpStartup, `SAIF.Signals, `SAIF.SmallLoad,
    `SAIF.Strip, `SAIF.Switch, `SAIF.Threshold,
    `SAIF.Total, `SAIF.Tube, `SAIF.Turn,
    `SAIF.Uniqueness, `SAIF.Vector, `SAIF.Waiting,
    `SAIF.WaitingExample, `SAIF.Walk, `SAIFBindingChecks,
    `SAIFBindingNotebook]
  let mut count := 0
  let mut total := 0
  let mut helpers := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if requested.contains m then
      count := count + 1
      IO.println s!"{m} has {data.constants.size} constants"
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          throwError "Unexpected axiom {ci.name}"
        if ci.name.toString.startsWith "_private." then helpers := helpers + 1
        let deps ← collectAxioms ci.name
        for used in deps do
          unless #[`Classical.choice, `propext, `Quot.sound].contains used do
            throwError "Unexpected dependency {used} in {ci.name}"
        total := total + 1
  unless count == requested.size do
    throwError "Missing modules"
  unless helpers > 0 do
    throwError "Private helpers missing"
  IO.println s!"Included {helpers} private constants"
  IO.println s!"Checked {total} constants in {count} local modules"
