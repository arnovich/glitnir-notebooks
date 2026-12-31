import Lean

/-! # Replay the compiled project declarations against the Mathlib imports

Run as a separate program after the strict build. The base environment
contains only Mathlib imports and their dependencies. No project module
is imported into it. These files use Lean's single-part compilation mode.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`Population.Adaptive, `Population.Calibration, `Population.Correction, `Population.Counts,
    `Population.Crossing, `Population.Density, `Population.Family, `Population.Feasibility,
    `Population.FreeBounds, `Population.Grid, `Population.Horizon, `Population.Interpolation,
    `Population.Intervals, `Population.Missing, `Population.Mixture, `Population.Powers,
    `Population.Reference, `Population.ReferenceEdge, `Population.Reflection, `Population.Reporter,
    `Population.Rounding, `Population.Signal, `Population.Stopping, `Population.Timing,
    `PopulationChecks, `PopulationNotebook, `Readout.Ambiguity, `Readout.Basic,
    `Readout.Binding, `Readout.Crossing, `Readout.Hidden, `Readout.History,
    `Readout.Mismatch, `Readout.Recovery, `Readout.Sampling, `Readout.ShortWindow,
    `SAIF, `SAIF.Bounds, `SAIF.Budgets, `SAIF.Existence,
    `SAIF.Feedback, `SAIF.Invariant, `SAIF.Lag, `SAIF.Model,
    `SAIF.Peak, `SAIF.Pool, `SAIF.Regularity, `SAIF.Resources,
    `SAIF.Switch, `SAIF.Uniqueness, `Sampling.Comparison, `Sampling.Controller,
    `Sampling.Data, `Sampling.Growth, `Sampling.OneReading, `Sampling.Readings,
    `Sampling.Recent]
  let mut base : Array Import := #[]
  let mut repeats := 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for name in modules do
    let path ← findOLean name
    if ← (OLeanLevel.private.adjustFileName path).pathExists then
      throw <| IO.userError s!"Unexpected multi-part module {name}"
    let (data, _) ← readModuleData path
    for dep in data.imports do
      unless modules.contains dep.module do
        unless dep.module == `Init || Name.isPrefixOf `Mathlib dep.module do
          throw <| IO.userError s!"Unexpected base import {dep.module}"
        unless base.contains dep do
          base := base.push dep
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsafe or partial declaration {ci.name}"
      -- Separate elaborations can emit the same equation theorem.
      -- Require agreement on its complete value, including its proof.
      if let some prev := decls[ci.name]? then
        let (.thmInfo x, .thmInfo y) := (prev, ci) |
          throw <| IO.userError s!"Repeated non-theorem {ci.name}"
        unless x == y do
          throw <| IO.userError s!"Conflicting declarations of {ci.name}"
        IO.println s!"Repeated identical theorem {ci.name} in {name}"
        repeats := repeats + 1
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project axiom {ci.name}"
      decls := decls.insert ci.name ci
  IO.println s!"Found {repeats} repeated occurrences of identical theorems."
  let env ← importModules base {} 0
  for name in modules do
    if env.header.moduleNames.contains name then
      throw <| IO.userError s!"Unexpected project module in base {name}"
  for (name, _) in decls do
    if (env.find? name).isSome then
      throw <| IO.userError s!"Name already in base {name}"
  let result ← env.toKernelEnv.replay decls
  for (name, ci) in decls do
    let some checked := result.find? name | throw <| IO.userError s!"Missing {name}"
    unless checked.type == ci.type do
      throw <| IO.userError s!"Type mismatch for {name}"
  IO.println s!"Kernel replay passed for {decls.size} declarations in {modules.size} modules."
