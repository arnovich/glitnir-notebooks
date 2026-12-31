import Lean
import Checks

/-! Inspect the transitive axioms of every notebook statement.
This file is a diagnostic. No proof module imports it. -/

#print axioms Palmitate.Notebook.solutions
#print axioms Palmitate.Notebook.stock_balance
#print axioms Palmitate.Notebook.fixed_output
#print axioms Palmitate.Notebook.finite_gap
#print axioms Palmitate.Notebook.no_additions
#print axioms Palmitate.Notebook.net_binding
#print axioms Palmitate.Notebook.shared_precursors
#print axioms Palmitate.Notebook.required_use
#print axioms Palmitate.Notebook.ninety_percent
#print axioms Palmitate.Notebook.parity
#print axioms Palmitate.Notebook.by_second_575
#print axioms Palmitate.Notebook.quiet_prefix
#print axioms Palmitate.Notebook.terminal_only

/-! Inspect every local constant in the imported modules, including helpers.
Fail if any module is missing, any local axioms are declared or any dependency
lies outside the three standard axioms used here. -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let requested := #[
    `Bridge.Backlog, `Bridge.Barrier, `Bridge.Charges,
    `Bridge.Close, `Bridge.Columns, `Bridge.Contact,
    `Bridge.ContactProgress, `Bridge.Contraction, `Bridge.Cost,
    `Bridge.Curve, `Bridge.CurvedBound, `Bridge.Demand,
    `Bridge.Depletion, `Bridge.Derivatives, `Bridge.Early,
    `Bridge.Envelope, `Bridge.Existence, `Bridge.ExistenceColumns,
    `Bridge.Finite, `Bridge.FiniteContrast, `Bridge.FiniteCurves,
    `Bridge.FiniteService, `Bridge.FiniteSupply, `Bridge.Fixed,
    `Bridge.Floor, `Bridge.High, `Bridge.HighGeometry,
    `Bridge.HighSat, `Bridge.HighUnsat, `Bridge.IntegralEquation,
    `Bridge.Inventory, `Bridge.Join, `Bridge.LPA,
    `Bridge.Labels, `Bridge.Late, `Bridge.LowPA,
    `Bridge.LowProfiles, `Bridge.Margins, `Bridge.Model,
    `Bridge.Moving, `Bridge.Numerics, `Bridge.Pairs,
    `Bridge.Peak, `Bridge.PeakClose, `Bridge.PeakRows,
    `Bridge.Pieces, `Bridge.Pools, `Bridge.Potential,
    `Bridge.Profiles, `Bridge.Progress, `Bridge.Recovery,
    `Bridge.RecoveryBound, `Bridge.Regular, `Bridge.Service,
    `Bridge.Slope, `Bridge.SourceOff, `Bridge.SupplyBound,
    `Bridge.Supported, `Bridge.Through, `Bridge.Trace,
    `Bridge.Transient, `Bridge.Upstream, `Bridge.Window,
    `Budget.Accounting, `Budget.Capacity, `Budget.Credit,
    `Budget.Inflow, `Budget.Inlet, `Budget.Ledger,
    `Budget.Mass, `Budget.Plans, `Budget.Positive,
    `Budget.Projection, `Budget.Reduction, `Budget.SupplyReader,
    `Budget.Timing, `Budget.Uniform, `Budget.Unique,
    `Budget.Waiting, `Checks, `PalmitateNotebook,
    `Turnover.Comparison, `Turnover.Model, `Turnover.Pointwise,
    `Turnover.Rates, `Turnover.Steady, `Turnover.Supply,
    `Turnover.Transient]
  let mut count := 0
  let mut total := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if requested.contains m then
      count := count + 1
      IO.println s!"{m} has {data.constants.size} constants"
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          throwError "Unexpected local assumption {ci.name}"
        let deps ← collectAxioms ci.name
        for used in deps do
          unless #[`Classical.choice, `propext, `Quot.sound].contains used do
            throwError "Unexpected dependency {used} in {ci.name}"
        total := total + 1
  unless count == requested.size do
    throwError "Missing modules"
  IO.println s!"Checked {total} constants in {count} local modules"
