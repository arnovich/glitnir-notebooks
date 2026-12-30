import PeriodicFlow
import Lean

/-! Inspect the transitive axiom dependencies of theorems in the library,
including private helpers. Run with `lake env lean Audit.lean`. -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut files := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless Name.isPrefixOf `PeriodicFlow mod do continue
    files := files + 1
    for c in md.constants do
      if let .axiomInfo _ := c then throwError "Unexpected axiom {c.name}"
      let .thmInfo _ := c | continue
      for ax in ← collectAxioms c.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{c.name} uses {ax}"
      count := count + 1
  unless count > 0 do throwError "No theorems checked"
  IO.println s!"Checked {count} theorem declarations across {files} modules."

#print axioms PeriodicFlow.log_exists
#print axioms PeriodicFlow.triad_comparable_rule
#print axioms PeriodicFlow.triad_comparable_angle
#print axioms PeriodicFlow.triad_comparable_bound
#print axioms PeriodicFlow.triad_unit_bound
#print axioms PeriodicFlow.triad_denominator_nonneg
#print axioms PeriodicFlow.triad_efficiency_nonneg
#print axioms PeriodicFlow.triad_direction_bound
#print axioms PeriodicFlow.triad_sharing_rule
#print axioms PeriodicFlow.triad_two_projections
#print axioms PeriodicFlow.triad_sharing_bound
#print axioms PeriodicFlow.triad_incompatible
#print axioms PeriodicFlow.triad_step_loss
#print axioms PeriodicFlow.triad_octave_cost
#print axioms PeriodicFlow.triad_octave_gap
#print axioms PeriodicFlow.triad_neighbour_gap
#print axioms PeriodicFlow.triad_shape_rule
#print axioms PeriodicFlow.triad_near_shape
#print axioms PeriodicFlow.triad_altitude_step
#print axioms PeriodicFlow.triad_fixed_gap
#print axioms PeriodicFlow.triad_chain_at
#print axioms PeriodicFlow.triad_chain_sharp_mass
#print axioms PeriodicFlow.triad_chain_sharp
#print axioms PeriodicFlow.triad_chain_nonnegative
#print axioms PeriodicFlow.triad_chain_total
#print axioms PeriodicFlow.duration_mode_cut
#print axioms PeriodicFlow.duration_mode
#print axioms PeriodicFlow.duration_pair
#print axioms PeriodicFlow.duration_rescale
#print axioms PeriodicFlow.triad_duration_at
#print axioms PeriodicFlow.triad_duration_chain
#print axioms PeriodicFlow.triad_prefix_moment
#print axioms PeriodicFlow.triad_cut_window_cost
#print axioms PeriodicFlow.triad_window_cost
#print axioms PeriodicFlow.triad_chain_cost_eventually
#print axioms PeriodicFlow.triad_chain_cost_small
#print axioms PeriodicFlow.triad_fraction_spec
#print axioms PeriodicFlow.triad_capacity_zero
#print axioms PeriodicFlow.triad_capacity_nonneg
#print axioms PeriodicFlow.triad_penalty_lower
#print axioms PeriodicFlow.triad_aggregate_cont_of_modes
#print axioms PeriodicFlow.triad_aggregate_cont
#print axioms PeriodicFlow.triad_aggregate_bound
#print axioms PeriodicFlow.triad_aggregate_discount
#print axioms PeriodicFlow.triad_aggregate_input
#print axioms PeriodicFlow.triad_aggregate_log
#print axioms PeriodicFlow.triad_aggregate_pass
#print axioms PeriodicFlow.triad_aggregate_prefix
#print axioms PeriodicFlow.triad_aggregate_physical_log
#print axioms PeriodicFlow.triad_aggregate_physical_pass
#print axioms PeriodicFlow.triad_matching_nonneg
#print axioms PeriodicFlow.triad_matching_gain
#print axioms PeriodicFlow.triad_partner_bound
#print axioms PeriodicFlow.triad_matching_bound
#print axioms PeriodicFlow.triad_matching_input
#print axioms PeriodicFlow.triad_matched_cont
#print axioms PeriodicFlow.triad_matching_prefix
#print axioms PeriodicFlow.triad_matching_physical_log
#print axioms PeriodicFlow.triad_matching_physical_pass
#print axioms PeriodicFlow.triad_stair_bound
#print axioms PeriodicFlow.triad_stair_units
#print axioms PeriodicFlow.triad_stair_at
#print axioms PeriodicFlow.triad_stair
#print axioms PeriodicFlow.triad_stair_range
#print axioms PeriodicFlow.triad_stair_cost
#print axioms PeriodicFlow.triad_scale_duration
#print axioms PeriodicFlow.triad_stair_time
#print axioms PeriodicFlow.triad_stair_work
#print axioms PeriodicFlow.triad_stair_time_mass
#print axioms PeriodicFlow.triad_scale_duration_mass
#print axioms PeriodicFlow.Notebooks.crossing_losses
#print axioms PeriodicFlow.Notebooks.crossing_straight
#print axioms PeriodicFlow.Notebooks.stair_sharp
#print axioms PeriodicFlow.Notebooks.stair_hundred
#print axioms PeriodicFlow.Notebooks.stair_work_bounds
#print axioms PeriodicFlow.Notebooks.stair_hundred_time
#print axioms PeriodicFlow.multi_mass
#print axioms PeriodicFlow.multi_first
#print axioms PeriodicFlow.separated_shells
#print axioms PeriodicFlow.multi_family
#print axioms PeriodicFlow.multi_beyond
#print axioms PeriodicFlow.axis_synthesis
#print axioms PeriodicFlow.multi_tenfold
#print axioms PeriodicFlow.multi_family_distance
#print axioms PeriodicFlow.Notebooks.waves_interact
#print axioms PeriodicFlow.Notebooks.waves_squared
#print axioms PeriodicFlow.Notebooks.waves_margin
#print axioms PeriodicFlow.Notebooks.waves_global
#print axioms PeriodicFlow.Notebooks.waves_unbounded
#print axioms PeriodicFlow.Notebooks.waves_distance
#print axioms PeriodicFlow.coarse_uniform_law
#print axioms PeriodicFlow.full_uniform_law
#print axioms PeriodicFlow.common_radius_ratio
#print axioms PeriodicFlow.common_radius_diverges
#print axioms PeriodicFlow.full_physical
#print axioms PeriodicFlow.exact_fourier_law
#print axioms PeriodicFlow.Notebooks.orders_scales
#print axioms PeriodicFlow.Notebooks.orders_zero
#print axioms PeriodicFlow.Notebooks.orders_shared_radius
#print axioms PeriodicFlow.Notebooks.orders_shared_gap
#print axioms PeriodicFlow.Notebooks.orders_exceed
#print axioms PeriodicFlow.Notebooks.orders_physical
#print axioms PeriodicFlow.Notebooks.orders_scalar
#print axioms PeriodicFlow.carrier_work
#print axioms PeriodicFlow.carrier_shortfall_iff
#print axioms PeriodicFlow.reverse_obstruction
#print axioms PeriodicFlow.transfer_fraction_regular
#print axioms PeriodicFlow.transfer_fraction_obstruction
#print axioms PeriodicFlow.transfer_fraction_iff
#print axioms PeriodicFlow.Notebooks.ratio_decay
#print axioms PeriodicFlow.Notebooks.ratio_rise
#print axioms PeriodicFlow.Notebooks.ratio_no_middle
#print axioms PeriodicFlow.Notebooks.ratio_sparse
#print axioms PeriodicFlow.Notebooks.ratio_test_exists
#print axioms PeriodicFlow.crowd_rate
#print axioms PeriodicFlow.crowd_log_bound
#print axioms PeriodicFlow.crowd_log_charge
#print axioms PeriodicFlow.crowd_first_growth
#print axioms PeriodicFlow.crowd_second_growth
#print axioms PeriodicFlow.crowd_excess_obstruction
#print axioms PeriodicFlow.crowd_regular
#print axioms PeriodicFlow.crowd_active
#print axioms PeriodicFlow.crowd_omitted
#print axioms PeriodicFlow.crowd_cost_lower
#print axioms PeriodicFlow.crowd_cost_diverges
#print axioms PeriodicFlow.crowd_cost_iff
#print axioms PeriodicFlow.crowd_degree_obstruction
#print axioms PeriodicFlow.crowd_first_cost
#print axioms PeriodicFlow.crowd_first_excess
#print axioms PeriodicFlow.crowd_best_exists
#print axioms PeriodicFlow.crowd_surplus_diverges
#print axioms PeriodicFlow.crowd_work_iff
#print axioms PeriodicFlow.crowd_work_late
#print axioms PeriodicFlow.crowd_dense_late
#print axioms PeriodicFlow.crowd_first_barrier
#print axioms PeriodicFlow.crowd_first_data
#print axioms PeriodicFlow.crowd_ledger
#print axioms PeriodicFlow.Notebooks.transfers_rate
#print axioms PeriodicFlow.Notebooks.transfers_criterion
#print axioms PeriodicFlow.Notebooks.transfers_within_allowance
#print axioms PeriodicFlow.Notebooks.transfers_together
#print axioms PeriodicFlow.Notebooks.transfers_late_cost
#print axioms PeriodicFlow.Notebooks.transfers_after_deletion
#print axioms PeriodicFlow.Notebooks.transfers_scalar
