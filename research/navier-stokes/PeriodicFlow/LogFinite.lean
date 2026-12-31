import PeriodicFlow.DecayLattice

/-! Any bounded set of Fourier frequencies is finite, including both
signs and the zero mode when the cutoff is nonnegative. -/
namespace PeriodicFlow

theorem log_finite (N : ℝ) : {k | frequency k ≤ N}.Finite := by
  have pos : 0 < (1 : ℝ) / (1 + |N|)^6 := by positivity
  have finite := Filter.eventually_cofinite.mp
    (lattice_decay.tendsto_cofinite_zero.eventually_lt_const pos)
  refine finite.subset ?_
  intro k hk
  change ¬ (1 : ℝ) / (1 + frequency k)^6 < 1 / (1 + |N|)^6
  have nn := frequency_nonneg k
  exact not_lt.mpr (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity)
      (add_le_add_right ((show frequency k ≤ N from hk).trans (le_abs_self N)) 1) 6))

end PeriodicFlow
