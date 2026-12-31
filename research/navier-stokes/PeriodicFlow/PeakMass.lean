import PeriodicFlow.LogObstruction

/-! The retained forcing loses at most one cutoff factor when converting
back to velocity coordinates. Integrating gives a linear budget bound. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {Z : Spectrum} {u f : ℝ → Spectrum} {N t : ℝ}

private theorem peak_force (cut : LogCut N t Z u f) (hn : 0 < N)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) t)
    (sum : Summable fun k => ‖velocity frequency (f s) k‖) :
    mass (velocity frequency (f s)) ≤ N * logSize u s ^ 2 := by
  let v := velocity frequency (u s)
  have vs := cut.path.vel.series s hs
  obtain ⟨sf,eq⟩ := flux_series refDirection v ref_direction_unit vs
  have cmp (k : RefGrid) : ‖velocity frequency (f s) k‖ ≤ N * ‖flux refDirection v k‖ := by
    rw [velocity, cut.source s hs k]
    split
    next keep =>
      rw [norm_smul, Real.norm_of_nonneg (frequency_nonneg _)]
      exact mul_le_mul_of_nonneg_right keep (norm_nonneg _)
    rw [smul_zero,norm_zero]
    exact mul_nonneg hn.le (norm_nonneg _)
  have bound := sum.tsum_le_tsum cmp (sf.mul_left N)
  rw [tsum_mul_left] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ hn.le)
  change mass (flux refDirection v) ≤ mass v ^ 2
  rw [eq, sq]
  exact (convolution_bound refDirection v v ref_direction_unit vs vs).2.2.trans
    (half_le_self (mul_self_nonneg _))

/-- A large velocity at a given cutoff requires a large accumulated budget. -/
theorem peak_mass (cut : LogCut N t Z u f) (data : PhysicalData Z) (hn : 0 < N) (ht : 0 ≤ t) :
    logSize u t ≤ mass Z + N * logBudget u t := by
  let v := fun s => velocity frequency (u s)
  let p := fun s => velocity frequency (f s)
  have force : Regular t p := by
    refine log_regular_on (N := N) (fun k => (cut.path.forcing.cont k).const_smul (frequency k)) ?_
    intro s hs k hk
    simp [p, velocity, cut.source s hs k, not_le.mpr hk]
  have lap : Regular t (fun s k => frequency k ^ 2 • v s k) := by
    refine log_regular_on (N := N) (fun k => (cut.path.vel.cont k).const_smul (frequency k ^ 2)) ?_
    intro s hs k hk
    simp [v, velocity, cut.support s hs k hk]
  have deriv (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
      HasDerivAt (fun r => v r k) (p s k - frequency k ^ 2 • v s k) s := by
    have d := (cut.path.eqn k s hs).const_smul (frequency k)
    rw [smul_sub, smul_comm (frequency k) (frequency k ^ 2)] at d
    exact d
  have bal := spectral_balance frequency v p cut.path.vel force lap deriv t (right_mem_Icc.mpr ht)
  have nn := intervalIntegral.integral_nonneg (μ := volume) ht
    (fun s _ => drag_nonneg frequency (v s))
  refine ((le_add_of_nonneg_right nn).trans bal).trans (add_le_add ?_ ?_)
  · exact (div_le_div_iff_of_pos_right hn).mp
      ((le_add_of_nonneg_left (mass_nonneg _)).trans (cut.initial data hn))
  rw [logBudget, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on ht (force.total.intervalIntegrable_of_Icc ht)
    (((cut.path.vel.total.pow 2).intervalIntegrable_of_Icc ht).const_mul N)
    (fun s hs => peak_force cut hn s hs (force.series s hs))

end PeriodicFlow
