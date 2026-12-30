import PeriodicFlow.BandAbsolute

/-! A budget comparison using only a reference simulation. At any contact
with the tolerance, the other budget is at most the reference plus that
tolerance, so the two-path exponential estimate becomes explicit. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N K T c : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

private theorem budget_cont (cut : LogCut N T Z z g) (ht : 0 ≤ T) :
    ContinuousOn (logBudget z) (Icc 0 T) := by
  have prim := intervalIntegral.continuousOn_primitive_interval'
    ((cut.path.vel.total.pow 2).intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
  rw [uIcc_of_le ht] at prim
  exact prim

/-- A strict upper bound on the absolute gap, with no hypothesis about
the size of the second simulation and no ordering of the cutoffs. -/
theorem band_cross (low : LogCut N T Z z g) (high : LogCut K T Z u f) (ht : 0 ≤ T)
    (hc : 0 < c)
    (pass : bandSeed N K T Z z * (8 * Real.exp (logBudget z T / 4 + c / 8) - 6) < c) :
    |logBudget u T - logBudget z T| < c := by
  by_contra! large
  have cont := ((budget_cont high ht).sub (budget_cont low ht)).abs
  obtain ⟨t,mem,hit⟩ := intermediate_value_Icc ht cont
    (show c ∈ Icc |logBudget u 0 - logBudget z 0| |logBudget u T - logBudget z T| from
      ⟨by simpa [logBudget] using hc.le,large⟩)
  change |logBudget u t - logBudget z t| = c at hit
  have seed : bandSeed N K t Z z ≤ bandSeed N K T Z z :=
    add_le_add le_rfl (intervalIntegral.integral_mono_interval le_rfl mem.1 mem.2
      (Filter.Eventually.of_forall fun _ => mass_nonneg _)
      ((band_defect_cont low K).intervalIntegrable_of_Icc ht))
  have earlier : logBudget z t ≤ logBudget z T :=
    intervalIntegral.integral_mono_interval le_rfl mem.1 mem.2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((low.path.vel.total.pow 2).intervalIntegrable_of_Icc ht)
  have ex : (logBudget u t + logBudget z t) / 8 ≤ logBudget z T / 4 + c / 8 := by
    linarith only [earlier,(le_abs_self _).trans_eq hit]
  have nn : 0 ≤ logBudget z T :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  have factor : 0 ≤ 8 * Real.exp (logBudget z T / 4 + c / 8) - 6 := by
    linarith only [Real.add_one_le_exp (logBudget z T / 4 + c / 8),nn,hc]
  apply (not_le_of_gt pass)
  refine hit.symm.trans_le ((band_absolute (low.shorten mem.2) (high.shorten mem.2) mem.1).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right seed factor)
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.exp_le_exp.mpr ex])
    (band_seed_nonneg N K Z z mem.1)

end PeriodicFlow
