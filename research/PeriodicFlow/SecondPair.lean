import PeriodicFlow.BandSeed
import PeriodicFlow.BandSquare

/-! Express the difference balance in terms of just the coarser mass
and the discrepancy. No upper bound on the finer solution is needed. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N K T : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

theorem second_pair (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (ht : 0 ≤ T) :
    mass (u T - z T) + (∫ s in (0:ℝ)..T, drag frequency (u s - z s)) ≤
      bandSeed N K T Z z + ∫ s in (0:ℝ)..T,
        (logSize z s * mass (velocity frequency (u s - z s)) +
          mass (velocity frequency (u s - z s)) ^ 2 / 2) := by
  let v := fun s => mass (velocity frequency (u s - z s))
  have cv : ContinuousOn v (Icc 0 T) := (band_velocity low high).total
  have bal := band_balance low high (right_mem_Icc.mpr ht)
  rw [band_initial low high] at bal
  refine bal.trans (add_le_add le_rfl (intervalIntegral.integral_mono_on ht
    (((band_mean_cont low high).mul cv).intervalIntegrable_of_Icc ht)
    (((low.path.vel.total.mul cv).add ((cv.pow 2).div_const 2)).intervalIntegrable_of_Icc ht) ?_))
  intro s hs
  have cmp := sim_mass_error (high.path.vel.series s hs) (low.path.vel.series s hs) le_rfl
  have eq : velocity frequency (u s - z s) =
      velocity frequency (u s) - velocity frequency (z s) := by
    funext k
    simp only [velocity,Pi.sub_apply,smul_sub]
  rw [← eq] at cmp
  change |logSize u s - logSize z s| ≤ v s at cmp
  change (logSize u s + logSize z s)/2 * v s ≤ logSize z s * v s + v s ^ 2 / 2
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp cmp).2
    (show 0 ≤ v s from mass_nonneg _)]

end PeriodicFlow
