import PeriodicFlow.SecondBalance
import PeriodicFlow.SecondBarrier
import PeriodicFlow.SecondPair

/-! A bound obtained at one cutoff controls the integrated squared
velocity change to every finer solve at the same horizon. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N K T R c : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

private theorem second_joint (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (data : PhysicalData Z) (ht : 0 ≤ T) (hn : 0 < N) (nested : N ≤ K)
    (cap : mass (velocity frequency Z) ≤ R) :
    mass (u T - z T) + drag frequency (z T)/N^2 +
      (∫ s in (0:ℝ)..T, drag frequency (u s - z s)) ≤ R / N^2 + ∫ s in (0:ℝ)..T,
        (logSize z s * mass (velocity frequency (u s - z s)) +
          mass (velocity frequency (u s - z s)) ^ 2 / 2 +
          logSize z s ^ 2 * (drag frequency (z s)/N^2) / 4) := by
  have cv := (band_velocity low high).total
  have cm : ContinuousOn (logSize z) (Icc 0 T) := low.path.vel.total
  have cy := continuous_drag frequency z low.path.lap
  have ia : IntervalIntegrable (fun s => logSize z s * mass (velocity frequency (u s - z s)) +
      mass (velocity frequency (u s - z s)) ^ 2 / 2) volume 0 T := ((cm.mul cv).add ((cv.pow 2).div_const 2)).intervalIntegrable_of_Icc
    (μ := volume) ht
  have ib : IntervalIntegrable (fun s => logSize z s ^ 2 * (drag frequency (z s)/N^2) / 4)
      volume 0 T := (((cm.pow 2).mul (cy.div_const (N^2))).div_const 4).intervalIntegrable_of_Icc
    (μ := volume) ht
  rw [intervalIntegral.integral_add ia ib]
  linarith only [second_pair low high ht,band_seed_le low data nested T (right_mem_Icc.mpr ht),
    low.second_initial data hn,low.second_balance data hn T (right_mem_Icc.mpr ht),
    div_le_div_of_nonneg_right cap (sq_nonneg N)]

theorem second_compare (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (data : PhysicalData Z) (ht : 0 ≤ T) (hn : 0 < N) (nested : N ≤ K)
    (hr : 0 < R) (cap : mass (velocity frequency Z) ≤ R) (hc : 0 < c)
    (large : (1+2*c)*R < N^2)
    (pass : logBudget z T < logThreshold (N^2) ((1+2*c)*R)) :
    (1+2*c)*c * bandSquare u z T < 1 := by
  let w := fun s => u s - z s
  have reg : Regular T w := high.path.reg.sub low.path.reg
  have lap : Regular T (fun s k => frequency k ^ 2 • w s k) := by
    simp only [w, Pi.sub_apply, smul_sub]
    exact high.path.lap.sub low.path.lap
  have modes := low_modes reg (band_velocity low high) lap
  have hn2 := sq_pos_of_pos hn
  refine second_barrier (M := logSize z) ht (div_pos hr hn2) hc ?_ reg.total
    ((continuous_drag frequency z low.path.lap).div_const (N^2)) low.path.vel.total
    (band_velocity low high).total modes.drag ?_ ?_ ?_
  · rw [← mul_div_assoc,div_lt_one hn2]
    exact large
  · intro s hs
    exact ⟨mass_nonneg _,div_nonneg (drag_nonneg _ _) hn2.le,
      drag_nonneg _ _,modes.interp s hs⟩
  · intro t mem
    exact second_joint (low.shorten mem.2) (high.shorten mem.2) data mem.1 hn nested cap
  rw [← mul_div_assoc,one_div,inv_div,← mul_div_assoc]
  exact pass

end PeriodicFlow
