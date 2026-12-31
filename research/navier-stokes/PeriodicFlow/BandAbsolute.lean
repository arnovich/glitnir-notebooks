import PeriodicFlow.BandDistance
import PeriodicFlow.BandScalar

/-! The projected initial mismatch and the integrated difference of flux
projections control the budget gap between two exact Galerkin paths. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def bandSeed (N K T : ℝ) (Z : Spectrum) (z : ℝ → Spectrum) :=
  mass (logProject K (inverseWeight Z) - logProject N (inverseWeight Z)) +
    ∫ s in (0:ℝ)..T, bandDefect N K z s

variable {N K T : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

theorem band_seed_nonneg (N K : ℝ) (Z : Spectrum) (z : ℝ → Spectrum) (ht : 0 ≤ T) :
    0 ≤ bandSeed N K T Z z :=
  add_nonneg (mass_nonneg _) (intervalIntegral.integral_nonneg ht fun _ _ => mass_nonneg _)

/-- The defect integrated over the whole interval bounds the forcing
on each prefix. No ordering of the cutoffs is needed. -/
theorem band_distance_bound (low : LogCut N T Z z g) (high : LogCut K T Z u f) (ht : 0 ≤ T) :
    bandDistance u z T ≤ bandSeed N K T Z z * (4 * Real.exp (bandCost u z T / 4) - 3) := by
  let w := fun s => u s - z s
  have reg : Regular T w := high.path.reg.sub low.path.reg
  have lap : Regular T (fun s k => frequency k ^ 2 • w s k) := by
    simp only [w, Pi.sub_apply, smul_sub]
    exact high.path.lap.sub low.path.lap
  refine band_scalar ht (band_seed_nonneg N K Z z ht) reg.total (continuous_drag frequency w lap)
    (band_mean_cont low high) (band_velocity low high).total ?_ ?_
  · intro s hs
    have cap := (interpolate_modes frequency (w s) frequency_nonneg (reg.series s hs)
      (summable_drag frequency w lap s hs)).2
    have sq := pow_le_pow_left₀ (mass_nonneg _) cap 2
    rw [Real.sq_sqrt (mul_nonneg (mass_nonneg _) (drag_nonneg _ _))] at sq
    exact ⟨mass_nonneg _, drag_nonneg _ _, sq⟩
  intro t mem
  have bal := band_balance low high mem
  rw [band_initial low high] at bal
  have defect_le : (∫ s in (0:ℝ)..t, bandDefect N K z s) ≤
      ∫ s in (0:ℝ)..T, bandDefect N K z s :=
    intervalIntegral.integral_mono_interval le_rfl mem.1 mem.2
      (Filter.Eventually.of_forall fun _ => mass_nonneg _)
      ((band_defect_cont low K).intervalIntegrable_of_Icc ht)
  exact bal.trans (add_le_add (add_le_add le_rfl defect_le) le_rfl)

/-- Bound the absolute gap using only the two budgets and the seed
computed from the reference path and the initial coefficients. -/
theorem band_absolute (low : LogCut N T Z z g) (high : LogCut K T Z u f) (ht : 0 ≤ T) :
    |logBudget u T - logBudget z T| ≤ bandSeed N K T Z z *
      (8 * Real.exp ((logBudget u T + logBudget z T) / 8) - 6) := by
  have cap : bandCost u z T / 4 ≤ (logBudget u T + logBudget z T) / 8 := by
    linarith only [band_cost low high ht]
  have growth := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr cap)
    (band_seed_nonneg N K Z z ht)
  linarith only [band_gap low high ht, band_distance_bound low high ht, growth]

end PeriodicFlow
