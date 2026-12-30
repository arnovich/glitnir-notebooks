import PeriodicFlow.LogExist
import PeriodicFlow.LogGrowth
import PeriodicFlow.CutoffContinuation
import PeriodicFlow.LogRestart
import PeriodicFlow.Extension

/-! No truncated trajectory needs to be supplied by the caller. Existence
and uniqueness identify its integral. The lower limit is taken in the
extended reals to distinguish divergence to positive infinity. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory

def logRatio (Z : Spectrum) (T : ℝ) : EReal :=
  liminf (fun n : ℕ => ((galBudgetAt Z n T / Real.log (n:ℝ) : ℝ) : EReal)) atTop

variable {Z : Spectrum} {T N R : ℝ}

/-- The condition concerns a single exact cutoff. The PDE solution continues
strictly past T and agrees with any classical velocity of the same trace. -/
theorem log_continue (data : PhysicalData Z) (ht : 0 < T) (pos : 0 < R)
    (cap : mass Z ≤ R) (high : R < N) (pass : galBudgetAt Z N T < logThreshold N R) :
    LogRegular Z T := by
  obtain ⟨_,_,cut⟩ := log_exists data (pos.trans high) ht.le
  rw [gal_budget_eq data (pos.trans high) ht.le cut] at pass
  exact cut.continuePast data ht pos cap high pass

theorem log_obstruction (data : PhysicalData Z) (ht : 0 < T) (pos : 0 < R)
    (cap : mass Z ≤ R) (high : R < N) (fail : ¬ LogRegular Z T) :
    4*Real.log (N/R) - 2 + 2*R/N ≤ galBudgetAt Z N T :=
  le_of_not_gt fun pass => fail (log_continue data ht pos cap high pass)

/-- Positive radius caps also handle zero initial data without taking log zero. -/
theorem log_liminf_obstruction (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) : 4 ≤ logRatio Z T :=
  log_growth_lower (B := fun n => galBudgetAt Z n T)
    (add_pos_of_nonneg_of_pos (mass_nonneg Z) zero_lt_one)
    (fun _ high => log_obstruction data ht (add_pos_of_nonneg_of_pos
      (mass_nonneg Z) zero_lt_one) (le_add_of_nonneg_right zero_le_one)
      high fail)

theorem log_cut_from_growth (pos : 0 < R) (growth : logRatio Z T < 4) :
    ∃ n : ℕ, R < (n:ℝ) ∧ galBudgetAt Z n T < logThreshold n R :=
  log_growth_cut (B := fun n => galBudgetAt Z n T) pos growth

/-- The outstanding analytic hypothesis is required at every possible
restart datum, but only on the unit interval. -/
theorem log_global (growth : ∀ a : Spectrum, PhysicalData a → logRatio a 1 < 4)
    (Z : Spectrum) (data : PhysicalData Z) : NoBlowup (field Z) := by
  refine log_restart ?_ Z data
  intro a ha
  have pos := add_pos_of_nonneg_of_pos (mass_nonneg a) zero_lt_one
  obtain ⟨_,large,pass⟩ := log_cut_from_growth pos (growth a ha)
  obtain ⟨_,_,cut⟩ := log_exists ha (pos.trans large) zero_le_one
  rw [gal_budget_eq ha (pos.trans large) zero_le_one cut] at pass
  exact cut.reach ha pos (le_add_of_nonneg_right zero_le_one) large zero_le_one pass

/-- Smooth periodic spatial data, without any Fourier size restriction. -/
theorem log_global_spatial (growth : ∀ a : Spectrum, PhysicalData a → logRatio a 1 < 4)
    (w : Wind) (smooth : SmoothWind w) (real : ∀ x j, (w x j).im = 0)
    (div : ∀ x, divField w x = 0) (mean : (∫ x in cell 0, w x) = 0) : NoBlowup w := by
  have hw : SpatialPerturbation (mass (inverseWeight (coefficient w))) w :=
    ⟨smooth,real,div,mean,le_rfl⟩
  have rapid := coefficient_rapid smooth
  have data : PhysicalData (coefficient w) :=
    ⟨rapid,coefficient_real hw,coefficient_div hw,coefficient_mean hw⟩
  have result := log_global growth _ data
  rwa [coefficient_inversion smooth (by simpa only [pow_zero,one_mul] using rapid 0)] at result

end PeriodicFlow
