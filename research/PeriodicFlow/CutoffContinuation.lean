import PeriodicFlow.LogControl
import PeriodicFlow.LogPhysical

/-! A strict inequality at a single cutoff gives a longer classical trajectory. -/
namespace PeriodicFlow

variable {N T R : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem LogCut.continuePast (cut : LogCut N T Z z g) (data : PhysicalData Z)
    (ht : 0 < T) (pos : 0 < R) (cap : mass Z ≤ R) (large : R < N)
    (pass : logBudget z T < logThreshold N R) : LogRegular Z T := by
  obtain ⟨_,lt,_,seg,init⟩ := cut.extend data pos cap large ht pass
  exact log_physical data ht lt seg init

theorem LogCut.obstruction (cut : LogCut N T Z z g) (data : PhysicalData Z)
    (ht : 0 < T) (pos : 0 < R) (cap : mass Z ≤ R) (large : R < N)
    (fail : ¬ LogRegular Z T) : logThreshold N R ≤ logBudget z T :=
  le_of_not_gt fun pass => fail (cut.continuePast data ht pos cap large pass)

end PeriodicFlow
