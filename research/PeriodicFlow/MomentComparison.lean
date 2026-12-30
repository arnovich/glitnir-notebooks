import PeriodicFlow.SecondTransfer

/-! Comparison with every larger cutoff under a first-moment bound. -/
namespace PeriodicFlow

theorem compare_moment {N K T R c : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}
    (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (data : PhysicalData Z) (ht : 0 ≤ T) (hn : 0 < N) (nested : N ≤ K)
    (hr : 0 < R) (cap : mass (velocity frequency Z) ≤ R) (hc : 0 < c)
    (large : (1+2*c)*R < N^2)
    (pass : logBudget z T < logThreshold (N^2) ((1+2*c)*R)) :
    (1+2*c)*c * bandSquare u z T < 1 := by
  exact second_compare low high data ht hn nested hr cap hc large pass

end PeriodicFlow
