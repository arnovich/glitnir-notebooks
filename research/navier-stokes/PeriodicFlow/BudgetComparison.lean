import PeriodicFlow.BandSigned

/-! Comparison using the sum of the two squared Fourier budgets. -/
namespace PeriodicFlow

variable {N K T c : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

theorem compare_budget (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (nested : N ≤ K) (ht : 0 ≤ T) (hc : 0 < c) (budget : logBudget u T + logBudget z T ≤ 4*c^2) :
    2*(1-2*c) * bandDistance u z T ≤ logBudget u T - logBudget z T := by
  apply band_signed low high nested ht hc
  linarith only [band_cost low high ht,budget]

end PeriodicFlow
