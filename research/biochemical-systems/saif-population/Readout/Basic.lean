import SAIF

/-! # A reporter with equal response to free and occupied material -/

namespace Readout
open Set SAIF

/-- Total in calibrated, dimensionless units. -/
noncomputable def total (X : ℝ → State) (t : ℝ) : ℝ := X t 1 + X t 4

/-- Unlike either pool, the total has no binding flux in its rate. -/
theorem total_rate {L a b t : ℝ} {X : ℝ → State} (h : solves L a b X)
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (total X) (X t 0 - total X t + 4/5 * X t 4) (Icc a b) t := by
  have d := hasDerivWithinAt_pi.mp (h t ht)
  convert (d 1).add (d 4) using 1
  · rfl
  change X t 0 - (X t 1 + X t 4) + 4/5 * X t 4 =
    X t 0 - X t 1 - flux L (X t) + (flux L (X t) - X t 4 / 5)
  ring

end Readout
