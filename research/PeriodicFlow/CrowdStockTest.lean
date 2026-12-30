import PeriodicFlow.CrowdStock

noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t δ : ℝ}

example (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (hd : 0 < δ) :
    IntervalIntegrable (crowdRatio δ (2^n) u) volume 0 T ∧
    (∫ t in (0:ℝ)..T, crowdRatio δ (2^n) u t) =
      Real.log (crowdStock δ (2^n) u T) - Real.log (crowdStock δ (2^n) u 0) := crowd_log_change cut ht hd

example (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (hd : 0 < δ) :
    IntervalIntegrable (crowdSecond δ (2^n) u) volume 0 T ∧
    (∫ t in (0:ℝ)..T, crowdSecond δ (2^n) u t) =
      Real.log (1 + Real.log (crowdStock δ (2^n) u T)) -
        Real.log (1 + Real.log (crowdStock δ (2^n) u 0)) := crowd_second_change cut ht hd

example (δ N : ℝ) (u : ℝ → Spectrum) :
    crowdStock δ N u 0 = 1 + viscRate N u 0 := by
  simp [crowdStock,farDrain]

end PeriodicFlow
