import PeriodicFlow.CrowdLog

open PeriodicFlow Set

example (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) {B : ℝ} (hb : 0 ≤ B) :
    let Y := viscRate N u t
    4 * B * (∑ q ∈ (log_finite N).toFinset,
      frequency q ^ 2 * Real.log (1 + frequency q ^ 2) * ‖velocity frequency (u t) q‖ ^ 2) ≤
      crowdFactor B * (1 + Real.log (1 + Y)) * Y +
        residenceViscosity N u t / (4 * (1 + Y)) :=
  crowd_log_bound N u t hb

example (N : ℝ) (t : ℝ) : crowdLog N (fun _ => 0) t = 0 := by
  simp [crowdLog,velocity]

example : crowdFactor 0 = 0 := by simp [crowdFactor]

example {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) :
    IntervalIntegrable (crowdLog (2^n) u) MeasureTheory.volume 0 T :=
  (crowd_log_cont cut).intervalIntegrable_of_Icc ht

example (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) {B : ℝ} (hb : 0 ≤ B) :
    0 ≤ crowdFactor B * crowdLog N u t :=
  mul_nonneg (crowd_factor_nonneg hb) (crowd_log_nonneg N u t)

#print axioms crowd_log_bound
#print axioms crowd_log_cont
