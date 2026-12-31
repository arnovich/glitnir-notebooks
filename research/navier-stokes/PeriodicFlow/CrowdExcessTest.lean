import PeriodicFlow.CrowdExcess

namespace PeriodicFlow
open MeasureTheory

example (N B : ℝ) (A : Fan) (V : Spectrum) :
    0 ≤ crowdExcess N B A V :=
  crowd_excess_nonneg N B A V

example (N B : ℝ) (A : Fan) (u : ℝ → Spectrum) (t : ℝ) :
    crowdLoad N A (velocity frequency (u t)) ≤
      B * crowdLog N u t + crowdExcess N B A (velocity frequency (u t)) :=
  crowd_load_excess N B A u t

example (N B : ℝ) (A : Fan) (V : Spectrum)
    (few : ∀ q ∈ (log_finite N).toFinset,
      crowdDegree N A q ≤ B * (frequency q^2 * Real.log (1 + frequency q^2))) :
    crowdExcess N B A V = 0 :=
  crowd_excess_zero N B A V few

-- Zero allowance charges the entire load.
example (N : ℝ) (A : Fan) (V : Spectrum) : crowdExcess N 0 A V = crowdLoad N A V :=
  crowd_excess_base N A V

-- An arbitrary real threshold includes negative and zero values.
example {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (B : ℝ) :
    IntervalIntegrable (fun t => crowdExcess (2^n) B (crowdPositive (velocity frequency (u t)))
      (velocity frequency (u t))) volume 0 T :=
  crowd_excess_int cut ht B

-- The raw time-dependent count is also integrable.
example {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) :
    IntervalIntegrable (fun t => crowdLoad (2^n) (crowdPositive (velocity frequency (u t)))
      (velocity frequency (u t))) volume 0 T := by
  simpa only [crowd_excess_base] using crowd_excess_int cut ht 0

example {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (B : ℝ) (C : Fan) (α : ℝ) :
    IntervalIntegrable (fun t => crowdExcess (2^n) B (crowdStrong C α (velocity frequency (u t)))
      (velocity frequency (u t))) volume 0 T :=
  crowd_strong_int cut ht B C α

-- The zero threshold recovers exactly the old positive selection.
example (V : Spectrum) :
    crowdStrong (fun k q => frequency q < frequency k) 0 V = crowdPositive V := by
  funext k q
  simp [crowdStrong,crowdPositive]

#print axioms crowd_strong_int
#print axioms crowd_excess_int
#print axioms crowd_load_excess

end PeriodicFlow
