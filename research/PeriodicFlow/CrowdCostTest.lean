import PeriodicFlow.CrowdCost

open PeriodicFlow Filter MeasureTheory Set

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

example (fail : ¬ LogRegular Z T) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1/2 * Real.log (n:ℝ) + K <
      ∫ t in (0:ℝ)..T, crowdCost Z (2^n) 0 (u n) t :=
  crowd_cost_lower fan_absorb_rule crowd_reserve_rule cuts data ht fail K

example (fail : ¬ LogRegular Z T) (hb : 0 ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..T, crowdCost Z (2^n) B (u n) t) atTop atTop :=
  crowd_cost_diverges fan_absorb_rule crowd_reserve_rule cuts data ht fail hb

example (hb : 0 ≤ B) :
    LogRegular Z T ↔ ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..T, crowdCost Z (2^n) B (u n) t) ≤ C :=
  crowd_cost_iff fan_absorb_rule crowd_reserve_rule cuts data ht hb

example (hb : 0 ≤ B)
    (often : ∃ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ q ∈ (log_finite ((2:ℝ)^n)).toFinset,
      crowdDegree (2^n) (crowdActive Z (velocity frequency (u n t))) q ≤
        B * (frequency q^2 * Real.log (1 + frequency q^2))) :
    LogRegular Z T :=
  crowd_degree_regular fan_absorb_rule crowd_reserve_rule cuts data ht hb often

example (fail : ¬ LogRegular Z T) (hb : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Icc (0:ℝ) T, ∃ q ∈ (log_finite ((2:ℝ)^n)).toFinset,
      B * (frequency q^2 * Real.log (1 + frequency q^2)) <
        crowdDegree (2^n) (crowdActive Z (velocity frequency (u n t))) q :=
  crowd_degree_obstruction fan_absorb_rule crowd_reserve_rule cuts data ht fail hb

#print axioms crowd_cost_lower
#print axioms crowd_cost_diverges
#print axioms crowd_cost_iff
#print axioms crowd_degree_regular
#print axioms crowd_degree_obstruction
