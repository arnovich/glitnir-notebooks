import PeriodicFlow.CrowdSmooth

open PeriodicFlow Filter MeasureTheory Set

example {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (B : ℝ) :
    IntervalIntegrable (crowdCost Z (2^n) B u) volume 0 T :=
  crowd_cost_int cut ht B

example {u f : ℕ → ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (reg : LogRegular Z T) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ B : ℝ, 0 ≤ B →
      crowdCost Z (2^n) B (u n) t ≤ C :=
  crowd_smooth cuts data ht reg

example (Z : Spectrum) (N t : ℝ) (u : ℝ → Spectrum) :
    crowdCost Z N 0 u t = crowdLoad N (crowdActive Z (velocity frequency (u t)))
      (velocity frequency (u t)) :=
  crowd_excess_base _ _ _

example (Z : Spectrum) (N B t : ℝ) : crowdCost Z N B (fun _ => 0) t = 0 := by
  simp [crowdCost,crowdExcess,velocity]

#print axioms crowd_cost_int
#print axioms crowd_smooth
