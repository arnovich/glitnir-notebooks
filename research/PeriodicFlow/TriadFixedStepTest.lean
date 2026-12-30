import PeriodicFlow.TriadFixedStep
open PeriodicFlow

example {v : ℕ → Spectrum} (phys : ∀ i, PhysicalData (v i)) (K : ℕ → ℝ)
    (q : ℕ → RefGrid) {L : ℕ} (start : 0 < frequency (q 0))
    (cross : 2*frequency (q 0) ≤ frequency (q (L+1)))
    (same : ∀ i < L, q (i+2) - q (i+1) = q (i+1) - q i) :
    triadEfficiency (K 0) (v 0) (q 1) (q 0) ≤ 99/100 ∨
    triadEfficiency (K L) (v L) (q (L+1)) (q L) ≤ 99/100 :=
  triad_fixed_gap triad_comparable_rule triad_shape_rule phys K q start cross same

#print axioms triad_fixed_gap
