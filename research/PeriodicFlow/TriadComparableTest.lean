import PeriodicFlow.TriadComparable
open PeriodicFlow

example {v : Spectrum} (phys : PhysicalData v) (K : ℝ) (k q : RefGrid)
    {δ : ℝ} (pos : 0 ≤ δ) (one : δ ≤ 1) (comp : δ*(frequency k * frequency q) ≤ frequency (k-q)^2) :
    2 * |(signedWeight K k - signedWeight K q) * triExchange v k q| ≤
      (1-δ/32) * (frequency (k-q) * Real.sqrt (frequency k * frequency q) *
        ‖v k‖ * ‖v (k-q)‖ * ‖v q‖) :=
  triad_comparable_bound triad_comparable_rule phys K k q pos one comp

example (K : ℝ) (k q : RefGrid) (comp : frequency k * frequency q ≤ frequency (k-q)^2) :
    2 * |signedWeight K k - signedWeight K q| * triadAltitude k q ≤
      31/32 * (frequency (k-q) * Real.sqrt (frequency k * frequency q)) := by
  simpa only [show (1:ℝ)-1/32 = 31/32 by norm_num] using
    triad_comparable_angle triad_comparable_rule K k q (δ := 1) zero_le_one le_rfl (by simpa)

#print axioms triad_comparable_rule
#print axioms triad_comparable_bound
#print axioms triad_comparable_angle
