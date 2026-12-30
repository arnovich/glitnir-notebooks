import PeriodicFlow.TriadDirection
open PeriodicFlow
open scoped InnerProductSpace

example {v : Spectrum} (phys : PhysicalData v) (K : ℝ) (k q : RefGrid) :
    triadEfficiency K v k q ≤ ‖⟪triadDirection k q, triadUnit (v (k-q))⟫_ℂ‖ :=
  triad_direction_bound signed_angle_rule phys K k q

example (v : Spectrum) (K : ℝ) (k : RefGrid) : triadEfficiency K v k k = 0 := by
  simp [triadEfficiency,triadDenominator,frequency_zero]

#print axioms triad_direction_bound
#print axioms triad_efficiency_nonneg
#print axioms triad_unit_bound
