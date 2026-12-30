import PeriodicFlow.TriadSharing
open PeriodicFlow
open scoped InnerProductSpace

example {v : Spectrum} (phys : PhysicalData v) (K : ℝ) (k q l r : RefGrid)
    (same : k-q = l-r) :
    triadEfficiency K v k q ^ 2 + triadEfficiency K v l r ^ 2 ≤
      1 + ‖⟪triadDirection k q, triadDirection l r⟫_ℂ‖ :=
  triad_sharing_bound signed_angle_rule triad_sharing_rule phys K k q l r same

example {v : Spectrum} (phys : PhysicalData v) (K : ℝ) (k q l r : RefGrid)
    (same : k-q = l-r) {a : ℝ} (pos : 0 ≤ a)
    (sep : 1 + ‖⟪triadDirection k q, triadDirection l r⟫_ℂ‖ ≤ 2*a^2) :
    triadEfficiency K v k q ≤ a ∨ triadEfficiency K v l r ≤ a :=
  triad_incompatible signed_angle_rule triad_sharing_rule phys K k q l r same pos sep

example {v : Spectrum} (phys : PhysicalData v) (K : ℝ) (k q l r : RefGrid)
    (same : k-q = l-r)
    (orth : ⟪triadDirection k q, triadDirection l r⟫_ℂ = 0) :
    triadEfficiency K v k q ^ 2 + triadEfficiency K v l r ^ 2 ≤ 1 := by
  simpa [orth] using triad_sharing_bound signed_angle_rule triad_sharing_rule phys K k q l r same

#print axioms triad_sharing_rule
#print axioms triad_sharing_bound
#print axioms triad_incompatible
