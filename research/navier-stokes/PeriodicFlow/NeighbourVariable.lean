import PeriodicFlow.NeighbourDefs

/-! The additional test on the radial jump scales with the source
weight. The transfer retains its original sign after the two tests. -/
noncomputable section
namespace PeriodicFlow

def jumpRate (N : ℝ) (u : ℝ → Spectrum) (w : RefGrid → ℝ) (h η r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    ∑ q ∈ (log_finite N).toFinset with h < frequency q ∧ h < frequency k - frequency q ∧
        η * w q ^ 2 < (frequency k - frequency q)^3,
      (w k ^ 2 - w q ^ 2) * triExchange (velocity frequency (u r)) k q

end PeriodicFlow
