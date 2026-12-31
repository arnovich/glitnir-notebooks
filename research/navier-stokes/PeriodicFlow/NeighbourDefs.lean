import PeriodicFlow.FarFlow

/-! A radial weight w is applied to the velocity before squaring its norm.
After pairing exchanges the difference of the squared weights is signed. -/
noncomputable section
namespace PeriodicFlow

structure BandWeight (w : RefGrid → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ w k
  mono : ∀ {q k}, frequency q ≤ frequency k → w q ≤ w k
  slope : ∀ {q k}, frequency q ≤ frequency k → w k - w q ≤ frequency k - frequency q

def bandStock (N : ℝ) (u : ℝ → Spectrum) (w : RefGrid → ℝ) (r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset, w k ^ 2 * ‖velocity frequency (u r) k‖ ^ 2

def bandDiss (N : ℝ) (u : ℝ → Spectrum) (w : RefGrid → ℝ) (r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    frequency k ^ 2 * w k ^ 2 * ‖velocity frequency (u r) k‖ ^ 2

def skipRate (N : ℝ) (u : ℝ → Spectrum) (w : RefGrid → ℝ) (h r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    ∑ q ∈ (log_finite N).toFinset with h < frequency q ∧ h < frequency k - frequency q,
      (w k ^ 2 - w q ^ 2) * triExchange (velocity frequency (u r)) k q

end PeriodicFlow
