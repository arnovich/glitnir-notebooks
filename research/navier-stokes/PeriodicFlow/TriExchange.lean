import PeriodicFlow.LogEnergy
import PeriodicFlow.ResidenceFlux

noncomputable section
namespace PeriodicFlow
/-- Signed work of the projected nonlinearity against the weighted velocity. -/
def triFlow (N : ℝ) (z : ℝ → Spectrum) (w : RefGrid → ℝ) (t : ℝ) :=
  let v := velocity frequency (z t)
  let F := velocity frequency (flux refDirection v)
  ∑ k ∈ (log_finite N).toFinset, w k * inner ℝ (v k) (F k)

end PeriodicFlow

/-! Pairing each ordered transfer with its reverse cancels the common
weight. No positivity or monotonicity of the weights is required. -/
namespace PeriodicFlow
open Set

variable {N T t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

/-- The factor one half accounts for both orders of each pair. -/
theorem tri_exchange (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Icc (0:ℝ) T) (w : RefGrid → ℝ) :
    triFlow N z w t = (1/2) * ∑ k ∈ (log_finite N).toFinset,
      ∑ q ∈ (log_finite N).toFinset, (w k - w q) *
        triExchange (velocity frequency (z t)) k q := by
  let S := (log_finite N).toFinset
  let a := velocity frequency (z t)
  have phys : PhysicalData a := cut.physical data hn t ht
  have off (k : RefGrid) (hk : k ∉ S) : a k = 0 := by
    have outside := lt_of_not_ge (fun h : frequency k ≤ N => hk ((log_finite N).mem_toFinset.mpr h))
    simp [a, velocity, cut.support t ht k outside]
  have rev : (∑ k ∈ S, ∑ q ∈ S, w q * triExchange a k q) =
      -∑ k ∈ S, ∑ q ∈ S, w k * triExchange a k q := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
    rw [tri_swap phys q k, mul_neg]
  change (∑ k ∈ S, w k * inner ℝ (a k) (velocity frequency (flux refDirection a) k)) =
    (1/2) * ∑ k ∈ S, ∑ q ∈ S, (w k - w q) * triExchange a k q
  conv_lhs => simp only [tri_row phys S off, Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [rev]
  ring

end PeriodicFlow
