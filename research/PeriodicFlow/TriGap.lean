import PeriodicFlow.TriExchange

/-! Count each unequal pair once, oriented from smaller weight to larger
weight. The transfer itself retains its sign. -/
namespace PeriodicFlow
open Set

variable {N T t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem tri_gap (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Icc (0:ℝ) T) (w : RefGrid → ℝ) :
    triFlow N z w t = ∑ k ∈ (log_finite N).toFinset,
      ∑ q ∈ (log_finite N).toFinset with w q < w k,
        (w k - w q) * triExchange (velocity frequency (z t)) k q := by
  let S := (log_finite N).toFinset
  let a := velocity frequency (z t)
  let f := fun k q => if w q < w k then (w k - w q) * triExchange a k q else 0
  have pair (k q) : (w k - w q) * triExchange a k q = f k q + f q k := by
    rcases lt_trichotomy (w q) (w k) with h | h | h
    · simp [f, h, h.not_gt]
    · simp [f, h]
    · simp only [f, ite_eq_left h, ite_eq_right h.not_gt, zero_add]
      rw [tri_swap (cut.physical data hn t ht) k q]
      ring
  have rev : (∑ k ∈ S, ∑ q ∈ S, f q k) = ∑ k ∈ S, ∑ q ∈ S, f k q := Finset.sum_comm
  rw [tri_exchange cut data hn ht w]
  simp only [Finset.sum_filter]
  change (1/2) * (∑ k ∈ S, ∑ q ∈ S, (w k - w q) * triExchange a k q) =
    ∑ k ∈ S, ∑ q ∈ S, f k q
  simp only [pair, Finset.sum_add_distrib, rev]
  ring

end PeriodicFlow
