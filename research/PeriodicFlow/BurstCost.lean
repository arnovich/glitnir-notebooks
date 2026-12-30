import PeriodicFlow.BurstFlux
import PeriodicFlow.BurstRule
import PeriodicFlow.WideGapEstimate

/-! Any complete rise from A/2 to A must pay for its enstrophy gain
and all viscous losses on the same interval. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t A : ℝ}

theorem burst_crossing_work (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 < A)
    (low : viscRate (2^n) u s = A/2) (high : viscRate (2^n) u t = A)
    (range : ∀ r ∈ Icc s t, A/2 ≤ viscRate (2^n) u r ∧ viscRate (2^n) u r ≤ A) :
    let Q := farDrain (2^n) u t - farDrain (2^n) u s
    let J := viscLoss (2^n) u t - viscLoss (2^n) u s
    (Q+A/4)^4 ≤ 2000000*A^2*J*Q^3 := by
  have work := burst_full_work cut data hs st ht ha.le (fun r hr => (range r hr).2)
  have cont : ContinuousOn (residenceTransfer (2^n) u) (Icc 0 T) := band_flow_cont cut frequency
  have int := intervalIntegral.integral_interval_sub_left
    ((cont.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (μ := volume) (hs.trans st))
    ((cont.mono (Icc_subset_Icc le_rfl (st.trans ht))).intervalIntegrable_of_Icc hs)
  rw [wide_balance (cut.shorten ht) (hs.trans st),
    wide_balance (cut.shorten (st.trans ht)) hs,low,high] at int
  rw [← int] at work
  refine le_trans (le_of_eq ?_) work
  ring

/-- Two independent lower bounds on the local palinstrophy Q, one from
the duration of the rise, the other from the initial energy. -/
theorem burst_crossing_cost (rule : BurstCostRule)
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 < A)
    (low : viscRate (2^n) u s = A/2) (high : viscRate (2^n) u t = A)
    (range : ∀ r ∈ Icc s t, A/2 ≤ viscRate (2^n) u r ∧ viscRate (2^n) u r ≤ A) :
    let Q := farDrain (2^n) u t - farDrain (2^n) u s
    let J := viscLoss (2^n) u t - viscLoss (2^n) u s
    A^2 ≤ 512000000*J*Q^3 ∧ A ≤ 512000000*(t-s)*Q^3 ∧ A^3 ≤ 1024000000*mass Z^2*Q^4 := by
  obtain ⟨hj,hq,duration,energy⟩ := burst_loss cut data hs st ht ha range
  exact rule _ _ _ _ _ ha hq hj (burst_crossing_work cut data hs st ht ha low high range)
    duration energy

end PeriodicFlow
