import PeriodicFlow.BurstCost
import PeriodicFlow.BurstOctave
import PeriodicFlow.BurstSurplus

/-! A quantitative alternative for a complete rise. Keep the drain
inside the fourth power when comparing a dyadic cap with a proposed
budget. The strict inequality uses the positive fourth power of A. -/
namespace PeriodicFlow
open Set

def BurstThresholdRule : Prop :=
  ∀ A Q J B : ℝ, 0 < A → 0 ≤ Q →
    (Q+A/4)^4 ≤ 2000000*A^2*J*Q^3 → A^2*J ≤ 4096*B^2*Q →
    A < (8192000000*B^2 - 1)*Q

theorem burst_threshold_of_surplus (surplus : BurstSurplusRule) : BurstThresholdRule := by
  intro A Q J B ha hq work cap
  linarith only [surplus A Q J ha hq work,cap]

theorem burst_threshold_rule : BurstThresholdRule :=
  burst_threshold_of_surplus burst_surplus_rule

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t A : ℝ}

/-- The budget P is arbitrary. Taking P to be the drain over the full
horizon rules out any crossing satisfying both the cap and the size test. -/
theorem burst_more_than_budget (rule : BurstThresholdRule)
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 < A)
    (low : viscRate (2^n) u s = A/2) (high : viscRate (2^n) u t = A)
    (range : ∀ r ∈ Icc s t, A/2 ≤ viscRate (2^n) u r ∧ viscRate (2^n) u r ≤ A)
    {L B P : ℝ} (hl : 0 < L) (hb : 0 < B)
    (small : L^2*mass Z^2 ≤ A/4)
    (cap : ∀ r ∈ Icc s t, ∀ m : ℕ, 32*B*(2^m*L) < A →
      criticalBand (2^n) (2^m*L) (2*(2^m*L)) u r ≤ B)
    (size : (8192000000*B^2 - 1)*P ≤ A) :
    P < farDrain (2^n) u t - farDrain (2^n) u s := by
  have loss := burst_dyadic_loss cut data hs st ht ha range hl hb small cap
  have work := burst_crossing_work cut data hs st ht ha low high range
  have nonneg := sub_nonneg.mpr (drain_mono cut hs st ht)
  have cost := rule _ _ _ _ ha nonneg work loss
  have pos : 0 < 8192000000*B^2 - 1 := pos_of_mul_pos_left (ha.trans cost) nonneg
  exact lt_of_mul_lt_mul_left (size.trans_lt cost) pos.le

end PeriodicFlow
