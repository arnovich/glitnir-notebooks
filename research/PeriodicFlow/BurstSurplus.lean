import PeriodicFlow.BurstRule

/-! The exact work on an enstrophy rise controls a strict surplus.
Retaining Q in the fourth power is essential here. -/
namespace PeriodicFlow

def BurstSurplusRule : Prop :=
  ∀ A Q J : ℝ, 0 < A → 0 ≤ Q →
    (Q+A/4)^4 ≤ 2000000*A^2*J*Q^3 → Q + A < 2000000*A^2*J

theorem burst_surplus_rule : BurstSurplusRule := by
  intro A Q J ha hq work
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hq 3)
  linarith only [work, show 0 < A^4 by positivity, show 0 ≤ A^3*Q by positivity,
    show 0 ≤ A^2*Q^2 by positivity]

end PeriodicFlow
