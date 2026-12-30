import PeriodicFlow.FarBound

/-! Charge selected work W to palinstrophy P and a source load H weighted
by enstrophy Y. The second estimate keeps half the palinstrophy after
allowing a quarter of P in unselected signed work. -/
namespace PeriodicFlow

def CrowdPayRule : Prop :=
  ∀ W Y P H : ℝ, 0 ≤ Y → 0 ≤ P → 0 ≤ H → W^2 ≤ 4 * P * Y * H →
    2*W ≤ P + 4*Y*H

theorem crowd_pay_rule : CrowdPayRule := by
  intro W Y P H hy hp hh rate
  refine (le_abs_self (2*W)).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
  rw [sq_abs]
  linarith only [sq_nonneg (P - 4*Y*H),rate]

def CrowdReserveRule : Prop :=
  ∀ F W Y P H : ℝ, 0 ≤ Y → 0 ≤ P → 0 ≤ H → W^2 ≤ 4 * P * Y * H →
    F ≤ W + P/4 → 2*(F-P)+P/2 ≤ 4*Y*H

theorem crowd_reserve_rule : CrowdReserveRule := by
  intro F W Y P H hy hp hh rate miss
  linarith only [crowd_pay_rule W Y P H hy hp hh rate,miss]

end PeriodicFlow
