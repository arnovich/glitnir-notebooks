import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local cost of an enstrophy doubling. The arguments are the upper
enstrophy, local drain, local enstrophy integral, duration and an
upper bound on squared velocity norm. -/
namespace PeriodicFlow

def BurstCostRule : Prop :=
  ∀ a q j Δ e : ℝ, 0 < a → 0 ≤ q → 0 ≤ j →
    (q+a/4)^4 ≤ 2000000*a^2*j*q^3 → j ≤ Δ*a → a*j ≤ 2*e*q →
    a^2 ≤ 512000000*j*q^3 ∧ a ≤ 512000000*Δ*q^3 ∧ a^3 ≤ 1024000000*e*q^4

theorem burst_cost_rule : BurstCostRule := by
  intro a q j Δ e ha hq _ work time energy
  have grow : (a/4)^4 ≤ (q+a/4)^4 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hq) _
  have basic : a^2 ≤ 512000000*j*q^3 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    linarith only [grow,work]
  refine ⟨basic,?_,?_⟩
  · apply le_of_mul_le_mul_left _ ha
    linarith only [basic,mul_le_mul_of_nonneg_right time (pow_nonneg hq 3)]
  · linarith only [mul_le_mul_of_nonneg_left basic ha.le,
      mul_le_mul_of_nonneg_right energy (pow_nonneg hq 3)]

end PeriodicFlow
