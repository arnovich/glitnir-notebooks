import PeriodicFlow.FarBound

/-! Scalar estimates for removing a collection of frequency pairs from signed
transfer. The absolute work W bounds the loss F-G, while the load B and
energy E determine the fraction c of the dissipative rate P that it costs. -/
namespace PeriodicFlow

def FanAbsorbRule : Prop :=
  ∀ W B E P c : ℝ, 0 ≤ W → 0 ≤ P → 0 ≤ c → W^2 ≤ 4 * B * E * P^2 →
    4 * B * E ≤ c^2 → W ≤ c * P

theorem fan_absorb_rule : FanAbsorbRule := by
  intro W B E P c hw hp hc rate cap
  apply (sq_le_sq₀ hw (mul_nonneg hc hp)).mp
  rw [mul_pow]
  exact rate.trans (mul_le_mul_of_nonneg_right cap (sq_nonneg P))

def FanSplitRule : Prop :=
  ∀ F G P a c : ℝ, (a+c)*P < F → F-G ≤ c*P → a*P < G

theorem fan_split_rule : FanSplitRule := by
  intro F G P a c rise loss
  rw [add_mul] at rise
  exact (lt_sub_iff_add_lt.mpr rise).trans_le (sub_le_comm.mp loss)

end PeriodicFlow
