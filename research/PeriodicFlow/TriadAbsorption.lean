import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Charge a mode's signed incoming work to its viscosity and a
quadratic expression in its projected convolution. -/
namespace PeriodicFlow

def TriadAbsorbRule : Prop :=
  ∀ r v m F : ℝ, 0 < r → F ≤ v*m → 2*r*F ≤ r^3*v^2 + m^2/r

theorem triad_absorb_rule : TriadAbsorbRule := by
  intro r v m F hr cap
  rw [← sub_le_iff_le_add', le_div_iff₀ hr]
  linarith only [sq_nonneg (m-r^2*v),mul_le_mul_of_nonneg_left cap (sq_nonneg r)]

end PeriodicFlow
