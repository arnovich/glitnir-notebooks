import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Localize the growth of enstrophy by absorbing the high frequencies
in the viscous term. The boundary 500 D = K is allowed. -/
namespace PeriodicFlow

def LogPackRule : Prop :=
  ∀ D S L P F K E : ℝ, 0 ≤ D → 0 ≤ L → 0 ≤ P → L ≤ S →
    F^2 ≤ 500*S*D*P → K*(S-L)+E ≤ P → 500*D ≤ K → 2*(F-P)+E ≤ 500*D*L

theorem log_pack_rule : LogPackRule := by
  intro D S L P F K E hd hc hp hl conv tail low
  have high := (add_le_add_left
    (mul_le_mul_of_nonneg_right low (sub_nonneg.mpr hl)) E).trans tail
  rcases hp.eq_or_lt with h|pos
  · subst P
    have hz : F = 0 := by nlinarith only [conv,sq_nonneg F]
    rw [hz,sub_zero,mul_zero]
    linarith only [high,mul_nonneg hd (sub_nonneg.mpr hl),mul_nonneg hd hc]
  apply le_of_mul_le_mul_left _ pos
  linarith only [sq_nonneg (P-F),conv,mul_le_mul_of_nonneg_right high pos.le]

end PeriodicFlow
