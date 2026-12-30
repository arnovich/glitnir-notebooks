import PeriodicFlow.CubicBudget
import PeriodicFlow.CubicPath
import PeriodicFlow.SplitTrial
import PeriodicFlow.ExponentialBounds
noncomputable section
namespace PeriodicFlow
set_option maxRecDepth 8192

/-- At the split h, v and u enclose exp(-h) from below and above. -/
def CubicPass (m n p l d e x h u v y : ℝ) : Prop :=
  let C₁ := tailCost m n p 0 1 - tailCost m n p h v
  let D₁ := tailLoss l d e 0 1 - tailLoss l d e h v
  0 < h ∧ h ≤ 256 ∧ 0 ≤ u ∧ 1 ≤ u * (1 + h/256)^256 ∧
  0 ≤ v ∧ v ≤ (1 - h/256)^256 ∧
  C₁ < 256 ∧ x + D₁ < y * (1 - C₁/256)^256 ∧ 0 ≤ y ∧ y < 1 ∧
  SupportPass y (tailLoss l d e h u) (tailCost m n p h u)

private theorem exp_below {c : ℝ} (hc : c ≤ 256) :
    (1 - c/256)^256 ≤ Real.exp (-c) := by
  have bound := support_exp_lower (c := -c) 256 (by decide) (by norm_num; linarith only [hc])
  simpa only [Nat.cast_ofNat, neg_div, ← sub_eq_add_neg] using bound

theorem cubic_advance {x y C D : ℝ} (cap : C < 256)
    (test : x + D < y * (1 - C/256)^256) (hy : 0 ≤ y) :
    (x+D) * Real.exp C ≤ y := by
  rw [← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv y, ← Real.exp_neg]
  exact test.le.trans (mul_le_mul_of_nonneg_left (exp_below cap.le) hy)

end PeriodicFlow
