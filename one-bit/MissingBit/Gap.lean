import MissingBit.Model

/-! # How much separation does the extra demand force?

The minimum removal per unit of demand over the band is 10/13. The
largest possible opposing term is 1.062 times the width of the band.
These estimates apply even if the two histories have already separated
before the observation window begins.
-/

namespace MissingBit
open Set

/-- Cross multiplication gives a uniform bound all the way to k = 1/20. -/
theorem removal_floor (p : Plant) {α m : ℝ} (hα : 1881 / 2000 ≤ α) (hm : 4 / 5 ≤ m) :
    1881 / 2600 ≤ removal p α m := by
  have hm0 : 0 ≤ m := by linarith
  apply (le_div_iff₀ (show 0 < 1 + p.k * m from
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.hk.1 hm0))).mpr
  linarith [mul_le_mul_of_nonneg_right p.hk.2 hm0, mul_le_mul_of_nonneg_right hα hm0]

/-- Supply cancels exactly, leaving a loss times the difference and the extra removal. -/
theorem gap_identity (p : Plant) (α v : ℝ) (x y : State) (hs : x 0 = y 0) (he : x 2 = y 2) :
    field p 0 v x 3 - field p α v y 3 =
      removal p α (y 3) - (p.b + growth p y) * (x 3 - y 3) := by
  change p.a * x 2 - (p.b + growth p x) * x 3 - removal p 0 (x 3) -
    (p.a * y 2 - (p.b + growth p y) * y 3 - removal p α (y 3)) = _
  have g : growth p x = growth p y := by unfold growth; rw [hs, he]
  have zero : removal p 0 (x 3) = 0 := by simp [removal]
  rw [g, he, zero]
  ring

theorem gap_rate (p : Plant) {α : ℝ} (hα : 1881 / 2000 ≤ α) (v : ℝ) (x y : State)
    (hs : x 0 = y 0) (he : x 2 = y 2) (hy : Physical y)
    (hxmax : x 3 ≤ 6 / 5) (hymin : 4 / 5 ≤ y 3) :
    19413 / 65000 ≤ field p 0 v x 3 - field p α v y 3 := by
  rw [gap_identity p α v x y hs he]
  have g := growth_bounds p hy
  have gap : x 3 - y 3 ≤ 2 / 5 := by linarith
  have tilt := mul_le_mul_of_nonneg_left gap
    (by linarith [g.1, p.hb.1] : 0 ≤ p.b + growth p y)
  linarith [p.hb.2, g.2, removal_floor p hα hymin]

end MissingBit
