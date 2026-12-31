/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.Stepped

@[expose] public section

namespace GimleLean.Probability

/-- The cubic drift step cannot stretch the gap inside a fixed box when the step is small. -/
theorem cubic_step_nonexpanding {a b M h : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hh : 0 ≤ h) (hsmall : h * (3 * M ^ 2) ≤ 1) :
    |(a - h * a ^ 3) - (b - h * b ^ 3)| ≤ |a - b| := by
  have ha₂ := sq_le_sq.mpr (ha.trans (le_abs_self M))
  have hb₂ := sq_le_sq.mpr (hb.trans (le_abs_self M))
  have hlo : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith only [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
  have hhi : a ^ 2 + a * b + b ^ 2 ≤ 3 * M ^ 2 := by
    nlinarith only [sq_nonneg (a - b), ha₂, hb₂]
  have hpos := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hhi hh).trans hsmall)
  rw [show (a - h * a ^ 3) - (b - h * b ^ 3) =
      (a - b) * (1 - h * (a ^ 2 + a * b + b ^ 2)) by ring,
    abs_mul, abs_of_nonneg hpos]
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (mul_nonneg hh hlo))

end GimleLean.Probability
