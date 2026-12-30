import MissingBit

/-! # Rational bounds for exponential decay

Divide the argument by eight so that the six-term Taylor estimate applies
on the unit interval. The lower polynomial stays nonnegative there, so
taking eighth powers preserves both inequalities.
-/

namespace OneBit
open Set
noncomputable section

/-- Lower estimate for exp(−x) on [0,8]. -/
def lo (x : ℝ) : ℝ :=
  let u := x / 8
  (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 -
    u ^ 6 * 7 / (720 * 6)) ^ 8

/-- Upper estimate for exp(−x) on [0,8]. -/
def hi (x : ℝ) : ℝ :=
  let u := x / 8
  (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 +
    u ^ 6 * 7 / (720 * 6)) ^ 8

theorem lo_nonneg (x : ℝ) : 0 ≤ lo x := by
  unfold lo
  positivity

theorem hi_nonneg (x : ℝ) : 0 ≤ hi x := by
  unfold hi
  positivity

/-- Group the lower estimate into nonnegative terms of orders zero, two and four. -/
private theorem unit_bounds {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let p := 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120
    let d := u ^ 6 * 7 / (720 * 6)
    0 ≤ p - d ∧ p - d ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ p + d := by
  have ha : |-u| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2
  have estimate := Real.exp_bound ha (n := 6) (by decide)
  rw [abs_neg, abs_of_nonneg hu.1, abs_le] at estimate
  norm_num [Finset.sum_range_succ, Nat.factorial] at estimate
  refine ⟨?_, by linarith [estimate.1], by linarith [estimate.2]⟩
  have h2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have low := mul_nonneg (sq_nonneg u) (show 0 ≤ 1 / 2 - u / 6 by linarith [hu.2])
  have high := mul_nonneg (show 0 ≤ u ^ 4 by positivity)
    (show 0 ≤ 1 / 24 - u / 120 - u ^ 2 * 7 / (720 * 6) by linarith [hu.2])
  linarith only [hu.2, low, high]

private theorem rescale (x : ℝ) : Real.exp (-(x / 8)) ^ 8 = Real.exp (-x) := by
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

theorem lo_le {x : ℝ} (hx : x ∈ Icc 0 8) : lo x ≤ Real.exp (-x) := by
  have h := unit_bounds (show x / 8 ∈ Icc (0 : ℝ) 1 by constructor <;> linarith [hx.1, hx.2])
  exact (pow_le_pow_left₀ h.1 h.2.1 8).trans_eq (rescale x)

theorem le_hi {x : ℝ} (hx : x ∈ Icc 0 8) : Real.exp (-x) ≤ hi x := by
  have h := unit_bounds (show x / 8 ∈ Icc (0 : ℝ) 1 by constructor <;> linarith [hx.1, hx.2])
  exact (rescale x).symm.trans_le (pow_le_pow_left₀ (Real.exp_nonneg _) h.2.2 8)

end
end OneBit
