/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.ScaleStep
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified values of the scale function

Comparing derivatives with explicit functions gives rational bounds for
the ratio S(1)/S(4) without numerical integration.
-/

@[expose] public section

open scoped Topology

namespace GimleLean.Probability

/-- Compare two functions vanishing together at zero through their derivatives. -/
private theorem le_of_deriv_le {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h₀ : f 0 = g 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, 0 ≤ x → x ≤ c → f' x ≤ g' x) : f c ≤ g c := by
  have hm : MonotoneOn (fun x => g x - f x) (Set.Icc 0 c) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c)
      (fun x _ => ((hg x).sub (hf x)).continuousAt.continuousWithinAt)
      (fun x _ => ((hg x).sub (hf x)).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact sub_nonneg.mpr (h x hx.1.le hx.2.le)
  have := hm (Set.left_mem_Icc.mpr hc) (Set.right_mem_Icc.mpr hc) hc
  simp only [h₀, sub_self] at this
  linarith

private theorem main_deriv (x : ℝ) : HasDerivAt (fun x => x / 2 * Real.exp (x ^ 2))
    (Real.exp (x ^ 2) / 2 + x ^ 2 * Real.exp (x ^ 2)) x := by
  have h := ((hasDerivAt_id x).div_const 2).fun_mul (((hasDerivAt_id x).fun_pow 2).exp)
  refine h.congr_deriv ?_
  simp
  ring

private theorem exp_series {y : ℝ} (hy : 0 ≤ y) : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem odd_deriv (a b c d x : ℝ) :
    HasDerivAt (fun x : ℝ => a * x + b * x ^ 3 + c * x ^ 5 + d * x ^ 7)
      (a + 3 * b * x ^ 2 + 5 * c * x ^ 4 + 7 * d * x ^ 6) x := by
  have h := ((((hasDerivAt_id x).const_mul a).fun_add (((hasDerivAt_id x).fun_pow 3).const_mul b)).fun_add
    (((hasDerivAt_id x).fun_pow 5).const_mul c)).fun_add (((hasDerivAt_id x).fun_pow 7).const_mul d)
  refine h.congr_deriv ?_
  simp
  ring

theorem cubicScale_one_le : cubicScale 1 ≤ Real.exp 1 / 2 - 153 / 210 := by
  have h := le_of_deriv_le (f := cubicScale) (g := fun x => x / 2 * Real.exp (x ^ 2) -
      (1 / 2 * x + 1 / 6 * x ^ 3 + 1 / 20 * x ^ 5 + 1 / 84 * x ^ 7)) (c := 1)
    cubicScale_hasDerivAt (fun x => (main_deriv x).sub (odd_deriv _ _ _ _ x)) (by simp)
    zero_le_one (fun x _ _ => by
      have := exp_series (sq_nonneg x)
      linarith)
  norm_num at h
  linarith

theorem cubicScale_one_ge : 623 / 1000 ≤ cubicScale 1 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 14 + x ^ 9 / 54)
      (x ^ 2 * (1 + x ^ 2 + (x ^ 2) ^ 2 / 2 + (x ^ 2) ^ 3 / 6)) x := by
    have h := ((((hasDerivAt_id x).fun_pow 3).div_const 3).fun_add
      (((hasDerivAt_id x).fun_pow 5).div_const 5)).fun_add
      (((hasDerivAt_id x).fun_pow 7).div_const 14) |>.fun_add
      (((hasDerivAt_id x).fun_pow 9).div_const 54)
    refine h.congr_deriv ?_
    simp
    ring
  have h := le_of_deriv_le hd cubicScale_hasDerivAt (by simp) zero_le_one fun x _ _ =>
    mul_le_mul_of_nonneg_left (exp_series (sq_nonneg x)) (sq_nonneg x)
  norm_num at h
  linarith

theorem cubicScale_four_ge : 15 / 8 * Real.exp 16 ≤ cubicScale 4 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => (Real.exp (4 * x) - 1) / 8) (Real.exp (4 * x) / 2) x := by
    have h := ((((hasDerivAt_id x).const_mul 4).exp).sub_const 1).div_const 8
    refine h.congr_deriv ?_
    simp
    ring
  have h := le_of_deriv_le (f := fun x => x / 2 * Real.exp (x ^ 2) - (Real.exp (4 * x) - 1) / 8)
    (g := cubicScale) (c := 4) (fun x => (main_deriv x).sub (hd x)) cubicScale_hasDerivAt (by simp)
    (by norm_num) (fun x h₀ h₄ => by
      have : Real.exp (x ^ 2) ≤ Real.exp (4 * x) := Real.exp_le_exp.mpr (by nlinarith)
      linarith)
  norm_num at h
  linarith

theorem cubicScale_four_le : cubicScale 4 ≤ 2 * Real.exp 16 := by
  have h := le_of_deriv_le (f := cubicScale) (c := 4) cubicScale_hasDerivAt main_deriv (by simp)
    (by norm_num) (fun x _ _ => by linarith [Real.exp_pos (x ^ 2)])
  norm_num at h
  exact h

/-- The crossing probability of level four lies between one in 29 million
and one in 26 million. -/
theorem cubicScale_ratio_four : 1 / 29000000 < cubicScale 1 / cubicScale 4 ∧
    cubicScale 1 / cubicScale 4 < 1 / 26000000 := by
  have he : Real.exp 16 = Real.exp 1 ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
  have hl : (8886000 : ℝ) < Real.exp 16 := by
    rw [he]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 16)
  have hu : Real.exp 16 < 8887000 := by
    rw [he]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 16)
      (by norm_num)
  have h₄ := cubicScale_pos (show (0 : ℝ) < 4 by norm_num)
  constructor
  · rw [lt_div_iff₀ h₄]
    linarith [cubicScale_four_le, cubicScale_one_ge]
  · rw [div_lt_iff₀ h₄]
    linarith [cubicScale_four_ge, cubicScale_one_le, Real.exp_one_lt_d9]

end GimleLean.Probability
