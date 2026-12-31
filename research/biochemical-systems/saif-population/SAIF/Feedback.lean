import SAIF.Model

/-! # A lower bound for feedback and a linear term

After clearing the positive denominator we need a quadratic to stay
nonnegative. Its discriminant is negative at both ends of the interval
for $q$. The original inequality is affine in $q$, so interpolation
gives the bound on the entire interval.
-/

namespace SAIF

/-- Complete the square after multiplying by the positive feedback denominator. -/
private theorem feedback_endpoint {p : State} (hz : 0 ≤ p 3) {a b : ℝ} (ha : 0 < a)
    (hd : (b + a * kappa)^2 ≤ 4 * a * (4 / 5 * alpha * kappa)) :
    b ≤ 4 / 5 * control p + a * p 3 := by
  have pos : 0 < kappa + p 3 := add_pos_of_pos_of_nonneg kappa_pos hz
  rw [control, ← mul_div_assoc, div_add' _ _ _ pos.ne', le_div_iff₀ pos]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * a by exact mul_pos (by norm_num) ha)
  linarith only [sq_nonneg (2 * a * p 3 + a * kappa - b), hd]

/-- Uniform lower bound for the weighted supply term in the controller estimate. -/
theorem feedback_payment {p : State} (hz : 0 ≤ p 3) {q : ℝ} (h0 : 0 ≤ q) (h4 : q ≤ 22 / 5) :
    (4 / 5 : ℝ) * control p + (68 / 25 * (91 / 50 + 4 / 5 * q)) * p 3 ≥
      247 / 125 + 29 / 250 * q := by
  have left : 247 / 125 ≤ 4 / 5 * control p + (68 / 25 * (91 / 50)) * p 3 :=
    feedback_endpoint hz (by norm_num) (by norm_num [alpha, kappa])
  have right : 247 / 125 + 29 / 250 * (22 / 5) ≤
      4 / 5 * control p + (68 / 25 * (91 / 50 + 4 / 5 * (22 / 5))) * p 3 :=
    feedback_endpoint hz (by norm_num) (by norm_num [alpha, kappa])
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr h4),
    mul_le_mul_of_nonneg_left right h0]

end SAIF
