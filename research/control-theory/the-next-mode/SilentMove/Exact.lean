import SilentMove.Curve
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Closed form and an exact one-percent example -/
noncomputable section
namespace SilentMove
open Real Set CircleGate

theorem ratio_sine {n : ℕ} {a A : ℝ} (h : Gap n A a) :
    ratio n A a = sin (((n+1:ℝ)*a-A)/2) / sin ((A-(n-1:ℝ)*a)/2) := by
  have ha := h.bounds
  have h₀ : 0 < cos ((A-n*a)/2) := cos_pos_of_mem_Ioo
    ⟨by linarith [h.left,pi_pos],by linarith [h.right,ha.2]⟩
  have h₁ : 0 < cos (a/2) := cos_pos_of_mem_Ioo
    ⟨by linarith [ha.1,pi_pos],by linarith [ha.2]⟩
  have he := second_factor h₀ h₁ (ratio n A a)
  rw [h.parameter.2,sub_self,zero_mul,zero_mul,minus,
    show (A-n*a)/2 - a/2 = -(((n+1:ℝ)*a-A)/2) by ring,sin_neg,
    show (A-n*a)/2 + a/2 = (A-(n-1:ℝ)*a)/2 by ring] at he
  have hp := sin_pos_of_pos_of_lt_pi (x := (A-(n-1:ℝ)*a)/2)
    (by linarith [h.left,ha.1]) (by linarith [h.right,ha.2])
  exact (eq_div_iff hp.ne').mpr (by linarith)

/-- Every value from the new floor to the absolute ceiling is attained. -/
theorem one_percent_exact :
    residuals 3 π (101/100 * (5*π/3)) =
      Icc ((2*sin (π/15)/sin (11*π/120))^2) 4 := by
  have h : Gap 3 (π/2) (19*π/120) := by
    constructor <;> norm_num <;> linarith [pi_pos]
  have he := range_gap h
  rw [ratio_sine h,Real.sin_pi_div_two,mul_one,mul_one,
    show turn-2*(π/2) = π by unfold turn; ring,
    show duration (19*π/120) = 101/100*(5*π/3) by unfold duration turn; ring,
    show (((3:ℕ):ℝ)+1)*(19*π/120)-π/2 = 2*(π/15) by norm_num; ring,
    show π/2-(((3:ℕ):ℝ)-1)*(19*π/120) = 2*(11*π/120) by norm_num; ring,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  norm_num at he
  simpa only [mul_div_assoc] using he

private theorem bounds {l x u : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) (hy : x ≤ u) (hu : u ≤ 1) :
    l-u^3/6 ≤ sin x ∧ sin x ≤ u-l^3/6+u^5/100 := by
  have hp := hl.trans hx
  have hb := (abs_le.mp (sin_bound (x := x)
    (by rw [abs_of_nonneg hp]; exact hy.trans hu))).2
  rw [abs_of_nonneg hp] at hb
  constructor
  · linarith [sin_ge_sub_cube hp,pow_le_pow_left₀ hp hy 3]
  linarith [pow_le_pow_left₀ hl hx 3,pow_le_pow_left₀ hp hy 5]

theorem one_percent_bracket : 1.464 < (2:ℝ)*sin (π/15)/sin (11*π/120) ∧
    (2:ℝ)*sin (π/15)/sin (11*π/120) < 1.465 := by
  have hx := bounds (l := 3.141592/15) (x := π/15) (u := 3.141593/15)
    (by norm_num) (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num)
  have hy := bounds (l := 11*3.141592/120) (x := 11*π/120) (u := 11*3.141593/120)
    (by norm_num) (by linarith [pi_gt_d6]) (by linarith [pi_lt_d6]) (by norm_num)
  have hp := sin_pos_of_pos_of_lt_pi (x := 11*π/120) (by positivity) (by linarith [pi_pos])
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

end SilentMove
