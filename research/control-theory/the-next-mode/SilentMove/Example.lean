import SilentMove.Delay
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A one percent extension

A move of distance π that cancels modes 1 and 2 needs time 5π/3. Even
allowing one percent longer forces a substantial response at mode 3.
-/
noncomputable section
namespace SilentMove
open Real Set

theorem extra_percent {u : ℝ → ℝ} (hu : Command (101/100 * (5*π/3)) u)
    (hq : Quiet 3 u) (hd : distance u = π) :
    C u 3 ≤ -13/10 := by
  let a := 19*π/120
  have hl := Real.pi_gt_d2
  have hr := Real.pi_lt_d2
  have hp : 0 < a := by unfold a; positivity
  have ha : (47:ℝ)/100 ≤ sin a := by
    have ha₁ : a ≤ 1/2 := by unfold a; linarith
    have ha₂ : 497/1000 ≤ a := by unfold a; linarith
    linarith [sin_ge_sub_cube hp.le,pow_le_pow_left₀ hp.le ha₁ 3]
  have hb : (99:ℝ)/100 ≤ sin (3*a) := by
    rw [show 3*a = π/2 - π/40 by unfold a; ring,sin_pi_div_two_sub]
    have h : π/40 ≤ 1/10 := by linarith
    linarith [pow_le_pow_left₀ (by positivity) h 2,
      one_sub_sq_div_two_le_cos (x := π/40)]
  have he : 0 ≤ cos (3*a) := cos_nonneg_of_mem_Icc (by unfold a; constructor <;> linarith)
  have hc : price 3 a ≤ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left (sin_le_one (3*a))
      (show 0 ≤ 1+cos a by linarith [neg_one_le_cos a])
    unfold price
    norm_num
    linarith [cos_le_one a,mul_nonneg (show 0 ≤ sin a by linarith) he]
  have hT : 101/100*(5*π/3) = duration a := by unfold duration a turn; ring
  rw [hT] at hu
  have h := delay (n := 3) (by decide) hp (by norm_num; unfold a; linarith) hu hq
  rw [hd,show turn - 2*((↑(3:ℕ):ℝ)*a) - π = π/20 by norm_num [turn,a]; ring] at h
  norm_num at h
  by_contra! hbad
  have h₁ : (68:ℝ)/100 ≤ C u 3 + 2*sin (3*a) := by linarith
  linarith [mul_le_mul ha h₁ (by norm_num) (by linarith),
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ π/20)]

end SilentMove
