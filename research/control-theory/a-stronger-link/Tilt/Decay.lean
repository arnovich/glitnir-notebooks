import Tilt.Bounds

/-! # Tails uniform in the offset

After one time unit a diagonal quadratic form in C and E decreases
at least exponentially. A simpler inverse-time bound suffices to pass
continuity in the shooting parameter through the infinite-time limit. -/
namespace Chain.Tilt
open Set
noncomputable section

def energy (z : Point) : ℝ := (z 2)^2+100*(z 3)^2

def drift (d : ℝ) (z : Point) : ℝ :=
  -2*(z 1-d)*(z 2)^2 - 200*(z 1+d)*(z 3)^2 -
    2*(101*z 0-198)*z 2*z 3

theorem positive (z : Point) : 0 ≤ energy z := by unfold energy; positivity

theorem small_p (z : Point) : p z^2 ≤ 2*energy z := by
  unfold p energy
  linear_combination sq_nonneg (z 2+z 3) + 198 * sq_nonneg (z 3)

theorem small_s (z : Point) : s z^2 ≤ 2*energy z := by
  unfold s energy
  linear_combination sq_nonneg (z 2-z 3) + 198 * sq_nonneg (z 3)

private theorem comparison {d : ℝ} {z : Point} (hd : Small d)
    (hr : 2-1/50 ≤ z 0 ∧ z 0 ≤ 2+1/50) (hl : 1/2 ≤ z 1) :
    drift d z ≤ -(energy z)/5 := by
  have a : 0 ≤ 101*z 0-198 := by linarith only [hr.1]
  have b : 101*z 0-198 ≤ 7 := by linarith only [hr.2]
  have h₁ : 0 ≤ 2*(z 1-d)-1/5-7/10 := by linarith only [hl,(abs_le.mp hd).2]
  have h₂ : 0 ≤ 200*(z 1+d)-20-70 := by linarith only [hl,(abs_le.mp hd).1]
  unfold energy drift
  linear_combination (z 2)^2*h₁ + (z 3)^2*h₂ + ((z 2)^2/10+10*(z 3)^2)*b +
    ((101*z 0-198)/10) * sq_nonneg (z 2+10*z 3)

namespace Shot

variable {d e t l r : ℝ} {w : Path} (q : Shot d e w)
include q

theorem lower_rate (t : ℝ) :
    HasDerivAt (fun t => U (w t)) (-(p (w t))^2) t := by
  refine ((q.rates t 0).sub (q.rates t 1)).congr_deriv ?_
  simp [field,p]
  ring

theorem upper_rate (t : ℝ) :
    HasDerivAt (fun t => V (w t)) ((s (w t))^2) t := by
  refine ((q.rates t 0).add (q.rates t 1)).congr_deriv ?_
  simp [field,s]
  ring

theorem u_mono (hlr : l ≤ r) : U (w r) ≤ U (w l) :=
  decreases hlr q.lower_rate (fun _ _ => neg_nonpos.mpr (sq_nonneg _))

theorem v_mono (hlr : l ≤ r) : V (w l) ≤ V (w r) :=
  increases hlr q.upper_rate (fun _ _ => sq_nonneg _)

theorem energy_rate (t : ℝ) :
    HasDerivAt (fun t => energy (w t)) (drift d (w t)) t := by
  refine (((q.rates t 2).pow 2).add (((q.rates t 3).pow 2).const_mul 100)).congr_deriv ?_
  simp [field,drift]
  ring

theorem decay (ht : 1 ≤ t) : drift d (w t) ≤ -(energy (w t))/5 :=
  comparison q.small (q.offset (zero_le_one.trans ht)) (q.late ht)

theorem tail (ht : 1 ≤ t) : (t-1)*energy (w t) ≤ 300 := by
  have H := decreases ht (fun x =>
    ((((hasDerivAt_id' x).sub_const 1).mul (q.energy_rate x)).sub
      ((q.d_rate x).const_mul 100))) (by
        intro x hx
        have h := q.decay hx.1
        have hu : drift d (w x) ≤ 0 := by linarith only [h,positive (w x)]
        have hn := sub_nonneg.mpr hx.1
        simp only [energy]
        linear_combination (x-1)*hu + 99*sq_nonneg (w x 2))
  simp only [Pi.mul_apply,Pi.sub_apply] at H
  linarith only [H,q.d_le (zero_le_one.trans ht),q.d_pos (show (0:ℝ) ≤ 1 by norm_num)]

theorem u_tail (hl : 1 ≤ l) (hlr : l ≤ r) :
    U (w l)-10*energy (w l) ≤ U (w r) := by
  have H := increases hlr (fun x =>
    (q.lower_rate x).sub ((q.energy_rate x).const_mul 10)) (by
      intro x hx
      linear_combination 10 * q.decay (hl.trans hx.1) + small_p (w x))
  simp only [Pi.sub_apply] at H
  linarith only [H,positive (w r)]

theorem v_tail (hl : 1 ≤ l) (hlr : l ≤ r) :
    V (w r) ≤ V (w l)+10*energy (w l) := by
  have H := decreases hlr (fun x =>
    (q.upper_rate x).add ((q.energy_rate x).const_mul 10)) (by
      intro x hx
      linear_combination 10 * q.decay (hl.trans hx.1) + small_s (w x))
  simp only [Pi.add_apply] at H
  linarith only [H,positive (w r)]

end Shot
end
end Chain.Tilt
