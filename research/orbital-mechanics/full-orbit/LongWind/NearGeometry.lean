import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import LongWind.Obstruction

/-!
# The best two-interval response in the circular clock

A pair has total length 2π and half-gap s. Its loss of cosine moment
in the direction 2h cannot exceed 2 sin(s) (1−cos(2h−s)). This function
has a maximum at s=2h/3 and there is a pair attaining the resulting
bound. These statements concern the circular comparison clock.
-/

noncomputable section
namespace LongWind.Near
open Set Real

def deadline (h : ℝ) := 2*π + 4*h
def value (h : ℝ) := 4*sin h*(1-cos h)
def deficit (h s : ℝ) := 2*sin s*(1-cos (2*h-s))

variable {h s a b c d : ℝ}

lemma slope (h s : ℝ) :
    HasDerivAt (deficit h) (2*(cos s-cos (2*h-2*s))) s := by
  convert ((hasDerivAt_sin s).const_mul 2).mul
    (((hasDerivAt_id' s).const_sub (2*h)).cos.const_sub 1) using 1
  · rfl
  rw [show 2*h-2*s = (2*h-s)-s by ring,cos_sub]
  ring

lemma deficit_bound (hh : h ∈ Icc 0 (π/2)) (hs : s ∈ Icc 0 (2*h)) :
    deficit h s ≤ 4*sin (2*h/3)^3 := by
  have he : deficit h (2*h/3) = 4*sin (2*h/3)^3 := by
    rw [deficit,show 2*h-2*h/3 = 2*(2*h/3) by ring,cos_two_mul_eq_one_sub]
    ring
  rw [← he]
  have c : Continuous (deficit h) := by unfold deficit; fun_prop
  have f : Differentiable ℝ (deficit h) := fun x => (slope h x).differentiableAt
  rcases lt_trichotomy s (2*h/3) with hl | rfl | hr
  · obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope (deficit h) hl c.continuousOn f.differentiableOn
    rw [(slope h t).deriv,eq_div_iff (sub_pos.mpr hl).ne'] at eq
    have hc := cos_le_cos_of_nonneg_of_le_pi (hs.1.trans ht.1.le)
      (show 2*h-2*t ≤ π by linarith [hs.1,ht.1,hh.2]) (by linarith [ht.2])
    linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hl.le)]
  · exact le_rfl
  obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope (deficit h) hr c.continuousOn f.differentiableOn
  rw [(slope h t).deriv,eq_div_iff (sub_pos.mpr hr).ne'] at eq
  have hb : |2*h-2*t| ≤ t := by
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,hs.2]
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [ht.2,hs.2,hh.2]) hb
  rw [cos_abs] at hc
  linarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hr.le)]

lemma harmonic_floor (hh : h ∈ Icc 0 (π/2)) (t : Times (deadline h) a b c d)
    (e : b-a+(d-c) = 2*π) :
    -(4*sin (2*h/3)^3) ≤ harmonic (a-2*h) (b-2*h) (c-2*h) (d-2*h) := by
  let s := (c-b)/2
  have he := t.end_le
  unfold deadline at he
  have hs : s ∈ Icc 0 (2*h) := by
    unfold s
    constructor <;> linarith [t.gap,t.start]
  have hz : |a+s-2*h| ≤ 2*h-s := by
    unfold s
    rw [abs_le]
    constructor <;> linarith [t.start]
  have hu := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hs.1,hh.2]) hz
  rw [cos_abs] at hu
  have hv := sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2,hh.2])
  have hi := deficit_bound hh hs
  unfold deficit at hi
  rw [harmonic,show d-2*h = a+2*s-2*h+2*π by unfold s; linarith,sin_add_two_pi,
    show sin (b-2*h) - sin (a-2*h) + (sin (a+2*s-2*h) - sin (c-2*h)) =
      (sin (a+2*s-2*h) - sin (a-2*h)) - (sin (c-2*h)-sin (b-2*h)) by ring,
    sin_sub_sin,sin_sub_sin,show (a+2*s-2*h-(a-2*h))/2 = s by ring,
    show (a+2*s-2*h+(a-2*h))/2 = a+s-2*h by ring,
    show (c-2*h-(b-2*h))/2 = s by unfold s; ring]
  linarith [mul_le_mul_of_nonneg_left hu hv,
    mul_le_of_le_one_right hv (cos_le_one ((c-2*h+(b-2*h))/2))]

theorem attains (hh : h ∈ Icc 0 (π/2)) :
    ∃ a b c d, Times (deadline h) a b c d ∧ b-a+(d-c) = 2*π ∧
      harmonic (a-2*h) (b-2*h) (c-2*h) (d-2*h) = -(4*sin (2*h/3)^3) := by
  refine ⟨0,4*h/3,8*h/3,2*π+4*h/3,?_,by ring,?_⟩
  · unfold deadline
    constructor <;> linarith [hh.1,hh.2]
  rw [harmonic,show 4*h/3-2*h = -(2*h/3) by ring,show 8*h/3-2*h = 2*h/3 by ring,
    show 2*π+4*h/3-2*h = -(2*h/3)+2*π by ring,sin_add_two_pi,
    show 0-2*h = -(3*(2*h/3)) by ring,sin_neg,sin_neg,sin_three_mul]
  ring

end LongWind.Near
