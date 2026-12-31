import LongWind.NearGeometry

/-! The two-interval deficit is at most two thirds of the target deficit.
The target deficit is at least cubic in the excess time parameter. -/

noncomputable section
namespace LongWind.Near
open Set Real

variable {h : ℝ}

lemma cubic (hh : h ∈ Icc 0 (π/2)) : h^3 ≤ value h := by
  have ha := hh.1
  have hl : 2*h/π ≤ 1 := (div_le_one pi_pos).mpr (by linarith [hh.2])
  have hu := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    (show π/4 ∈ Icc 0 π by constructor <;> linarith [pi_pos])
    (sub_nonneg.mpr hl) (show 0 ≤ 2*h/π by positivity) (by ring)
  simp only [smul_eq_mul,sin_zero,mul_zero,zero_add,sin_pi_div_four] at hu
  rw [show 2*h/π*(π/4) = h/2 by field_simp; ring] at hu
  have h₁ : 2*(h/π)^2 ≤ sin (h/2)^2 := by
    have hs := pow_le_pow_left₀ (by positivity) hu 2
    rw [show (2*h/π*(√2/2))^2 = 2*(h/π)^2 by
      rw [mul_pow,div_pow,div_pow,sq_sqrt (by norm_num)]
      ring] at hs
    exact hs
  have h₂ : 32*(h/π)^3 ≤ value h := by
    have hc := cos_two_mul_eq_one_sub (h/2)
    rw [show 2*(h/2)=h by ring] at hc
    rw [value,hc]
    have hs := mul_le_sin ha hh.2
    have hm := mul_le_mul hs h₁ (by positivity)
      (sin_nonneg_of_nonneg_of_le_pi ha (by linarith [hh.2]))
    calc
      _ = 8*(2/π*h*(2*(h/π)^2)) := by ring
      _ ≤ 8*(sin h*sin (h/2)^2) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = _ := by ring
  refine le_trans ?_ h₂
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hp : π^3 ≤ 32 := by linarith [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 3]
  linarith [mul_le_mul_of_nonneg_left hp (pow_nonneg ha 3)]

private lemma polynomial {x : ℝ} (hx : 3/4 ≤ x^2) (ha : 0 ≤ x) (hb : x ≤ 1) :
    9*x ≤ (4*x^2-1)*(4-(4*x^3-3*x)) := by
  have h₁ : 0 ≤ 4*x^4 + 4*x^3 - 4*x - 1 := by
    linarith [mul_le_mul_of_nonneg_left hx ha,pow_le_pow_left₀ (by norm_num) hx 2]
  linarith [mul_nonneg (sub_nonneg.mpr hb) h₁]

lemma ratio (hh : h ∈ Icc 0 (π/2)) :
    4*sin (2*h/3)^3 ≤ 2*value h/3 := by
  let u := h/3
  have ht : 0 ≤ u := by unfold u; linarith [hh.1]
  have hu : u ≤ π/6 := by unfold u; linarith [hh.2]
  have hs := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have hc : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have hq : 3/4 ≤ cos u^2 := by
    rw [← sq_cos_pi_div_six]
    exact pow_le_pow_left₀ (cos_nonneg_of_mem_Icc
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
      (cos_le_cos_of_nonneg_of_le_pi ht (by linarith [pi_pos]) hu) 2
  have hi : 9*sin (2*h/3) ≤ 2*sin h*(4-cos h) := by
    have he : sin h = sin u*(4*cos u^2-1) := by
      have hw := sin_three_mul u
      rw [show 3*u = h by unfold u; ring] at hw
      linarith [congrArg (fun x : ℝ => sin u*x) (sin_sq_add_cos_sq u)]
    have he' := cos_three_mul u
    rw [show 3*u = h by unfold u; ring] at he'
    rw [he,he',show 2*h/3 = 2*u by unfold u; ring,sin_two_mul]
    linarith [mul_le_mul_of_nonneg_left (polynomial hq hc (cos_le_one u)) hs]
  have hw := sin_three_mul (2*h/3)
  rw [show 3*(2*h/3) = 2*h by ring,sin_two_mul h] at hw
  unfold value
  linarith

end LongWind.Near
