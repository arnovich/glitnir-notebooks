import SilentMove.Low

/-! # A one-parameter family of phases -/

noncomputable section
namespace CircleGate
open Real MeasureTheory Metric Set
open scoped ComplexConjugate

def shift (b : ℝ) (z : ℂ) := (z+b)/(1+b*z)
def pulse (n : ℕ) (b A : ℝ) := cut (fun t => wind n (shift b) (point t)) (cos A)
def den (b t : ℝ) := 1 + b^2 + 2*b*cos t
def score (n : ℕ) (b A t : ℝ) := cos A * den b t -
  (cos ((n+1:ℕ)*t) + 2*b*cos (n*t) + b^2*cos ((n-1:ℕ)*t))

variable {b : ℝ} {n : ℕ}

theorem shift_reg (hb : |b| < 1) : regular (shift b) := by
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) (closedBall 0 1) := differentiableOn_id
  have hn := hid.add (differentiableOn_const (b:ℂ))
  have hd := (differentiableOn_const (1:ℂ)).add ((differentiableOn_const (b:ℂ)).mul hid)
  refine hn.div hd ?_
  intro z hz h
  have hw : ‖(b:ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by simpa [mem_closedBall] using hz)).trans_lt hb
  change 1 + (b:ℂ)*z = 0 at h
  have he : (b:ℂ)*z = -1 := by linear_combination h
  simp [he] at hw

theorem denom (t : ℝ) : Complex.normSq (1+(b:ℂ)*point t) = den b t := by
  have he : (point t).re = cos t := Complex.exp_ofReal_mul_I_re _
  have hn : (point t).re^2 + (point t).im^2 = 1 := by
    have hw := Complex.normSq_eq_norm_sq (point t)
    rw [point_norm,one_pow,Complex.normSq_apply] at hw
    simpa [pow_two] using hw
  rw [Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,den,← he]
  linear_combination b^2 * hn

theorem den_pos (hb : |b| < 1) (t : ℝ) : 0 < den b t := by
  have h : |b*cos t| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  unfold den
  nlinarith [neg_le_abs (b*cos t),sq_pos_of_pos (sub_pos.mpr hb),sq_abs b]

theorem shift_norm (hb : |b| < 1) (n : ℕ) (t : ℝ) :
    ‖wind n (shift b) (point t)‖ = 1 := by
  have hz : (point t + b) = point t * conj (1+(b:ℂ)*point t) := by
    rw [map_add,map_one,map_mul,Complex.conj_ofReal,mul_add,mul_one,mul_left_comm,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,point_norm]
    simp
  have hp : ‖1+(b:ℂ)*point t‖ ≠ 0 := by
    intro he
    have hh := den_pos hb t
    rw [← denom,Complex.normSq_eq_norm_sq,he] at hh
    simp at hh
  rw [wind,shift,norm_mul,norm_pow,point_norm,one_pow,one_mul,norm_div,hz,norm_mul,
    point_norm,one_mul,RCLike.norm_conj,div_self hp]

theorem score_eq (hn : 0 < n) (hb : |b| < 1) (A t : ℝ) :
    score n b A t =
      (cos A - (wind n (shift b) (point t)).re) * den b t := by
  let z := point t
  have he : wind n (shift b) z * (den b t : ℂ) =
      z^(n+1) + 2*b*z^n + (b:ℂ)^2*z^(n-1) := by
    have hp : (den b t : ℂ) ≠ 0 := by exact_mod_cast (den_pos hb t).ne'
    have h₁ : z * conj z = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,point_norm]; simp
    have h₂ : z^n * conj z = z^(n-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn,pow_succ,mul_assoc,h₁,mul_one]
    have h₃ : Complex.normSq (1+(b:ℂ)*z) = den b t := denom t
    rw [wind,shift,div_eq_mul_inv,Complex.inv_def,h₃,Complex.ofReal_inv,map_add,map_one,
      map_mul,Complex.conj_ofReal,mul_assoc,mul_assoc,mul_assoc,inv_mul_cancel₀ hp,pow_succ]
    linear_combination (b:ℂ)*z^n*h₁ + (b:ℂ)^2*h₂
  have h := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.add_re,
    ← Complex.ofReal_pow,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,add_zero,mul_zero,
    z,power_re] at h
  rw [score,sub_mul]
  linear_combination h

end CircleGate
