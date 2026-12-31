import SilentMove.Twist

/-! # Locating the first switch

The coefficient is chosen so that the command begins at the prescribed
edge. A product identity controls the sign throughout the excluded gap. -/

noncomputable section
namespace CircleGate
open Real Set

def ratio (n : ℕ) (A a : ℝ) :=
  (tan (a/2) - tan ((A-n*a)/2)) / (tan (a/2) + tan ((A-n*a)/2))

structure Gap (n : ℕ) (A a : ℝ) : Prop where
  pos : 0 < n
  left : (n:ℝ)*a < A
  right : A ≤ ((n:ℝ)+1)*a
  small : A < π
  large : 0 < A

variable {n : ℕ} {a A b t : ℝ}

theorem Gap.bounds (h : Gap n A a) : 0 < a ∧ a < π := by
  have ha : 0 < a := pos_of_mul_pos_right (h.large.trans_le h.right) (by positivity)
  exact ⟨ha,lt_of_le_of_lt (le_mul_of_one_le_left ha.le (by exact_mod_cast h.pos))
    (h.left.trans h.small)⟩

theorem Gap.parameter (h : Gap n A a) :
    ratio n A a ∈ Ico (0:ℝ) 1 ∧
    (1+ratio n A a)*tan ((A-n*a)/2) = (1-ratio n A a)*tan (a/2) := by
  have ha := h.bounds
  have h₀ : 0 < (A-n*a)/2 := by linarith [h.left]
  have h₁ : (A-n*a)/2 ≤ a/2 := by linarith [h.right]
  have h₂ : a/2 < π/2 := by linarith [ha.2]
  have hp := tan_pos_of_pos_of_lt_pi_div_two h₀ (h₁.trans_lt h₂)
  have he := strictMonoOn_tan.monotoneOn
    ⟨by linarith [pi_pos], h₁.trans_lt h₂⟩ ⟨by linarith [pi_pos],h₂⟩ h₁
  have hd : 0 < tan (a/2) + tan ((A-n*a)/2) := by linarith
  unfold ratio
  refine ⟨⟨div_nonneg (sub_nonneg.mpr he) hd.le, (div_lt_iff₀ hd).mpr (by linarith)⟩,?_⟩
  linear_combination div_mul_cancel₀ (tan (a/2) - tan ((A-n*a)/2)) hd.ne'

theorem Gap.abs_lt (h : Gap n A a) : |ratio n A a| < 1 := by
  rw [abs_of_nonneg h.parameter.1.1]
  exact h.parameter.1.2

def plus (b r v : ℝ) := sin (r+v) + b*sin (r-v)
def minus (b s v : ℝ) := sin (s-v) + b*sin (s+v)

theorem product_eq (hn : 0 < n) (b A t : ℝ) :
    score n b A t =
      -2 * plus b ((A+n*t)/2) (t/2) * minus b ((A-n*t)/2) (t/2) := by
  have h (x y : ℝ) := Real.two_mul_sin_mul_sin x y
  let r := (A+n*t)/2
  let s := (A-n*t)/2
  let v := t/2
  have h₁ := h (r+v) (s-v)
  have h₂ := h (r+v) (s+v)
  have h₃ := h (r-v) (s-v)
  have h₄ := h (r-v) (s+v)
  rw [show r+v-(s-v) = ((n+1:ℕ):ℝ)*t by unfold r v s; push_cast; ring,
    show r+v+(s-v) = A by unfold r v s; ring] at h₁
  rw [show r+v-(s+v) = n*t by unfold r v s; ring,
    show r+v+(s+v) = A+t by unfold r v s; ring,cos_add] at h₂
  rw [show r-v-(s-v) = n*t by unfold r v s; ring,
    show r-v+(s-v) = A-t by unfold r v s; ring,cos_sub] at h₃
  rw [show r-v-(s+v) = ((n-1:ℕ):ℝ)*t by unfold r v s; rw [Nat.cast_sub hn]; push_cast; ring,
    show r-v+(s+v) = A by unfold r v s; ring] at h₄
  unfold score den plus minus
  linear_combination h₁ + b*h₂ + b*h₃ + b^2*h₄

theorem compare_sines {r s v : ℝ} (hb : b ∈ Ico (0:ℝ) 1)
    (hs : 0 ≤ s) (hr : s ≤ r) (hp : r+s < π) (hv : v ∈ Icc 0 (π/2)) :
    minus b s v ≤ plus b r v := by
  have hc : 0 < cos ((r+s)/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have hd : 0 ≤ cos ((r-s)/2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩
  have hu : 0 ≤ cos v := cos_nonneg_of_mem_Icc ⟨by linarith [hv.1,pi_pos],hv.2⟩
  have hw : 0 ≤ sin v := sin_nonneg_of_nonneg_of_le_pi hv.1 (by linarith [hv.2,pi_pos])
  have hg : 0 ≤ sin r - sin s := by
    rw [Real.sin_sub_sin]
    have := sin_nonneg_of_nonneg_of_le_pi (x := (r-s)/2) (by linarith) (by linarith)
    positivity
  have hh : 0 ≤ cos r + cos s := by rw [Real.cos_add_cos]; positivity
  have h₁ := mul_nonneg (mul_nonneg (add_nonneg zero_le_one hb.1) hg) hu
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.2.le) hh) hw
  unfold minus plus
  rw [sin_sub,sin_add,sin_sub,sin_add]
  linarith

theorem second_factor {s v : ℝ} (hs : 0 < cos s) (hv : 0 < cos v) (b : ℝ) :
    minus b s v = ((1+b)*tan s - (1-b)*tan v) * cos s * cos v := by
  rw [minus,sin_sub,sin_add,tan_eq_sin_div_cos,tan_eq_sin_div_cos]
  field_simp
  ring

theorem Gap.edge (h : Gap n A a) : score n (ratio n A a) A a = 0 := by
  have ha := h.bounds
  have h₀ : 0 < cos ((A-n*a)/2) := cos_pos_of_mem_Ioo
    ⟨by linarith [h.left,pi_pos],by linarith [h.right,ha.2]⟩
  have h₁ : 0 < cos (a/2) := cos_pos_of_mem_Ioo
    ⟨by linarith [ha.1,pi_pos],by linarith [ha.2]⟩
  rw [product_eq h.pos,second_factor h₀ h₁,h.parameter.2,sub_self,zero_mul,zero_mul,mul_zero]

theorem Gap.excluded (h : Gap n A a) (ht : t ∈ Icc 0 a) :
    score n (ratio n A a) A t ≤ 0 := by
  let r := (A+n*t)/2
  let s := (A-n*t)/2
  have ha := h.bounds
  have hn := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α := ℝ) n)
  have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht.1
  have h₀ : (A-n*a)/2 ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [h.left,pi_pos],by linarith [h.right,ha.2]⟩
  have h₁ : s ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by unfold s; linarith [h₀.1],by unfold s; linarith [h.small]⟩
  have h₂ : t/2 ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,ha.2]⟩
  have h₃ : a/2 ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [ha.1,pi_pos],by linarith [ha.2]⟩
  have h₄ := strictMonoOn_tan.monotoneOn h₀ h₁ (by unfold s; linarith)
  have h₅ := strictMonoOn_tan.monotoneOn h₂ h₃ (by linarith [ht.2])
  have hm : 0 ≤ minus (ratio n A a) s (t/2) := by
    rw [second_factor (cos_pos_of_mem_Ioo h₁) (cos_pos_of_mem_Ioo h₂)]
    apply mul_nonneg _ (cos_pos_of_mem_Ioo h₂).le
    apply mul_nonneg _ (cos_pos_of_mem_Ioo h₁).le
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr h.parameter.1.2.le)).trans
      (h.parameter.2.symm.le.trans
        (mul_le_mul_of_nonneg_left h₄ (add_nonneg zero_le_one h.parameter.1.1)))
  have hp := compare_sines (s := s) (r := r) (v := t/2) h.parameter.1
    (by unfold s; linarith [h.left]) (by unfold s r; linarith)
    (by unfold s r; linarith [h.small]) ⟨by linarith [ht.1],h₂.2.le⟩
  rw [product_eq h.pos]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hm.trans hp)) hm

end CircleGate
