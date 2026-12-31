import FullOrbit.VolterraChord

/-! The two half-angle minors controlling the positive part of the
angular filter. No division at a vanishing lag is needed. -/

noncomputable section
namespace FullOrbit.Lambda
open Set Real Chord

def wave (u t : ℝ) := u*ker t - sin t
def plus (u t : ℝ) := max (wave u t) 0
def loss (u : ℝ) := Real.sqrt (1 + u^2) - u
def area (s : ℝ) := s - sin s

lemma cwave (u : ℝ) : Continuous (wave u) := by unfold wave ker; fun_prop
lemma cplus (u : ℝ) : Continuous (plus u) := (cwave u).max continuous_const
lemma carea : Continuous area := by unfold area; fun_prop
lemma cker : Continuous ker := by unfold ker; fun_prop
lemma plus_nn (u x : ℝ) : 0 ≤ plus u x := le_max_right _ _

lemma loss_nn (u : ℝ) : 0 ≤ loss u := by
  have hh := sq_sqrt (show (0:ℝ) ≤ 1 + u^2 by positivity)
  unfold loss
  nlinarith [sqrt_nonneg (1+u^2)]

lemma wave_floor (u t : ℝ) : plus u t - loss u ≤ wave u t := by
  unfold plus
  apply sub_le_iff_le_add.mpr
  apply max_le (le_add_of_nonneg_right (loss_nn u))
  have hh := sq_sqrt (show (0:ℝ) ≤ 1 + u^2 by positivity)
  have he : u*cos t + sin t ≤ √(1+u^2) := by
    have le : (u*cos t + sin t)^2 ≤ 1 + u^2 := by
      have ht := sin_sq_add_cos_sq t
      have e : (u*cos t + sin t)^2 + (u*sin t - cos t)^2 = 1+u^2 := by
        linear_combination (1+u^2)*ht
      linarith [sq_nonneg (u*sin t - cos t)]
    nlinarith [sqrt_nonneg (1+u^2)]
  unfold loss wave ker
  linarith only [he]

private def phase (u t : ℝ) := u * h t - cos (t/2)

private lemma factor (u t : ℝ) : wave u t = 2*h t*phase u t := by
  rw [wave,ker_sq,show sin t = 2*sin (t/2)*cos (t/2) by
    rw [← sin_two_mul,show 2*(t/2)=t by ring]]
  unfold phase h
  ring

private lemma phase_minor (u t s z : ℝ) :
    h s * phase u (t-z) - phase u t * h (s-z) = h z * phase u (t-s) := by
  unfold phase
  have hc : h s*cos ((t-z)/2)-cos (t/2)*h (s-z) = h z*cos ((t-s)/2) := by
    simp only [h,sub_div,cos_sub,sin_sub]
    ring
  linear_combination u*minors t z s - hc

variable {t s z u : ℝ}

/-- The causal source at z costs at most its filtered value at t
times the ratio for a source at zero. -/
theorem wave_bound (ht : t < 2*π) (hs : s ∈ Icc 0 t) (hz : z ∈ Icc 0 s)
    (hu : 0 < wave u t) (he : 0 < wave u (t-s)) :
    ker (s-z)*wave u t ≤ ker s * plus u (t-z) := by
  have pos : ∀ r ∈ Icc (0:ℝ) t, 0 ≤ h r :=
    fun r hr => h_nn hr.1 (hr.2.trans ht.le)
  have a := pos t ⟨hs.1.trans hs.2,le_rfl⟩
  have b := pos s hs
  have c := pos z ⟨hz.1,hz.2.trans hs.2⟩
  have d := pos (t-s) ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩
  have e := pos (s-z) ⟨sub_nonneg.mpr hz.2,by linarith [hs.2,hz.1]⟩
  have hn := pos (t-z) ⟨by linarith [hs.2,hz.2],by linarith [hz.1]⟩
  have pt : 0 ≤ phase u t := by
    rw [factor] at hu
    exact le_of_not_gt (fun h => hu.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) h.le))
  have ps : 0 ≤ phase u (t-s) := by
    have hh := he
    rw [factor] at hh
    exact le_of_not_gt (fun h => hh.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) h.le))
  have h₁ : h t*h (s-z) ≤ h s*h (t-z) := by
    linarith only [minors t z s,mul_nonneg c d]
  have h₂ : h (s-z)*phase u t ≤ h s*phase u (t-z) := by
    linarith only [phase_minor u t s z,mul_nonneg c ps]
  have h₃ := mul_le_mul h₁ h₂ (mul_nonneg e pt) (mul_nonneg b hn)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (ker_nn s))
  rw [ker_sq,ker_sq,factor,factor]
  change 2*h (s-z)^2*(2*h t*phase u t) ≤ 2*h s^2*(2*h (t-z)*phase u (t-z))
  linarith only [h₃]

end FullOrbit.Lambda
