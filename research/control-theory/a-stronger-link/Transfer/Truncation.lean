import Transfer.Balance
import Transfer.Pairing

/-! # Cutting both tails

Write d for the progress at the left endpoint. It also equals the unfinished
fraction at the right endpoint. The squared error from starting clean is at
most 2d. The adjoint estimate then bounds the lost output population by 12d. -/
namespace Chain.Shape
noncomputable section

variable {g K F : ℝ} (h : Shape g K F)

theorem left_energy (t : ℝ) :
    (h.ideal.x t)^2 + (h.ideal.a t)^2 = 1 - ramp F t := by
  simp only [ideal,h.source_sq,mul_pow,bell_sq]
  ring

theorem source_lower (t : ℝ) : 1 - ramp F t ≤ h.source t := by
  have H := mul_le_of_le_one_left (ramp_pos F t).le h.qsmall
  have he : (1-ramp F t)^2 ≤ h.source t ^ 2 := by
    rw [h.source_sq, sq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left H _) (sub_pos.mpr (ramp_lt_one F t)).le
  exact le_of_sq_le_sq he (h.source_pos t).le

theorem initial_error {v : Amplitudes} {l : ℝ} (init : Prepared v l) :
    population (difference h.ideal v) l ≤ 2 * ramp F l := by
  obtain ⟨hx,ha,hb,hy⟩ := init
  simp only [population,difference,Pi.sub_apply,hx,ha,hb,hy,sub_zero]
  have hl := h.left_energy l
  have hr : h.ideal.b l ^ 2 + h.ideal.y l ^ 2 ≤ ramp F l := by
    simp only [ideal,mul_pow,bell_sq]
    linarith only [mul_le_of_le_one_left (ramp_pos F l).le h.small]
  have hx' : 1 - ramp F l ≤ h.ideal.x l := h.source_lower l
  linarith only [hl,hr,hx']

private def residual (v : Amplitudes) (t : ℝ) : ℝ :=
  (v.x t)^2+(v.a t)^2+(v.b t)^2

private theorem residual_compare (z w : Amplitudes) (t : ℝ) :
    residual w t ≤ 2*population (difference z w) t + 2*residual z t := by
  simp only [population,difference,residual,Pi.sub_apply]
  linarith only [sq_nonneg (2*z.x t - w.x t), sq_nonneg (2*z.a t - w.a t),
    sq_nonneg (2*z.b t - w.b t), sq_nonneg (z.y t - w.y t)]

private theorem profile_tail (T : ℝ) : residual h.ideal T ≤ 2*ramp F (-T) := by
  have h₁ : h.ideal.b T ^ 2 ≤ 1 - ramp F T := by
    change (h.A*bell F T)^2 ≤ _
    rw [mul_pow,bell_sq]
    exact (mul_le_of_le_one_left
      (mul_nonneg (ramp_pos F T).le (sub_pos.mpr (ramp_lt_one F T)).le) h.small).trans
      (mul_le_of_le_one_left (sub_pos.mpr (ramp_lt_one F T)).le (ramp_lt_one F T).le)
  unfold residual
  rw [h.left_energy, ramp_neg]
  linarith only [h₁]

private theorem first_three (T : ℝ) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F) :
    (h.A*h.ideal.x T)^2 + (h.A*h.ideal.a T)^2 + (h.scale*h.ideal.b T)^2 ≤
      2 * ramp F (-T) := by
  have h₁ : (h.scale*h.ideal.b T)^2 ≤ 1 - ramp F T := by
    change (h.scale*(h.A*bell F T))^2 ≤ _
    rw [← mul_assoc, mul_pow, bell_sq]
    have hs : (h.scale*h.A)^2 ≤ 1 := pow_le_one₀
      (mul_nonneg (h.scale_pos hg hK).le h.positive.le) (h.scale_bound hg hK hF)
    exact (mul_le_of_le_one_left
      (mul_nonneg (ramp_pos F T).le (sub_pos.mpr (ramp_lt_one F T)).le) hs).trans
      (mul_le_of_le_one_left (sub_pos.mpr (ramp_lt_one F T)).le (ramp_lt_one F T).le)
  rw [mul_pow, mul_pow, ← mul_add, h.left_energy, ramp_neg]
  linarith only [h₁, mul_le_of_le_one_left (sub_pos.mpr (ramp_lt_one F T)).le h.small]

private theorem terminal_pairing {v : Amplitudes} {T : ℝ}
    (hg : 0 < g) (hK : 0 < K) (hF : 0 < F) (hr : residual v T ≤ 8*ramp F (-T)) :
    h.dual v T ≤ 5*ramp F (-T) + |v.y T| := by
  have hlast : (h.scale*h.ideal.y T + (1-h.scale*h.A))*v.y T ≤ |v.y T| := by
    have H := h.scale_bound hg hK hF
    have hs := h.scale_pos hg hK
    have ha := h.positive
    have hrp := ramp_pos F T
    have hpos : 0 ≤ h.scale*h.ideal.y T + (1-h.scale*h.A) :=
      add_nonneg (mul_nonneg hs.le (mul_nonneg ha.le hrp.le)) (sub_nonneg.mpr H)
    have hsmall : h.scale*h.ideal.y T + (1-h.scale*h.A) ≤ 1 := by
      change h.scale*(h.A*ramp F T) + _ ≤ _
      linarith only [mul_le_of_le_one_right (mul_nonneg hs.le ha.le) (ramp_lt_one F T).le]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hpos).trans
      (mul_le_of_le_one_left (abs_nonneg _) hsmall)
  unfold dual
  unfold residual at hr
  linarith only [h.first_three T hg hK hF, hr, hlast, sq_nonneg (h.A*h.ideal.x T - v.x T),
    sq_nonneg (h.A*h.ideal.a T - v.a T), sq_nonneg (h.scale*h.ideal.b T - v.b T)]

/-- This lower bound applies to the actual solution initialized exactly at (1,0,0,0). -/
theorem finite_lower {v : Amplitudes} {T : ℝ}
    (hg : 0 < g) (hK : 0 < K) (hF : 0 < F) (hT : 0 ≤ T)
    (init : Prepared v (-T)) (hv : Motion g K h.pumpPulse (stokesPulse F) (-T) T v) :
    limit g K F - 12*ramp F (-T) ≤ (v.y T)^2 := by
  have hlr := neg_le_self hT
  have diff := ((h.ideal_motion (-T) T).contracts hv hlr hg.le).trans (h.initial_error init)
  have tail : residual v T ≤ 8*ramp F (-T) := by
    linarith only [diff,h.profile_tail T,residual_compare h.ideal v T]
  have hp := h.terminal_pairing hg hK hF tail
  rw [h.dual_holds hK hlr hv init] at hp
  have ha : h.A ≤ 1 := le_of_sq_le_sq (by simpa using h.small) zero_le_one
  have h₁ := mul_le_mul_of_nonneg_left (h.source_lower (-T)) h.positive.le
  have h₂ := mul_le_of_le_one_left (ramp_pos F (-T)).le ha
  have h₃ : h.A - 6*ramp F (-T) ≤ |v.y T| := by linarith only [hp,h₁,h₂]
  rw [← h.target, ← sq_abs (v.y T)]
  linarith only [mul_le_mul_of_nonneg_left h₃ h.positive.le, h₂, sq_nonneg (h.A-|v.y T|)]

end
end Chain.Shape
