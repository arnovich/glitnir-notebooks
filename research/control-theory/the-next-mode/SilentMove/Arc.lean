import SilentMove.Geometry

/-! # The attainable moments

The cut is measurable. It leaves the entire stipulated gap empty.
All sine coefficients vanish by reflection. The cosine coefficients
through the first remaining mode reduce to those of a single arc. -/

noncomputable section
namespace CircleGate
open Real MeasureTheory Set

variable {n : ℕ} {a A b t : ℝ}

theorem pulse_eq (hn : 0 < n) (hb : |b| < 1) (A t : ℝ) :
    pulse n b A t = if 0 < score n b A t then 1 else 0 := by
  unfold pulse cut under
  simp only [score_eq hn hb, mul_pos_iff_of_pos_right (den_pos hb t),sub_pos]

theorem reflect (hn : 0 < n) (hb : |b| < 1) (A t : ℝ) :
    pulse n b A (2*π-t) = pulse n b A t := by
  rw [pulse_eq hn hb,pulse_eq hn hb]
  have he : score n b A (2*π-t) = score n b A t := by
    simp only [score,den,mul_sub,cos_nat_mul_two_pi_sub,cos_two_pi_sub]
  rw [he]

theorem integrable (hn : 0 < n) (hb : |b| < 1) (A : ℝ) :
    IntervalIntegrable (pulse n b A) volume 0 (2*π) := by
  have he : pulse n b A = {t | 0 < score n b A t}.indicator (fun _ => 1) := by
    ext t
    rw [pulse_eq hn hb]
    rfl
  have hs : Continuous (score n b A) := by unfold score den; fun_prop
  have hm := measurableSet_lt (measurable_const (a := (0:ℝ))) hs.measurable
  have hi : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 (2*π) := intervalIntegrable_const
  rw [he]
  exact ⟨hi.1.indicator hm,hi.2.indicator hm⟩

theorem Gap.support (h : Gap n A a) (ht : t ∈ Icc 0 (2*π))
    (he : pulse n (ratio n A a) A t ≠ 0) : t ∈ Ioo a (2*π-a) := by
  constructor
  · by_contra! hle
    rw [pulse_eq h.pos h.abs_lt] at he
    simp [not_lt.mpr (h.excluded ⟨ht.1,hle⟩)] at he
  · by_contra! hle
    rw [← reflect h.pos h.abs_lt,pulse_eq h.pos h.abs_lt] at he
    have hu := h.excluded (t := 2*π-t) ⟨by linarith [ht.2],by linarith⟩
    simp [not_lt.mpr hu] at he

theorem sine_zero (hn : 0 < n) (hb : |b| < 1) (A : ℝ) (j : ℕ) :
    (∫ t in (0:ℝ)..(2*π), pulse n b A t * sin (j*t)) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 2*π)
    (fun t => pulse n b A t * sin (j*t)) (2*π)
  simp only [reflect hn hb,mul_sub,sin_nat_mul_two_pi_sub,mul_neg,
    intervalIntegral.integral_neg,sub_self,sub_zero] at h
  linarith

theorem mean_eq (hn : 0 < n) (hb : |b| < 1) (A : ℝ) :
    (∫ t in (0:ℝ)..(2*π), pulse n b A t) =
      ∫ t in (0:ℝ)..(2*π), if cos t < cos A then (1:ℝ) else 0 := by
  have h := zeroth hn (shift_reg hb) (shift_norm hb n) (cos A)
  simpa [coef,cut,under,pulse,point,Complex.exp_ofReal_mul_I_re] using h

theorem cosine_eq {j : ℕ} (hj : 0 < j) (hjn : j ≤ n) (hb : |b| < 1) (A : ℝ) :
    coef (pulse n b A) j =
      (if j = n then b else 0) * (∫ t in (0:ℝ)..(2*π),
        (if cos t < cos A then (1:ℝ) else 0) * cos t) := by
  have h := positive hj hjn (shift_reg hb) (shift_norm hb n) (cos A)
  have hz : (shift b 0).re = b := by simp [shift]
  rw [hz] at h
  simpa [pulse,coef,cut,under,point,Complex.exp_ofReal_mul_I_re] using h

end CircleGate
