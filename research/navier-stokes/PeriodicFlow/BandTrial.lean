import PeriodicFlow.BandAction

/-! Reconstruction of the finite three-dimensional trial from the real walk sums. -/
noncomputable section
namespace PeriodicFlow
open Real

def stripTrial (a : ℝ) (n : ℕ) (t : ℝ) : Spectrum :=
  stripField (fun j => shearSum a n j t)

def stripSource (a : ℝ) (n : ℕ) (t : ℝ) : Spectrum :=
  stripField (fun j => shearAction a (shearSum a n) j t - lastAction a n j t)

theorem strip_initial (a : ℝ) (n : ℕ) :
    stripTrial a n 0 = axisWave 1 2 1 (1/a^2) := by
  funext k
  by_cases hk : inStrip k ∧ k 0 = 0
  · obtain ⟨h,hx⟩ := hk
    have hr := strip_rate h
    simp [hx,bandRate] at hr
    have hf : frequency k = 1 := by rcases hr with h | h <;> linarith [frequency_nonneg k]
    have hz := h.2
    have e : k = axisKey 1 (k 1) := by
      ext i
      fin_cases i <;> simp [axisKey,hx,hz]
    have ne : axisKey 1 1 ≠ axisKey 1 (-1) := by decide +kernel
    rw [stripTrial,stripField,ite_eq_left h,shear_sum_initial,stripUnit,hf]
    conv_rhs => rw [e]
    ext i
    rcases h.1 with h | h <;> by_cases hi : i = 2 <;>
      simp [axisWave,axisMode,ne,ne.symm,PiLp.smul_apply,Complex.real_smul,hx,h,hi,
        EuclideanSpace.single,div_eq_mul_inv,Complex.inv_I]
  have off (j : ℤ) (hj : j = 1 ∨ j = -1) : k ≠ axisKey 1 j := by
    rintro rfl
    apply hk
    rcases hj with rfl | rfl <;> simp [inStrip,axisKey]
  rw [axisWave,Pi.add_apply,axisMode,axisMode,ite_eq_right (off _ (.inl rfl)),
    ite_eq_right (off _ (.inr rfl)), add_zero]
  unfold stripTrial stripField
  split
  next h =>
    have hx : k 0 ≠ 0 := fun eq => hk ⟨h,eq⟩
    have hy : k 1 ≠ 0 := by rcases h.1 with h | h <;> simp [h]
    simp [shear_sum_initial,hx,hy]
  rfl

theorem strip_finite (a : ℝ) (n : ℕ) :
    FiniteTrial (stripKeys (n+1)) (stripTrial a n) (stripSource a n) := by
  have hc (j : ℤ) : Continuous (shearSum a n j) :=
    continuous_iff_continuousAt.mpr fun t => (shear_sum_deriv a n j t).continuousAt
  have hl (j : ℤ) : Continuous (lastAction a n j) := by
    have h₁ := walk_cont a n (j+1)
    have h₂ := walk_cont a n (j-1)
    unfold lastAction shearAction signedTerm
    fun_prop
  constructor
  · intro t
    apply strip_support
    intro j hj
    exact shear_sum_off_band a n j (by simp only [bandKeys,Finset.mem_Icc] at *; omega) t
  · intro t
    apply strip_support
    intro j hj
    have hv (l : ℤ) (h : l ∉ bandKeys n) := shear_sum_off_band a n l h t
    rw [residual_off_band a n j hj t,shearAction,hv (j+1) (by
      simp only [bandKeys,Finset.mem_Icc] at *; omega), hv (j-1) (by
      simp only [bandKeys,Finset.mem_Icc] at *; omega)]
    ring
  · intro k
    unfold stripTrial stripField
    by_cases h : inStrip k <;> simp only [h,↓reduceIte] <;> fun_prop
  · intro k
    unfold stripSource stripField shearAction
    by_cases h : inStrip k <;> simp only [h,↓reduceIte] <;> fun_prop
  intro k t
  by_cases h : inStrip k
  · simp only [stripTrial,stripSource,stripField,h,↓reduceIte,strip_rate h,smul_smul,
      ← sub_smul]
    exact (shear_sum_deriv a n (k 0*k 1) t).smul_const (stripUnit k)
  simp only [stripTrial,stripSource,stripField,h,↓reduceIte,smul_zero,sub_zero]
  exact hasDerivAt_const _ _

theorem strip_defect (a : ℝ) (n : ℕ) (t : ℝ) :
    residualDefect (orderPath a (stripTrial a n) t) (stripSource a n t) =
    stripField (fun j => lastAction a n j t) := by
  have off (k : RefGrid) (hk : k ∉ ({axisKey 0 1, axisKey 0 (-1)} : Finset RefGrid)) :
      axisWave 0 1 1 a k = 0 := by simpa using (axis_trial 0 1 a).support 0 k hk
  have v : Vertical (stripTrial a n t) := strip_vertical _
  have mix := mixed_flux (velocity_series off)
    (velocity_series ((strip_finite a n).support t)) (exp (-t)) 1
  rw [one_smul, shear_flux_zero, v.flux_zero, smul_zero, smul_zero, zero_add,
    add_zero, mul_one] at mix
  rw [residualDefect,orderPath,order_vel_add,order_vel_scale,mix]
  change exp (-t) • drivenCross (axisWave 0 1 1 a)
    (stripField (fun j => shearSum a n j t)) - _ = _
  rw [strip_action a t (shearSum a n)]
  funext k
  simp only [Pi.sub_apply,stripSource,stripField]
  split <;> simp [sub_smul]

end PeriodicFlow
