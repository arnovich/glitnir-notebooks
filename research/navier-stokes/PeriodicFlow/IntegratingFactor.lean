import PeriodicFlow.ResidenceFlux

/-! Scale a differential inequality by the exponential of the unused
prefix allowance. This factor stays at least one, regardless of the sign
of the instantaneous rate or the final prefix. -/
namespace PeriodicFlow
open Set MeasureTheory

theorem twice_factor {T U : ℝ} {d v p f : ℝ → ℝ}
    (ht : 0 ≤ T) (cd : ContinuousOn d (Icc 0 T)) (cv : ContinuousOn v (Icc 0 T))
    (cp : ContinuousOn p (Icc 0 T)) (cf : ContinuousOn f (Icc 0 T))
    (deriv : ∀ t ∈ Ioo (0:ℝ) T, HasDerivAt d (v t) t)
    (hd : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ d t) (hp : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ p t)
    (bal : ∀ t ∈ Icc (0:ℝ) T, v t + p t / 2 ≤ (1 + d t) * f t)
    (cap : ∀ t ∈ Icc (0:ℝ) T, (∫ r in (0:ℝ)..t, f r) ≤ U) :
    (∫ r in (0:ℝ)..T, p r) ≤ 2 * (1 + d 0) * Real.exp U := by
  let E := fun t => Real.exp (U - ∫ r in (0:ℝ)..t, f r)
  let Y := fun t => (1 + d t) * E t
  let y := fun t => v t * E t + (1 + d t) * (E t * -f t)
  have cE : ContinuousOn E (Icc 0 T) := by
    have c := intervalIntegral.continuousOn_primitive_interval'
      (cf.intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rw [uIcc_of_le ht] at c
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.sub c)
  have cY : ContinuousOn Y (Icc 0 T) := (continuousOn_const.add cd).mul cE
  have cy : ContinuousOn y (Icc 0 T) :=
    (cv.mul cE).add ((continuousOn_const.add cd).mul (cE.mul cf.neg))
  have dy (t : ℝ) (mem : t ∈ Ioo (0:ℝ) T) : HasDerivAt Y (y t) t := by
    have de : HasDerivAt E (E t * -f t) t :=
      ((intervalIntegral.integral_hasDerivAt_right
        ((cf.mono (Icc_subset_Icc le_rfl mem.2.le)).intervalIntegrable_of_Icc mem.1.le)
        ((cf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t mem)
        (cf.continuousAt (Icc_mem_nhds mem.1 mem.2))).const_sub U).exp
    exact ((deriv t mem).const_add 1).mul de
  have slope (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) : p t ≤ -2 * y t := by
    have one : 1 ≤ E t := Real.one_le_exp_iff.mpr (sub_nonneg.mpr (cap t mem))
    unfold y
    linarith only [mul_le_mul_of_nonneg_right (bal t mem) (zero_le_one.trans one),
      mul_le_mul_of_nonneg_left one (hp t mem)]
  have i := cy.intervalIntegrable_of_Icc (μ := volume) ht
  have paid := intervalIntegral.integral_mono_on ht (cp.intervalIntegrable_of_Icc ht)
    (i.const_mul (-2)) slope
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht cY dy i] at paid
  have pos : 0 ≤ Y T := mul_nonneg (add_nonneg zero_le_one (hd T ⟨ht,le_rfl⟩))
    (Real.exp_pos _).le
  have zero : Y 0 = (1 + d 0) * Real.exp U := by simp [Y,E]
  linarith only [paid,pos,zero]

end PeriodicFlow
