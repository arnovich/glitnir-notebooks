import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dissipation for one Fourier coefficient. Comparing a weighted displacement with
a scalar primitive avoids differentiating the norm of the mode at a zero. -/

namespace PeriodicFlow

open Set MeasureTheory

/-- An exponential weight removes the linear decay, including at modes that vanish. -/
theorem mode_balance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z h : ℝ → E) (d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hz : ContinuousOn z (Icc 0 t)) (hh : ContinuousOn h (Icc 0 t))
    (deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt z (h s - d • z s) s) :
    ‖z t‖ + (∫ s in (0 : ℝ)..t, d * ‖z s‖) ≤ ‖z 0‖ + (∫ s in (0 : ℝ)..t, ‖h s‖) := by
  let f := fun s => Real.exp (d * s) • z s
  let g := fun s => Real.exp (d * s) * ‖h s‖
  let b := fun s => Real.exp (-(d * s)) * (‖z 0‖ + ∫ r in (0 : ℝ)..s, g r)
  have fc : ContinuousOn f (Icc 0 t) := by unfold f; fun_prop
  have gc : ContinuousOn g (Icc 0 t) := by unfold g; fun_prop
  have ic : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, g r) (Icc 0 t) := by
    simpa only [uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval'
      (gc.intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
  have bc : ContinuousOn b (Icc 0 t) := by unfold b; fun_prop
  have fd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      HasDerivAt f (Real.exp (d * s) • h s) s := by
    have H := (((hasDerivAt_id' s).const_mul d).exp).smul (deriv s hs)
    simp only [mul_one, smul_sub, smul_smul, sub_add_cancel] at H
    exact H
  have major (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : ‖z s‖ ≤ b s := by
    have sub := Icc_subset_Icc (le_refl (0 : ℝ)) hs.2
    have sub' := Ioo_subset_Ioo (le_refl (0 : ℝ)) hs.2
    have disp : ‖f s - f 0‖ ≤ ∫ r in (0 : ℝ)..s, g r := by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le hs.1 (fc.mono sub)
        (fun r hr => (fd r (sub' hr)).differentiableAt.differentiableWithinAt) _
        ((gc.mono sub).intervalIntegrable_of_Icc hs.1)
      refine Filter.Eventually.of_forall fun r hr => ?_
      rw [(fd r (sub' hr)).deriv, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have bound := (norm_le_norm_sub_add (f s) (f 0)).trans
      (add_le_add_left disp ‖f 0‖)
    unfold b
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm, add_comm]
    simpa [f, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using bound
  have bd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      HasDerivAt b (‖h s‖ - d * b s) s := by
    have ider := intervalIntegral.integral_hasDerivAt_right
      ((gc.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((gc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (gc.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have H := ((((hasDerivAt_id' s).const_mul d).neg).exp).mul (ider.const_add ‖z 0‖)
    convert H using 1
    unfold b
    change _ = _ + _ * (Real.exp (d * s) * ‖h s‖)
    simp only [Pi.neg_apply]
    rw [← mul_assoc (Real.exp (-(d * s))), ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  have dci : IntervalIntegrable (fun s => d * b s) volume 0 t :=
    (continuousOn_const.mul bc).intervalIntegrable_of_Icc ht
  have hic := hh.norm.intervalIntegrable_of_Icc (μ := volume) ht
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht bc bd (hic.sub dci)
  have b0 : b 0 = ‖z 0‖ := by simp [b]
  rw [b0, intervalIntegral.integral_sub hic dci] at eq
  have cmp := intervalIntegral.integral_mono_on ht
    ((continuousOn_const.mul hz.norm).intervalIntegrable_of_Icc ht) dci
    (fun s hs => mul_le_mul_of_nonneg_left (major s hs) hd)
  exact (add_le_add (major t (right_mem_Icc.mpr ht)) cmp).trans (by linarith only [eq])

end PeriodicFlow
