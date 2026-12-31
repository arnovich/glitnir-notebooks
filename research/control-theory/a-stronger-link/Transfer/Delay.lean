import Transfer.Balance

/-! # The right pair starts empty

Define the mismatch D = 2K a − (F + 2g) b. The right pair has population R
and satisfies R′ = F b² + D b. The exact differential inequality below forces
a positive amount of integrated mismatch on a finite window with nonzero
output. A shifted denominator keeps the test function finite at the start. -/
namespace Chain
open Set MeasureTheory
noncomputable section

variable {l r g K F c : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

def mismatch (g K F : ℝ) (z : Amplitudes) (t : ℝ) : ℝ :=
  2*K*z.a t - (F+2*g)*z.b t

private def price (F c l t : ℝ) : ℝ := 4*F / (c * Real.exp (F*(t-l)) - 1)

private theorem denom_pos (hc : 1 < c) (hF : 0 < F) {t : ℝ} (ht : l ≤ t) :
    0 < c * Real.exp (F*(t-l)) - 1 := by
  apply sub_pos.mpr
  exact hc.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hc).le
    (Real.one_le_exp_iff.mpr (mul_nonneg hF.le (sub_nonneg.mpr ht))))

private theorem price_deriv (hc : 1 < c) (hF : 0 < F) {t : ℝ} (ht : l ≤ t) :
    HasDerivAt (price F c l) (-(F*price F c l t) - (price F c l t)^2 / 4) t := by
  have hd := (((((hasDerivAt_id' t).sub_const l).const_mul F).exp).const_mul c).sub_const 1
  refine ((hasDerivAt_const t (4*F)).div hd (denom_pos hc hF ht).ne').congr_deriv ?_
  have hpos := denom_pos hc hF ht
  simp only [price]
  field_simp
  ring

private theorem right_deriv (h : Motion g K p s l r z) (F : ℝ) (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (right z)
      (F*(z.b t)^2 + mismatch g K F z t*z.b t) (Icc l r) t := by
  refine (((h.second t ht).pow 2).add ((h.output t ht).pow 2)).congr_deriv ?_
  unfold mismatch
  ring

private theorem shift_cost (hlr : l ≤ r) (hc : 1 < c) (hF : 0 < F)
    (h : Motion g K p s l r z) (init : Prepared z l) :
    4*F*right z r ≤ (c * Real.exp (F*(r-l)) - 1) * fluence (mismatch g K F z) l r := by
  let R := right z
  let D := mismatch g K F z
  let P := price F c l
  let d := fun t => (-(F*P t) - (P t)^2/4) * R t + P t * (F*(z.b t)^2 + D t*z.b t)
  have he (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt (fun x => P x*R x) (d t) (Icc l r) t :=
    (price_deriv hc hF ht.1).hasDerivWithinAt.mul (right_deriv h F t ht)
  have hP : ContinuousOn P (Icc l r) :=
    fun t ht => (price_deriv hc hF ht.1).continuousAt.continuousWithinAt
  have hD : ContinuousOn D (Icc l r) :=
    (continuousOn_const.mul h.a_cont).sub (continuousOn_const.mul h.b_cont)
  have hR : ContinuousOn R (Icc l r) :=
    fun t ht => (right_deriv h F t ht).continuousWithinAt
  have hd : ContinuousOn d (Icc l r) := by
    have hb := h.b_cont
    unfold d
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    (f := fun x => P x*R x) (f' := d) (hP.mul hR)
    (fun t ht => (he t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hd.intervalIntegrable_of_Icc hlr)
  have hq : ContinuousOn (fun t => (D t)^2) (Icc l r) := fun t ht => (hD t ht).pow 2
  have hm : (∫ t in l..r, d t) ≤ fluence D l r := by
    apply intervalIntegral.integral_mono_on hlr (hd.intervalIntegrable_of_Icc hlr)
      (hq.intervalIntegrable_of_Icc hlr)
    intro t ht
    have hp : 0 ≤ P t := div_nonneg (by positivity) (denom_pos hc hF ht.1).le
    have hr : R t = (z.b t)^2+(z.y t)^2 := rfl
    unfold d
    rw [hr]
    linarith only [sq_nonneg (2*D t-P t*z.b t),sq_nonneg (P t*z.y t),
      mul_nonneg (mul_nonneg hF.le hp) (sq_nonneg (z.y t))]
  have h0 : R l = 0 := by simp [R,right,init.2.2.1,init.2.2.2]
  rw [hi, h0, mul_zero, sub_zero] at hm
  change 4*F/(c * Real.exp (F*(r-l)) - 1) * right z r ≤ _ at hm
  rw [div_mul_eq_mul_div, div_le_iff₀ (denom_pos hc hF hlr), mul_comm (fluence D l r)] at hm
  exact hm

/-- A nonzero transfer in finite time pays for a mismatch between the intermediates. -/
theorem delay (hlr : l ≤ r) (hF : 0 < F) (h : Motion g K p s l r z) (init : Prepared z l) :
    4*F*right z r ≤ (Real.exp (F*(r-l)) - 1) * fluence (mismatch g K F z) l r := by
  let E := Real.exp (F*(r-l))
  let J := fluence (mismatch g K F z) l r
  have he : 0 < E := Real.exp_pos _
  have hj : 0 ≤ J := intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (1 + E*J)
  have hd : 0 < δ := by unfold δ; positivity
  have hb : δ * (1+E*J) = ε := div_mul_cancel₀ _ (by positivity)
  have H := shift_cost hlr (show 1 < 1+δ by linarith) hF h init
  change 4*F*right z r ≤ ((1+δ)*E - 1)*J at H
  change 4*F*right z r ≤ (E-1)*J + ε
  linarith only [hb,H,hd]

end
end Chain
