import Pair.Residual

/-! # What time costs with two finite drives

The input discrepancy cannot vanish in finite time with positive output.
A scalar integrating factor compares its integral to the displacement
2(1−x) of the source. It is first shifted away from a singularity at
the left endpoint. -/

namespace Chain
open Set
noncomputable section

variable {l r g K F M c m : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

theorem Motion.available (hz : Motion g K p s l r z) (hg : 0 < g) (iz : Prepared z l)
    {t : ℝ} (ht : t ∈ Icc l r) : (z.a t)^2+(z.y t)^2 ≤ 2*(1-z.x t) := by
  have sub := Icc_subset_Icc (le_refl l) ht.2
  have h : Motion g K p s l t z :=
    ⟨fun x hx => (hz.input x (sub hx)).mono sub,fun x hx => (hz.first x (sub hx)).mono sub,
      fun x hx => (hz.second x (sub hx)).mono sub,fun x hx => (hz.output x (sub hx)).mono sub⟩
  have a : 0 ≤ fluence z.a l t := intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have b : 0 ≤ fluence z.b l t := intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have H := h.loss ht.1
  obtain ⟨ix,ia,ib,iy⟩ := iz
  simp only [population,ix,ia,ib,iy] at H
  linarith only [H,sq_nonneg (z.b t),sq_nonneg (1-z.x t),mul_nonneg hg.le a,
    mul_nonneg hg.le b]

namespace Startup

private def multiplier (M l δ t : ℝ) : ℝ :=
  2*M/((1+δ)*Real.exp (2*M*(t-l))-1)

variable {δ : ℝ}

private theorem den (hd : 0 < δ) (hM : 0 < M) {t : ℝ} (hlt : l ≤ t) :
    0 < (1+δ)*Real.exp (2*M*(t-l))-1 := by
  have a := Real.one_le_exp_iff.mpr (mul_nonneg (show 0 ≤ 2*M by positivity)
    (sub_nonneg.mpr hlt))
  exact sub_pos.mpr ((lt_add_of_pos_right _ hd).trans_le
    (le_mul_of_one_le_right (by positivity) a))

private theorem slope (hd : 0 < δ) (hM : 0 < M) {t : ℝ} (hlt : l ≤ t) :
    HasDerivAt (multiplier M l δ)
      (-2*M*multiplier M l δ t-(multiplier M l δ t)^2) t := by
  have h := (((((hasDerivAt_id' t).sub_const l).const_mul (2*M)).exp).const_mul
    (1+δ)).sub_const 1
  have hpos := den hd hM hlt
  refine ((hasDerivAt_const t (2*M)).div h hpos.ne').congr_deriv ?_
  unfold multiplier
  field_simp
  ring

private theorem comparison {P α a x : ℝ} (hM : 0 < M) (hP : 0 ≤ P)
    (ha : a^2 ≤ 2*(1-x)) :
    (-2*M*P-P^2)*(2*(1-x)) + P*(2*(α*a)) ≤ (α-M*a)^2 := by
  linear_combination (2*M*P+P^2) * ha + sq_nonneg (α-M*a-P*a)

private theorem shifted (hlr : l ≤ r) (hd : 0 < δ) (hM : 0 < M) (hg : 0 < g)
    (hp : Continuous p) (hz : Motion g K p s l r z) (iz : Prepared z l) :
    2*M*(z.y r)^2 ≤ ((1+δ)*Real.exp (2*M*(r-l))-1)*fluence (misfit M p z) l r := by
  let W := multiplier M l δ
  let R := fun t => 2*(1-z.x t)
  let d := fun t => (-2*M*W t-(W t)^2)*R t + W t*(2*(p t*z.a t))
  have hR (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt R (2*(p t*z.a t)) (Icc l r) t :=
    (((hz.input t ht).const_sub 1).const_mul 2).congr_deriv (by ring)
  have he (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt (fun t => W t*R t) (d t) (Icc l r) t :=
    (slope hd hM ht.1).hasDerivWithinAt.mul (hR t ht)
  have cw : ContinuousOn W (Icc l r) :=
    fun t ht => (slope hd hM ht.1).continuousAt.continuousWithinAt
  have cr : ContinuousOn R (Icc l r) := fun t ht => (hR t ht).continuousWithinAt
  have cd : ContinuousOn d (Icc l r) := by
    have ca := hz.a_cont
    unfold d
    fun_prop
  have cm : ContinuousOn (fun t => (misfit M p z t)^2) (Icc l r) :=
    (hp.continuousOn.sub (continuousOn_const.mul hz.a_cont)).pow 2
  have hi : (∫ t in l..r, d t) ≤ fluence (misfit M p z) l r := by
    apply intervalIntegral.integral_mono_on hlr (cd.intervalIntegrable_of_Icc hlr)
      (cm.intervalIntegrable_of_Icc hlr)
    intro t ht
    exact comparison hM (div_nonneg (by positivity) (den hd hM ht.1).le)
      (by linarith only [hz.available hg iz ht,sq_nonneg (z.y t)])
  have h0 : R l = 0 := by simp [R,iz.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr (f := fun t => W t*R t)
    (cw.mul cr) (fun t ht => (he t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) (cd.intervalIntegrable_of_Icc hlr),h0,mul_zero,sub_zero] at hi
  unfold W multiplier at hi
  rw [div_mul_eq_mul_div,div_le_iff₀ (den hd hM hlr),mul_comm (fluence _ _ _)] at hi
  have hr : (z.y r)^2 ≤ R r := by
    unfold R
    linarith only [hz.available hg iz (right_mem_Icc.mpr hlr),sq_nonneg (z.a r)]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans hi

/-- The nonzero output itself forces a positive integrated discrepancy. -/
theorem launch (hlr : l ≤ r) (hM : 0 < M) (hg : 0 < g)
    (hp : Continuous p) (hz : Motion g K p s l r z) (iz : Prepared z l) :
    2*M*(z.y r)^2 ≤ (Real.exp (2*M*(r-l))-1)*fluence (misfit M p z) l r := by
  let e := Real.exp (2*M*(r-l))
  let J := fluence (misfit M p z) l r
  have he : 0 < e := Real.exp_pos _
  have hj : 0 ≤ J := intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (1+e*J)
  have hd : 0 < δ := by unfold δ; positivity
  have hk : δ*(1+e*J) = ε := div_mul_cancel₀ _ (by positivity)
  have H := shifted hlr hd hM hg hp hz iz
  change 2*M*(z.y r)^2 ≤ ((1+δ)*e-1)*J at H
  change 2*M*(z.y r)^2 ≤ (e-1)*J+ε
  linarith only [hk,hd,H]

end Startup
end
end Chain
