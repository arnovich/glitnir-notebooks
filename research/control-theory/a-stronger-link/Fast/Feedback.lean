import Fast.Mixing

/-! # A feedback trial with a small initial seed

Use the feedback law only to produce a pair of continuous waveforms.
The later experiment replays these waveforms from the true input.
The nonlinear auxiliary field is cut off outside a ball. A direct
population estimate shows that the cutoff is inactive. -/
namespace Chain.Fast
open Set Metric
noncomputable section

abbrev Point := Fin 4 → ℝ

def field (g K M N : ℝ) (v : Point) : Point :=
  ![-(M*v 1*v 1),M*v 1*v 0-g*v 1-K*v 2,K*v 1-g*v 2-N*v 2*v 3,N*v 2*v 2]

structure Trial (g K M N δ T : ℝ) (p s : ℝ → ℝ) (z : Amplitudes) : Prop where
  start : z.x 0 = 1 ∧ z.a 0 = δ ∧ z.b 0 = 0 ∧ z.y 0 = 0
  motion : Motion g K p s 0 T z
  cp : Continuous p
  cs : Continuous s
  input : ∀ t ∈ Icc 0 T, p t = M*z.a t
  output : ∀ t ∈ Icc 0 T, s t = N*z.b t

variable {g K M N δ T : ℝ}

private theorem smooth (g K M N : ℝ) : ContDiff ℝ 1 (field g K M N) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [field] <;> fun_prop

private def total (v : Point) : ℝ := (v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2

private theorem contained {v : ℝ → Point} {u : Point → ℝ}
    (hg : 0 < g) (hd : 0 < δ) (hd' : δ ≤ 1) (hu : ∀ x, 0 ≤ u x)
    (h0 : v 0 = ![1,δ,0,0])
    (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (u (v t) • field g K M N (v t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : v t ∈ closedBall (0 : Point) 2 := by
  let d := fun r => -(2*g*u (v r))*((v r 1)^2+(v r 2)^2)
  have dn : AntitoneOn (fun r => total (v r)) (Icc 0 T) := by
    refine Shoot.decreasing (d := d) ?_ ?_
    · intro r hr
      have H := hasDerivWithinAt_pi.mp (h r hr)
      refine (((((H 0).pow 2).add ((H 1).pow 2)).add ((H 2).pow 2)).add
        ((H 3).pow 2)).congr_deriv ?_
      simp [d,field]
      ring
    · intro r _
      have h := hu (v r)
      unfold d
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have H := dn (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp [total,h0] at H
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have hh : (v t i)^2 ≤ (2:ℝ)^2 := by
    have d := pow_le_pow_left₀ hd.le hd' 2
    fin_cases i <;> linarith! only [H,d,sq_nonneg (v t 0),sq_nonneg (v t 1),
      sq_nonneg (v t 2),sq_nonneg (v t 3)]
  rw [Real.norm_eq_abs]
  exact (sq_le_sq.mp hh).trans_eq (abs_of_pos (by norm_num))

theorem trial (hg : 0 < g) (K M N : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) (ht : 0 ≤ T) :
    ∃ p s z, Trial g K M N δ T p s z := by
  let β : ContDiffBump (0 : Point) := ⟨2,3,by norm_num,by norm_num⟩
  let f : Point → Point := (β : Point → ℝ) • field g K M N
  have hc : ContDiff ℝ 1 f := β.contDiff.smul (smooth g K M N)
  have hs : HasCompactSupport f := β.hasCompactSupport.smul_right
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  have uf : Continuous (Function.uncurry (fun (_ : ℝ) => f)) :=
    hc.continuous.comp continuous_snd
  obtain ⟨v,h0,h⟩ := Window.solve ht (2*L) (by positivity) uf ![1,δ,0,0] (by
    intro t ht x y
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hL.dist_le_mul x y)
  have hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (field g K M N (v t)) (Icc 0 T) t := by
    intro t hx
    refine (h t hx).congr_deriv ?_
    have hb := contained (u := β) (K := K) (M := M) (N := N) hg hd hd' (fun _ => β.nonneg) h0 h hx
    change β (v t) • field g K M N (v t) = _
    rw [β.one_of_mem_closedBall hb,one_smul]
  let w := fun t => v (projIcc 0 T ht t)
  have hw : Continuous w :=
    (show ContinuousOn v (Icc 0 T) from fun t hx => (h t hx).continuousWithinAt).domRestrict.comp
      continuous_projIcc
  let p := fun t => M*w t 1
  let s := fun t => N*w t 2
  let z : Amplitudes := ⟨fun t => v t 0,fun t => v t 1,fun t => v t 2,fun t => v t 3⟩
  have eq (t : ℝ) (hx : t ∈ Icc 0 T) : w t = v t := by simp [w,projIcc_of_mem _ hx]
  have a : ∀ t ∈ Icc 0 T, p t = M*z.a t := fun t hx => by simp [p,z,eq t hx]
  have b : ∀ t ∈ Icc 0 T, s t = N*z.b t := fun t hx => by simp [s,z,eq t hx]
  refine ⟨p,s,z,⟨by simp [z,h0],?_,by unfold p; fun_prop,by unfold s; fun_prop,a,b⟩⟩
  constructor <;> intro t hx <;> simp only [a t hx,b t hx]
  · exact hasDerivWithinAt_pi.mp (hv t hx) 0
  · exact hasDerivWithinAt_pi.mp (hv t hx) 1
  · exact hasDerivWithinAt_pi.mp (hv t hx) 2
  · exact hasDerivWithinAt_pi.mp (hv t hx) 3

end
end Chain.Fast
