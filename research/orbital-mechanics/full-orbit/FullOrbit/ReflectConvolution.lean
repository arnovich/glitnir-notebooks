import FullOrbit.ReflectMoment
import FullOrbit.ReflectSource

/-! The response splits into a lag, a linear convolution, and a
reflected excess term. A common primitive proves both convolution identities. -/

noncomputable section
namespace FullOrbit.Reflect
open Real Set MeasureTheory

variable {L d : ℝ} {X Y : Arc L}

/-- The circular kernel convolved with itself. -/
def conv (s : ℝ) : ℝ := s*(1+cos s/2) - 3*sin s/2

def linear (X Y : Arc L) (d : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..d, conv (d-s)*deriv (m X Y) s

private def slope (s : ℝ) : ℝ := 1-cos s-s*sin s/2
private def accel (s : ℝ) : ℝ := (sin s-s*cos s)/2

lemma conv_cont : Continuous conv := by unfold conv; fun_prop

private lemma first (d s : ℝ) : HasDerivAt (fun t => conv (d-t)) (-slope (d-s)) s := by
  have h := (hasDerivAt_id' s).const_sub d
  convert (h.fun_mul ((h.cos.div_const 2).const_add 1)).sub
    ((h.sin.const_mul 3).div_const 2) using 1
  · rfl
  unfold slope
  ring

private lemma second (d s : ℝ) : HasDerivAt (fun t => slope (d-t)) (-accel (d-s)) s := by
  have h := (hasDerivAt_id' s).const_sub d
  convert (h.cos.const_sub 1).sub ((h.fun_mul h.sin).div_const 2) using 1
  · rfl
  unfold accel
  ring

private lemma third (d s : ℝ) :
    HasDerivAt (fun t => accel (d-t)) (slope (d-s)-ker (d-s)) s := by
  have h := (hasDerivAt_id' s).const_sub d
  convert (h.sin.sub (h.fun_mul h.cos)).div_const 2 using 1
  · rfl
  unfold slope ker
  ring

private lemma balance {x v q : ℝ → ℝ} (hd : d ∈ Icc 0 L)
    (cx : ContinuousOn x (Icc 0 L)) (cv : ContinuousOn v (Icc 0 L))
    (hq : AbsolutelyContinuousOnInterval q 0 L) (x0 : x 0 = 0) (v0 : v 0 = 0)
    (dx : ∀ s ∈ Ioo 0 L, HasDerivAt x (v s) s)
    (dv : ∀ s ∈ Ioo 0 L, HasDerivAt v (q s-x s) s) :
    moment x d = conv d * q 0 + ∫ s in (0:ℝ)..d, conv (d-s)*deriv q s := by
  have hl := hd.1.trans hd.2
  have ca : Continuous (fun t => conv (d-t)) := conv_cont.comp (by fun_prop)
  have cb : Continuous (fun t => slope (d-t)) := by unfold slope; fun_prop
  have cc : Continuous (fun t => accel (d-t)) := by unfold accel; fun_prop
  have aa := ac_c1 hl ca.continuousOn cb.neg.continuousOn (fun s _ => first d s)
  have ab := ac_c1 hl cb.continuousOn cc.neg.continuousOn (fun s _ => second d s)
  have ac := ac_c1 hl cc.continuousOn (cb.sub (ker_cont d)).continuousOn (fun s _ => third d s)
  have cq := hq.continuousOn
  rw [uIcc_of_le hl] at cq
  have av := ac_c1 hl cv (cq.sub cx) dv
  have ax := ac_c1 hl cx cv dx
  have sub : uIcc 0 d ⊆ uIcc 0 L := by
    rw [uIcc_of_le hl,uIcc_of_le hd.1]
    exact Icc_subset_Icc_right hd.2
  let W := fun s => conv (d-s)*q s + slope (d-s)*v s + accel (d-s)*x s
  have aw : AbsolutelyContinuousOnInterval W 0 d :=
    (((aa.fun_mul hq).add (ab.fun_mul av)).add (ac.fun_mul ax)).mono sub
  have hz : W 0 = conv d*q 0 := by simp [W,x0,v0]
  have he : W d = 0 := by simp [W,conv,slope,accel]
  have hi := (hq.mono sub).intervalIntegrable_deriv.continuousOn_mul ca.continuousOn
  have hj : IntervalIntegrable (fun s => ker (d-s)*x s) volume 0 d :=
    ((ker_cont d).continuousOn.mul (cx.mono (Icc_subset_Icc_right hd.2))).intervalIntegrable_of_Icc hd.1
  have hh : (∫ s in (0:ℝ)..d, conv (d-s)*deriv q s) - moment x d = 0 - conv d*q 0 := by
    rw [moment,← intervalIntegral.integral_sub hi hj]
    refine Eq.trans ?_ (aw.integral_deriv_eq_sub.trans (by rw [he,hz]))
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hq.ae_differentiableAt,volume.ae_ne d] with s hdq hn hs
    have hu := sub (uIoc_subset_uIcc hs)
    rw [uIoc_of_le hd.1] at hs
    have hc : s ∈ Ioo 0 L := ⟨hs.1,(lt_of_le_of_ne hs.2 hn).trans_le hd.2⟩
    symm
    apply HasDerivAt.deriv
    convert (((first d s).fun_mul (hdq hu).hasDerivAt).add
      ((second d s).fun_mul (dv s hc))).add ((third d s).fun_mul (dx s hc)) using 1
    ring
  linarith only [hh]

theorem conv_eq (hd : 0 ≤ d) : moment ker d = conv d := by
  have ha : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1:ℝ)) 0 d :=
    ac_c1 hd continuousOn_const (continuousOn_const (c := (0:ℝ))) (fun s _ => hasDerivAt_const s 1)
  have hh := balance (right_mem_Icc.mpr hd) (x := ker) (v := sin) (by unfold ker; fun_prop)
    continuous_sin.continuousOn ha (by simp [ker]) sin_zero
    (fun s _ => by unfold ker; simpa using (hasDerivAt_cos s).const_sub 1)
    (fun s _ => by simpa [ker] using hasDerivAt_sin s)
  simpa using hh

lemma linear_eq (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (hd : d ∈ Icc 0 L) :
    moment (fun s => 1-rho X Y s) d = linear X Y d := by
  have hh := balance hd (x := fun s => 1-rho X Y s) (v := fun s => (X.p s+Y.p s)/2)
    (continuousOn_const.sub (Budget.cm_rho X Y)) ((X.cp.add Y.cp).div_const _)
    hm (by norm_num [rho,X.x0,Y.x0]) (by simp [X.p0,Y.p0])
    (fun s hs => by
      convert (((X.dx s hs).add (Y.dx s hs)).div_const 2).const_sub 1 using 1
      · rfl
      ring)
    (fun s hs => by
      convert ((X.dp s hs).add (Y.dp s hs)).div_const 2 using 1
      unfold rho m
      ring)
  have hz : m X Y 0 = 0 := by simp [m,X.q0,Y.q0]
  simpa only [hz,mul_zero,zero_add,linear] using hh

lemma lag_integral (hd : 0 ≤ d) : (∫ s in (0:ℝ)..d, ker (d-s)) = lag d := by
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  have h (s : ℝ) : HasDerivAt lag (ker s) s := by
    have hh := hasDerivAt_id' s
    unfold lag ker
    exact hh.sub (hasDerivAt_sin s)
  have ck : Continuous ker := by unfold ker; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd
    (by unfold lag; fun_prop) (fun s _ => h s) (ck.intervalIntegrable _ _)]
  simp [lag]

lemma moment_int {r : ℝ → ℝ} (hd : d ∈ Icc 0 L) (c : ContinuousOn r (Icc 0 L)) :
    IntervalIntegrable (fun s => ker (d-s)*r s) volume 0 d :=
  ((ker_cont d).continuousOn.mul (c.mono (Icc_subset_Icc_right hd.2))).intervalIntegrable_of_Icc hd.1

theorem response_eq (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (hd : d ∈ Icc 0 L) :
    response X Y d / 2 =
      lag d + 3 * linear X Y d + moment (excess X Y) d := by
  have ia := (ker_cont d).intervalIntegrable (μ := volume) 0 d
  have ib := moment_int (r := fun s => 1-rho X Y s) hd
    (continuousOn_const.sub (Budget.cm_rho X Y))
  have ic := moment_int hd (cont_excess X Y)
  rw [← linear_eq hm hd,← lag_integral hd.1, moment,moment,response,div_eq_mul_one_div,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ia (ib.const_mul _),
    ← intervalIntegral.integral_add (ia.add (ib.const_mul _)) ic]
  apply intervalIntegral.integral_congr
  intro s _
  unfold excess
  ring

end FullOrbit.Reflect
