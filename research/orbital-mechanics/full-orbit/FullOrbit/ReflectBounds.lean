import FullOrbit.ReflectPair
import FullOrbit.ReflectSmall

/-! The two scalar tests imply the strict triple-zero estimate. -/

noncomputable section
namespace FullOrbit.Reflect
open Real Set MeasureTheory

variable {L d s : ℝ} {X Y : Arc L} {A B C : ℝ → ℝ}

private lemma restrict (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (hs : s ∈ Icc 0 L) :
    AbsolutelyContinuousOnInterval (m X Y) 0 s := by
  apply hm.mono
  rw [uIcc_of_le X.ht,uIcc_of_le hs.1]
  exact Icc_subset_Icc_right hs.2

private lemma cumulative (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (hs : s ∈ Icc 0 L) :
    (∫ y in (0:ℝ)..s, deriv (m X Y) y) = m X Y s := by
  rw [(restrict hm hs).integral_deriv_eq_sub]
  simp [m,X.q0,Y.q0]

private lemma cross (hd : d ∈ Ioc 0 L) (hp : d < 2*π)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (b : Bounds X Y d A B C)
    (hs : s ∈ Icc 0 d) :
    ker (d-s)*R X Y s*(lag s*(1-rho X Y s)+3*linear X Y s) ≤
      charge (m X Y) (slack d A) s := by
  have hh : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans hd.2⟩
  have i := (restrict hm hh).intervalIntegrable_deriv
  have c : Continuous (fun t => conv (s-t)) := conv_cont.comp (by fun_prop)
  have ik := i.continuousOn_mul (ker_cont s).continuousOn
  have ip := i.continuousOn_mul c.continuousOn
  have iw := i.continuousOn_mul (slack_cont d b.ca).continuousOn
  rw [charge,← cumulative hm hh,Budget.mean hm hh,linear,cost,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ik.const_mul _) (ip.const_mul _),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i.const_mul _) iw]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hs.1
    (((ik.const_mul _).add (ip.const_mul _)).const_mul _) ((i.const_mul _).add iw)
  intro y hy
  have hn := Budget.nonneg X Y y ⟨hy.1,hy.2.trans_le hh.2⟩
  linarith only [mul_le_mul_of_nonneg_right (b.pair hd hp hs (Ioo_subset_Icc_self hy)) hn]

private def net (X Y : Arc L) (d s : ℝ) :=
  ker (d-s)*R X Y s*(response X Y s/2) - 3*conv (d-s)

private lemma pointwise (hd : d ∈ Ioc 0 L) (hp : d < 2*π)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) (r : Shape d (excess X Y))
    (b : Bounds X Y d A B C) (hs : s ∈ Icc 0 d) :
    net X Y d s ≤ lag d * A (d-s) + moment (excess X Y) d * B (d-s) -
      slack d A s + charge (m X Y) (slack d A) s := by
  have hh : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans hd.2⟩
  have hn : 0 ≤ lag s := sub_nonneg.mpr (Real.sin_le hs.1)
  have bound := mul_le_mul_of_nonneg_left (Lambda.radial X Y hh)
    (mul_nonneg (ker_nn (d-s)) hn)
  have ht : slack d A s = lag d * A (d-s) - (2*ker (d-s)*lag s-3*conv (d-s)) := by
    rw [slack,reward,sub_sub_cancel]
  rw [net,response_eq hm hh]
  linarith only [bound,ht,b.excess hd hp r hs,cross hd hp hm b hs]

private lemma net_cost (hd : d ∈ Icc 0 L) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L) :
    cost (m X Y) (net X Y d) d =
      feedback X Y 0 d d (response X Y)/2 - 3*linear X Y d := by
  have fb := fb_int hm (left_mem_Icc.mpr X.ht) hd d (response_cont X Y)
  have c : Continuous (fun t => conv (d-t)) := conv_cont.comp (by fun_prop)
  have ip := (restrict hm hd).intervalIntegrable_deriv.continuousOn_mul c.continuousOn
  rw [cost,feedback,linear,div_eq_mul_one_div,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      (fb.mul_const _) (ip.const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ => by unfold net gain; ring

theorem large (hd : d ∈ Ioc 0 L) (hp : d < 2*π)
    (hx : AbsolutelyContinuousOnInterval X.q 0 L)
    (hy : AbsolutelyContinuousOnInterval Y.q 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (b : Bounds X Y d A B C) :
    feedback X Y 0 d d (response X Y) < response X Y d := by
  have hc := Ioc_subset_Icc_self hd
  have r := shape hc hp hx hy
  have nn := excess_nn r (right_mem_Icc.mpr hd.1.le)
  have upper := Budget.total hm hc
  rw [cumulative hm hc] at upper
  have ca : Continuous (fun s => A (d-s)) := b.ca.comp (by fun_prop)
  have cb : Continuous (fun s => B (d-s)) := b.cb.comp (by fun_prop)
  have cf : ContinuousOn (net X Y d) (Icc 0 d) := by
    refine ContinuousOn.mono (s := Icc 0 L) ?_ (Icc_subset_Icc_right hd.2)
    have cr := cR X Y
    have cp := response_cont X Y
    unfold net ker conv
    fun_prop
  have h := charged hd.1.le (restrict hm hc)
    (fun s hs => Budget.nonneg X Y s ⟨hs.1,hs.2.trans_le hd.2⟩)
    upper.le ca cb (slack_cont d b.ca) cf
    (show 0 < lag d from sub_pos.mpr (Real.sin_lt hd.1)) nn b.wa b.wb
    (fun s hs => b.slack_nn hd hp (Ioo_subset_Icc_self hs))
    (fun s hs => pointwise hd hp hm r b (Ioo_subset_Icc_self hs))
  rw [net_cost hc hm] at h
  linarith only [h,response_eq hm hc]

end FullOrbit.Reflect
