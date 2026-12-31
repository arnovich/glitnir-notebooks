import FullOrbit.BudgetTime
import FullOrbit.Filter

/-! A final interval can be emphasized without resetting the orbit.
The same lag moment controls the displacement at an earlier angle. -/

noncomputable section
namespace FullOrbit.Budget
open Set Real MeasureTheory

variable {L a p s w z : ℝ} {X Y : Arc L} {q : ℝ → ℝ}

lemma clip {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 p)
    (hg : Continuous g) (zero : g 0 = 0) (hp : 0 ≤ p) (ha : a ≤ p) :
    (∫ s in (0:ℝ)..p, g (max (a-s) 0)*f s) =
      ∫ s in (0:ℝ)..(max a 0), g (max a 0-s)*f s := by
  let b := max a 0
  have hb : b ∈ Icc 0 p := ⟨le_max_right _ _,max_le ha hp⟩
  have hc : Continuous (fun s => g (max (a-s) 0)) := hg.comp (by fun_prop)
  have hi := hf.continuousOn_mul hc.continuousOn
  have sub (x y : ℝ) (hx : x ∈ Icc 0 p) (hy : y ∈ Icc 0 p) : uIcc x y ⊆ uIcc 0 p := by
    rw [uIcc_of_le hp]
    exact uIcc_subset_Icc hx hy
  have h₀ : (∫ s in b..p, g (max (a-s) 0)*f s) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => 0) ?_) (by simp)
    rw [uIcc_of_le hb.2]
    intro s hs
    dsimp only
    rw [max_eq_right (sub_nonpos.mpr ((le_max_left a 0).trans hs.1)),zero,zero_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (sub 0 b (left_mem_Icc.mpr hp) hb))
    (hi.mono_set (sub b p hb (right_mem_Icc.mpr hp))),h₀,add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hb.1]
  intro s hs
  dsimp only
  rcases le_total a 0 with h|h
  · have hs' : s = 0 := le_antisymm (hs.2.trans (max_le h le_rfl)) hs.1
    rw [hs',sub_zero,sub_zero]
  · have he : s ≤ a := hs.2.trans (max_le le_rfl h)
    rw [max_eq_left h,max_eq_left (sub_nonneg.mpr he)]

lemma truncated (hq : AbsolutelyContinuousOnInterval q 0 L) (hp : p ∈ Icc 0 L) :
    IntervalIntegrable (deriv q) volume 0 p := by
  apply hq.intervalIntegrable_deriv.mono_set
  rw [uIcc_of_le hp.1,uIcc_of_le (hp.1.trans hp.2)]
  exact Icc_subset_Icc_right hp.2

theorem weighted (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hp : p ∈ Icc 0 L) (hz : 0 ≤ z)
    (hw : 1 ≤ w) :
    (∫ s in (0:ℝ)..p, (w^3*lag (p-s)-(w^3-1)*lag (max (p-s-z) 0))*deriv (m X Y) s) ≤
      ((2*π-p)+z*(1+2*w^3-3*w^2))/2 := by
  have ha : max (p-z) 0 ∈ Icc 0 p := ⟨le_max_right _ _,max_le (sub_le_self p hz) hp.1⟩
  have hb : max (p-z) 0 ∈ Icc 0 L := ⟨ha.1,ha.2.trans hp.2⟩
  have hc : Continuous lag := by unfold lag; fun_prop
  have hi := truncated hm hp
  have hj : Continuous (fun s => lag (p-s)) := hc.comp (by fun_prop)
  have hk : Continuous (fun s => lag (max (p-z-s) 0)) := hc.comp (by fun_prop)
  have he : (∫ s in (0:ℝ)..p, (w^3*lag (p-s)-(w^3-1)*lag (max (p-s-z) 0))*deriv (m X Y) s) =
      w^3*(∫ s in (0:ℝ)..p, 1-rho X Y s) -
      (w^3-1)*(∫ s in (0:ℝ)..(max (p-z) 0), 1-rho X Y s) := by
    rw [mean_area hm hp,mean_area hm hb,
      ← clip hi hc (by simp [lag]) hp.1 (sub_le_self p hz),
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hi.continuousOn_mul hj.continuousOn).const_mul _)
        ((hi.continuousOn_mul hk.continuousOn).const_mul _)]
    exact intervalIntegral.integral_congr fun s _ => by rw [sub_right_comm p s z]; ring
  rw [he,mean_integral X Y hp,mean_integral X Y hb]
  have hw' := zero_le_one.trans hw
  have hn : 0 ≤ 1+2*w^3-3*w^2 := by
    linarith only [show 0 ≤ (w-1)^2*(1+2*w) by positivity]
  have hu : p-max (p-z) 0 ≤ z := by linarith [le_max_left (p-z) 0]
  have h₁ := area_weight hx hp ha hw'
  have h₂ := area_weight hy hp ha hw'
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu hn]

lemma lag_aux {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 p)
    (hn : ∀ t ∈ Ioo 0 p, 0 ≤ f t) (hp : p ≤ 2*π) (ha : a ∈ Ico 0 p) :
    (∫ s in (0:ℝ)..a, ker (a-s)*f s) ≤
      (∫ s in (0:ℝ)..p, lag (p-s)*f s) * (π^2+(p-a)^2)/(2*π^2*(p-a)) := by
  have hp0 := ha.1.trans ha.2.le
  have hd := sub_pos.mpr ha.2
  have hk : Continuous ker := by unfold ker; fun_prop
  have ht := clip hi hk (by simp [ker]) hp0 ha.2.le
  rw [max_eq_left ha.1] at ht
  have ck : Continuous (fun s => ker (max (a-s) 0)) := hk.comp (by fun_prop)
  have cj : Continuous (fun s => lag (p-s)) := by unfold lag; fun_prop
  rw [← ht,le_div_iff₀ (by positivity),mul_comm _ (2*π^2*(p-a)),mul_comm _ (π^2+(p-a)^2),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hp0
    ((hi.continuousOn_mul ck.continuousOn).const_mul _)
    ((hi.continuousOn_mul cj.continuousOn).const_mul _)
  intro t ht
  rw [← mul_assoc,← mul_assoc _ (lag _)]
  apply mul_le_mul_of_nonneg_right _ (hn t ht)
  rcases le_total t a with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hh := lag_quotient (sub_nonneg.mpr h) hd (by linarith [ht.1])
    rwa [show a-t+(p-a) = p-t by ring] at hh
  rw [max_eq_right (sub_nonpos.mpr h),ker,cos_zero,sub_self,mul_zero]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sin_le (sub_nonneg.mpr ht.2.le)))

theorem lag_point {B : ℝ} (hq : AbsolutelyContinuousOnInterval X.q 0 L)
    (hp : p ∈ Icc 0 L) (ht : p ≤ 2*π) (hs : s ∈ Ico 0 p)
    (hb : (∫ u in (0:ℝ)..p, 1-X.x u) ≤ B) :
    1-X.x s ≤ B*(π^2+(p-s)^2)/(2*π^2*(p-s)) := by
  rw [inverse hq ⟨hs.1,hs.2.le.trans hp.2⟩]
  have hn (t : ℝ) (hu : t ∈ Ioo 0 p) : 0 ≤ deriv X.q t := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le hp.2))]
    exact X.mono.derivWithin_nonneg
  apply (lag_aux (truncated hq hp) hn ht hs).trans
  rw [← area hq hp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hs.2.le))

theorem mean_lag_point {B : ℝ} (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hp : p ∈ Icc 0 L) (ht : p ≤ 2*π) (hs : s ∈ Ico 0 p)
    (hb : (∫ u in (0:ℝ)..p, 1-rho X Y u) ≤ B) :
    1-rho X Y s ≤ B*(π^2+(p-s)^2)/(2*π^2*(p-s)) := by
  rw [mean hm ⟨hs.1,hs.2.le.trans hp.2⟩]
  apply (lag_aux (truncated hm hp) (fun t hu => nonneg X Y t ⟨hu.1,hu.2.trans_le hp.2⟩)
    ht hs).trans
  rw [← mean_area hm hp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
    (mul_nonneg (by positivity) (sub_nonneg.mpr hs.2.le))

end FullOrbit.Budget
