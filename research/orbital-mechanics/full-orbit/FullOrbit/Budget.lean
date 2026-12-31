import FullOrbit.BudgetExcess
import FullOrbit.BudgetLag
import FullOrbit.ReflectLag

/-! Numerical versions of the lag and radius bounds for the scalar tests.
All estimates use the angular prefix from the initial circle. -/

noncomputable section
namespace FullOrbit.Budget
open Set Real

variable {L p l B : ℝ} {X Y : Arc L}

theorem floor_simple (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hp : p ∈ Icc 0 L)
    (hl : l ∈ Icc 0 p) : 1/(2+(2*π-p)) ≤ rho X Y (p-l) := by
  have hs : p-l ∈ Icc 0 p := ⟨sub_nonneg.mpr hl.2,sub_le_self _ hl.1⟩
  have ht := hp.2.trans (X.duration.trans hx)
  have hu := rho_pos X Y (show p-l ∈ Icc 0 L from ⟨hs.1,hs.2.trans hp.2⟩)
  have hv := (div_le_iff₀ hu).mp (mean_radius hx hy hp hs)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ 2-π/2 by linarith [pi_lt_d2]) hu.le]

lemma mean_half (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hp : p ∈ Icc 0 L) :
    (∫ s in (0:ℝ)..p, 1-rho X Y s) ≤ (2*π-p)/2 := by
  have h₁ := area_weight hx hp (left_mem_Icc.mpr hp.1) zero_le_one
  have h₂ := area_weight hy hp (left_mem_Icc.mpr hp.1) zero_le_one
  rw [mean_integral X Y hp]
  linarith only [h₁,h₂]

theorem floor_of_area (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hp : p ∈ Icc 0 L) (ht : p ≤ 2*π) (hl : l ∈ Ioc 0 p)
    (hb : (∫ s in (0:ℝ)..p, 1-rho X Y s) ≤ B) :
    l-B*(1/2+5*l*l/98) ≤ l*rho X Y (p-l) := by
  have hs : p-l ∈ Ico 0 p := ⟨sub_nonneg.mpr hl.2,sub_lt_self _ hl.1⟩
  have hh := mean_lag_point hm hp ht hs hb
  rw [sub_sub_cancel] at hh
  have hn : 0 ≤ B := le_trans (intervalIntegral.integral_nonneg hp.1
    (fun s hu => sub_nonneg.mpr (rho_one X Y (Icc_subset_Icc_right hp.2 hu)))) hb
  have hl' := hl.1
  have hi : l*(1-rho X Y (p-l)) ≤ B*((π^2+l^2)/(2*π^2)) := by
    apply (mul_le_mul_of_nonneg_left hh hl'.le).trans_eq
    field_simp
  have hv : (π^2+l^2)/(2*π^2) ≤ 1/2+5*l*l/98 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg l) (show 0 ≤ 5*π^2-49 by nlinarith [pi_gt_d2])]
  linarith only [hi,mul_le_mul_of_nonneg_left hv hn]

theorem floor_lag (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hp : p ∈ Icc 0 L)
    (hl : l ∈ Ioc 0 p) :
    l-min 0.94 ((2*π-p)/2)*(1/2+5*l*l/98) ≤ l*rho X Y (p-l) :=
  floor_of_area hm hp (hp.2.trans (X.duration.trans hx)) hl
    (le_min ((mean_time hx hy hp).trans (Reflect.uniform_budget hp.1)) (mean_half hx hy hp))

theorem floor_late (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hp : p ∈ Icc 0 L)
    (hl : l ∈ Ioc 0 p) (h : 3.6 ≤ p) :
    l-(6.284-p)*(1/2-0.059*(6.284-p))*(1/2+5*l*l/98) ≤ l*rho X Y (p-l) :=
  floor_of_area hm hp (hp.2.trans (X.duration.trans hx)) hl
    ((mean_time hx hy hp).trans (Reflect.late_budget h (hp.2.trans (X.duration.trans hx))))

end FullOrbit.Budget
