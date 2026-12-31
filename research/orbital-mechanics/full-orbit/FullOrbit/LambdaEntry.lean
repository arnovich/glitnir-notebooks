import FullOrbit.Budget
import FullOrbit.LambdaRows

/-! Enter the table by testing the radius floors on actual angular lags. -/

noncomputable section
namespace FullOrbit.Table
open Set Real FilterGoals Lambda

variable {L d u l a b : ℝ} {X Y : Arc L} {N₁ N₂ : ℝ → ℝ}

lemma radius (hd : d ∈ Ioc 0 L) (hl : l ∈ Ioo 0 d) : 0 < rho X Y (d-l) :=
  Budget.rho_pos X Y ⟨sub_nonneg.mpr hl.2.le,(sub_le_self _ hl.1.le).trans hd.2⟩

private lemma test_of_valid (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (w₁ : Weight X Y d N₁) (w₂ : Weight X Y d N₂)
    (h₁ : 0 < wave u d) (h₂ : 0 < margin u (basic d) d)
    (good : ∀ l ∈ Ioo 0 d, 0 < wave u l → Valid X Y d u (N₁ l) (N₂ l) l) :
    LambdaTest X Y d u (basic d) := by
  have he := Budget.excess_simple hx hy (Ioc_subset_Icc_self hd)
  rw [mul_assoc] at he
  exact lambda_of_weights (C := fun l => rho X Y (d-l)) hd hm he
    (fun _ hl _ => ⟨radius hd hl,le_rfl⟩) h₁ h₂ w₁ w₂
    (fun l hl hf => (good l hl hf).1) (fun l hl hf => (good l hl hf).2)

private lemma test_of_probe (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (w₁ : Weight X Y d N₁) (w₂ : Weight X Y d N₂)
    (hl : l ∈ Ioo 0 d) (hf : 0 < wave u l)
    (good : ∀ l ∈ Ioo 0 d, 0 < wave u l → Valid X Y d u (N₁ l) (N₂ l) l) :
    LambdaTest X Y d u (basic d) := by
  obtain ⟨h₁,h₂⟩ := good l hl hf
  have hh : 0 ≤ 2*wave u l := by positivity
  have hr : 0 < rho X Y (d-l) := radius hd hl
  refine test_of_valid hm hx hy hd w₁ w₂ ?_ ?_ good
  · have ne := (mul_nonneg hh (ker_nn _)).trans_lt h₁
    by_contra! h
    exact ne.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h hr.le) (w₁.nn _ hl))
  have ne := (mul_nonneg hh (lag_nn (sub_nonneg.mpr hl.2.le))).trans_lt h₂
  by_contra! h
  exact ne.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg h hr.le) (w₂.nn _ hl))

lemma cut_nn (hl : 0 ≤ l) : 0 ≤ cut l := by unfold cut; positivity

lemma floor_pos (lo : 590/1000 ≤ l) (hi : l ≤ 6284/1000) : 0 ≤ floorNum l := by
  unfold floorNum cut
  linarith only [lo,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

lemma floor_bound (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (hl : l ∈ Ioc 0 d) : floorNum l ≤ l*rho X Y (d-l) := by
  have hh := Budget.floor_lag hm hx hy (Ioc_subset_Icc_self hd) hl
  have he := mul_le_mul_of_nonneg_right (min_le_left (0.94:ℝ) ((2*π-d)/2)) (cut_nn hl.1.le)
  unfold floorNum cut at *
  linarith only [hh,he]

lemma last_bound (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (hl : l ∈ Ioc 0 d) : lastNum d l ≤ l*rho X Y (d-l) := by
  have hh := Budget.floor_lag hm hx hy (Ioc_subset_Icc_self hd) hl
  have he := mul_le_mul_of_nonneg_right
    ((min_le_right (0.94:ℝ) ((2*π-d)/2)).trans (div_le_div_of_nonneg_right
      (deficit_le d) zero_le_two)) (cut_nn hl.1.le)
  unfold lastNum cut at *
  linarith only [hh,he]

private lemma early_probe (hu : 14/5 ≤ u) : 0 < wave u 1 := by
  have h := ker_lower (s := 1) zero_le_one (by norm_num)
  unfold wave
  linarith only [mul_le_mul hu h (by norm_num) (by linarith), sin_le_one 1]

private lemma middle_probe (hu : 3/5 ≤ u) : 0 < wave u (29/10) := by
  have h : 19/10 ≤ ker (29/10) := by
    have hh := ker_upper (π-29/10)
    unfold ker at *
    rw [cos_pi_sub] at hh
    linarith only [hh,pow_le_pow_left₀ (show 0 ≤ π-29/10 by linarith [pi_gt_three])
      (show π-29/10 ≤ 1/4 by linarith [pi_lt_d4]) 2]
  unfold wave
  linarith only [mul_le_mul hu h (by norm_num) (by linarith),sin_le_one (29/10)]


lemma early_row (E : Taylor) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (ht : d < 2*π) (hd' : 7/5 ≤ d) (hu : 14/5 ≤ u) (row : EarlyRow d u) :
    LambdaTest X Y d u (basic d) := by
  have hw := one_weight hm hd
  refine test_of_probe hm hx hy hd hw hw ⟨zero_lt_one,by linarith⟩ (early_probe hu) ?_
  intro l hl hf
  have hu' : 0 < u := by linarith
  have hl' : l ∈ Ioc 0 d := ⟨hl.1,hl.2.le⟩
  rcases le_or_gt l (590/1000) with hlo|hlo
  · have hs := Budget.floor_simple hx hy (Ioc_subset_Icc_self hd) (Ioc_subset_Icc_self hl')
    have he := (div_le_iff₀ (show 0 < 2+(2*π-d) by linarith)).mp hs
    have hu := mul_le_mul_of_nonneg_right (deficit_le d) (radius (X := X) (Y := Y) hd hl).le
    unfold deficit at hu
    exact early E ht hl' hu' hf (by linarith [gap_pos ht]) zero_le_one
      (by linarith only [he,hu]) (row.1 l ⟨hl.1.le,hlo⟩)
  exact early E ht hl' hu' hf hl.1 (floor_pos hlo.le (hl.2.le.trans (allowed ht)))
    (floor_bound hm hx hy hd hl') (row.2 l ⟨hlo.le,hl.2.le⟩)

lemma middle_row (E : Taylor) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (ht : d < 2*π) (hd' : 3 ≤ d) (hu : u ∈ Icc (3/5:ℝ) (23/10))
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (row : MiddleRow d u a b) : LambdaTest X Y d u (basic d) := by
  refine test_of_probe hm hx hy hd (blend_weight hm hx hy hd ht ha)
    (blend_weight hm hx hy hd ht hb) ⟨by norm_num,by linarith⟩ (middle_probe hu.1) ?_
  intro l hl hf
  have hu' : 0 < u := by linarith [hu.1]
  have hl' : l ∈ Ioc 0 d := ⟨hl.1,hl.2.le⟩
  have lo := active_middle hu' hu.2 hl.1 (hl.2.trans ht) hf
  have hp := floor_pos (show 590/1000 ≤ l by linarith) (hl.2.le.trans (allowed ht))
  have hr := floor_bound hm hx hy hd hl'
  rcases le_or_gt l 1 with h|h
  · exact middle E ht hl' hu' hf lo ha hb (Or.inl ⟨h,rfl⟩) hp hr (row.1 l ⟨lo,h⟩)
  exact middle E ht hl' hu' hf lo ha hb (Or.inr ⟨h.le,rfl⟩) hp hr (row.2 l ⟨h.le,hl.2.le⟩)

lemma late_row (E : Taylor) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hx : X.t L ≤ 2*π) (hy : Y.t L ≤ 2*π) (hd : d ∈ Ioc 0 L)
    (ht : d < 2*π) (hd' : 5250/1000 ≤ d)
    (row : ∀ l ∈ Icc (1800/1000:ℝ) d, Late d l) :
    LambdaTest X Y d (gap d/2) (basic d) := by
  have hw := final_weight hm hx hy hd ht
  have hp := deficit_pos ht
  refine test_of_valid hm hx hy hd hw hw (hp.trans_le (late_wave hd' ht))
    ((mul_pos hp (coef_pos hd' ht)).trans_le (late_margin hd' ht)) ?_
  intro l hl hf
  have lo := active_late hd' ht hl.1 hl.2.le hf
  have hl' : l ∈ Ioc 0 d := ⟨hl.1,hl.2.le⟩
  have hr : 0 ≤ lastNum d l := by
    have h := floor_pos (show 590/1000 ≤ l by linarith) (hl.2.le.trans (allowed ht))
    have hh := mul_le_mul_of_nonneg_right
      (show gap d ≤ 2*47/50 by linarith [late_gap hd']) (cut_nn hl.1.le)
    unfold floorNum at h
    unfold lastNum
    linarith only [h,hh]
  exact late E hd' ht hl' hf hr (last_bound hm hx hy hd hl') (row l ⟨lo,hl.2.le⟩)

end FullOrbit.Table
