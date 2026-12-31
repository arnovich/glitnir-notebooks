module

public import Bridge.HighSat
public import Bridge.HighUnsat

/-! Simultaneous progress margins from 2000 to 2740 µM of inventory. -/

@[expose] public section
noncomputable section
namespace Bridge

theorem upper_s_margins {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2740) :
    ∃ m : ℝ, min 808 (lateS t) ≤ m ∧ 0 ≤ t-highS t-m ∧
      0 < demandMargin (highW t) (highDs t) 3.499 17.52 (t-highS t-m) ∧
      0 < demandMargin t (highDs t) 3.499 17.52 (t-highS t-m) := by
  rcases le_total t 2308 with h | h
  · exact ⟨808, min_le_left _ _, upper_s_fixed hl h⟩
  have hf : 0 < 1-fraction t := by unfold fraction scale; linarith only [hu]
  obtain ⟨hg, hw, ht⟩ := upper_s_scaled h hu
  rw [← upper_s_clear hf] at hg
  exact ⟨lateS t, min_le_right _ _, nonneg_of_mul_nonneg_left hg hf,
    upper_s_cancel hf hw, upper_s_cancel hf ht⟩

/-- Each progress curve is supported at both extremes of possible PL
stock. The two saturated costs need not cross exactly at 2308. -/
theorem high_profile {t : ℝ} (hl : 2000 ≤ t) (hu : t ≤ 2740) :
    Profile t (highW t) (highS t) (highU t) (highDs t) (highDu t)
      (min 808 (lateS t)) (lateU t) := by
  have ht : 0 ≤ t := by linarith only [hl]
  obtain ⟨ho, hw, hs, hd⟩ := high_geometry hl hu
  obtain ⟨m, hm, hy, hsw, hst⟩ := upper_s_margins hl hu
  obtain ⟨hg, hut⟩ := upper_u_total hl hu
  have hle : t-highS t-m ≤ t-highS t-min 808 (lateS t) := sub_le_sub_left hm _
  exact ⟨ho, hw, hs, hd, hy.trans hle, hg,
    demandMargin_extend hw (by norm_num) (by norm_num) hy hle hsw,
    demandMargin_extend ht (by norm_num) (by norm_num) hy hle hst,
    demandMargin_pos hw (upper_u_stock hl hu), demandMargin_pos ht hut⟩

end Bridge
