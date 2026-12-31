import Reversal.Work

/-!
# Escape with the long burst first

Throughout the first pulse the inverse radius remains above 0.98.
The radial speed cannot exceed the mass already lost, so r < 5/2
throughout the second pulse. This suffices for positive energy.
-/

noncomputable section
namespace Reversal
open Set Real OrbitLoss

variable {θ r p : ℝ → ℝ} {s t : ℝ}

private lemma early (n : Newton π θ (wind (9/20)) r p) (hs : s ∈ Ioo (0:ℝ) (9/20)) :
    98/100 ≤ (r s)⁻¹ := by
  have ha : (9:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  have he : s < π := by linarith [hs.2,pi_gt_d2]
  have hl := (n.restrict he.le).inverse_lower ((schedule ha).1.restrict he.le)
    hs.1.le he zero_le_one
  linarith [sin_ge_sub_cube hs.1.le,pow_le_pow_left₀ hs.1.le hs.2.le 3]

private lemma late (n : Newton π θ (wind (9/20)) r p) (ht : t ∈ Ioo (resumeAt (9/20)) π) :
    2/5 ≤ (r t)⁻¹ := by
  have ha : (9:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  obtain ⟨hl,hm,hu⟩ := times ha
  have hb := hl.trans hm
  have hs := (schedule ha).2.2.2.1 _ (right_mem_Icc.mpr hm)
  have bound (u : ℝ) (h : u ∈ Ioo 0 π) : p u ≤ wind (9/20) u :=
    (le_abs_self _).trans (strip n ha (Ioo_subset_Icc_self h)).2
  have h₁ (u : ℝ) (h : u ∈ Ioo (0:ℝ) (resumeAt (9/20))) : p u ≤ 9/20 := by
    have hh := (schedule ha).1.change h.1.le h.2.le hu
    linarith [bound u ⟨h.1,h.2.trans_le hu⟩,hh.1]
  have h₂ (u : ℝ) (h : u ∈ Ioo (resumeAt (9/20)) t) : p u ≤ 3/5 := by
    have hi := hb.trans_lt h.1
    have hj := h.2.trans ht.2
    have hh := (schedule ha).1.change hi.le hj.le le_rfl
    linarith [bound u ⟨hi,hj⟩,hh.1,(schedule ha).2.1]
  have h₃ := gain_le hb (n.cr.mono (Icc_subset_Icc_right hu))
    (fun u h => n.dr u (Ioo_subset_Ioo_right hu h)) h₁
  have h₄ := gain_le ht.1.le (n.cr.mono (Icc_subset_Icc hb ht.2.le))
    (fun u h => n.dr u (Ioo_subset_Ioo hb ht.2.le h)) h₂
  rw [← one_div,le_div_iff₀ (n.positive _ ⟨hb.trans ht.1.le,ht.2.le⟩)]
  unfold resumeAt at h₃ h₄
  linarith [n.r0,ht.2,pi_lt_d2]

/-- Every solution is unbound when the initial burst loses 45%. -/
theorem long_first (n : Newton π θ (wind (9/20)) r p) :
    0 < energy₂ (3/5) (r π) (p π) := by
  obtain ⟨s,hs,t,ht,h⟩ := work n (by norm_num)
  linarith [early n hs,late n ht]

end Reversal
