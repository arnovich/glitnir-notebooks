import HalfOrbit.GreenKernel

/-!
# The first zero and the size of its slope

When the first positive arc ends at a zero, its terminal slope is
negative. For lengths in (2.2, 2.34], compare both endpoints at the
point 0.9 units before that zero.
-/

noncomputable section
namespace HalfOrbit.Green
open Real Set

variable {H P A : ℝ → ℝ} {a b c d : ℝ}

private lemma first_zero {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (ha : 0 < f a) :
    (∀ t ∈ Icc a b, 0 < f t) ∨
    ∃ c ∈ Ioc a b, f c = 0 ∧ ∀ t ∈ Ico a c, 0 < f t := by
  by_cases hn : (Icc a b ∩ f ⁻¹' Iic 0).Nonempty
  · right
    have hclosed := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0))
    have hcompact := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨c,⟨hc₁,hc₂⟩,hmin⟩ := hcompact.exists_isLeast hn
    change f c ≤ 0 at hc₂
    have hac : a < c := hc₁.1.lt_of_ne (by rintro rfl; linarith)
    obtain ⟨w,hw,h0⟩ := intermediate_value_Icc' hac.le
      (hc.mono (Icc_subset_Icc_right hc₁.2)) ⟨hc₂,ha.le⟩
    have hw' : c ≤ w := hmin ⟨⟨hw.1,hw.2.trans hc₁.2⟩,h0.le⟩
    refine ⟨c,⟨hac,hc₁.2⟩,by rwa [hw.2.antisymm hw'] at h0,?_⟩
    intro t ht
    exact lt_of_not_ge fun ht' => ht.2.not_ge
      (hmin ⟨⟨ht.1,ht.2.le.trans hc₁.2⟩,ht'⟩)
  · exact Or.inl fun t ht => lt_of_not_ge fun ht' => hn ⟨t,ht,ht'⟩

private lemma Arc.rise (h : Arc H P A a b) (ha : H a = 0)
    (pos : ∀ t ∈ Ioo a b, 0 < P t) : ∀ t ∈ Ioc a b, 0 < H t := by
  have hm : StrictMonoOn H (Icc a b) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := P) (convex_Icc a b) h.cH
    · rw [interior_Icc]
      exact fun _ ht => (h.dH _ ht).hasDerivWithinAt
    rwa [interior_Icc]
  intro t ht
  exact ha ▸ hm (left_mem_Icc.mpr (ht.1.le.trans ht.2)) (Ioc_subset_Icc_self ht) ht.1

lemma Arc.first (h : Arc H P A a b) (ha : H a = 0) (hp : 0 < P a) :
    (∀ t ∈ Ioc a b, 0 < H t) ∨
    ∃ c ∈ Ioc a b, H c = 0 ∧ ∀ t ∈ Ioo a c, 0 < H t := by
  rcases first_zero h.cP hp with rise | ⟨s,hs,_,step⟩
  · exact Or.inl (h.rise ha fun _ ht => rise _ (Ioo_subset_Icc_self ht))
  have lift := (h.restrict le_rfl hs.2).rise ha fun _ ht => step _ (Ioo_subset_Ico_self ht)
  rcases first_zero (h.cH.mono (Icc_subset_Icc_left hs.1.le)) (lift s ⟨hs.1,le_rfl⟩) with
    good | ⟨c,hc,hz,gt⟩
  · left
    intro t ht
    rcases le_total t s with hts|hst
    · exact lift t ⟨ht.1,hts⟩
    · exact good t ⟨hst,ht.2⟩
  · refine Or.inr ⟨c,⟨hs.1.trans hc.1,hc.2⟩,hz,?_⟩
    intro t ht
    rcases le_total t s with hts|hst
    · exact lift t ⟨ht.1,hts⟩
    · exact gt t ⟨hst,ht.2⟩

lemma Arc.short (h : Arc H P A a b) (ha : H a = 0) (hp : 0 < P a)
    (hlen : b-a ≤ 1) : ∀ t ∈ Ioc a b, 0 < H t := by
  rcases h.first ha hp with done | ⟨c,hc,hz,pos⟩
  · exact done
  have hl : c-a ≤ 1 := by linarith [hc.2]
  have low := (h.restrict le_rfl hc.2).lower_bound hc.1 hl ha pos
  have cp := mul_pos (lower_pos (sub_pos.mpr hc.1) hl) hp
  exact False.elim (hz.not_gt (cp.trans_le low))

lemma Arc.end_slope (h : Arc H P A a b) (hab : a < b) (hlen : b-a ≤ π)
    (hb : H b = 0) (pos : ∀ t ∈ Ioo a b, 0 < H t) : P b < 0 := by
  obtain ⟨s,has,hsb⟩ := exists_between hab
  have estimate := (h.restrict has.le le_rfl).flip.upper_bound hsb
    (by linarith) (by simpa using hb)
    (fun t ht => pos _ ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  simp only [add_sub_cancel_right,add_sub_cancel_left] at estimate
  have good := (pos s ⟨has,hsb⟩).trans_le estimate
  exact neg_pos.mp (pos_of_mul_pos_right good (upper_pos (sub_pos.mpr hsb)).le)

lemma Arc.slope_ratio (h : Arc H P A a b) (ha : H a = 0) (hp : 0 < P a)
    (hb : H b = 0) (pos : ∀ t ∈ Ioo a b, 0 < H t)
    (hlo : (11:ℝ)/5 < b-a) (hhi : b-a ≤ 117/50) :
    (9:ℝ)/25 * (-P b) ≤ P a := by
  let s := b-9/10
  have ha' : a < s := by unfold s; linarith
  have hb' : s < b := by unfold s; linarith
  have width : b-s = 9/10 := by unfold s; ring
  have down := (h.restrict ha'.le le_rfl).flip.lower_bound hb' (by linarith)
    (by simpa using hb) (fun t ht => pos _ ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  simp only [add_sub_cancel_right,add_sub_cancel_left,width] at down
  have up := (h.restrict le_rfl hb'.le).upper_bound ha' (by linarith [pi_gt_three]) ha
    (fun _ ht => pos _ (Ioo_subset_Ioo_right hb'.le ht))
  have hc : upper (s-a) ≤ 37/25 := by
    have he := pow_le_pow_left₀ (sub_nonneg.mpr ha'.le) (show s-a ≤ 36/25 by linarith) 3
    unfold upper
    linarith
  have limit := up.trans (mul_le_mul_of_nonneg_right hc hp.le)
  unfold lower at down
  linarith

end HalfOrbit.Green
