import Reversal.Model

/-!
# Work done by both pulses

The derivative of twice the energy during a pulse at rate one is twice
the inverse radius. The mean value theorem gives one sample per pulse.
The times can differ between pulses and need never be computed.
-/

noncomputable section
namespace Reversal
open Set Real OrbitLoss

variable {a b k : ℝ} {f d θ r p q : ℝ → ℝ}

lemma gain (h : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (d s) s) :
    ∃ t ∈ Ioo a b, f b - f a = d t * (b-a) := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f d h hc hd
  exact ⟨s,hs,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

lemma gain_le (h : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (d s) s)
    (hu : ∀ s ∈ Ioo a b, d s ≤ k) : f b - f a ≤ k * (b-a) := by
  rcases h.eq_or_lt with he|hl
  · simp [he]
  obtain ⟨s,hs,he⟩ := gain hl hc hd
  rw [he]
  exact mul_le_mul_of_nonneg_right (hu _ hs) (sub_nonneg.mpr h)

/-- Pointwise work law, also valid on a coast with rate zero. -/
lemma power {T : ℝ} (n : Newton T θ q r p) {s m : ℝ} (hs : s ∈ Ioo 0 T)
    (hq : HasDerivAt q m s) :
    HasDerivAt (fun t => energy₂ (q t) (r t) (p t)) (2*m*(r s)⁻¹) s := by
  have hr := n.positive s (Ioo_subset_Icc_self hs)
  have dr := n.dr s hs
  convert (((n.dp s hs).pow 2).add ((hasDerivAt_const s (1:ℝ)).div (dr.pow 2)
    (pow_ne_zero 2 hr.ne'))).sub (((hq.const_sub 1).const_mul 2).div dr hr.ne') using 1
  · rfl
  norm_num
  field_simp
  ring

/-- An exact work identity, with unknown sample times in the two open legs. -/
theorem work (n : Newton π θ (wind a) r p) (ha : a ∈ Ioo (0:ℝ) (3/5)) :
    ∃ s ∈ Ioo 0 a, ∃ t ∈ Ioo (resumeAt a) π,
      energy₂ (3/5) (r π) (p π) =
        -1 + 2*(a*(r s)⁻¹ + (3/5-a)*(r t)⁻¹) := by
  have h := Ioo_subset_Icc_self ha
  have hb : a < resumeAt a := by unfold resumeAt; linarith [pi_gt_d2]
  have he : resumeAt a < π := by unfold resumeAt; linarith [ha.2]
  let e := fun t => energy₂ (wind a t) (r t) (p t)
  have hn (t : ℝ) (ht : t ∈ Icc 0 π) := (n.positive t ht).ne'
  have hc : ContinuousOn e (Icc 0 π) :=
    ((n.cp.pow 2).add (continuousOn_const.div (n.cr.pow 2)
      (fun t ht => pow_ne_zero 2 (hn t ht)))).sub
        (((continuousOn_const.sub (law h).cont).const_mul 2).div n.cr hn)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 a) : HasDerivAt e (2*1*(r t)⁻¹) t :=
    power n ⟨ht.1,ht.2.trans (hb.trans he)⟩ (first_rate h ht)
  have hm (t : ℝ) (ht : t ∈ Ioo a (resumeAt a)) : HasDerivAt e (2*0*(r t)⁻¹) t :=
    power n ⟨ha.1.trans ht.1,ht.2.trans he⟩ (coast_rate h ht)
  have hf (t : ℝ) (ht : t ∈ Ioo (resumeAt a) π) : HasDerivAt e (2*1*(r t)⁻¹) t :=
    power n ⟨(ha.1.trans hb).trans ht.1,ht.2⟩ (last_rate h ht)
  obtain ⟨s,hs,h₁⟩ := gain ha.1 (hc.mono (Icc_subset_Icc_right (hb.trans he).le)) hd
  obtain ⟨_,_,h₂⟩ := gain hb (hc.mono (Icc_subset_Icc ha.1.le he.le)) hm
  obtain ⟨t,ht,h₃⟩ := gain he (hc.mono (Icc_subset_Icc_left (ha.1.trans hb).le)) hf
  have h₀ : e 0 = -1 := by norm_num [e,(law h).start,n.r0,n.p0,energy₂]
  have hπ : e π = energy₂ (3/5) (r π) (p π) := by simp [e,(schedule h).2.1]
  rw [h₀] at h₁
  rw [hπ] at h₃
  refine ⟨s,hs,t,ht,?_⟩
  unfold resumeAt at h₂ h₃
  linarith

end Reversal
