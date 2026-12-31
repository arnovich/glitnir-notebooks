import OrbitLoss.Direction
import OrbitLoss.Pulse

/-!
# The optimal single pulse

Through the point (α, q) on a loss curve draw the line of slope K,
clipped between zero and total loss. It lies below the original curve to
the left and above to the right. The sine multiplier in the projected
equations changes sign at exactly that point. Hence the clipped curve
bounds the component in direction α. This compares cumulative histories
directly, including those with no piecewise smooth description.
-/

noncomputable section
namespace OrbitLoss
open Set Real

variable {T K : ℝ} {θ v q y p : ℝ → ℝ}

/-- The cap through a given point is the best one can do in that direction. -/
lemma Motion.compare (m : Motion T v q y p) (h : Sweep T θ v) (hT : 0 ≤ T)
    {r z u : ℝ → ℝ} (n : Motion T v r z u) {α : ℝ}
    (hd : ∀ t ∈ Ioo 0 T, 0 ≤ (r t - q t) * sin (θ t - α)) :
    component α θ y p T ≤ component α θ z u T := by
  let G := fun t => component α θ z u t - component α θ y p t
  have hc : ContinuousOn G (Icc 0 T) := (n.component_cont h α).sub (m.component_cont h α)
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt G (v t * ((r t - q t) * sin (θ t - α))) t := by
    convert (n.component_deriv h α t ht).sub (m.component_deriv h α t ht) using 1
    ring
  have hh := rising hc he (fun t ht => mul_nonneg (h.forward t ht) (hd t ht))
    (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simpa [G,component,m.y0,m.p0,n.y0,n.p0] using hh

lemma Capped.clip_sign (d : Capped T K θ q) (h : Sweep T θ v) (hK : 0 < K)
    (hW : θ T ≤ π) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    let a := θ s - q s / K
    let b := θ s + (q T - q s) / K
    0 ≤ (packet K a b (θ t) - q t) * sin (θ t - θ s) := by
  intro a b
  have hq := (d.change le_rfl hs.1 hs.2).1
  have hq' := (d.change le_rfl ht.1 ht.2).1
  rw [d.start, sub_zero] at hq hq'
  have ha : a ≤ θ s := sub_le_self _ (div_nonneg hq hK.le)
  have hb : θ s ≤ b := le_add_of_nonneg_right (div_nonneg (d.change hs.1 hs.2 le_rfl).1 hK.le)
  have he : K * (b - a) = q T := by unfold a b; field_simp; ring
  have hl : K * (θ t - a) = q s + K * (θ t - θ s) := by unfold a; field_simp; ring
  obtain ⟨ht₀, htT⟩ := h.range ht
  obtain ⟨hs₀, hsT⟩ := h.range hs
  rcases le_total (θ s) (θ t) with hst|hts
  · apply mul_nonneg _ (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    rcases le_total b (θ t) with h₁|h₁
    · rw [(packet_finished (ha.trans hb) h₁).1, he]
      exact (d.change ht.1 ht.2 le_rfl).1
    · rw [packet, max_eq_left (sub_nonneg.mpr (ha.trans hst)), max_eq_right (sub_nonpos.mpr h₁)]
      linarith [(d.ordered h hs ht hst).2]
  · apply mul_nonneg_of_nonpos_of_nonpos _
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
    rw [packet, max_eq_right (sub_nonpos.mpr (hts.trans hb))]
    rcases le_total a (θ t) with h₁|h₁
    · rw [max_eq_left (sub_nonneg.mpr h₁)]
      linarith [(d.ordered h ht hs hts).2]
    · rw [max_eq_right (sub_nonpos.mpr h₁)]
      linarith

lemma packet_projection {a b u α : ℝ} (hab : a ≤ b) (hb : b ≤ u) (hK : 0 < K)
    (hw : u ≤ π) (ha : 0 ≤ a) :
    (packetY K a b u + K * (b - a)) * cos (u - α) + packetP K a b u * sin (u - α)
      ≤ ceilingAmp K (K * (b - a)) := by
  obtain ⟨_, hy, hp⟩ := packet_finished (K := K) hab hb
  have h₁ : sin (α - a) = sin (u-a) * cos (u-α) - cos (u-a) * sin (u-α) := by
    simpa only [show u-a-(u-α) = α-a by ring] using sin_sub (u-a) (u-α)
  have h₂ : sin (α - b) = sin (u-b) * cos (u-α) - cos (u-b) * sin (u-α) := by
    simpa only [show u-b-(u-α) = α-b by ring] using sin_sub (u-b) (u-α)
  rw [hy, hp]
  calc
    _ = K * (sin (α - a) - sin (α - b)) := by rw [h₁,h₂]; ring
    _ ≤ ceilingAmp K (K * (b - a)) := by
      rw [sin_sub_sin, ceilingAmp, show K * (b - a) / (2 * K) = (b-a)/2 by field_simp,
        show (α - a - (α - b)) / 2 = (b-a)/2 by ring]
      have hsin := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (b-a)/2 by linarith)
        (by linarith [pi_pos])
      have hle := mul_le_mul_of_nonneg_left (cos_le_one ((α - a + (α - b)) / 2))
        (mul_nonneg hK.le hsin)
      linarith

lemma Motion.support (m : Motion T v q y p) (h : Sweep T θ v)
    (d : Capped T K θ q) (hT : 0 ≤ T) (hK : 0 < K) (hW : θ T ≤ π)
    {α : ℝ} (hα : α ∈ Icc 0 (θ T)) :
    (y T + q T) * cos (θ T - α) + p T * sin (θ T - α) ≤ ceilingAmp K (q T) := by
  rw [← h.start] at hα
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hT h.cont hα
  let a := θ s - q s / K
  let b := θ s + (q T - q s) / K
  obtain ⟨hq,hk⟩ := (d.restrict hs.2).total (h.restrict hs.2) hs.1
  obtain ⟨hm,hc⟩ := d.change hs.1 hs.2 le_rfl
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ hK).mpr (by linarith))
  have hb : b ≤ θ T := by
    have hu := (div_le_iff₀ hK).mpr (show q T - q s ≤ (θ T - θ s) * K by linarith)
    unfold b
    linarith
  have hab : a ≤ b := (sub_le_self _ (div_nonneg hq hK.le)).trans
    (le_add_of_nonneg_right (div_nonneg hm hK.le))
  have he : K * (b - a) = q T := by unfold a b; field_simp; ring
  have h₁ := m.compare h hT (h.packet_motion K ha hab) (α := θ s)
    (fun _ ht => d.clip_sign h hK hW hs (Ioo_subset_Icc_self ht))
  have h₂ := packet_projection (α := θ s) hab hb hK hW ha
  dsimp only [component, Function.comp_apply] at h₁
  rw [he] at h₂
  linarith

end OrbitLoss
