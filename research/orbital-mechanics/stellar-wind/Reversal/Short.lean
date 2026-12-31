import Reversal.Clock
import Reversal.Work

/-!
# A bound orbit with the short burst first

Project onto the radius direction at an arbitrary observation t during
the last pulse. For s in the first pulse, the angular separation is
at least π/2 + 0.584 − s and at most π. Hence the projection of each
new mass increment is at most −sin(0.584 − s). A cubic bound provides
a polynomial primitive. Subsequent loss cannot increase this corrected
projection, which equals 1/r(t) − 1 at the observation.
-/

noncomputable section
namespace Reversal
open Set Real OrbitLoss

variable {θ r p : ℝ → ℝ} {s t : ℝ}

private def shadow (θ r p : ℝ → ℝ) (z s : ℝ) :=
  component z θ (fun u => (r u)⁻¹ - 1) p s + wind (3/20) s * (cos (θ s-z) - 1)

private lemma shadow_deriv (n : Newton π θ (wind (3/20)) r p)
    (z : ℝ) (hs : s ∈ Ioo 0 π) {m : ℝ} (hd : HasDerivAt (wind (3/20)) m s) :
    HasDerivAt (shadow θ r p z) (m * (cos (θ s-z) - 1)) s := by
  convert (n.motion.component_deriv n.turn z s hs).add
    (hd.mul (((n.turn.speed s hs).sub_const z).cos.sub_const 1)) using 1
  · rfl
  · ring

private def limit (s : ℝ) :=
  -s + (584/1000-s)^2/2 - (584/1000-s)^4/24

private def slope (s : ℝ) :=
  -1 - (584/1000-s) + (584/1000-s)^3/6

private lemma limit_deriv (s : ℝ) : HasDerivAt limit (slope s) s := by
  have t := hasDerivAt_id' s
  have d := t.const_sub (584/1000)
  convert (t.neg.add ((d.pow 2).div_const 2)).sub ((d.pow 4).div_const 24) using 1
  · rfl
  unfold slope
  ring

private lemma first_shadow (n : Newton π θ (wind (3/20)) r p)
    (ht : t ∈ Icc (resumeAt (3/20)) π) (hs : s ∈ Ioo (0:ℝ) (3/20)) :
    cos (θ s-θ t) - 1 ≤ slope s := by
  have ha : (3:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  obtain ⟨hl,hm,hu⟩ := times ha
  have hb := hl.trans hm
  have h₁ : s ∈ Icc 0 π := ⟨hs.1.le,hs.2.le.trans (hm.trans hu)⟩
  have h₂ : t ∈ Icc 0 π := ⟨hb.trans ht.1,ht.2⟩
  have h₃ := (reached n).trans
    (n.turn.monotone ⟨hb,hu⟩ h₂ ht.1)
  unfold checkpoint at h₃
  have hd : 0 ≤ 584/1000-s := by linarith [hs.2]
  have low : 584/1000-s+π/2 ≤ θ t - θ s := by
    linarith [pi_lt_d4,slow n ha h₁]
  have high : θ t - θ s ≤ π := by
    linarith [slow n ha h₂,ht.2,(n.turn.range h₁).1]
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) high low
  rw [cos_add_pi_div_two,← cos_neg (θ t - θ s),neg_sub] at hc
  unfold slope
  linarith [sin_ge_sub_cube hd]

/-- Every sample in the last pulse has inverse radius below 7/9. -/
theorem inverse_late (n : Newton π θ (wind (3/20)) r p)
    (ht : t ∈ Icc (resumeAt (3/20)) π) : (r t)⁻¹ < 7/9 := by
  have ha : (3:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  obtain ⟨hl,hm,hu⟩ := times ha
  have hb := hl.trans hm
  let f := shadow θ r p (θ t)
  have hc : ContinuousOn f (Icc 0 π) :=
    (n.motion.component_cont n.turn _).add ((law ha).cont.mul
      ((continuous_cos.comp_continuousOn (n.turn.cont.sub continuousOn_const)).sub
        continuousOn_const))
  have hk : Continuous limit := continuous_iff_continuousAt.mpr
    (fun s => (limit_deriv s).continuousAt)
  have h₁ (s : ℝ) (hs : s ∈ Ioo (0:ℝ) (3/20)) :
      HasDerivAt (fun u => f u - limit u) (1 * (cos (θ s-θ t)-1) - slope s) s :=
    (shadow_deriv n _ (Ioo_subset_Ioo_right (hm.trans hu) hs) (first_rate ha hs)).sub
      (limit_deriv s)
  have h₂ (s : ℝ) (hs : s ∈ Ioo (3/20) (resumeAt (3/20))) :
      HasDerivAt f (0 * (cos (θ s-θ t)-1)) s :=
    shadow_deriv n _ (Ioo_subset_Ioo hl hu hs) (coast_rate ha hs)
  have h₃ (s : ℝ) (hs : s ∈ Ioo (resumeAt (3/20)) t) :
      HasDerivAt f (1 * (cos (θ s-θ t)-1)) s :=
    shadow_deriv n _ (Ioo_subset_Ioo hb ht.2 hs) (last_rate ha (Ioo_subset_Ioo_right ht.2 hs))
  have k₁ := gain_le (k := 0) hl
    ((hc.mono (Icc_subset_Icc_right (hm.trans hu))).sub hk.continuousOn) h₁
    (fun s hs => by linarith [first_shadow n ht hs])
  have k₂ := gain_le (k := 0) hm (hc.mono (Icc_subset_Icc hl hu)) h₂ (fun _ _ => by simp)
  have k₃ := gain_le (k := 0) ht.1 (hc.mono (Icc_subset_Icc hb ht.2)) h₃
    (fun s _ => by linarith [cos_le_one (θ s-θ t)])
  have h₀ : f 0 = 0 := by simp [f,shadow,component,n.r0,n.p0,(law ha).start]
  have he : f t = (r t)⁻¹ - 1 := by simp [f,shadow,component]
  change f (3/20) - limit (3/20) - (f 0 - limit 0) ≤ _ at k₁
  unfold limit at k₁
  linarith

/-- Every solution is bound when the initial burst loses 15%. -/
theorem short_first (n : Newton π θ (wind (3/20)) r p) :
    energy₂ (3/5) (r π) (p π) < 0 := by
  obtain ⟨s,hs,t,ht,h⟩ := work n (by norm_num)
  have ha : (3:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  have hi : s ∈ Icc 0 π := ⟨hs.1.le,by linarith [hs.2,pi_gt_d2]⟩
  linarith [(strip n ha hi).1,inverse_late n (Ioo_subset_Icc_self ht)]

end Reversal
