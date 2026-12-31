import OrbitLoss.TimeRate

/-! A physical-time corollary with an explicit strictly negative energy margin. -/

noncomputable section
namespace OrbitLoss
open Set Real

variable {T F K : ℝ} {θ r q p : ℝ → ℝ}

lemma turn_loss_monotone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    s - sin s ≤ t - sin t := by
  have hd (x : ℝ) (_ : x ∈ Ioo 0 t) :
      HasDerivAt (fun u => u - sin u) (1 - cos x) x := (hasDerivAt_id' x).sub (hasDerivAt_sin x)
  exact rising (continuous_id.sub continuous_sin).continuousOn hd
    (fun x _ => sub_nonneg.mpr (cos_le_one x)) ⟨hs,hst⟩ (right_mem_Icc.mpr (hs.trans hst)) hst

/-- Sufficient conversion from a physical-time cap F to an angular cap K. -/
theorem Newton.angle_rate (n : Newton T θ q r p) (d : Capped T F id q)
    (hT : T < π) (hF : 0 ≤ F) (hK : 0 < K) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ε ≤ 1 - F * (T - sin T)) (hfk : F ≤ K * ε^2) :
    Capped T K θ q := by
  let G := fun t => K * θ t - F * t
  have hg : ContinuousOn G (Icc 0 T) := (n.turn.cont.const_mul K).sub (continuousOn_id.const_mul F)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt G (K * (r t)⁻¹ ^ 2 - F) t := by
    simpa using! ((n.turn.speed t ht).const_mul K).sub ((hasDerivAt_id' t).const_mul F)
  have hs (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 ≤ K * (r t)⁻¹ ^ 2 - F := by
    have hl := (n.restrict ht.2.le).inverse_lower (d.restrict ht.2.le) ht.1.le (ht.2.trans hT) hF
    have he : ε ≤ (r t)⁻¹ := by
      linarith [mul_le_mul_of_nonneg_left (turn_loss_monotone ht.1.le ht.2.le) hF]
    exact sub_nonneg.mpr (hfk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε he 2) hK.le))
  refine ⟨d.start, ?_⟩
  intro s t h₁ h₂ h₃
  have h := rising hg hd hs ⟨h₁,h₂.trans h₃⟩ ⟨h₁.trans h₂,h₃⟩ h₂
  obtain ⟨hl,hu⟩ := d.change h₁ h₂ h₃
  dsimp only [G,id] at h hu
  exact ⟨hl,by linarith⟩

/-- Tangency at π/6 gives enough slack for the 51 percent example. -/
lemma half_sine : sin (1/2) < 12/25 := by
  let c := cos (π/6)
  have hd (t : ℝ) (_ : t ∈ Ioo 0 (π/6)) :
      HasDerivAt (fun x => sin x - c*x) (cos t - c) t := by
    simpa using! (hasDerivAt_sin t).sub ((hasDerivAt_id' t).const_mul c)
  have hm := rising (continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn hd
    (fun t ht => sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi ht.1.le
      (by linarith [pi_pos]) ht.2.le))
    (show (1:ℝ)/2 ∈ Icc 0 (π/6) from ⟨by norm_num, by linarith [pi_gt_d2]⟩)
    (right_mem_Icc.mpr (by positivity)) (by linarith [pi_gt_d2])
  have hc : 43/50 ≤ c := by
    unfold c
    rw [cos_pi_div_six]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg (3:ℝ)]
  change sin (1/2) - c * (1/2) ≤ sin (π/6) - c * (π/6) at hm
  rw [sin_pi_div_six] at hm
  have h := mul_le_mul hc (show (7:ℝ)/300 ≤ π/6 - 1/2 by linarith [pi_gt_d2])
    (by norm_num) (by linarith)
  linarith

/-- Even losing 51 percent can be guaranteed compatible with binding.
The initial orbital period is 2π. Both caps here are in physical time.
If loss stops at T, the instantaneous energy is the orbital energy
of the remaining constant-mass system. -/
theorem quarter_period (n : Newton T θ q r p) (d : Capped T (1/3) id q)
    (ht : T ∈ Icc 0 (π/2)) (hq : q T ≤ 51/100) :
    energy₂ (q T) (r T) (p T) < -3/10000 := by
  have hT : T < π := by linarith [ht.2,pi_pos]
  have hr : 17/21 ≤ 1 - 1/3 * (T - sin T) := by
    have hl := turn_loss_monotone ht.1 ht.2
    rw [sin_pi_div_two] at hl
    linarith [pi_lt_d4]
  have hK : 0 < (51:ℝ)/100 := by norm_num
  have dc := n.angle_rate d hT (by norm_num) hK (by norm_num) hr (by norm_num)
  have hu := (n.motion.energy_bounds n.turn dc ht.1 hK ((n.angle_le d ht.1 hT).trans hT.le)).2
  obtain ⟨hl,hc⟩ := dc.total n.turn ht.1
  have h₀ : 0 ≤ q T / (2 * (51/100)) := by positivity
  have h₁ : q T / (2 * (51/100)) ≤ 1/2 := (div_le_iff₀ (by norm_num)).mpr (by linarith)
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_d2]) h₁
  have h₂ : ceilingAmp (51/100) (q T) ≤ (51/50) * (12/25) := by
    unfold ceilingAmp
    linarith [half_sine]
  have h₃ := (amp_signs hK ((n.angle_le d ht.1 hT).trans hT.le) hl hc).2
  rw [energy_coordinates]
  linarith [pow_le_pow_left₀ h₃ h₂ 2, pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 49/100) (by linarith : 49/100 ≤ 1 - q T) 2]

end OrbitLoss
