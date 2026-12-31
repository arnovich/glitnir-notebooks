import OrbitLoss.Support

/-!
# Sharp energy bounds

The upper bound follows by testing the component parallel to the final
eccentricity vector. For the lower bound apply the same component inequality
to unused rate capacity in the direction of the arc midpoint.
-/

noncomputable section
namespace OrbitLoss
open Set Real

variable {T K W Q : ℝ} {θ v q y p : ℝ → ℝ}

lemma unit_projection (x y u : ℝ) :
    (x * cos u + y * sin u)^2 + (x * sin u - y * cos u)^2 = x^2 + y^2 := by
  linear_combination (x^2 + y^2) * sin_sq_add_cos_sq u

/-- A vector in the sector has a nonnegative parallel projection there.
The half-turn includes the collinear case with a negative horizontal component. -/
lemma in_sector {A B : ℝ} (hW : 0 < W) (hw : W ≤ π)
    (hb : 0 ≤ B) (ha : 0 ≤ A * sin W - B * cos W) :
    ∃ u ∈ Icc 0 W, 0 ≤ A * cos u + B * sin u ∧ A * sin u - B * cos u = 0 := by
  rcases hb.eq_or_lt with h|h
  · rw [← h] at ha ⊢
    rcases le_or_gt 0 A with hp|hn
    · exact ⟨0,left_mem_Icc.mpr hW.le,by simpa using hp,by simp⟩
    have hh : W = π := by
      by_contra he
      have hs := sin_pos_of_pos_of_lt_pi hW (lt_of_le_of_ne hw he)
      linarith [mul_neg_of_neg_of_pos hn hs]
    subst W
    exact ⟨π,right_mem_Icc.mpr pi_pos.le,by simpa using hn.le, by simp⟩
  · let G := fun u => A * sin u - B * cos u
    have hc : Continuous G := by unfold G; fun_prop
    have hz : (0:ℝ) ∈ Icc (G 0) (G W) := ⟨by simp [G, hb], ha⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hW.le hc.continuousOn hz
    refine ⟨u,hu,?_,he⟩
    have h₁ : (A * cos u + B * sin u) * sin u = B := by
      unfold G at he
      linear_combination cos u * he + B * sin_sq_add_cos_sq u
    by_contra! h₂
    have h₃ := sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans hw)
    linarith [mul_nonpos_of_nonpos_of_nonneg h₂.le h₃]

lemma Motion.still (m : Motion T v q y p) (h : Sweep T θ v)
    (d : Capped T K θ q) (hT : 0 ≤ T) (hz : θ T = 0) :
    q T = 0 ∧ y T = 0 ∧ p T = 0 := by
  have hq (s : ℝ) (hs : s ∈ Icc 0 T) : q s = 0 := by
    obtain ⟨h₁,h₂⟩ := h.range hs
    have he : θ s = 0 := le_antisymm (h₂.trans hz.le) h₁
    obtain ⟨h₃,h₄⟩ := (d.restrict hs.2).total (h.restrict hs.2) hs.1
    rw [he,mul_zero] at h₄
    exact le_antisymm h₄ h₃
  have hc : ContinuousOn (fun s => -((y s)^2 + (p s)^2)) (Icc 0 T) :=
    ((m.cy.pow 2).add (m.cp.pow 2)).neg
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun t => -((y t)^2 + (p t)^2)) 0 s := by
    convert (((m.dy s hs).pow 2).add ((m.dp s hs).pow 2)).neg using 1
    norm_num [hq s (Ioo_subset_Icc_self hs)]
    ring
  have he := rising (g := fun _ => 0) hc hd (fun _ _ => le_rfl)
    (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp [m.y0,m.p0] at he
  refine ⟨hq T (right_mem_Icc.mpr hT), ?_, ?_⟩ <;> nlinarith [sq_nonneg (y T),sq_nonneg (p T)]

lemma Motion.upper (m : Motion T v q y p) (h : Sweep T θ v)
    (d : Capped T K θ q) (hT : 0 ≤ T) (hK : 0 < K) (hW : θ T ≤ π) :
    (y T + q T)^2 + (p T)^2 ≤ (ceilingAmp K (q T))^2 := by
  rcases (h.range (right_mem_Icc.mpr hT)).1.eq_or_lt with hz|hz
  · obtain ⟨hq,hy,hp⟩ := m.still h d hT hz.symm
    simp [hq,hy,hp,ceilingAmp]
  obtain ⟨hb, ha⟩ := m.direction h d hT hW
  obtain ⟨u,hu,hu₁,hu₂⟩ := in_sector hz hW hb ha
  have hs := m.support h d hT hK hW (α := θ T - u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  rw [show θ T - (θ T - u) = u by ring] at hs
  rw [← unit_projection (y T + q T) (p T) u, hu₂, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact pow_le_pow_left₀ hu₁ hs 2

lemma amp_signs (hK : 0 < K) (hw : W ≤ π) (hQ : 0 ≤ Q) (hc : Q ≤ K * W) :
    0 ≤ floorAmp K W Q ∧ 0 ≤ ceilingAmp K Q := by
  have ht : 0 ≤ (K * W - Q) / (2 * K) := div_nonneg (by linarith) (by linarith)
  have he : (K * W - Q) / (2 * K) ≤ W/2 :=
    (div_le_iff₀ (by linarith : 0 < 2 * K)).mpr (by linarith)
  have hs : Q / (2*K) ≤ W/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) he) (by linarith))
  · exact mul_nonneg (by linarith) (sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg hQ (by linarith)) (by linarith [pi_pos]))

/-- Maximum-rate history across the entire arc. -/
lemma Sweep.full (h : Sweep T θ v) (K : ℝ) :
    Motion T v (fun t => K * θ t) (fun t => K * (sin (θ t) - θ t))
      (fun t => K * (1 - cos (θ t))) := by
  refine ⟨?_, ?_, by simp [h.start], by simp [h.start], ?_, ?_⟩
  · exact ((continuous_sin.comp_continuousOn h.cont).sub h.cont).const_mul _
  · exact (continuousOn_const.sub (continuous_cos.comp_continuousOn h.cont)).const_mul _
  · intro t ht
    convert (((h.speed t ht).sin).sub (h.speed t ht)).const_mul K using 1
    ring
  · intro t ht
    convert (((h.speed t ht).cos).const_sub 1).const_mul K using 1
    ring

lemma Capped.unused (d : Capped T K θ q) (h : Sweep T θ v) :
    Capped T K θ (fun t => K * θ t - q t) := by
  refine ⟨by simp [h.start,d.start], ?_⟩
  intro s t hs hst ht
  obtain ⟨h₁,h₂⟩ := d.change hs hst ht
  constructor <;> linarith

lemma Motion.unused (m : Motion T v q y p) (h : Sweep T θ v) (K : ℝ) :
    Motion T v (fun t => K * θ t - q t) (fun t => K * (sin (θ t) - θ t) - y t)
      (fun t => K * (1 - cos (θ t)) - p t) := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using (h.full K).linear m 1 (-1)

lemma full_project (K u : ℝ) :
    K * sin u * cos (u/2) + K * (1 - cos u) * sin (u/2) = 2 * K * sin (u/2) := by
  have hs : sin u = 2 * sin (u/2) * cos (u/2) := by
    simpa only [show 2 * (u/2) = u by ring] using sin_two_mul (u/2)
  have hc : cos u = 2 * cos (u/2)^2 - 1 := by
    simpa only [show 2 * (u/2) = u by ring] using cos_two_mul (u/2)
  rw [hs,hc]
  ring

lemma Motion.lower_component (m : Motion T v q y p) (h : Sweep T θ v)
    (d : Capped T K θ q) (hT : 0 ≤ T) (hK : 0 < K) (hW : θ T ≤ π) :
    floorAmp K (θ T) (q T) ≤
      (y T + q T) * cos (θ T/2) + p T * sin (θ T/2) := by
  have hw := (h.range (right_mem_Icc.mpr hT)).1
  have hu := (m.unused h K).support h (d.unused h) hT hK hW
    (α := θ T/2) ⟨by linarith, by linarith⟩
  rw [show θ T - θ T/2 = θ T/2 by ring] at hu
  unfold floorAmp
  linarith [full_project K (θ T)]

theorem Motion.energy_bounds (m : Motion T v q y p) (h : Sweep T θ v)
    (d : Capped T K θ q) (hT : 0 ≤ T) (hK : 0 < K) (hW : θ T ≤ π) :
    twiceEnergy (q T) (y T) (p T) ∈ Icc ((floorAmp K (θ T) (q T))^2 - (1-q T)^2)
      ((ceilingAmp K (q T))^2 - (1-q T)^2) := by
  obtain ⟨hq, hc⟩ := d.total h hT
  have hl := pow_le_pow_left₀ (amp_signs hK hW hq hc).1 (m.lower_component h d hT hK hW) 2
  rw [energy_identity]
  refine ⟨sub_le_sub ?_ le_rfl,sub_le_sub ?_ le_rfl⟩
  · linarith [unit_projection (y T + q T) (p T) (θ T/2),
      sq_nonneg ((y T + q T) * sin (θ T / 2) - p T * cos (θ T / 2))]
  · exact m.upper h d hT hK hW

end OrbitLoss
