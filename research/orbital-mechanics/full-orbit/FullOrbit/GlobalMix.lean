import FullOrbit.GlobalData

/-! Convex interpolation of cumulative histories. An extreme increment
of a mixture with positive weight on the seed forces the same increment
of the seed. Apply this on the five legs of a pulse pair. -/

noncomputable section
namespace FullOrbit.Global
open Set Real Wind OrbitLoss

variable {T F Q v : ℝ} {a q : ℝ → ℝ} {z : Choice}

def mix (a q : ℝ → ℝ) (v t : ℝ) := (1-v)*a t + v*q t

lemma mix_cap (d : Capped T F id a) (e : Capped T F id q) (hv : v ∈ Icc 0 1) :
    Capped T F id (mix a q v) := by
  refine ⟨by simp [mix,d.start,e.start],?_⟩
  intro s t hs hst ht
  obtain ⟨ha,ha'⟩ := d.change hs hst ht
  obtain ⟨hq,hq'⟩ := e.change hs hst ht
  have hw := sub_nonneg.mpr hv.2
  unfold mix
  constructor
  · linarith only [mul_nonneg hw ha,mul_nonneg hv.1 hq]
  linarith only [mul_le_mul_of_nonneg_left ha' hw,mul_le_mul_of_nonneg_left hq' hv.1]

private lemma endpoint {x y w : ℝ} (hx : x ∈ Icc 0 w) (hy : y ∈ Icc 0 w)
    (hv : v ∈ Ico 0 1) (h : (1-v)*x+v*y = 0 ∨ (1-v)*x+v*y = w) :
    (1-v)*x+v*y = x := by
  have hw := sub_pos.mpr hv.2
  rcases h with h|h
  · rw [h]
    exact hx.1.eq_or_lt.resolve_right fun he => by
      linarith only [h,mul_pos hw he,mul_nonneg hv.1 hy.1]
  rw [h]
  exact (hx.2.eq_or_lt.resolve_right fun he => by
    linarith only [h,mul_lt_mul_of_pos_left he hw,mul_le_mul_of_nonneg_left hy.2 hv.1]).symm

/-- All four switches may coincide. No positive duration is required. -/
theorem mix_pulse (hf : 0 < F) (d : Capped T F id a) (e : Capped T F id q)
    (hv : v ∈ Ico 0 1) (hz : z ∈ parameters T F Q)
    (eq : EqOn (mix a q v) (pulse F Q z) (Icc 0 T)) :
    EqOn (mix a q v) a (Icc 0 T) := by
  let f := pulse F Q z
  have step {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (at_s : f s = a s)
      (ex : f t - f s = 0 ∨ f t - f s = F*(t-s)) : f t = a t := by
    have h : f t-f s = (1-v)*(a t-a s)+v*(q t-q s) := by
      unfold f
      rw [← eq ⟨hs.trans hst,ht⟩,← eq ⟨hs,hst.trans ht⟩,mix,mix]
      ring
    rw [h] at ex
    have he := h.trans (endpoint (d.change hs hst ht) (e.change hs hst ht) hv ex)
    linarith
  let b := z.1 + z.2.1 / F
  let c := z.1 + (z.2.1 + z.2.2) / F
  let D := z.1 + (Q + z.2.2) / F
  have hb : z.1 ≤ b := le_add_of_nonneg_right (div_nonneg hz.2.1.1 hf.le)
  have hc : b ≤ c := add_le_add_right
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hz.2.2.1) hf.le) _
  have hd : c ≤ D := add_le_add_right
    (div_le_div_of_nonneg_right (add_le_add_left hz.2.1.2 _) hf.le) _
  have ht : D ≤ T := by
    unfold D
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hf]
    linarith [hz.2.2.2]
  have legs (t : ℝ) (h : z.1 ≤ t) :
      (t ≤ b → f t = F*(t-z.1)) ∧ (t ∈ Icc b c → f t = z.2.1) ∧
      (t ∈ Icc c D → f t = F*(t-z.1)-z.2.2) ∧ (D ≤ t → f t = Q) := by
    have hh := burst_legs hf hz.2.1 hz.2.2.1 (t-z.1)
    unfold f
    rw [pulse,max_eq_left (sub_nonneg.mpr h)]
    dsimp only [b,c,D]
    exact ⟨fun h₁ => hh.1 (by linarith),fun h₁ => hh.2.1 ⟨by linarith [h₁.1],by linarith [h₁.2]⟩,
      fun h₁ => hh.2.2.1 ⟨by linarith [h₁.1],by linarith [h₁.2]⟩,fun h₁ => hh.2.2.2 (by linarith)⟩
  have h₀ : f 0 = a 0 := (HalfOrbit.wait hz hz.1.1).trans d.start.symm
  have s₀ (t : ℝ) (h : t ∈ Icc 0 z.1) : f t = a t :=
    step le_rfl h.1 (h.2.trans hz.1.2) h₀ (Or.inl
      (sub_eq_zero.mpr ((HalfOrbit.wait hz h.2).trans (HalfOrbit.wait hz hz.1.1).symm)))
  have s₁ (t : ℝ) (h : t ∈ Icc z.1 b) : f t = a t := by
    apply step hz.1.1 h.1 (h.2.trans (hc.trans (hd.trans ht))) (s₀ _ (right_mem_Icc.mpr hz.1.1))
    right
    rw [(legs t h.1).1 h.2,(legs _ le_rfl).1 hb]
    ring
  have s₂ (t : ℝ) (h : t ∈ Icc b c) : f t = a t := by
    apply step (hz.1.1.trans hb) h.1 (h.2.trans (hd.trans ht)) (s₁ _ (right_mem_Icc.mpr hb))
    left
    rw [(legs t (hb.trans h.1)).2.1 h,(legs b hb).2.1 (left_mem_Icc.mpr hc),sub_self]
  have s₃ (t : ℝ) (h : t ∈ Icc c D) : f t = a t := by
    apply step (hz.1.1.trans (hb.trans hc)) h.1 (h.2.trans ht) (s₂ _ (right_mem_Icc.mpr hc))
    right
    rw [(legs t (hb.trans (hc.trans h.1))).2.2.1 h,
      (legs c (hb.trans hc)).2.2.1 (left_mem_Icc.mpr hd)]
    ring
  intro t h
  refine (eq h).trans ?_
  rcases le_total t z.1 with h₁|h₁
  · exact s₀ t ⟨h.1,h₁⟩
  rcases le_total t b with h₂|h₂
  · exact s₁ t ⟨h₁,h₂⟩
  rcases le_total t c with h₃|h₃
  · exact s₂ t ⟨h₂,h₃⟩
  rcases le_total t D with h₄|h₄
  · exact s₃ t ⟨h₃,h₄⟩
  apply step (hz.1.1.trans (hb.trans (hc.trans hd))) h₄ h.2 (s₃ _ (right_mem_Icc.mpr hd))
  left
  rw [(legs t h₁).2.2.2 h₄,(legs D (hb.trans (hc.trans hd))).2.2.2 le_rfl,sub_self]

end FullOrbit.Global
