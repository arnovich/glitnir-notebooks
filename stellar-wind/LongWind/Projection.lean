import OrbitLoss.Direction
import OrbitLoss.Existence

/-!
# A projection estimate for monotone loss

No derivative of the driver is used here. When a nondecreasing
quantity multiplies a nonpositive cosine correction, replacing it
by its current value gives a smooth upper comparison from the right.
-/

noncomputable section
namespace LongWind
open OrbitLoss Set Real Filter Topology

structure Law (T : ℝ) (q : ℝ → ℝ) : Prop where
  cont : ContinuousOn q (Icc 0 T)
  start : q 0 = 0
  mono : MonotoneOn q (Icc 0 T)
  finish : q T ≤ 1

variable {T F : ℝ} {q f y p v θ : ℝ → ℝ}

lemma of_cap (hF : 0 ≤ F) (d : Capped T F id q) (e : q T ≤ 1) : Law T q :=
  ⟨d.continuous hF,d.start,fun _ hs _ ht h => sub_nonneg.mp (d.change hs.1 h ht.2).1,e⟩

lemma Law.bounds (d : Law T q) {t : ℝ} (h : t ∈ Icc 0 T) : q t ∈ Icc 0 1 := by
  have ht := h.1.trans h.2
  exact ⟨d.start.ge.trans (d.mono (left_mem_Icc.mpr ht) h h.1),
    (d.mono h (right_mem_Icc.mpr ht) h.2).trans d.finish⟩

lemma Law.restrict (d : Law T q) {t : ℝ} (h : t ∈ Icc 0 T) : Law t q :=
  ⟨d.cont.mono (Icc_subset_Icc_right h.2),d.start,d.mono.mono (Icc_subset_Icc_right h.2),
    (d.bounds h).2⟩

lemma touched (ht : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T))
    (h : ∀ t ∈ Ioo 0 T, ∃ g, HasDerivAt g 0 t ∧ f t = g t ∧
      ∀ z ∈ Icc t T, f z ≤ g z) : f T ≤ f 0 := by
  rcases ht.eq_or_lt with he|he
  · rw [he]
  have step (s : ℝ) (hs : s ∈ Ioc 0 T) : f T ≤ f s := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary
      (hc.mono (Icc_subset_Icc_left hs.1.le)) (B := fun _ => f s) (B' := fun _ => 0)
      le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) ?_
      (right_mem_Icc.mpr hs.2)
    intro t ht r hr
    obtain ⟨g,dg,hg,hb⟩ := h t ⟨hs.1.trans_le ht.1,ht.2⟩
    have hu : ∀ᶠ z in 𝓝[>] t, t < z ∧ z < T :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2))
    refine ((dg.hasDerivWithinAt.liminf_right_slope_le hr).and_eventually hu).mono ?_
    rintro z ⟨hz,hl,hr⟩
    refine lt_of_le_of_lt ?_ hz
    rw [slope_def_field,slope_def_field,hg]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hb z ⟨hl.le,hr.le⟩) _)
      (sub_nonneg.mpr hl.le)
  have hz : 0 ∈ closure (Ioc 0 T) := by
    rw [closure_Ioc he.ne]
    exact left_mem_Icc.mpr ht
  exact ContinuousWithinAt.closure_le hz continuousWithinAt_const
    ((hc _ (left_mem_Icc.mpr ht)).mono Ioc_subset_Icc_self) step

theorem projection (m : Motion T v q y p) (h : Sweep T θ v) (d : Law T q)
    (ht : 0 ≤ T) (β : ℝ) : (y T+q T)*cos β + p T*sin β ≤ q T := by
  let α := θ T-β
  let G := fun s => component α θ y p s + q s * (cos (θ s - α)-1)
  have cg : ContinuousOn G (Icc 0 T) :=
    (m.component_cont h α).add (d.cont.mul
      ((continuous_cos.comp_continuousOn (h.cont.sub continuousOn_const)).sub continuousOn_const))
  have hg : G T ≤ G 0 := by
    apply touched ht cg
    intro t hs
    refine ⟨fun s => component α θ y p s + q t * (cos (θ s - α)-1),?_,rfl,?_⟩
    · convert (m.component_deriv h α t hs).add
        ((((h.speed t hs).sub_const α).cos.sub_const 1).const_mul (q t)) using 1
      ring
    intro s hu
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right
      (d.mono (Ioo_subset_Icc_self hs) ⟨hs.1.le.trans hu.1,hu.2⟩ hu.1)
      (sub_nonpos.mpr (cos_le_one _)))
  simp [G,component,d.start,m.y0,m.p0,α] at hg
  linarith

lemma strip (m : Motion T v q y p) (h : Sweep T θ v) (d : Law T q)
    (ht : 0 ≤ T) : -2*q T ≤ y T ∧ y T ≤ 0 ∧ |p T| ≤ q T := by
  have h₁ := projection m h d ht 0
  have h₂ := projection m h d ht π
  have h₃ := projection m h d ht (π/2)
  have h₄ := projection m h d ht (-(π/2))
  simp at h₁ h₂ h₃ h₄
  rw [abs_le]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end LongWind
