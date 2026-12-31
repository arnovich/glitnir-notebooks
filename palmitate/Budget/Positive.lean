module

public import Budget.Uniform

/-! For a fixed terminal t, test the continuous corrected trajectory
against the fixed lower barrier −B(t) in the donor coordinate.
Monotonicity then supplies the inward sign at every earlier violation. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Set MeasureTheory

variable {B : ℝ → ℝ} {D T R t : ℝ} {x : X} {y : ℝ → Y}

theorem correct_change {F : ℝ → Y → Y} {v : Y} {a : ℝ}
    (h : Equation F v T y) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (L : Y →L[ℝ] ℝ) :
    L (y t) - L (y a) = ∫ s in a..t, L (F s (y s)) := by
  have hh := left_mem_Icc.mpr (ha.1.trans ha.2)
  have part (u v : ℝ) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) :
      IntervalIntegrable (fun s => F s (y s)) volume u v := by
    apply h.integrable.mono_set
    rw [uIcc_of_le (ha.1.trans ha.2)]
    exact uIcc_subset_Icc hu hv
  rw [L.intervalIntegral_comp_comm (part a t ha ht),← map_sub,h.integral t ht,h.integral a ha,
    add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left
      (part 0 t hh ht) (part 0 a hh ha)]

theorem InputPlan.positive (h : InputPlan B T) (hr : 0 ≤ R) {v : Y} (hv : 0 ≤ v)
    (hy : Equation (truncated B R) v T y) (ht : t ∈ Icc 0 T) :
    0 ≤ actual B y t := by
  intro i
  let f (s : ℝ) := y s i + feed (B t) i
  have hc : ContinuousOn f (Icc 0 t) :=
    ((continuous_apply i).comp_continuousOn (hy.continuous.mono (Icc_subset_Icc_right ht.2))).add
      continuousOn_const
  have hs : IsClosed {s | s ∈ Icc (0 : ℝ) t ∧ 0 ≤ f s} :=
    isClosed_Icc.isClosed_le continuousOn_const hc
  have ha : 0 ∈ Icc (0 : ℝ) t ∩ {s | s ∈ Icc (0 : ℝ) t ∧ 0 ≤ f s} := by
    refine ⟨left_mem_Icc.mpr ht.1,left_mem_Icc.mpr ht.1,?_⟩
    unfold f
    rw [hy.start h.horizon]
    exact add_nonneg (hv i) (h.feed_nonnegative ht i)
  obtain ⟨r,⟨hr',_,hi⟩,hmax⟩ :=
    (isCompact_Icc.inter_right hs).exists_isMaxOn ⟨0,ha⟩ continuousOn_id
  have hsub : Icc r t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hr'.1 ht.2
  have hlow (s : ℝ) (hs : s ∈ Ioo r t) : f s ≤ 0 := by
    by_contra! hpos
    have hh : s ∈ Icc (0 : ℝ) t := ⟨hr'.1.trans hs.1.le,hs.2.le⟩
    exact hs.1.not_ge (isMaxOn_iff.mp hmax s ⟨hh,hh,hpos.le⟩)
  rcases hr'.2.eq_or_lt with he | he
  · change 0 ≤ f t
    rwa [← he]
  have hlim : ∀ s ∈ Icc r t, f s ≤ 0 := by
    intro s hst
    exact ContinuousWithinAt.closure_le (f := f) (g := fun _ => 0)
      (by rw [closure_Ioo he.ne]; exact hst)
      ((hc s ⟨hr'.1.trans hst.1,hst.2⟩).mono
        (show Ioo r t ⊆ Icc (0 : ℝ) t from fun _ hu => ⟨hr'.1.trans hu.1.le,hu.2.le⟩))
      continuousWithinAt_const hlow
  have hd : 0 ≤ y t i - y r i := by
    have hu := correct_change hy (hsub (left_mem_Icc.mpr he.le)) ht
      (ContinuousLinearMap.proj i : Y →L[ℝ] ℝ)
    apply le_of_le_of_eq _ hu.symm
    apply intervalIntegral.integral_nonneg he.le
    intro s hs
    have hn : actual B y s i ≤ 0 :=
      (add_le_add_right (h.feed_mono (hsub hs) ht hs.2 i) (y s i)).trans (hlim s hs)
    have hzero : clip R (actual B y s) i = 0 := by
      rw [clip,max_eq_right hn,min_eq_left hr]
    exact Reserve.inward le_rfl _ (clip_mem hr (actual B y s)).1 i hzero
  change 0 ≤ f t
  unfold f at hi ⊢
  linarith only [hi,hd]

end Budget
