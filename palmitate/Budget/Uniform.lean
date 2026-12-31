module

public import Budget.Projection

/-! A fixed point for the truncated 70-coordinate system with monotone forcing. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Input Bridge.Reserve Set MeasureTheory

def truncated (B : ℝ → ℝ) (R t : ℝ) (v : Y) := rhs 0 (clip R (v + feed (B t)))

variable {B : ℝ → ℝ} {D T R t : ℝ} {x : X} {y : ℝ → Y}

theorem InputPlan.bounds (h : InputPlan B T) (ht : t ∈ Icc 0 T) : B t ∈ Icc 0 (B T) :=
  ⟨h.starts ▸ h.increasing (left_mem_Icc.mpr h.horizon) ht ht.1,
    h.increasing ht (right_mem_Icc.mpr h.horizon) ht.2⟩

theorem InputPlan.feed_mono (h : InputPlan B T) {s : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hle : s ≤ t) : feed (B s) ≤ feed (B t) := by
  intro i
  cases i
  · exact h.increasing hs ht hle
  exact le_rfl

theorem InputPlan.feed_nonnegative (h : InputPlan B T) (ht : t ∈ Icc 0 T) :
    0 ≤ feed (B t) := by
  intro i
  cases i
  · exact (h.bounds ht).1
  exact le_rfl

theorem InputPlan.actual_integrable (h : InputPlan B T)
    (hy : ContinuousOn y (Icc 0 T)) : IntegrableOn (actual B y) (Icc 0 T) := by
  have hb : IntervalIntegrable B volume 0 T := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le h.horizon]
    exact h.increasing
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.horizon] at hb
  have hs : ∀ t, feed (B t) = B t • feed 1 := by
    intro t
    ext i
    cases i <;> simp [feed, together]
  unfold actual
  simp only [hs]
  exact (hy.integrableOn_Icc (μ := volume)).add (hb.smul_const (feed 1))

theorem InputPlan.uniform (h : InputPlan B T) (hr : 0 ≤ R) :
    ∃ K, Uniform (truncated B R) T K := by
  obtain ⟨k,hl⟩ := compact_lipschitz (Reserve.smooth (le_refl 0))
    (isCompact_Icc : IsCompact (Icc (0 : Y) (fun _ => R))) (fun _ hx => hx.1)
  have hc : LipschitzWith (k*1) (rhs 0 ∘ clip R) :=
    lipschitzOnWith_univ.mp (hl.comp (clip_lipschitz R).lipschitzOnWith
      (fun x _ => clip_mem hr x))
  refine ⟨k+1,h.horizon,by positivity,?_,?_⟩
  · intro s _ v w
    have hu := hc.dist_le_mul (v + feed (B s)) (w + feed (B s))
    rw [mul_one,dist_add_right] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
  · intro y hy
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.horizon]
    have hi := h.actual_integrable hy
    have hm := hc.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : Y) (fun _ => R))).exists_bound_of_continuousOn
      (show ContinuousOn (rhs 0) (Icc 0 (fun _ => R)) from
        fun v hv => (Reserve.smooth le_rfl v hv.1).continuousAt.continuousWithinAt)
    exact (integrableOn_const (measure_Icc_lt_top : volume (Icc (0 : ℝ) T) < ⊤).ne
      (C := C)).mono' hm (Filter.Eventually.of_forall fun s => hC _ (clip_mem hr (actual B y s)))

end Budget
