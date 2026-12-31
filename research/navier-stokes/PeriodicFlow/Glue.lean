import PeriodicFlow.Segment
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! Restart the spectral equation with matching data. The joined trajectory has
a single continuous right-hand side, so its derivative exists even at the restart. -/

noncomputable section
namespace PeriodicFlow

open Set

variable {G E : Type*}
    {S T : ℝ} {u v : ℝ → G → E}

/-- Concatenation in local time coordinates. -/
def joinPath (S : ℝ) (u v : ℝ → G → E) (s : ℝ) : G → E :=
  if s ≤ S then u s else v (s - S)

theorem join_left {s : ℝ} (h : s ≤ S) : joinPath S u v s = u s := by
  simp [joinPath, h]

theorem join_right {s : ℝ} (he : u S = v 0) (h : S ≤ s) : joinPath S u v s = v (s-S) := by
  rcases h.eq_or_lt with rfl | h'
  · simp [joinPath, he]
  simp [joinPath, not_le.mpr h']

variable [NormedAddCommGroup E]

/-- Each moment retains a summable envelope, the sum of the two original envelopes. -/
theorem join_regular (hs : 0 ≤ S) (ht : 0 ≤ T) (hu : Regular S u) (hv : Regular T v)
    (he : u S = v 0) : Regular (S + T) (joinPath S u v) := by
  have shift : MapsTo (fun s => s - S) (Icc S (S + T)) (Icc 0 T) := by
    intro s h
    exact ⟨sub_nonneg.mpr h.1, sub_le_iff_le_add.mpr (by rw [add_comm]; exact h.2)⟩
  constructor
  · intro k
    rw [← Icc_union_Icc_eq_Icc hs (le_add_of_nonneg_right ht)]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact (hu.cont k).congr (fun _ hx => congrFun (join_left hx.2) k)
    · have hcont := (hv.cont k).comp' (continuousOn_id.sub continuousOn_const) shift
      exact hcont.congr (fun _ hx => congrFun (join_right he hx.1) k)
  obtain ⟨f, hf, sf, bf⟩ := hu.dom
  obtain ⟨g, hg, sg, bg⟩ := hv.dom
  refine ⟨fun k => f k + g k, fun k => add_nonneg (hf k) (hg k), sf.add sg, ?_⟩
  intro s h k
  rcases le_total s S with hl | hr
  · rw [join_left hl]
    exact (bf s ⟨h.1,hl⟩ k).trans (le_add_of_nonneg_right (hg _))
  rw [join_right he hr]
  exact (bg _ (shift ⟨hr,h.2⟩) k).trans (le_add_of_nonneg_left (hf _))

/-- Recover a common derivative at the joining instant from the primitive on both sides. -/
theorem join_derivative [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E}
    (hs : 0 < S) (ht : 0 < T) (cf : ContinuousOn f (Icc 0 (S+T)))
    (cg : ContinuousOn g (Icc 0 (S+T)))
    (hl : ∀ t ∈ Ioo (0:ℝ) S, HasDerivAt f (g t) t)
    (hr : ∀ t ∈ Ioo S (S+T), HasDerivAt f (g t) t) :
    HasDerivAt f (g S) S := by
  have hst : S < S + T := lt_add_of_pos_right _ ht
  have hint : EqOn f (fun t => f S + ∫ z in S..t, g z) (Icc 0 (S+T)) := by
    intro t h
    dsimp only
    rcases le_total t S with hle | hge
    · have sub := Icc_subset_Icc h.1 hst.le
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        hle (cf.mono sub) (fun z hz => hl z ⟨h.1.trans_lt hz.1,hz.2⟩)
          ((cg.mono sub).intervalIntegrable_of_Icc hle)]
      abel
    · have sub := Icc_subset_Icc hs.le h.2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hge (cf.mono sub)
        (fun z hz => hr z ⟨hz.1,hz.2.trans_le h.2⟩)
        ((cg.mono sub).intervalIntegrable_of_Icc hge)]
      abel
  have d := intervalIntegral.integral_hasDerivAt_right
    ((cg.mono (Icc_subset_Icc hs.le hst.le)).intervalIntegrable_of_Icc le_rfl)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (cg.mono Ioo_subset_Icc_self) S ⟨hs,hst⟩)
    (cg.continuousAt (Icc_mem_nhds hs hst))
  exact (d.const_add _).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hs hst) (fun _ h => hint h))

variable [InnerProductSpace ℂ E] {r : G → ℝ}

theorem join_smooth (hs : 0 ≤ S) (ht : 0 ≤ T) (hu : SmoothPath r S u) (hv : SmoothPath r T v)
    (he : u S = v 0) : SmoothPath r (S + T) (joinPath S u v) := by
  intro j
  have eq : (fun s k => (r k ^ j) • joinPath S u v s k) =
      joinPath S (fun s k => (r k ^ j) • u s k) (fun s k => (r k ^ j) • v s k) := by
    funext s k
    unfold joinPath
    split <;> rfl
  rw [eq]
  exact join_regular hs ht (hu j) (hv j) (by rw [he])

variable [AddCommGroup G] [DecidableEq G] [CompleteSpace E] {n : G → E}

theorem joined_segment (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hs : 0 < S) (ht : 0 < T)
    (hu : Segment n r S u) (hv : Segment n r T v) (he : u S = v 0) :
    Segment n r (S + T) (joinPath S u v) := by
  let w := joinPath S u v
  have hw : SmoothPath r (S+T) w := join_smooth hs.le ht.le hu.smooth hv.smooth he
  refine ⟨hw, ?_⟩
  intro k s h
  let rhs := fun t => flux n (velocity r (w t)) k - (r k ^ 2) • w t k
  have hl (t : ℝ) (h : t ∈ Ioo (0:ℝ) S) :
      HasDerivAt (fun z => w z k) (rhs t) t := by
    unfold rhs w
    rw [join_left h.2.le]
    apply (hu.eqn k t h).congr_of_eventuallyEq
    exact Filter.eventually_of_mem (Iio_mem_nhds h.2)
      (fun z hz => congrFun (join_left (le_of_lt hz)) k)
  have hr (t : ℝ) (h : t ∈ Ioo S (S+T)) :
      HasDerivAt (fun z => w z k) (rhs t) t := by
    unfold rhs w
    rw [join_right he h.1.le]
    have hshift : t - S ∈ Ioo (0:ℝ) T :=
      ⟨sub_pos.mpr h.1, sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact h.2)⟩
    have d := (hv.eqn k _ hshift).scomp t ((hasDerivAt_id' t).sub_const S)
    rw [one_smul] at d
    apply d.congr_of_eventuallyEq
    exact Filter.eventually_of_mem (Ioi_mem_nhds h.1)
      (fun z hz => congrFun (join_right he (le_of_lt hz)) k)
  rcases lt_trichotomy s S with l | e | g
  · exact hl s ⟨h.1,l⟩
  · subst s
    have cf := hw.base.cont k
    have cg : ContinuousOn rhs (Icc 0 (S+T)) :=
      ((hw.velocities.base.accel n hn).cont k).sub (continuousOn_const.smul cf)
    exact join_derivative hs ht cf cg hl hr
  exact hr s ⟨g,h.2⟩

theorem glue_segments (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hs : 0 < S) (ht : 0 < T)
    (hu : Segment n r S u) (hv : Segment n r T v) (he : u S = v 0) :
    ∃ w, Segment n r (S + T) w ∧ w 0 = u 0 :=
  ⟨joinPath S u v, joined_segment hn hs ht hu hv he, join_left hs.le⟩

end PeriodicFlow
