import SAIF.Contact

/-! # The safety boundary decreases strictly with waiting time

Every comparison is made at the same elapsed time. The two minima need
not occur at the same time. The unloaded controller difference provides
a continuous quantitative bound on the change of critical capacity.
-/

namespace SAIF
open Set

variable {τ σ L : ℝ} {X Y : ℝ → State}

private theorem contact {τ : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hx : LoadBounds τ (boundary τ) X) :
    ∃ s ∈ Icc (1/2:ℝ) (3/5), X (τ+s) 1 = 9/5 := by
  obtain ⟨m,hm,_,low,_⟩ := boundary_touch hτ hx
  exact ⟨m-τ, ⟨by linarith [hm.1],by linarith [hm.2]⟩, by rw [add_sub_cancel,low]⟩

private theorem early_time {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) (3/5)) :
    s ∈ Icc (0:ℝ) (9/10) := Icc_subset_Icc (by norm_num) (by norm_num) hs

private theorem time_in_run {s : ℝ} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hs : s ∈ Icc (1/2:ℝ) (3/5)) : τ+s ∈ Icc τ 100 :=
  ⟨by linarith [hs.1],by linarith [hs.2,hτ.2]⟩

private theorem boundary_nonneg (hτ : τ ∈ Icc (14:ℝ) 87) : 0 ≤ boundary τ :=
  le_trans (by norm_num) (boundary_range hτ).1

theorem boundary_decreases : StrictAntiOn boundary (Icc (14:ℝ) 87) := by
  intro τ hτ σ hσ lt
  have pos := boundary_nonneg hτ
  obtain ⟨X,hx⟩ := load_exists τ (boundary τ) hτ pos
  obtain ⟨Y,hy⟩ := load_exists σ (boundary τ) hσ pos
  obtain ⟨s,hs,eq⟩ := contact hτ hx
  have drop := earlier_higher hτ hσ lt ⟨pos,(boundary_range hτ).2⟩ hx hy s (early_time hs)
  by_contra! h
  exact (drop.trans_eq eq).not_ge ((safe_iff hσ pos hy).mpr h _ (time_in_run hσ hs)).1

theorem boundary_change (hτ : τ ∈ Icc (14:ℝ) 87) (hσ : σ ∈ Icc (14:ℝ) 87)
    (lt : τ < σ) (hx : LoadBounds τ (boundary τ) X) (hy : LoadBounds σ (boundary σ) Y) :
    let d := imbalance (X τ) - imbalance (Y σ)
    5/21*d ≤ boundary τ - boundary σ ∧ boundary τ - boundary σ ≤ 55/28*d := by
  intro d
  have pos := boundary_nonneg hσ
  have small := (boundary_range hτ).2
  have gap := boundary_decreases hτ hσ lt
  obtain ⟨Z,hz⟩ := load_exists τ (boundary σ) hτ pos
  have same := same_start hτ hz hx (right_mem_Icc.mpr (by linarith [hτ.1]))
  have change := delay_response hτ hσ lt ⟨pos,gap.le.trans small⟩ hz hy
  dsimp only at change
  rw [same] at change
  have ord := short_order hτ pos gap small hz hx
  obtain ⟨s,hs,es⟩ := contact hτ hx
  obtain ⟨t,ht,et⟩ := contact hσ hy
  have stayX := (safe_iff hτ (boundary_nonneg hτ) hx).mpr le_rfl _ (time_in_run hτ ht)
  have stayY := (safe_iff hσ pos hy).mpr le_rfl _ (time_in_run hσ hs)
  unfold d
  constructor
  · linarith only [es,stayY.1,change.1,(change.2 s (early_time hs)).1,(ord s hs).2]
  · linarith only [et,stayX.1,change.1,(change.2 t (early_time ht)).2,(ord t ht).1]


theorem boundary_continuous : ContinuousOn boundary (Icc (14:ℝ) 87) := by
  obtain ⟨Z,hz⟩ := load_exists 87 0 (by constructor <;> norm_num) le_rfl
  let D := fun t => imbalance (Z t)
  have hc : ContinuousOn D (Icc (14:ℝ) 87) := by
    have H := hz.run.left.continuous.mono (Icc_subset_Icc (by norm_num : (0:ℝ) ≤ 14) le_rfl)
    exact ((continuous_apply 2).comp_continuousOn H).sub
      ((continuous_apply 3).comp_continuousOn H)
  have upper {a b : ℝ} (ha : a ∈ Icc (14:ℝ) 87) (hb : b ∈ Icc (14:ℝ) 87) (lt : a < b) :
      dist (boundary a) (boundary b) ≤ 2 * dist (D a) (D b) := by
    obtain ⟨X,hx⟩ := load_exists a (boundary a) ha (boundary_nonneg ha)
    obtain ⟨Y,hy⟩ := load_exists b (boundary b) hb (boundary_nonneg hb)
    have estimate := (boundary_change ha hb lt hx hy).2
    rw [shared_wait ha ha.2 hx hz, shared_wait hb hb.2 hy hz] at estimate
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (boundary_decreases ha hb lt)), Real.dist_eq]
    have norm : imbalance (Z a) - imbalance (Z b) ≤ |D a-D b| := le_abs_self _
    linarith only [estimate,norm,abs_nonneg (D a-D b)]
  apply Metric.continuousOn_iff.mpr
  intro b hb ε hε
  obtain ⟨δ,hδ,ok⟩ := Metric.continuousOn_iff.mp hc b hb (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro a ha lt
  have bound : dist (boundary a) (boundary b) ≤ 2 * dist (D a) (D b) := by
    rcases lt_trichotomy a b with l | e | g
    · exact upper ha hb l
    · simp [e]
    · rw [dist_comm, dist_comm (D a)]
      exact upper hb ha g
  linarith only [bound,ok a ha lt]

/-- Every capacity strictly between the two endpoint thresholds has
one last safe switch time in the open interval (14,87). -/
theorem one_last_time (hL : L ∈ Ioo (boundary 87) (boundary 14)) :
    ∃! t, t ∈ Ioo (14:ℝ) 87 ∧ boundary t = L := by
  obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo' (by norm_num : (14:ℝ) ≤ 87)
    boundary_continuous hL
  refine ⟨t,⟨ht,eq⟩,?_⟩
  intro u hu
  exact boundary_decreases.injOn (Ioo_subset_Icc_self hu.1) (Ioo_subset_Icc_self ht)
    (hu.2.trans eq.symm)

end SAIF
