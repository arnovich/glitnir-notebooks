import SAIF.Boundary

/-! # What happens at and just above the threshold?

At the boundary the output just touches the lower edge. At higher nearby
capacities, crossing it creates exactly one connected interval outside the
band. No claim of monotonicity of the later recovery is needed.
-/

namespace SAIF
open Set

variable {τ L : ℝ} {X : ℝ → State}

/-- One strict dip followed by values above the target floor. -/
theorem one_dip {m u : ℝ} (hs : solves L τ 100 X) (h₁ : τ < m) (h₂ : m < u)
    (h₃ : u ≤ 100) (down : StrictAntiOn (fun t => X t 1) (Icc τ m))
    (up : StrictMonoOn (fun t => X t 1) (Icc m u)) (start : 9/5 < X τ 1)
    (low : X m 1 < 9/5) (endpoints : ∀ t ∈ Icc u 100, 9/5 < X t 1)
    (top : ∀ t ∈ Icc τ 100, X t 1 < 11/5) :
    ∃ a ∈ Ioo τ m, ∃ b ∈ Ioo m u, X a 1 = 9/5 ∧ X b 1 = 9/5 ∧
      ∀ t ∈ Icc τ 100, X t 1 ∉ Icc (9/5:ℝ) (11/5) ↔ t ∈ Ioo a b := by
  have hc : ContinuousOn (fun t => X t 1) (Icc τ 100) :=
    (continuous_apply 1).comp_continuousOn hs.continuous
  obtain ⟨a,ha,ea⟩ := intermediate_value_Ioo' h₁.le
    (hc.mono (Icc_subset_Icc le_rfl (h₂.le.trans h₃))) ⟨low,start⟩
  obtain ⟨b,hb,eb⟩ := intermediate_value_Ioo h₂.le
    (hc.mono (Icc_subset_Icc h₁.le h₃)) ⟨low,endpoints u ⟨le_rfl,h₃⟩⟩
  refine ⟨a,ha,b,hb,ea,eb,?_⟩
  intro t ht
  have A := Ioo_subset_Icc_self ha
  have B := Ioo_subset_Icc_self hb
  constructor
  · intro outside
    have lt : X t 1 < 9/5 := lt_of_not_ge (fun h => outside ⟨h,(top t ht).le⟩)
    constructor
    · by_contra! h
      have z := down.antitoneOn ⟨ht.1,h.trans A.2⟩ A h
      exact lt.not_ge (ea.symm.trans_le z)
    · by_contra! h
      rcases le_total t u with near | far
      · have z := up.monotoneOn B ⟨B.1.trans h,near⟩ h
        exact lt.not_ge (eb.symm.trans_le z)
      · exact lt.not_ge (endpoints t ⟨far,ht.2⟩).le
  · intro inside
    have lt : X t 1 < 9/5 := by
      rcases le_total t m with earlier | later
      · exact (down A ⟨ht.1,earlier⟩ inside.1).trans_eq ea
      · exact (up ⟨later,inside.2.le.trans B.2⟩ B inside.2).trans_eq eb
    exact fun h => lt.not_ge h.1

theorem boundary_touch (hτ : τ ∈ Icc (14:ℝ) 87) (hx : LoadBounds τ (boundary τ) X) :
    ∃ m ∈ Ioo (τ+1/2) (τ+3/5), field (boundary τ) (X m) 1 = 0 ∧ X m 1 = 9/5 ∧
      ∀ t ∈ Icc τ 100, t ≠ m → 9/5 < X t 1 := by
  have range := boundary_range hτ
  have hL : 0 ≤ boundary τ := by linarith [range.1]
  obtain ⟨m,hm,eq,down,up⟩ := near_valley hτ range hx
  obtain ⟨stay,t,ht,hit⟩ := ((boundary_spec hτ).2 _ hL X hx).2.1 rfl
  have p : τ ≤ m := by linarith [hm.1]
  have q : m ≤ τ+9/10 := by linarith [hm.2]
  have low := (stay m ⟨p,by linarith [q,hτ.2]⟩).1
  have least (s : ℝ) (hs : s ∈ Icc τ (τ+9/10)) (ne : s ≠ m) : X m 1 < X s 1 := by
    rcases lt_or_gt_of_ne ne with a | b
    · exact down ⟨hs.1,a.le⟩ ⟨p,le_rfl⟩ a
    · exact up ⟨le_rfl,q⟩ ⟨b.le,hs.2⟩ b
  have same : t = m := by
    by_contra ne
    exact (hit.symm.not_lt (low.trans_lt (least t ⟨by linarith [ht.1],ht.2.le⟩ ne)))
  refine ⟨m,hm,eq,same ▸ hit,?_⟩
  intro s hs ne
  rcases le_total s (τ+9/10) with a | b
  · exact low.trans_lt (least s ⟨hs.1,a⟩ ne)
  · exact ((small_window hτ _ ⟨hL,range.2⟩ X hx).2.2 s ⟨b,hs.2⟩).1

end SAIF
