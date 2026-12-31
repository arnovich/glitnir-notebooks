import Wind.Model

/-! A continuous choice of speed at fixed radius. The allowed waiting
time need not be unique. For a given first pulse, every choice giving
the specified final radius has the same final speed. -/

noncomputable section
namespace Wind
open Set Real

variable {V H R P : ℝ} {A B : ℝ × ℝ → ℝ}

/-- Select a speed at each first pulse size. Compactness makes the
selected value continuous even without continuity of the chosen wait. -/
theorem select_speed (hh : 0 ≤ H)
    (ca : ContinuousOn A (Icc 0 V ×ˢ Icc 0 H)) (cb : ContinuousOn B (Icc 0 V ×ˢ Icc 0 H))
    (bounds : ∀ v ∈ Icc 0 V, A (v,H) ≤ R ∧ R ≤ A (v,0))
    (same : ∀ v ∈ Icc 0 V, ∀ b ∈ Icc 0 H, ∀ c ∈ Icc 0 H,
      A (v,b) = A (v,c) → B (v,b) = B (v,c)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 V) ∧
      (∀ v ∈ Icc 0 V, ∃ b ∈ Icc 0 H, A (v,b) = R ∧ B (v,b) = f v) ∧
      (∀ v ∈ Icc 0 V, ∀ b ∈ Icc 0 H, A (v,b) = R → B (v,b) = f v) := by
  let S := Icc 0 V ×ˢ Icc 0 H
  let L := S ∩ A ⁻¹' {R}
  have cs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have cl : IsCompact L := cs.of_isClosed_subset
    (ca.preimage_isClosed_of_isClosed cs.isClosed isClosed_singleton) inter_subset_left
  have every (v : ℝ) (hv : v ∈ Icc 0 V) : ∃ b ∈ Icc 0 H, A (v,b) = R := by
    have hc : ContinuousOn (fun b => A (v,b)) (Icc 0 H) :=
      ca.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hb => ⟨hv,hb⟩)
    exact intermediate_value_Icc' hh hc (bounds v hv : R ∈ Icc (A (v,H)) (A (v,0)))
  choose! β hβ hA using every
  let f := fun v => B (v,β v)
  have he (v : ℝ) (hv : v ∈ Icc 0 V) (b : ℝ) (hb : b ∈ Icc 0 H)
      (h : A (v,b) = R) : B (v,b) = f v :=
    same v hv b hb (β v) (hβ v hv) (h.trans (hA v hv).symm)
  refine ⟨f,?_,fun v hv => ⟨β v,hβ v hv,hA v hv,rfl⟩,he⟩
  apply continuousOn_iff_isClosed.mpr
  intro C hc
  have hb : ContinuousOn B L := cb.mono inter_subset_left
  have hh' : IsCompact (L ∩ B ⁻¹' C) := cl.of_isClosed_subset
    (hb.preimage_isClosed_of_isClosed cl.isClosed hc) inter_subset_left
  refine ⟨_,(hh'.image continuous_fst).isClosed,?_⟩
  ext v
  constructor
  · rintro ⟨h,hv⟩
    exact ⟨⟨(v,β v),⟨⟨⟨hv,hβ v hv⟩,hA v hv⟩,h⟩,rfl⟩,hv⟩
  · rintro ⟨⟨⟨w,b⟩,⟨⟨⟨hw,hb⟩,ha⟩,hp⟩,rfl⟩,hv⟩
    refine ⟨?_,hv⟩
    change f w ∈ C
    rw [← he w hw b hb ha]
    exact hp

end Wind
