import FullOrbit.GlobalContinuity

/-! Compact pulse outputs with the time and total loss allowed to vary.
A shorter pulse is continued by its final coast until the common deadline. -/

noncomputable section
namespace FullOrbit.Global
open Set Real Wind OrbitLoss Chart

variable {T F Q : ℝ} {u : Observation}

private def schedules (T F Q : ℝ) : Set Observation :=
  {u | u.2 ∈ Icc 0 T ∧ u.1.1 ∈ Icc 0 Q ∧ u.1.2 ∈ parameters u.2 F u.1.1}

private lemma schedules_closed (T F Q : ℝ) : IsClosed (schedules T F Q) := by
  unfold schedules parameters rectangle
  simp only [mem_ofPred_eq,mem_Icc,mem_prod]
  simp only [ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le
  all_goals fun_prop

private lemma longer (hf : 0 < F) (h : u ∈ schedules T F Q) :
    u.1.2 ∈ parameters T F u.1.1 := by
  obtain ⟨ht,_hq,hd,ha,hb⟩ := h
  exact ⟨⟨hd.1,hd.2.trans ht.2⟩,ha,hb.1,hb.2.trans
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hf.le) _)⟩

private lemma schedules_compact (T Q : ℝ) (hf : 0 < F) :
    IsCompact (schedules T F Q) := by
  have box : IsCompact ((Icc 0 Q ×ˢ (Icc 0 T ×ˢ Icc 0 Q ×ˢ Icc 0 (F*T))) ×ˢ Icc 0 T) :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).prod isCompact_Icc
  apply box.of_isClosed_subset (schedules_closed T F Q)
  intro u h
  obtain ⟨hd,ha,hb⟩ := longer hf h
  refine ⟨⟨h.2.1,hd,⟨ha.1,ha.2.trans h.2.1.2⟩,hb.1,hb.2.trans ?_⟩,h.1⟩
  exact (sub_le_self _ h.2.1.1).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hd.1) hf.le)

private lemma spread (hf : 0 < F) (u v : Observation) (s : ℝ) :
    |pulse F v.1.1 v.1.2 s - pulse F u.1.1 u.1.2 s| ≤
      (F+1)*dist v.1.2 u.1.2 + |v.1.1-u.1.1| := by
  refine (abs_sub_le _ (pulse F v.1.1 u.1.2 s) _).trans
    (add_le_add (pulse_distance hf _ _ _ _) ?_)
  unfold pulse bursts
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))

theorem bounded_compact (ht : 0 ≤ T) (hf : 0 < F) (hq : Q < 1) : IsCompact (bounded T F Q) := by
  let K := schedules T F Q
  let q := fun u : Observation => pulse F u.1.1 u.1.2
  have d (u : Observation) (hu : u ∈ K) : Capped T F id (q u) := cap hf (longer hf hu)
  have e (u : Observation) (hu : u ∈ K) : q u T ≤ 1 :=
    (HalfOrbit.finish (longer hf hu)).trans_le (hu.2.1.2.trans hq.le)
  have runs (u : Observation) (hu : u ∈ K) : ∃ θ r p, Newton T θ (q u) r p :=
    LongWind.exists_motion ht (LongWind.of_cap hf.le (d u hu) (e u hu))
  choose! θ r p n using runs
  let J := fun u : Observation => shot u.2 u.1.1 (θ u) (r u) (p u)
  have cj : ContinuousOn J K := by
    refine continuous_shot (M := fun u => u.1.1) (t := Prod.snd) hf d e n
      (fun _ hu => hu.1) continuousOn_id.snd continuousOn_id.fst.fst ?_
    intro u _
    exact ⟨fun v => (F+1)*dist v.1.2 u.1.2 + |v.1.1-u.1.1|,
      by fun_prop,by simp,fun v _ s _ => spread hf u v s⟩
  suffices bounded T F Q = J '' K by
    rw [this]
    exact (schedules_compact T Q hf).image_of_continuousOn cj
  ext y
  constructor
  · rintro ⟨⟨z,hz,φ,R,P,m,hr,hp,ha⟩,ht',hq'⟩
    let u : Observation := ((y.1.2.2.2,z),y.1.1)
    have hu : u ∈ K := ⟨ht',hq',hz⟩
    obtain ⟨a,b,c⟩ := LongWind.unique ht'.1 ((LongWind.of_cap hf.le (d u hu) (e u hu)).restrict ht')
      ((n u hu).restrict ht'.2) m
    have hh := right_mem_Icc.mpr ht'.1
    have hb : (r u y.1.1)⁻¹ = y.1.2.1 := by rw [b hh,hr,inv_inv]
    exact ⟨u,hu,Prod.ext (Prod.ext rfl (Prod.ext hb (Prod.ext ((c hh).trans hp) rfl)))
      ((a hh).trans ha)⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨shot_mem.mpr ⟨_,hu.2.2,_,_,_,(n u hu).restrict hu.1.2,rfl,rfl,rfl⟩,hu.1,hu.2.1⟩

end FullOrbit.Global
