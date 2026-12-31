import FullOrbit.Edges

/-! Boundary schedules and the last of the two-pulse comparisons. -/
noncomputable section
namespace FullOrbit
open Set Real OrbitLoss Wind

variable {L T F Q : ℝ} {w : S} {X Y : Arc L} {z : Choice}
    {q θ r p φ f R P : ℝ → ℝ}

/-- The only comparison hypotheses left for the angular estimates. -/
def Criterion (F : ℝ) : Prop :=
  ∀ {L : ℝ} (X Y : Arc L), L < 2*π → X.t L ≤ 2*π → Y.t L ≤ 2*π →
    Capped L F X.t X.q → Capped L F Y.t Y.q → Separated (field X Y)

lemma Matches.schedule (m : Matches X T θ (pulse F Q z) r p)
    (hf : 0 < F) (hz : z ∈ parameters T F Q) :
    ∃ w, Schedule F w X ∧ cuts X.t w = physical F Q z := by
  have inv (s : ℝ) (hs : s ∈ Icc 0 T) : ∃ t ∈ Icc 0 L, X.t t = s :=
    intermediate_value_Icc X.ht X.ct (by rwa [X.t0,m.finish])
  let y := physical F Q z
  have a : Ordered T y := physical_order hf hz
  obtain ⟨i,hi,ei⟩ := inv y.1 ⟨a.start,a.first.trans (a.mid.trans (a.second.trans a.finish))⟩
  obtain ⟨j,hj,ej⟩ := inv y.2.1 ⟨a.start.trans a.first,a.mid.trans (a.second.trans a.finish)⟩
  obtain ⟨k,hk,ek⟩ := inv y.2.2.1 ⟨(a.start.trans a.first).trans a.mid,a.second.trans a.finish⟩
  obtain ⟨l,hl,el⟩ := inv y.2.2.2
    ⟨((a.start.trans a.first).trans a.mid).trans a.second,a.finish⟩
  have hw : Ordered L (i,j,k,l) :=
    ⟨hi.1,(X.strict.le_iff_le hi hj).mp (ei.trans_le (a.first.trans ej.ge)),
      (X.strict.le_iff_le hj hk).mp (ej.trans_le (a.mid.trans ek.ge)),
      (X.strict.le_iff_le hk hl).mp (ek.trans_le (a.second.trans el.ge)),hl.2⟩
  have hc : cuts X.t (i,j,k,l) = y := by simp [cuts,ei,ej,ek,el]
  exact ⟨_,schedule_of_times hf hz hw hc m.wind,hc⟩

lemma Matches.same (m : Matches X T θ q r p) (n : Matches Y T φ f R P)
    (hr : r T = R T) (hp : p T = P T) (hq : q T = f T) :
    EqualEnd X Y :=
  ⟨m.finish.trans n.finish.symm,by rw [m.radius,n.radius,hr],by rw [m.speed,n.speed,hp],
    by rw [m.total,n.total,hq]⟩

lemma to_arc (ht : 0 ≤ T) (hf : 0 < F) (h : Capped T F id q) (e : q T < 1)
    (n : Newton T θ q r p) (hl : θ T = L) :
    ∃ X : Arc L, Matches X T θ q r p ∧ Capped L F X.t X.q :=
  hl ▸ arc_of_newton ht hf.le h e n

lemma on_boundary (hf : 0 < F) (e : EqualEnd X Y) (r : Schedule F w X)
    (hx : Capped L F X.t X.q) (hy : Capped L F Y.t Y.q)
    (h : Separated (field X Y)) (hT : X.t L = T)
    (hb : ¬ Interior T F (cuts X.t w))
    (hl : mass F (cuts X.t w) < 1) : Agrees X Y := by
  rcases r.start.eq_or_lt with a|a
  · exact earliest hf hx hy h e r (fun _ hs => (a.ge.not_gt (hs.1.trans hs.2)).elim)
  rcases r.finish.eq_or_lt with b|b
  · exact latest hf hx hy h e r b
  rcases r.first.eq_or_lt with c|c
  · exact collapsed hf hx hy h e r (.inl c)
  rcases r.mid.eq_or_lt with d|d
  · exact collapsed hf hx hy h e r (.inr (.inl d))
  rcases r.second.eq_or_lt with u|u
  · exact collapsed hf hx hy h e r (.inr (.inr u))
  have hi : w.1 ∈ Icc 0 L := ⟨a.le,by linarith⟩
  have hj : w.2.1 ∈ Icc 0 L := ⟨by linarith,by linarith⟩
  have hk : w.2.2.1 ∈ Icc 0 L := ⟨by linarith,by linarith⟩
  have hm : w.2.2.2 ∈ Icc 0 L := ⟨by linarith,b.le⟩
  exact (hb ⟨X.t0.symm.trans_lt (X.strict (left_mem_Icc.mpr X.ht) hi a),X.strict hi hj c,
    X.strict hj hk d,X.strict hk hm u,(X.strict hm (right_mem_Icc.mpr X.ht) b).trans_eq hT,hl⟩).elim

theorem boundary_rule (hf : 0 < F) (H : Criterion F) : BoundaryRule F := by
  intro T Q z q θ r p φ R P ht hq hz hb d e n k hr hp hl
  have dz := Global.cap hf hz
  have ez := HalfOrbit.finish hz
  obtain ⟨X,m,hx⟩ := to_arc ht.1 hf dz (ez.trans_lt hq.2) k hl
  obtain ⟨Y,j,hy⟩ := arc_of_newton ht.1 hf.le d (e.trans_lt hq.2) n
  obtain ⟨w,r,hc⟩ := m.schedule hf hz
  have a := H X Y (X.duration.trans_lt (m.finish.trans_lt ht.2))
    (m.finish.trans_le ht.2.le) (j.finish.trans_le ht.2.le) hx hy
  have eq := realize hf Q z
  have b : ¬Interior T F (cuts X.t w) := fun hi =>
    hb ⟨_,hi,by rw [hc,eq.1],by rw [hc,eq.2]⟩
  have same := on_boundary hf (m.same j hr hp (ez.trans e.symm)) r hx hy a m.finish b
    (by rw [hc,eq.1]; exact hq.2)
  exact (same.physical hf hx hy a m j).symm

end FullOrbit
