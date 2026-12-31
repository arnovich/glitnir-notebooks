import FullOrbit.Global
import FullOrbit.Prefix

/-! Reduction of the original physical theorem to three zero-count tests
and uniqueness of the angular linear equation. -/
noncomputable section
namespace FullOrbit
open Set Real Wind OrbitLoss

theorem of_criterion {T F Q : ℝ} {q θ r p : ℝ → ℝ} (ht : T ∈ Icc 0 (2*π)) (hf : 0 < F)
    (hq : Q ∈ Ico 0 1) (hc : Q ≤ F*T) (d : Capped T F id q) (e : q T = Q)
    (n : Newton T θ q r p) (H : Criterion F) :
    ∃ z ∈ parameters T F Q, Capped T F id (pulse F Q z) ∧ pulse F Q z T = Q ∧
      (∃ angle R P, Newton T angle (pulse F Q z) R P ∧ R T = r T ∧ P T = p T ∧ angle T = θ T) ∧
      ∀ w ∈ parameters T F Q, ∀ other S U, Newton T other (pulse F Q w) S U →
        S T = r T → U T = p T → other T = θ T → EqOn (pulse F Q w) (pulse F Q z) (Icc 0 T) := by
  obtain ⟨z,hz,dz,ez,φ,R,P,m,hr,hp,ha⟩ :=
    global_exists ht hf hq hc d e n (prefix_rule hf H) (boundary_rule hf H)
  refine ⟨z,hz,dz,ez,⟨φ,R,P,m,hr,hp,ha⟩,?_⟩
  intro w hw ψ S U k er ep ea
  have dw := Global.cap hf hw
  have ew := HalfOrbit.finish hw
  rcases hq.1.eq_or_lt with he|he
  · have zero {a : ℝ → ℝ} (h : Capped T F id a) (l : a T = Q)
        {s : ℝ} (hs : s ∈ Icc 0 T) : a s = 0 :=
      le_antisymm ((sub_nonneg.mp (h.change hs.1 hs.2 le_rfl).1).trans (l.trans he.symm).le)
        (((h.restrict hs.2).total (unit_sweep s) hs.1).1)
    exact fun _ hs => (zero dw ew hs).trans (zero dz ez hs).symm
  obtain ⟨X,i,hx⟩ := to_arc ht.1 hf dw (ew.trans_lt hq.2) k ea
  obtain ⟨Y,j,hy⟩ := to_arc ht.1 hf dz (ez.trans_lt hq.2) m ha
  have a := i.finish.trans_le ht.2
  have b := j.finish.trans_le ht.2
  have l := X.lt_period a (he.trans_eq (i.total.trans ew).symm)
  obtain ⟨u,cu,_⟩ := i.schedule hf hw
  obtain ⟨v,cv,_⟩ := j.schedule hf hz
  have g := i.same j (er.trans hr.symm) (ep.trans hp.symm) (ew.trans ez.symm)
  rcases le_total u.1 v.1 with h|h
  · have sh := H X Y l a b hx hy
    exact (earliest hf hx hy sh g cu (fun s hs => cv.off₀ s
      ⟨hs.1,hs.2.trans_le h⟩)).physical hf hx hy sh i j
  have sh := H Y X l b a hy hx
  exact ((earliest hf hy hx sh g.symm cv (fun s hs => cu.off₀ s
    ⟨hs.1,hs.2.trans_le h⟩)).physical hf hy hx sh j i).symm

end FullOrbit
