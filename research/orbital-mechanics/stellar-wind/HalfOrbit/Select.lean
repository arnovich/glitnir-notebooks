import HalfOrbit.SelectLast

/-!
# Matching the third coordinate

The level with fixed angle and radius is compact. Up to the initial delay
of a pair ending at the deadline, each delay is represented on that level.
The third coordinate is single-valued on each delay fibre. Projection of
closed subsets of the level gives continuity of that coordinate, without
choosing continuous pulse parameters.
-/

noncomputable section
namespace HalfOrbit
open Set Real Wind OrbitLoss

variable {T F Q a b c : ℝ} {q : ℝ → ℝ} {w z : Choice} {A B C : Choice → ℝ}

lemma Grid.path (g : Grid T F Q A B C) (h : Frame T F Q) (o : Orders T F Q)
    (hw : w ∈ parameters T F Q) (ha : A w = a) (hb : B w = b) :
    ∃ V : ℝ → ℝ, ContinuousOn V (Icc 0 w.1) ∧ V w.1 = C w ∧
      ∀ d ∈ Icc 0 w.1, ∃ z ∈ parameters T F Q, z.1 = d ∧
        A z = a ∧ B z = b ∧ C z = V d := by
  let S := (parameters T F Q ∩ A ⁻¹' {a}) ∩ B ⁻¹' {b}
  have sub : S ⊆ parameters T F Q := inter_subset_left.trans inter_subset_left
  have cs : IsCompact S := by
    have cl := g.ca.preimage_isClosed_of_isClosed h.compact.isClosed (isClosed_singleton (x := a))
    exact h.compact.of_isClosed_subset ((g.cb.mono inter_subset_left).preimage_isClosed_of_isClosed
      cl isClosed_singleton) sub
  have order (x : Choice) (hx : x ∈ S) (y : Choice) (hy : y ∈ S) (hd : x.1 ≤ y.1) :
      C x ≤ C y := by
    have ny := g.read y (sub hy)
    exact (o.twice ny (g.read x (sub hx))
      ((show A y = a from hy.1.2).trans (show A x = a from hx.1.2).symm)
      ((show B y = b from hy.2).trans (show B x = b from hx.2).symm)
      (ny.early h (sub hx) (fun _ ht => wait (sub hy) (ht.2.trans hd)))).1
  have cover (d : ℝ) (hd : d ∈ Icc 0 w.1) : ∃ z ∈ S, z.1 = d := by
    obtain ⟨z,hz,he,h₁,h₂⟩ := g.at_delay h o (g.read w hw)
      ⟨hd.1,hd.2.trans hw.1.2⟩ (fun _ ht => wait hw (ht.2.trans hd.2))
    exact ⟨z,⟨⟨hz,h₁.trans ha⟩,h₂.trans hb⟩,he⟩
  choose! Z valid delay using cover
  let V := fun d => C (Z d)
  have he (z : Choice) (hz : z ∈ S) (hd : z.1 ∈ Icc 0 w.1) : C z = V z.1 :=
    (order z hz _ (valid _ hd) (delay _ hd).ge).antisymm (order _ (valid _ hd) z hz (delay _ hd).le)
  refine ⟨V,?_,(he w ⟨⟨hw,ha⟩,hb⟩ (right_mem_Icc.mpr hw.1.1)).symm,
    fun _ hd => ⟨_,sub (valid _ hd),delay _ hd,(valid _ hd).1.2,(valid _ hd).2,rfl⟩⟩
  apply continuousOn_iff_isClosed.mpr
  intro D hD
  have ck := cs.of_isClosed_subset
    ((g.cc.mono sub).preimage_isClosed_of_isClosed cs.isClosed hD) inter_subset_left
  refine ⟨_,(ck.image continuous_fst).isClosed,?_⟩
  ext d
  constructor
  · rintro ⟨hd,hi⟩
    exact ⟨⟨Z d,⟨valid d hi,hd⟩,delay d hi⟩,hi⟩
  · rintro ⟨⟨z,⟨hz,hd⟩,rfl⟩,hi⟩
    exact ⟨show V z.1 ∈ D by rw [← he z hz hi]; exact hd,hi⟩

lemma one_history (h : Frame T F Q) (o : Orders T F Q)
    (hz : z ∈ parameters T F Q) (hw : w ∈ parameters T F Q)
    (nz : Reading T F Q (pulse F Q z) a b c) (nw : Reading T F Q (pulse F Q w) a b c) :
    EqOn (pulse F Q w) (pulse F Q z) (Icc 0 T) := by
  rcases le_total z.1 w.1 with hd|hd
  · exact (o.twice nw nz rfl rfl (nw.early h hz (fun _ ht => wait hw (ht.2.trans hd)))).2 rfl
  exact ((o.twice nz nw rfl rfl (nz.early h hw (fun _ ht => wait hz (ht.2.trans hd)))).2 rfl).symm

/-- All three readings are attained by one unique cumulative pulse history. -/
theorem select (h : Frame T F Q) (o : Orders T F Q) (d : Reading T F Q q a b c) :
    ∃ z ∈ parameters T F Q, Reading T F Q (pulse F Q z) a b c ∧
      ∀ w ∈ parameters T F Q, Reading T F Q (pulse F Q w) a b c →
        EqOn (pulse F Q w) (pulse F Q z) (Icc 0 T) := by
  obtain ⟨A,B,C,g⟩ := h.grid
  obtain ⟨w,hw,hend,ha,hb⟩ := g.last_pair h o d
  obtain ⟨V,cv,hv,pick⟩ := g.path h o hw ha hb
  have hd := hw.1.1
  have upper : c ≤ V w.1 := (o.twice (g.read w hw) d ha hb (d.late h hw hend)).1.trans hv.ge
  obtain ⟨x,hx,hx',ha',hb',hc'⟩ := pick 0 (left_mem_Icc.mpr hd)
  have hw₀ (t : ℝ) (ht : t ∈ Icc 0 x.1) : q t = 0 := by
    rw [ht.1.antisymm' (ht.2.trans hx'.le),d.1.start]
  have lower : V 0 ≤ c :=
    hc'.ge.trans (o.twice d (g.read x hx) ha'.symm hb'.symm (d.early h hx hw₀)).1
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hd cv (show c ∈ Icc (V 0) (V w.1) from ⟨lower,upper⟩)
  obtain ⟨z,hz,_,e₁,e₂,e₃⟩ := pick s hs
  have nz := g.read z hz
  rw [e₁,e₂,e₃,hs'] at nz
  exact ⟨z,hz,nz,fun _ hu => one_history h o hz hu nz⟩

end HalfOrbit
