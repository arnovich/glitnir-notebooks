import FullOrbit.Inject

/-! Continuation in the four angular switches. When the last switches
are shared, the corresponding rate differences vanish on the tail. -/
noncomputable section
namespace FullOrbit
open Set Real MeasureTheory

variable {L F : ℝ} {w u : S} {X Y : Arc L}

private def Coincide (w u : S) (X Y : Arc L) : Prop :=
  X.t L = Y.t L ∧ (w.2 = u.2 ∨ X.x L = Y.x L ∧
    (w.2.2 = u.2.2 ∨ X.p L = Y.p L ∧ (w.2.2.2 = u.2.2.2 ∨ X.q L = Y.q L)))

private lemma ordered_eq (hf : 0 < F) (H : Criterion F)
    (p : ChartPoint F w X) (q : ChartPoint F u Y)
    (e : Coincide w u X Y) (a : w.1 ≤ u.1) : w = u := by
  have b := p.schedule hf
  have c := q.schedule hf
  have hi := H X Y (X.duration.trans_lt p.bound) p.bound.le q.bound.le p.cap q.cap
  have f := b.early q.cap (fun s hs => c.off₀ s ⟨hs.1,hs.2.trans_le a⟩)
  have i := p.start.trans p.first
  have j := p.gap
  have k := p.second
  have l := p.finish
  apply chart_eq hf p q
  obtain ⟨t,h⟩ := e
  rcases h with m|⟨x,h⟩
  · have hm := Prod.mk.inj (show (w.2.1,w.2.2) = (u.2.1,u.2.2) from m)
    have h₁ := hm.1
    have h₂ := congrArg Prod.fst hm.2
    have h₃ := congrArg Prod.snd hm.2
    have hl := i.trans (j.trans (k.trans l))
    apply match_rates hf p.cap q.cap hi ⟨hl,le_rfl,le_rfl,le_rfl,id,id⟩
      ⟨t,.inl rfl,.inl rfl,.inl rfl⟩ one_ne_zero
    filter_upwards [f,volume.ae_ne w.2.1,volume.ae_ne w.2.2.1,volume.ae_ne w.2.2.2]
      with s fs ns ms ys hs
    have e₁ (h : w.2.1 < s) : rate X s = rate Y s := by
      rcases ms.lt_or_gt with r|r
      · exact (b.off₁ s ⟨h,r⟩).trans (c.off₁ s ⟨h₁.symm.trans_lt h,r.trans_eq h₂⟩).symm
      rcases ys.lt_or_gt with v|v
      · exact (b.on₂ s ⟨r,v⟩).trans (c.on₂ s ⟨h₂.symm.trans_lt r,v.trans_eq h₃⟩).symm
      exact (b.off₂ s ⟨v,hs.2⟩).trans (c.off₂ s ⟨h₃.symm.trans_lt v,hs.2⟩).symm
    rcases ns.lt_or_gt with n|n
    · have hp := (fs hs).1 n
      unfold Fits
      grind
    simp [Fits,e₁ n]
  rcases h with m|⟨v,h⟩
  · have h₂ := congrArg Prod.fst m
    have h₃ := congrArg Prod.snd m
    have bl := j.trans (k.trans l)
    apply match_rates hf p.cap q.cap hi ⟨i,bl.le,le_rfl,le_rfl,fun z => (bl.ne z).elim,id⟩
      ⟨t,.inr x,.inl rfl,.inl rfl⟩ one_ne_zero
    filter_upwards [f,volume.ae_ne w.2.2.1,volume.ae_ne w.2.2.2] with s fs ms ys hs
    rcases ms.lt_or_gt with r|r
    · have hp := fs hs
      unfold Fits at hp ⊢
      grind
    have e₁ : rate X s = rate Y s := by
      rcases ys.lt_or_gt with u|u
      · exact (b.on₂ s ⟨r,u⟩).trans (c.on₂ s ⟨h₂.symm.trans_lt r,u.trans_eq h₃⟩).symm
      exact (b.off₂ s ⟨u,hs.2⟩).trans (c.off₂ s ⟨h₃.symm.trans_lt u,hs.2⟩).symm
    simp [Fits,e₁]
  rcases h with m|m
  · apply match_rates hf p.cap q.cap hi
      ⟨i,j.le,(k.trans l).le,le_rfl,fun e => (j.ne e).elim,fun e => ((k.trans l).ne e).elim⟩
      ⟨t,.inr x,.inr v,.inl rfl⟩ one_ne_zero
    filter_upwards [f,volume.ae_ne w.2.2.2] with s fs ys hs
    rcases ys.lt_or_gt with r|r
    · have hp := fs hs
      unfold Fits at hp ⊢
      grind
    simp [Fits,b.off₂ s ⟨r,hs.2⟩,c.off₂ s ⟨m.symm.trans_lt r,hs.2⟩]
  exact match_rates hf p.cap q.cap hi
    ⟨i,j.le,k.le,l.le,fun e => (j.ne e).elim,fun e => (k.ne e).elim⟩
    ⟨t,.inr x,.inr v,.inr m⟩ one_ne_zero f

private lemma eq_of_coincide (hf : 0 < F) (H : Criterion F)
    (p : ChartPoint F w X) (q : ChartPoint F u Y)
    (e : Coincide w u X Y) : w = u := by
  rcases le_total w.1 u.1 with h|h
  · exact ordered_eq hf H p q e h
  exact (ordered_eq hf H q p (by unfold Coincide at *; grind) h).symm

theorem prefix_rule (hf : 0 < F) (H : Criterion F) : PrefixRule F := by
  intro L V k h
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro w hw u hu he
    obtain ⟨X,p,ex⟩ := h w hw
    obtain ⟨Y,q,ey⟩ := h u hu
    apply eq_of_coincide hf H p q
    simp only [ex,ey,Prod.mk.injEq] at he
    unfold Coincide
    grind

end FullOrbit
