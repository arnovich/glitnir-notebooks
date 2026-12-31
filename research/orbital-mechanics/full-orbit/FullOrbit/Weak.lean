import FullOrbit.Matching

/-! Remove empty legs before interpolating. Changing orientation only
changes the sign of the test used in the integral. -/

noncomputable section
namespace FullOrbit
open Set MeasureTheory OrbitLoss

variable {L F x y z ε : ℝ} {X Y : Arc L}

structure EqualEnd (X Y : Arc L) : Prop where
  t : X.t L = Y.t L
  x : X.x L = Y.x L
  p : X.p L = Y.p L
  q : X.q L = Y.q L

lemma EqualEnd.read (h : EqualEnd X Y) : Readings X Y x y z :=
  ⟨h.t,.inr h.x,.inr h.p,.inr h.q⟩

lemma EqualEnd.symm (h : EqualEnd X Y) : EqualEnd Y X :=
  ⟨h.t.symm,h.x.symm,h.p.symm,h.q.symm⟩

lemma Agrees.symm (h : Agrees X Y) : Agrees Y X := by
  filter_upwards [h] with t ht hi
  exact (ht hi).symm

variable (hf : 0 < F) (hx : Capped L F X.t X.q) (hy : Capped L F Y.t Y.q)
    (h : Separated (field X Y)) (e : EqualEnd X Y)
include hf hx hy h e

lemma few (hl : 0 < L) (a : 0 ≤ x) (b : x ≤ L) (he : ε ≠ 0)
    (f : ∀ᵐ s ∂volume, s ∈ Ioo 0 L → Fits x L L s (ε * (rate X s - rate Y s))) :
    Agrees X Y := by
  rcases a.eq_or_lt with rfl|a
  · apply match_rates hf hx hy h ⟨hl,le_rfl,le_rfl,le_rfl,id,id⟩ e.read (neg_ne_zero.mpr he)
    filter_upwards [f] with s fs hs
    rw [neg_mul]
    exact ⟨fun _ => neg_nonneg.mpr ((fs hs).2.1 hs.1 hs.2),
      fun lt => (hs.2.not_ge lt.le).elim,fun lt => (hs.2.not_ge lt.le).elim,
      fun lt => (hs.2.not_ge lt.le).elim⟩
  exact match_rates hf hx hy h ⟨a,b,le_rfl,le_rfl,id,id⟩ e.read he f

lemma weak (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ z) (l : z ≤ L)
    (he : ε ≠ 0)
    (f : ∀ᵐ s ∂volume, s ∈ Ioo 0 L → Fits x y z s (ε * (rate X s - rate Y s))) :
    Agrees X Y := by
  rcases X.ht.eq_or_lt with hl|hl
  · exact Filter.Eventually.of_forall fun s hs => (hl.ge.not_gt (hs.1.trans hs.2)).elim
  rcases b.eq_or_lt with rfl|b
  · apply few hf hx hy h e hl (a.trans c) l he
    filter_upwards [f,volume.ae_ne x] with s fs ne hs
    have := fs hs
    unfold Fits at *
    grind
  rcases c.eq_or_lt with rfl|c
  · apply few hf hx hy h e hl a (b.le.trans l) he
    filter_upwards [f,volume.ae_ne y] with s fs ne hs
    have := fs hs
    unfold Fits at *
    grind
  rcases a.eq_or_lt with rfl|a
  · apply match_rates hf hx hy h ⟨b,c.le,l,le_rfl,fun e => (c.ne e).elim,id⟩
      e.read (neg_ne_zero.mpr he)
    filter_upwards [f] with s fs hs
    rw [neg_mul]
    have g := fs hs
    exact ⟨fun h₁ => neg_nonneg.mpr (g.2.1 hs.1 h₁),
      fun h₁ h₂ => neg_nonpos.mpr (g.2.2.1 h₁ h₂),fun h₁ _ => neg_nonneg.mpr (g.2.2.2 h₁),
      fun lt => (hs.2.not_ge lt.le).elim⟩
  exact match_rates hf hx hy h ⟨a,b.le,c.le,l,fun eq => (b.ne eq).elim,
    fun eq => (c.ne eq).elim⟩ e.read he f

end FullOrbit
