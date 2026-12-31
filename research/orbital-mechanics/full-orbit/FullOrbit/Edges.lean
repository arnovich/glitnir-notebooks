import FullOrbit.Schedule
import FullOrbit.Weak

/-! On every angular leg the binary schedule itself controls the sign
of the difference against any wind. -/
noncomputable section
namespace FullOrbit
open Set MeasureTheory OrbitLoss

variable {L F : ℝ} {w u : S} {X Y : Arc L}

/-- A common zero prefix, followed by the two bursts of X. -/
lemma Schedule.early (r : Schedule F w X) (hy : Capped L F Y.t Y.q)
    (wait : ∀ s ∈ Ioo 0 w.1, rate Y s = 0) :
    ∀ᵐ s ∂volume, s ∈ Ioo 0 L →
      Fits w.2.1 w.2.2.1 w.2.2.2 s (1 * (rate X s - rate Y s)) := by
  filter_upwards [volume.ae_ne w.1] with s h hs
  rw [one_mul]
  have g := rate_bounds hy hs
  refine ⟨?_,?_,?_,?_⟩
  · intro l
    rcases h.lt_or_gt with a|a
    · rw [r.off₀ s ⟨hs.1,a⟩,wait s ⟨hs.1,a⟩,sub_self]
    rw [r.on₁ s ⟨a,l⟩,sub_nonneg]
    exact g.2
  · intro a b
    rw [r.off₁ s ⟨a,b⟩,sub_nonpos]
    exact g.1
  · intro a b
    rw [r.on₂ s ⟨a,b⟩,sub_nonneg]
    exact g.2
  intro a
  rw [r.off₂ s ⟨a,hs.2⟩,sub_nonpos]
  exact g.1

variable (hf : 0 < F) (hx : Capped L F X.t X.q) (hy : Capped L F Y.t Y.q)
    (h : Separated (field X Y)) (e : EqualEnd X Y)
include hf hx hy h e

lemma earliest (r : Schedule F w X) (wait : ∀ s ∈ Ioo 0 w.1, rate Y s = 0) :
    Agrees X Y :=
  weak hf hx hy h e (r.start.trans r.first) r.mid r.second r.finish one_ne_zero (r.early hy wait)

lemma latest (r : Schedule F w X) (last : w.2.2.2 = L) : Agrees X Y := by
  apply weak hf hx hy h e r.start r.first r.mid (r.second.trans r.finish)
    (neg_ne_zero.mpr one_ne_zero)
  filter_upwards [] with s hs
  rw [neg_one_mul]
  have g := rate_bounds hy hs
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    rw [r.off₀ s ⟨hs.1,a⟩,neg_sub,sub_zero]
    exact g.1
  · intro a b
    rw [r.on₁ s ⟨a,b⟩,neg_sub,sub_nonpos]
    exact g.2
  · intro a b
    rw [r.off₁ s ⟨a,b⟩,neg_sub,sub_zero]
    exact g.1
  intro a
  rw [r.on₂ s ⟨a,hs.2.trans_eq last.symm⟩,neg_sub,sub_nonpos]
  exact g.2

lemma collapsed (r : Schedule F w X)
    (col : w.1 = w.2.1 ∨ w.2.1 = w.2.2.1 ∨ w.2.2.1 = w.2.2.2) : Agrees X Y := by
  obtain ⟨i,j,a,b,c,k⟩ : ∃ i j : ℝ, 0 ≤ i ∧ i ≤ j ∧ j ≤ L ∧
      ((w.1 = w.2.1 ∧ i = w.2.2.1 ∧ j = w.2.2.2) ∨
       (w.2.1 = w.2.2.1 ∧ i = w.1 ∧ j = w.2.2.2) ∨
       (w.2.2.1 = w.2.2.2 ∧ i = w.1 ∧ j = w.2.1)) := by
    rcases col with e|e|e
    · exact ⟨_,_,(r.start.trans r.first).trans r.mid,r.second,r.finish,.inl ⟨e,rfl,rfl⟩⟩
    · exact ⟨_,_,r.start,(r.first.trans r.mid).trans r.second,r.finish,.inr (.inl ⟨e,rfl,rfl⟩)⟩
    exact ⟨_,_,r.start,r.first,(r.mid.trans r.second).trans r.finish,.inr (.inr ⟨e,rfl,rfl⟩)⟩
  apply weak hf hx hy h e a b c le_rfl (neg_ne_zero.mpr one_ne_zero)
  filter_upwards [volume.ae_ne w.2.1,volume.ae_ne w.2.2.1] with s l m hs
  rw [neg_one_mul,neg_sub]
  obtain ⟨lo,hi⟩ := rate_bounds hy hs
  have p := r.off₀ s
  have q := r.on₁ s
  have v := r.off₁ s
  have g := r.on₂ s
  have t := r.off₂ s
  simp only [mem_Ioo] at hs p q v g t
  unfold Fits
  rcases k with k|k|k <;> grind

end FullOrbit
