import FullOrbit.Columns
import FullOrbit.Solve

/-! Four ordered zeros, counting a repeated point by its successive
derivative conditions, force zero initial value. -/
noncomputable section
namespace FullOrbit
open Set

variable {L x y z w : ℝ} {A : Field L}

namespace Basis

private def Between (x y t : ℝ) : Prop := t ∈ Ioo x y ∨ x = t ∧ t = y

private lemma limits {t : ℝ} (p : Between x y t) : x ≤ t ∧ t ≤ y := by
  rcases p with h|h
  · exact ⟨h.1.le,h.2.le⟩
  exact ⟨h.1.le,h.2.le⟩

private lemma touch {t s : ℝ} (u : Between x y t) (v : Between y z s)
    (eq : t = s) : x = t ∧ t = y ∧ y = z := by
  rcases u with h|h <;> rcases v with k|k <;> constructor <;> grind

private lemma step {f g p d : ℝ → ℝ}
    (c : ContinuousOn (fun s => f s / p s) (Ioc 0 L))
    (h : ∀ s ∈ Ioo 0 L, HasDerivAt (fun t => f t / p t) (d s * g s / p s) s)
    (hd : ∀ s ∈ Ioo 0 L, d s ≠ 0) (hp : ∀ s ∈ Ioc 0 L, p s ≠ 0)
    (a : 0 < x) (b : x ≤ y) (l : y ≤ L)
    (hx : f x = 0) (hy : f y = 0) (hxy : x = y → g x = 0) :
    ∃ t, Between x y t ∧ g t = 0 := by
  rcases b.eq_or_lt with rfl|b
  · exact ⟨_,Or.inr ⟨rfl,rfl⟩,hxy rfl⟩
  have sub : Icc x y ⊆ Ioc 0 L := fun s hs => ⟨a.trans_le hs.1,hs.2.trans l⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_zero b (c.mono sub)
    (by simp [hx,hy]) (fun t ht => h t (Ioo_subset_Ioo a.le l ht))
  have hi := Ioo_subset_Ioo a.le l ht
  exact ⟨_,Or.inl ht,(mul_eq_zero.mp
    ((div_eq_zero_iff.mp he).resolve_right (hp _ (Ioo_subset_Ioc_self hi)))).resolve_left
      (hd _ hi)⟩

variable (B : Basis A) (K : Test A)

private lemma one (a : 0 < x) (b : x ≤ y) (l : y ≤ L)
    (hx : K.k x = 0) (hy : K.k y = 0) (hxy : x = y → K.v x = 0) :
    ∃ t, Between x y t ∧ B.u K t = 0 := by
  apply step (p := B.T.k) (d := fun _ => 1) (B.ca K) _ (fun _ _ => one_ne_zero)
    B.tne a b l hx hy
  · intro e
    simp [u,α,hx,hxy e]
  intro s hs
  rw [one_mul]
  exact B.da K hs

private lemma two (a : 0 < x) (b : x ≤ y) (l : y ≤ L)
    (hx : B.u K x = 0) (hy : B.u K y = 0) (hxy : x = y → B.g K x = 0) :
    ∃ t, Between x y t ∧ B.g K t = 0 :=
  step (p := B.u B.U) (d := fun _ => 1) (B.cb K) (fun _ hs => B.db K hs)
    (fun _ _ => one_ne_zero) B.une a b l hx hy hxy

private lemma three (a : 0 < x) (b : x < y) (l : y ≤ L)
    (hx : B.g K x = 0) (hy : B.g K y = 0) : K.k 0 = 0 := by
  obtain ⟨t,ht,he⟩ := step (p := B.g B.V) (d := A.d) (B.cγ K) (fun _ hs => B.dγ K hs)
    (fun s hs => (A.pos s (Ioo_subset_Icc_self hs)).ne') B.gne a b.le l hx hy
    (fun e => (b.ne e).elim)
  exact B.final K ⟨a.trans_le (limits ht).1,(limits ht).2.trans l⟩ he

private lemma pair {t s : ℝ} (p : Between x y t) (q : Between y z s)
    (a : 0 < x) (l : z ≤ L)
    (ht : B.u K t = 0) (hs : B.u K s = 0)
    (hx : K.k x = 0) (h : x = z → K.j x = 0) :
    ∃ r, Between t s r ∧ B.g K r = 0 := by
  apply B.two K (a.trans_le (limits p).1) ((limits p).2.trans (limits q).1)
    ((limits q).2.trans l) ht hs
  intro e
  obtain ⟨e₁,e₂,e₃⟩ := touch p q e
  have hz : x = z := e₁.trans (e₂.trans e₃)
  rw [← e₁] at ht ⊢
  simp [g,β,ht,v,α,hx,h hz]


include B in
lemma two_initial (a : 0 < x) (b : x ≤ y) (l : y ≤ L)
    (k : K.k 0 = 0) (v : K.v 0 = 0)
    (hx : K.k x = 0) (hy : K.k y = 0) (hxy : x = y → K.v x = 0) : K.j 0 = 0 := by
  obtain ⟨t,ht,he⟩ := B.one K a b l hx hy hxy
  have hh : t ∈ Ioc 0 L := ⟨a.trans_le (limits ht).1,(limits ht).2.trans l⟩
  have eq := B.sep.second (B.first K t) (by simp [first,Test.remove,k,B.tk])
    (by simp [first,Test.remove,v,B.tv]) t hh (B.fk _ hh) he
  simpa [first,Test.remove,B.tj] using eq

include B in
lemma three_initial (a : 0 < x) (b : x ≤ y) (c : y ≤ z) (l : z ≤ L)
    (k : K.k 0 = 0)
    (hx : K.k x = 0) (hy : K.k y = 0) (hz : K.k z = 0)
    (hxy : x = y → K.v x = 0) (hyz : y = z → K.v y = 0)
    (hxz : x = z → K.j x = 0) : K.v 0 = 0 := by
  obtain ⟨r,hr,er⟩ := B.one K a b (c.trans l) hx hy hxy
  obtain ⟨s,hs,es⟩ := B.one K (a.trans_le b) c l hy hz hyz
  obtain ⟨t,ht,he⟩ := B.pair K hr hs a l er es hx hxz
  have hh : t ∈ Ioc 0 L :=
    ⟨a.trans_le ((limits hr).1.trans (limits ht).1), (limits ht).2.trans ((limits hs).2.trans l)⟩
  have eq := B.sep.third (B.second K t)
    (by simp [second,first,Test.remove,k,B.tk,B.uk]) t hh (B.sk _ hh) (B.sv _ hh) he
  simpa [second,first,Test.remove,B.tv,B.uv] using eq

include B in
theorem count (a : 0 < x) (b : x ≤ y) (c : y ≤ z) (d : z ≤ w) (l : w ≤ L)
    (ne : x < w) (hx : K.k x = 0) (hy : K.k y = 0) (hz : K.k z = 0) (hw : K.k w = 0)
    (hxy : x = y → K.v x = 0) (hyz : y = z → K.v y = 0) (hzw : z = w → K.v z = 0)
    (hxz : x = z → K.j x = 0) (hyw : y = w → K.j y = 0) : K.k 0 = 0 := by
  obtain ⟨r,hr,er⟩ := B.one K a b (c.trans (d.trans l)) hx hy hxy
  obtain ⟨s,hs,es⟩ := B.one K (a.trans_le b) c (d.trans l) hy hz hyz
  obtain ⟨t,ht,et⟩ := B.one K (a.trans_le (b.trans c)) d l hz hw hzw
  obtain ⟨i,hi,ei⟩ := B.pair K hr hs a (d.trans l) er es hx hxz
  obtain ⟨j,hj,ej⟩ := B.pair K hs ht (a.trans_le b) l es et hy hyw
  apply B.three K (a.trans_le ((limits hr).1.trans (limits hi).1)) _
    ((limits hj).2.trans ((limits ht).2.trans l)) ei ej
  refine lt_of_le_of_ne ((limits hi).2.trans (limits hj).1) ?_
  intro eq
  obtain ⟨h₁,h₂,h₃⟩ := touch hi hj eq
  obtain ⟨e₁,e₂,_⟩ := touch hr hs (h₁.trans h₂)
  obtain ⟨_,e₃,e₄⟩ := touch hs ht h₃
  exact ne.ne (by grind)

end Basis

theorem Separated.basis (H : Separated A) (h : 0 ≤ L) : Nonempty (Basis A) := by
  obtain ⟨T,tk,tv,tj,tb⟩ := A.solve h 0 0 0 1
  obtain ⟨U,uk,uv,uj,_⟩ := A.solve h 0 0 1 0
  obtain ⟨V,vk,vv,_⟩ := A.solve h 0 1 0 0
  exact ⟨⟨T,U,V,tk,tv,tj,tb,uk,uv,uj,vk,vv,H⟩⟩

lemma Separated.four (h : Separated A) (K : Test A) (hx : 0 < x)
    (hy : x < y) (hz : y < z) (hw : z < w) (hl : w ≤ L)
    (p : K.k x = 0) (q : K.k y = 0) (r : K.k z = 0) (s : K.k w = 0) :
    K.k 0 = 0 := by
  obtain ⟨B⟩ := h.basis (by linarith)
  apply B.count K hx hy.le hz.le hw.le hl (by linarith) p q r s <;> intro <;> linarith

end FullOrbit
