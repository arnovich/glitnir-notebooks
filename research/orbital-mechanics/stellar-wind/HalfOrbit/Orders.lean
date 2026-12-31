import HalfOrbit.Compare
import HalfOrbit.Sign
import Wind.Maximum

/-! No change in order determines the first comparison. At equal angle
one change suffices for radius. At equal angle and radius two changes
suffice for signed radial velocity. -/
noncomputable section
namespace HalfOrbit
open Set Real OrbitLoss Wind

variable {T F Q a b c x y z s u : ℝ} {q f : ℝ → ℝ}

lemma readings_eq (h : Frame T F Q) (i : Reading T F Q q a b c) (j : Reading T F Q f x y z)
    (same : EqOn q f (Icc 0 T)) : b = y ∧ c = z := by
  obtain ⟨_,_,θ,r,p,n,rfl,rfl,rfl⟩ := i
  obtain ⟨e,ee,φ,R,P,m,rfl,rfl,rfl⟩ := j
  have k := LongWind.unique h.duration.1 (LongWind.of_cap h.rate.le e
    (ee.trans_le h.loss.2.le)) (replace_driver n same) m
  have ht := right_mem_Icc.mpr h.duration.1
  exact ⟨k.2.1 ht,congrArg Neg.neg (k.2.2 ht)⟩

lemma ordered (h : Frame T F Q) (i : Reading T F Q q a b c) (j : Reading T F Q f x y z)
    (le : ∀ t ∈ Icc 0 T, q t ≤ f t) :
    a ≤ x ∧ (a = x → EqOn q f (Icc 0 T)) := by
  obtain ⟨d,de,θ,r,p,n,rfl,rfl,rfl⟩ := i
  obtain ⟨e,ee,φ,R,P,m,rfl,rfl,rfl⟩ := j
  obtain ⟨w,l,adj,hw,hl,pos⟩ := no_switch (secant_bounds h.duration m n
    (LongWind.of_cap h.rate.le e (ee.trans_le h.loss.2.le))
    (LongWind.of_cap h.rate.le d (de.trans_le h.loss.2.le)))
  have sign (t : ℝ) (ht : t ∈ Ioo 0 T) (ne : f t ≠ q t) : 0 < w t*(f t-q t) :=
    mul_pos (pos _ ⟨ht.1.le,ht.2⟩) (sub_pos.mpr
      (lt_of_le_of_ne (le _ (Ioo_subset_Icc_self ht)) (Ne.symm ne)))
  have hh := compare h.duration.1 m n adj (e.start.trans d.start.symm) (ee.trans de.symm) sign
  simp only [pairing,hw,hl,zero_mul,sub_zero,zero_add,one_mul] at hh
  exact ⟨by linarith [hh.1],fun eq => (hh.2 (by linarith)).symm⟩

lemma crossed (h : Frame T F Q) (i : Reading T F Q q a b c) (j : Reading T F Q f x y z)
    (eq : a = x) (hs : s ∈ Icc 0 T) (left : ∀ t ∈ Icc 0 s, q t ≤ f t)
    (right : ∀ t ∈ Icc s T, f t ≤ q t) :
    y ≤ b ∧ (y = b → EqOn q f (Icc 0 T)) := by
  rcases hs.2.eq_or_lt with ht|ht
  · subst s
    have same := (ordered h i j left).2 eq
    exact ⟨(readings_eq h i j same).1.ge,fun _ => same⟩
  obtain ⟨d,de,θ,r,p,n,rfl,rfl,rfl⟩ := i
  obtain ⟨e,ee,φ,R,P,m,rfl,rfl,rfl⟩ := j
  obtain ⟨w,l,k,adj,hw,hl,neg,pos⟩ := one_sign (secant_bounds h.duration n m
    (LongWind.of_cap h.rate.le d (de.trans_le h.loss.2.le))
    (LongWind.of_cap h.rate.le e (ee.trans_le h.loss.2.le))) (show s ∈ Ico 0 T from ⟨hs.1,ht⟩)
  have sign (t : ℝ) (h₁ : t ∈ Ioo 0 T) (ne : q t ≠ f t) : 0 < w t*(q t-f t) := by
    rcases lt_trichotomy t s with hlt|rfl|hlt
    · exact mul_pos_of_neg_of_neg (neg _ ⟨h₁.1.le,hlt⟩)
        (sub_neg.mpr (lt_of_le_of_ne (left t ⟨h₁.1.le,hlt.le⟩) ne))
    · exact (ne ((left _ (right_mem_Icc.mpr hs.1)).antisymm
        (right _ (left_mem_Icc.mpr hs.2)))).elim
    exact mul_pos (pos _ ⟨hlt,h₁.2⟩)
      (sub_pos.mpr (lt_of_le_of_ne (right t ⟨hlt.le,h₁.2.le⟩) (Ne.symm ne)))
  have hh := compare h.duration.1 n m adj (d.start.trans e.start.symm) (de.trans ee.symm) sign
  have he : φ T = θ T := by linarith
  simp [pairing,hw,hl,he] at hh
  exact ⟨by linarith [hh.1],fun e' => hh.2 (by linarith)⟩

lemma twice (h : Frame T F Q) (i : Reading T F Q q a b c) (j : Reading T F Q f x y z)
    (eq : a = x) (er : b = y) (alt : Alternates T q f) :
    z ≤ c ∧ (z = c → EqOn q f (Icc 0 T)) := by
  obtain ⟨s,hs,u,hu,left,mid,right⟩ := alt
  have done (same : EqOn q f (Icc 0 T)) : z ≤ c ∧ (z = c → EqOn q f (Icc 0 T)) :=
    ⟨(readings_eq h i j same).2.ge,fun _ => same⟩
  rcases le_or_gt u s with us|us
  · apply done
    apply (ordered h i j _).2 eq
    intro t ht
    rcases le_total t s with l|l
    · exact left t ⟨ht.1,l⟩
    exact right t ⟨us.trans l,ht.2⟩
  rcases hu.2.eq_or_lt with he|he
  · subst u
    exact done ((crossed h i j eq hs left mid).2 er.symm)
  obtain ⟨d,de,θ,r,p,n,rfl,rfl,rfl⟩ := i
  obtain ⟨e,ee,φ,R,P,m,rfl,rfl,rfl⟩ := j
  obtain ⟨w,l,k,adj,hw,pos,neg,tail⟩ := two_signs (secant_bounds h.duration m n
    (LongWind.of_cap h.rate.le e (ee.trans_le h.loss.2.le))
    (LongWind.of_cap h.rate.le d (de.trans_le h.loss.2.le))) hs.1 he us
  have sign (t : ℝ) (ht : t ∈ Ioo 0 T) (ne : f t ≠ q t) : 0 < w t*(f t-q t) := by
    rcases lt_trichotomy t s with hlt|rfl|hlt
    · exact mul_pos (pos _ ⟨ht.1.le,hlt⟩)
        (sub_pos.mpr (lt_of_le_of_ne (left t ⟨ht.1.le,hlt.le⟩) (Ne.symm ne)))
    · exact (ne ((mid _ (left_mem_Icc.mpr us.le)).antisymm
        (left _ (right_mem_Icc.mpr hs.1)))).elim
    rcases lt_trichotomy t u with h₂|rfl|h₂
    · exact mul_pos_of_neg_of_neg (neg _ ⟨hlt,h₂⟩)
        (sub_neg.mpr (lt_of_le_of_ne (mid t ⟨hlt.le,h₂.le⟩) ne))
    · exact (ne ((mid _ (right_mem_Icc.mpr us.le)).antisymm
        (right _ (left_mem_Icc.mpr hu.2)))).elim
    exact mul_pos (tail _ ⟨h₂,ht.2⟩)
      (sub_pos.mpr (lt_of_le_of_ne (right t ⟨h₂.le,ht.2.le⟩) (Ne.symm ne)))
  have hh := compare h.duration.1 m n adj (e.start.trans d.start.symm) (ee.trans de.symm) sign
  have heq : φ T = θ T := by linarith
  simp [pairing,hw,er,heq] at hh
  exact ⟨by linarith [hh.1],fun eq' => (hh.2 (by linarith)).symm⟩

theorem orders (h : Frame T F Q) : Orders T F Q :=
  ⟨ordered h,fun i j e _ => crossed h i j e,twice h⟩

end HalfOrbit
