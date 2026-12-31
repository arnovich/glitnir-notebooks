import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Signs of the difference from a chord

The parametric curve (X,Y) has strictly positive horizontal velocity
and strictly increasing slope. Before its right endpoint it lies
strictly below each chord on the inside and above its extension outside.
-/

noncomputable section
namespace HalfOrbit.Sign
open Set

variable {T s b : ℝ} {X Y z R f : ℝ → ℝ}

/-- The derivative of the chord difference changes sign just once. -/
private lemma turn (hs : 0 ≤ s) (hb : b < T) (hsb : s < b)
    (cz : ContinuousOn z (Ico 0 T)) (dz : ∀ t ∈ Ioo 0 T, HasDerivAt z (f t) t)
    (zs : z s = 0) (zb : z b = 0) (r : ℝ)
    (hr : StrictMonoOn R (Ico 0 T))
    (hf : ∀ t ∈ Ioo 0 T, (f t < 0 ↔ R t < r) ∧ (0 < f t ↔ r < R t)) :
    (∀ t ∈ Ico 0 s, 0 < z t) ∧ (∀ t ∈ Ioo s b, z t < 0) ∧
      (∀ t ∈ Ioo b T, 0 < z t) := by
  have sub : Icc s b ⊆ Ico 0 T := fun _ h => ⟨hs.trans h.1,h.2.trans_lt hb⟩
  obtain ⟨c,hc,hfc⟩ := exists_hasDerivAt_eq_zero hsb (cz.mono sub) (zs.trans zb.symm)
    (fun t ht => dz t (Ioo_subset_Ioo hs hb.le ht))
  have hc' : c ∈ Ioo 0 T := Ioo_subset_Ioo hs hb.le hc
  have hrc : R c = r := by
    obtain ⟨hn,hp⟩ := hf c hc'
    rw [hfc] at hn hp
    exact le_antisymm (le_of_not_gt (fun hm => (lt_irrefl _) (hp.mpr hm)))
      (le_of_not_gt (fun hm => (lt_irrefl _) (hn.mpr hm)))
  have inc : c ∈ Ico 0 T := Ioo_subset_Ico_self hc'
  have left : StrictAntiOn z (Icc 0 c) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (f' := f) (convex_Icc 0 c)
      (cz.mono (fun _ ht => ⟨ht.1,ht.2.trans_lt hc'.2⟩))
    · rw [interior_Icc]
      exact fun _ ht => (dz _ (Ioo_subset_Ioo_right hc'.2.le ht)).hasDerivWithinAt
    rw [interior_Icc]
    intro t ht
    have hu := Ioo_subset_Ioo_right hc'.2.le ht
    exact (hf t hu).1.mpr ((hr (Ioo_subset_Ico_self hu) inc ht.2).trans_eq hrc)
  have right : StrictMonoOn z (Ico c T) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := f) (convex_Ico c T)
      (cz.mono (fun _ ht => ⟨hc'.1.le.trans ht.1,ht.2⟩))
    · rw [interior_Ico]
      exact fun _ ht => (dz _ (Ioo_subset_Ioo_left hc'.1.le ht)).hasDerivWithinAt
    rw [interior_Ico]
    intro t ht
    have hu := Ioo_subset_Ioo_left hc'.1.le ht
    exact (hf t hu).2.mpr (hrc.symm.trans_lt (hr inc (Ioo_subset_Ico_self hu) ht.1))
  have sc : s ∈ Icc 0 c := ⟨hs,hc.1.le⟩
  have bc : b ∈ Ico c T := ⟨hc.2.le,hb⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht
    exact zs.symm.trans_lt (left ⟨ht.1,(ht.2.trans hc.1).le⟩ sc ht.2)
  · intro t ht
    rcases le_total t c with hl|hr'
    · exact (left sc ⟨hs.trans ht.1.le,hl⟩ ht.1).trans_eq zs
    · exact (right ⟨hr',ht.2.trans hb⟩ bc ht.2).trans_eq zb
  · intro t ht
    exact zb.symm.trans_lt (right bc ⟨(hc.2.trans ht.1).le,ht.2⟩ ht.1)

/-- Choose the line by prescribing the two contact times. -/
lemma chord {x : ℝ → ℝ} (hs : 0 ≤ s) (hb : b < T) (hsb : s < b)
    (cx : ContinuousOn X (Ico 0 T)) (cy : ContinuousOn Y (Ico 0 T))
    (dx : ∀ t ∈ Ioo 0 T, HasDerivAt X (x t) t)
    (dy : ∀ t ∈ Ioo 0 T, HasDerivAt Y (R t * x t) t)
    (hx : ∀ t ∈ Ioo 0 T, 0 < x t)
    (hr : StrictMonoOn R (Ico 0 T)) :
    ∃ r d : ℝ, (∀ t ∈ Ico 0 s, 0 < Y t - r * X t - d) ∧
      (∀ t ∈ Ioo s b, Y t - r * X t - d < 0) ∧
      (∀ t ∈ Ioo b T, 0 < Y t - r * X t - d) := by
  have mx : StrictMonoOn X (Ico 0 T) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := x) (convex_Ico 0 T) cx
    · rw [interior_Ico]
      exact fun _ ht => (dx _ ht).hasDerivWithinAt
    rwa [interior_Ico]
  have gap := sub_pos.mpr (mx ⟨hs,hsb.trans hb⟩ ⟨hs.trans hsb.le,hb⟩ hsb)
  let r := (Y b - Y s)/(X b - X s)
  let d := Y s - r * X s
  let z := fun t => Y t - r * X t - d
  let g := fun t => (R t - r) * x t
  have cb : z b = 0 := by
    have eq : r * (X b - X s) = Y b - Y s := div_mul_cancel₀ _ gap.ne'
    unfold z d
    linarith
  have cz : ContinuousOn z (Ico 0 T) := (cy.sub (cx.const_mul r)).sub continuousOn_const
  have dz (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt z (g t) t := by
    convert ((dy t ht).sub ((dx t ht).const_mul r)).sub_const d using 1
    unfold g
    ring
  refine ⟨r,d,turn hs hb hsb cz dz (sub_self _) cb r hr ?_⟩
  intro t ht
  simp [g,mul_neg_iff,hx t ht,(hx t ht).not_gt]

end HalfOrbit.Sign
