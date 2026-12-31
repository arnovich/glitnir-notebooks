import SaltPulse.Evolution

/-!
# Scalar barriers and exact restriction

When the rate is inward pointing outside a wall, absolute continuity prevents
crossing. We integrate from the last contact, so no regularity of the input
at the contact time is needed.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory

variable {T i d a b t : ℝ} {F G x q : ℝ → ℝ}

theorem Evolution.cont (h : Evolution F i T q x) (hT : 0 ≤ T) :
    ContinuousOn x (Icc 0 T) := by
  simpa only [uIcc_of_le hT] using h.ac.continuousOn

theorem Evolution.shorten (h : Evolution F i T q x) (ht : t ∈ Icc 0 T) :
    Evolution F i t q x := by
  refine ⟨h.start,h.ac.mono ?_,?_⟩
  · rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  · filter_upwards [h.ode] with u hu p
    exact hu ⟨p.1,p.2.trans ht.2⟩

theorem Evolution.replace (h : Evolution F i T q x)
    (eq : ∀ t ∈ Icc 0 T, F (x t) = G (x t)) : Evolution G i T q x := by
  refine ⟨h.start,h.ac,?_⟩
  filter_upwards [h.ode] with t ht hu
  rw [← eq t hu]
  exact ht hu

theorem Evolution.restart (h : Evolution F i T q x) (ha : a ∈ Icc 0 T) :
    ∀ t ∈ Icc a T, x t - x a = ∫ s in a..t, F (x s) + q s :=
  fun _ ht => h.increment ha ⟨ha.1.trans ht.1,ht.2⟩

private theorem floor_aux {v : ℝ → ℝ} (hc : ContinuousOn x (Icc a b))
    (h : d ≤ x a) (hab : a ≤ b)
    (bal : ∀ s ∈ Icc a b, x b - x s = ∫ t in s..b, v t)
    (inward : ∀ t ∈ Icc a b, x t < d → 0 ≤ v t) : d ≤ x b := by
  let A := {t ∈ Icc a b | d ≤ x t}
  have closed : IsClosed A := isClosed_Icc.isClosed_le continuousOn_const hc
  have compact : IsCompact A := isCompact_Icc.of_isClosed_subset closed (fun _ ht => ht.1)
  obtain ⟨s,hs,last⟩ := compact.exists_isGreatest ⟨a,⟨le_rfl,hab⟩,h⟩
  have nn : 0 ≤ ∫ t in s..b, v t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hs.1.2
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    have H : ∀ᵐ t : ℝ, t ≠ s := by simp [ae_iff]
    filter_upwards [H] with t ht hu
    have mem : t ∈ Icc a b := ⟨hs.1.1.trans hu.1,hu.2⟩
    exact inward t mem (lt_of_not_ge (fun p => ht (le_antisymm (last ⟨mem,p⟩) hu.1)))
  rw [← bal s hs.1] at nn
  exact hs.2.trans (sub_nonneg.mp nn)

theorem Evolution.floor (h : Evolution F i T q x) (ha : a ∈ Icc 0 T) (hd : d ≤ x a)
    (inward : ∀ t ∈ Icc a T, x t < d → 0 ≤ F (x t) + q t) :
    ∀ t ∈ Icc a T, d ≤ x t := by
  intro t ht
  have H := h.cont (ha.1.trans ha.2)
  exact floor_aux (H.mono (Icc_subset_Icc ha.1 ht.2)) hd ht.1
    (fun s hs => h.increment ⟨ha.1.trans hs.1,hs.2.trans ht.2⟩ ⟨ha.1.trans ht.1,ht.2⟩)
    (fun u hu => inward u ⟨hu.1,hu.2.trans ht.2⟩)

theorem Evolution.ceiling (h : Evolution F i T q x) (ha : a ∈ Icc 0 T) (hd : x a ≤ d)
    (inward : ∀ t ∈ Icc a T, d < x t → F (x t) + q t ≤ 0) :
    ∀ t ∈ Icc a T, x t ≤ d := by
  intro t ht
  have H := h.cont (ha.1.trans ha.2)
  apply neg_le_neg_iff.mp
  apply floor_aux (x := fun u => -x u) (v := fun u => -(F (x u) + q u))
    (H.neg.mono (Icc_subset_Icc ha.1 ht.2)) (neg_le_neg hd) ht.1
  · intro s hs
    rw [intervalIntegral.integral_neg,
      ← h.increment (show s ∈ Icc 0 T from ⟨ha.1.trans hs.1,hs.2.trans ht.2⟩)
        (show t ∈ Icc 0 T from ⟨ha.1.trans ht.1,ht.2⟩)]
    ring
  · intro u hu p
    exact neg_nonneg.mpr (inward u ⟨hu.1,hu.2.trans ht.2⟩ (neg_lt_neg_iff.mp p))

theorem Evolution.rising (h : Evolution F i T q x)
    (rate : ∀ t ∈ Icc 0 T, 0 ≤ F (x t) + q t) :
    MonotoneOn x (Icc 0 T) := by
  intro a ha b hb hab
  rw [← sub_nonneg, h.increment ha hb]
  exact intervalIntegral.integral_nonneg hab
    (fun t ht => rate t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩)

#print axioms Evolution.ceiling
end SaltPulse
