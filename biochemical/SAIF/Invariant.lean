import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import SAIF.Model

/-! # Staying inside the physical box

Each rate points inward or along its face. Beyond a face, evaluating the rate at
the projected state keeps that sign. A scalar argument then rules out excursions.
-/

namespace SAIF
open Set

/-- After the last time the path is below the ceiling, an excursion above it
would have to be nonincreasing for its entire duration. -/
theorem ceiling {a b u : ℝ} {f d : ℝ → ℝ}
    (initial : f a ≤ u)
    (diff : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (sign : ∀ t ∈ Icc a b, u < f t → d t ≤ 0) :
    ∀ t ∈ Icc a b, f t ≤ u := by
  intro t ht
  have hc : ContinuousOn f (Icc a b) := fun s hs => (diff s hs).continuousWithinAt
  have compact : IsCompact {s ∈ Icc a t | f s ≤ u} := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun _ hs => hs.1)
    exact isClosed_Icc.isClosed_le (hc.mono (Icc_subset_Icc le_rfl ht.2)) continuousOn_const
  obtain ⟨r, hr, last⟩ := compact.exists_isGreatest ⟨a, ⟨le_rfl, ht.1⟩, initial⟩
  have sub : Icc r t ⊆ Icc a b := Icc_subset_Icc hr.1.1 ht.2
  have small : interior (Icc r t) ⊆ Icc a b := interior_subset.trans sub
  have falls : AntitoneOn f (Icc r t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc r t) (hc.mono sub)
    · exact fun s hs => (diff s (small hs)).mono small
    · intro s hs
      apply sign s (small hs)
      rw [interior_Icc] at hs
      exact lt_of_not_ge fun h => (not_le_of_gt hs.1)
        (last ⟨⟨hr.1.1.trans hs.1.le, hs.2.le⟩, h⟩)
  exact (falls (left_mem_Icc.mpr hr.1.2) (right_mem_Icc.mpr hr.1.2) hr.1.2).trans hr.2

private theorem floor_zero {a b : ℝ} {f d : ℝ → ℝ}
    (initial : 0 ≤ f a)
    (diff : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (sign : ∀ t ∈ Icc a b, f t < 0 → 0 ≤ d t) :
    ∀ t ∈ Icc a b, 0 ≤ f t := by
  have below := ceiling (f := -f) (d := -d) (u := 0) (neg_nonpos.mpr initial)
    (fun s hs => (diff s hs).neg)
    (fun s hs h => neg_nonpos.mpr (sign s hs (neg_pos.mp h)))
  exact fun s hs => neg_nonpos.mp (below s hs)

/-- On a lower face, all remaining terms in the rate are nonnegative. -/
private theorem lower_face {L : ℝ} (hL : 0 ≤ L) {p : State} (hp : physical L p)
    (i : Fin 5) (hz : p i = 0) : 0 ≤ field L p i := by
  fin_cases i
  · change 0 ≤ control p - p 0
    rw [show p 0 = 0 from hz, sub_zero]
    exact (control_range (hp 3).1).1
  · change 0 ≤ p 0 - p 1 - (p 1 * (L - p 4) - p 4)
    rw [show p 1 = 0 from hz]
    linarith [(hp 0).1, (hp 4).1]
  · change 0 ≤ 2 - 8 * p 2 * p 3 - 3 / 100 * p 2
    rw [show p 2 = 0 from hz]
    norm_num
  · change 0 ≤ p 1 - 8 * p 2 * p 3 - 3 / 100 * p 3
    rw [show p 3 = 0 from hz]
    linarith [(hp 1).1]
  · change 0 ≤ p 1 * (L - p 4) - p 4 - p 4 / 5
    rw [show p 4 = 0 from hz]
    simpa using mul_nonneg (hp 1).1 hL

/-- At the upper faces, loss offsets the largest possible input. -/
private theorem upper_face {L : ℝ} (hL : 0 ≤ L) {p : State} (hp : physical L p)
    (i : Fin 5) (hz : p i = upper L i) : field L p i ≤ 0 := by
  have pairing := mul_nonneg (hp 2).1 (hp 3).1
  have cmax : p 4 ≤ L := (hp 4).2
  fin_cases i
  · change control p - p 0 ≤ 0
    rw [show p 0 = alpha from hz]
    exact sub_nonpos.mpr (control_range (hp 3).1).2
  · change p 0 - p 1 - (p 1 * (L - p 4) - p 4) ≤ 0
    have binding := mul_nonneg (hp 1).1 (sub_nonneg.mpr cmax)
    linarith [show p 1 = alpha + L from hz, show p 0 ≤ alpha from (hp 0).2]
  · change 2 - 8 * p 2 * p 3 - 3 / 100 * p 2 ≤ 0
    linarith [show p 2 = 2 / (3 / 100) from hz]
  · change p 1 - 8 * p 2 * p 3 - 3 / 100 * p 3 ≤ 0
    linarith [show p 3 = (alpha + L) / (3 / 100) from hz,
      show p 1 ≤ alpha + L from (hp 1).2]
  · change p 1 * (L - p 4) - p 4 - p 4 / 5 ≤ 0
    rw [show p 4 = L from hz]
    linarith

/-- A solution of the projected equation starting in the box remains there
throughout the closed interval, even when the binding capacity is zero. -/
theorem box_invariant {L a b : ℝ} (hL : 0 ≤ L) {X : ℝ → State}
    (initial : physical L (X a))
    (sol : ∀ t ∈ Icc a b, HasDerivWithinAt X (field L (clip L (X t))) (Icc a b) t) :
    ∀ t ∈ Icc a b, physical L (X t) := by
  intro t ht i
  have diff : ∀ s ∈ Icc a b, HasDerivWithinAt (fun r => X r i)
      (field L (clip L (X s)) i) (Icc a b) s :=
    fun s hs => hasDerivWithinAt_pi.mp (sol s hs) i
  constructor
  · refine floor_zero (initial i).1 diff ?_ t ht
    intro s _ hs
    exact lower_face hL (clip_physical hL (X s)) i
      (max_eq_left ((min_le_right _ _).trans hs.le))
  · refine ceiling (initial i).2 diff ?_ t ht
    intro s _ hs
    apply upper_face hL (clip_physical hL (X s))
    unfold clip
    rw [min_eq_left hs.le, max_eq_right (upper_nonneg hL i)]

end SAIF
