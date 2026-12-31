import SAIF.Routes

/-! # Joining intervals with common bounds -/

namespace SAIF.Tube
open Set

theorem Route.append {f : Bool} {x y z : Box} {p q r lo hi : ℝ} {mode : Direction}
    (a : Route f x y p lo hi mode) (b : Route f y z q lo hi mode)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (sum : p + q = r) : Route f x z r lo hi mode := by
  intro l u t X hs beg stop start
  rw [← sum, ← add_assoc] at stop ⊢
  obtain ⟨left, entry⟩ := a hs beg (le_trans (le_add_of_nonneg_right hq) stop) start
  obtain ⟨right, exit⟩ := b hs (beg.trans (le_add_of_nonneg_right hp)) stop entry
  refine ⟨?_, exit⟩
  intro s h
  rcases le_total s (t + p) with hl | hr
  · exact left s ⟨h.1, hl⟩
  · exact right s ⟨hr, h.2⟩

theorem Route.times {f : Bool} {x y : Box} {d lo hi : ℝ} {mode : Direction}
    (H : Route f x y d lo hi mode) {l r a b : ℝ} {X : ℝ → State}
    (hs : solves (if f then 2 else 0) a b X) (beg : a ≤ l) (stop : r ≤ b)
    (span : l + d = r) (start : x.holds f (coord (X l))) :
    (∀ t ∈ Icc l r, X t 1 ∈ Ioo lo hi ∧
      mode.holds (if f then 2 else 0) (X t)) ∧ y.holds f (coord (X r)) := by
  subst r
  exact H hs beg stop start

end SAIF.Tube
