import SAIF.Clock
import SAIF.LocalTest

/-! # Soundness on a real segment, including a partial last segment -/

namespace SAIF.Tube
open Set

/-- At each possible state in the tube, the projected rates satisfy
the same matrix and residual bounds. -/
theorem local_rows {f : Bool} {L h : Ball} {P V : Row Jet} {a b : Row Ball}
    {s : ℝ} {x p v : State} (ht : s ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, Jet.Fits s (P i) (p i)) (hv : ∀ i, Jet.Fits s (V i) (v i))
    (okP : (denom P).pos = true) (okX : (totalZ (extent f P a b)).pos = true)
    (box : ∀ j, |mix (realFrame f) (x - p) j| ≤ affine (mids a) (mids b) s j)
    (i : Fin 5) : ∃ A : State,
      |dot (realFrame f i) ((fun j => h.mid * rate L.mid x j) - v) -
        dot A (mix (realFrame f) (x - p))| ≤ (budget f L h P V i).mid ∧
      ∀ j, cap i j (A j) ≤ (matrix f L h P (extent f P a b) i j).mid := by
  let u := realFrame f i
  have insideP := fun i => (hp i).range ht
  have insideX := has_extent ht hp box
  refine ⟨fun j => h.mid * along (sec L.mid x p u) (realBack f) j, ?_, ?_⟩
  · rw [decompose L.mid h.mid x p v u _ _ ((has_totalZ insideX).pos okX)
      ((has_denom insideP).pos okP) (unmix f _)]
    have fits := has_defect (L := L) (h := h) ht hp hv okP
    exact (has_dot (b := (fun j => h.mid * rate L.mid p j) - v) (has_frame f i) fits).mag
  · intro j
    have row := has_secRange (L := L) insideP insideX (has_frame f i) okP okX
    exact faceBound_ok (h.cut_has.mul (has_along row (has_back f) j)) i j

/-- A successful test encloses the output and all five coordinates of a path
from time zero through any intermediate time T, including T = 1. -/
theorem test_sound {f : Bool} {L h low high : Ball} {p : Row Quintic.Arc}
    {a b : Row Ball} {T : ℝ} {Y : ℝ → State}
    (ok : test f L h low high p a b = true) (hT : T ≤ 1)
    (hd : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun s => Y s i)
      (h.mid * rate L.mid (Y t) i) (Icc 0 T) t)
    (start : inside f (fun i => (p i).a) a (Y 0)) :
    ∀ t ∈ Icc 0 T, Y t 1 ∈ Ioo low.mid high.mid ∧
      ∀ i, |mix (realFrame f) (Y t - fun j => (p j).value t) i| ≤
        affine (mids a) (mids b) t i := by
  simp only [test, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨dp, dx⟩, lower⟩, upper⟩, eq⟩ := ok
  let e (s : ℝ) := mix (realFrame f) (Y s - fun i => (p i).value s)
  let d (s : ℝ) := mix (realFrame f) ((fun i => h.mid * rate L.mid (Y s) i) -
    fun i => (p i).rate s)
  have init : ∀ i, |e 0 i| ≤ mids a i := by
    simp only [e, Quintic.Arc.zero]
    exact start
  have dh : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun s => e s i) (d t i) (Icc 0 T) t :=
    fun t ht i => projected hd (realFrame f i) p t ht
  have time (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT⟩
  have hp (t : ℝ) (i : Fin 5) := (p i).value_fits t
  have hv (t : ℝ) (i : Fin 5) := (p i).rate_fits t
  have result := affine_tube hT dh init
    (fun t ht box => local_rows (L := L) (h := h) (x := Y t) (time t ht)
      (hp t) (hv t) dp dx box)
    (fun i => (inward_ok eq i).1) (fun i => (inward_ok eq i).2)
  intro t ht
  have bound := result t ht
  have actual := has_extent (v := Y t) (time t ht) (hp t) bound 1
  exact ⟨⟨sub_pos.mp ((actual.sub low.cut_has).pos lower),
    sub_pos.mp ((high.cut_has.sub actual).pos upper)⟩, bound⟩

end SAIF.Tube
