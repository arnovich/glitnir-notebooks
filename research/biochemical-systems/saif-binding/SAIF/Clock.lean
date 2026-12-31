import SAIF.Coordinates
import SAIF.Curve

/-! # Derivatives on the normalized segment clock

The clock change stays within a single phase, including its endpoints.
Subtract the polynomial arc in that same clock and project the difference
onto a fixed row of the coordinate frame.
-/

namespace SAIF.Tube
open Set

theorem normalized {L a b l h T : ℝ} {X : ℝ → State} (hs : solves L a b X)
    (span : ∀ s ∈ Icc 0 T, l + h * s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 5) :
    HasDerivWithinAt (fun s => coord (X (l + h * s)) i)
      (h * rate L (coord (X (l + h * t))) i) (Icc 0 T) t := by
  have clock : HasDerivWithinAt (fun s => l + h * s) h (Icc 0 T) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul h).const_add l).hasDerivWithinAt (s := Icc 0 T)
  exact (coord_deriv hs (span t ht) i).scomp (h := fun s => l + h * s) t clock
    (fun {s} hst => span s hst)

theorem projected {Y : ℝ → State} {L h T : ℝ}
    (hd : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun s => Y s i)
      (h * rate L (Y t) i) (Icc 0 T) t)
    (u : State) (p : Row Quintic.Arc) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => dot u (Y s - fun i => (p i).value s))
      (dot u ((fun i => h * rate L (Y t) i) - fun i => (p i).rate t)) (Icc 0 T) t := by
  have term (i : Fin 5) : HasDerivWithinAt (fun s => u i * (Y s i - (p i).value s))
      (u i * (h * rate L (Y t) i - (p i).rate t)) (Icc 0 T) t :=
    ((hd t ht i).sub ((p i).deriv t).hasDerivWithinAt).const_mul (u i)
  exact ((((term 0).add (term 1)).add (term 2)).add (term 3)).add (term 4)

end SAIF.Tube
