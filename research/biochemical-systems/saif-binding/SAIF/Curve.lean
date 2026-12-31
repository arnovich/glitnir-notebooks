import SAIF.Jet
import SAIF.Quintic

/-! # A quintic arc and enclosures for its value and derivative

The six midpoints define one exact real polynomial. The two jets enclose
that same polynomial and its derivative, including arithmetic rounding.
-/

namespace SAIF.Quintic

/-- Position, velocity and half the acceleration at each end in normalized time. -/
structure Arc where
  a : Ball
  b : Ball
  c : Ball
  A : Ball
  B : Ball
  C : Ball

namespace Arc

noncomputable def value (p : Arc) (t : ℝ) : ℝ :=
  val p.a.mid p.b.mid p.c.mid p.A.mid p.B.mid p.C.mid t

noncomputable def rate (p : Arc) (t : ℝ) : ℝ :=
  vel p.a.mid p.b.mid p.c.mid p.A.mid p.B.mid p.C.mid t

theorem zero (p : Arc) : p.value 0 = p.a.mid := start _ _ _ _ _ _
theorem one (p : Arc) : p.value 1 = p.A.mid := finish _ _ _ _ _ _

theorem deriv (p : Arc) (t : ℝ) : HasDerivAt p.value (p.rate t) t :=
  Quintic.deriv _ _ _ _ _ _ t

private def scalar (n : ℕ) : Ball := ⟨Nat.mul n scale, 0, 0⟩

private theorem scalar_fits (n : ℕ) : (scalar n).Has (n : ℝ) := by
  rw [Ball.scaled_has]
  simp [scalar]

private def d (p : Arc) : Ball :=
  cubic (scalar 3) (scalar 4) (scalar 6) (scalar 10)
    p.a.cut p.b.cut p.c.cut p.A.cut p.B.cut p.C.cut

private def e (p : Arc) : Ball :=
  quartic (scalar 2) (scalar 3) (scalar 7) (scalar 8) (scalar 15)
    p.a.cut p.b.cut p.c.cut p.A.cut p.B.cut p.C.cut

private def f (p : Arc) : Ball :=
  quintic (scalar 3) (scalar 6) p.a.cut p.b.cut p.c.cut p.A.cut p.B.cut p.C.cut

def curve (p : Arc) : Jet := Jet.of p.a.cut p.b.cut p.c.cut p.d p.e p.f

def slope (p : Arc) : Jet :=
  Jet.of p.b.cut (scalar 2 * p.c.cut) (scalar 3 * p.d)
    (scalar 4 * p.e) (scalar 5 * p.f) (scalar 0)

private theorem d_fits (p : Arc) :
    p.d.Has (cubic 3 4 6 10 p.a.mid p.b.mid p.c.mid p.A.mid p.B.mid p.C.mid) := by
  have h := (scalar_fits 10).mul (p.A.cut_has.sub p.a.cut_has)
  have h' := (h.sub ((scalar_fits 6).mul p.b.cut_has)).sub ((scalar_fits 4).mul p.B.cut_has)
  simpa only [d, cubic, Nat.cast_ofNat] using
    (h'.sub ((scalar_fits 3).mul p.c.cut_has)).add p.C.cut_has

private theorem e_fits (p : Arc) :
    p.e.Has (quartic 2 3 7 8 15 p.a.mid p.b.mid p.c.mid p.A.mid p.B.mid p.C.mid) := by
  have h := ((scalar_fits 8).mul p.b.cut_has).add ((scalar_fits 7).mul p.B.cut_has)
  have h' := (h.add ((scalar_fits 3).mul p.c.cut_has)).sub ((scalar_fits 2).mul p.C.cut_has)
  simpa only [e, quartic, Nat.cast_ofNat] using
    h'.sub ((scalar_fits 15).mul (p.A.cut_has.sub p.a.cut_has))

private theorem f_fits (p : Arc) :
    p.f.Has (quintic 3 6 p.a.mid p.b.mid p.c.mid p.A.mid p.B.mid p.C.mid) := by
  have h := (scalar_fits 6).mul (p.A.cut_has.sub p.a.cut_has)
  have h' := h.sub ((scalar_fits 3).mul (p.b.cut_has.add p.B.cut_has))
  simpa only [f, quintic, Nat.cast_ofNat] using (h'.sub p.c.cut_has).add p.C.cut_has

theorem value_fits (p : Arc) (t : ℝ) : Jet.Fits t p.curve (p.value t) :=
  Jet.fits_of t p.a.cut_has p.b.cut_has p.c.cut_has p.d_fits p.e_fits p.f_fits

theorem rate_fits (p : Arc) (t : ℝ) : Jet.Fits t p.slope (p.rate t) := by
  simpa only [slope, rate, vel, Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero] using
    Jet.fits_of t p.b.cut_has ((scalar_fits 2).mul p.c.cut_has)
      ((scalar_fits 3).mul p.d_fits) ((scalar_fits 4).mul p.e_fits)
      ((scalar_fits 5).mul p.f_fits) (scalar_fits 0)

end Arc
end SAIF.Quintic
