import SAIF.Frame
import SAIF.Secant

/-! # Five simultaneous scalar enclosures -/

namespace SAIF.Tube

def every (f : Fin 5 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4

theorem every_eq {f : Fin 5 → Bool} : every f = true ↔ ∀ i, f i = true := by
  simp only [every, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩

noncomputable def mids (x : Row Ball) : State := fun i => (x i).mid

def inside (loaded : Bool) (x r : Row Ball) (v : State) : Prop :=
  ∀ i, |mix (realFrame loaded) (v - mids x) i| ≤ (r i).mid

theorem has_mid (a : Ball) : a.Has a.mid := by
  simpa only [Ball.Has, sub_self, abs_zero] using a.rad_nonneg

def symmetric (r : Ball) : Ball := ⟨0, 0, r.mag.p⟩

theorem has_symmetric {r : Ball} {z : ℝ} (h : |z| ≤ r.mid) : (symmetric r).Has z := by
  have H := h.trans ((le_abs_self _).trans (has_mid r).mag)
  simp only [Ball.Has, symmetric, Ball.rad, Ball.mid, Nat.cast_zero, sub_zero, zero_div]
  simpa only [Ball.mid, Ball.mag, Nat.cast_zero, sub_zero] using H

theorem has_dot {u v : Row Ball} {a b : State}
    (hu : ∀ i, (u i).Has (a i)) (hv : ∀ i, (v i).Has (b i)) :
    (dot u v).Has (dot a b) :=
  (((((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add
    ((hu 2).mul (hv 2))).add ((hu 3).mul (hv 3))).add ((hu 4).mul (hv 4))

theorem has_along {u : Row Ball} {m : Mat Ball} {a : State} {b : Mat ℝ}
    (hu : ∀ i, (u i).Has (a i)) (hm : ∀ i j, (m i j).Has (b i j)) (j : Fin 5) :
    (along u m j).Has (along a b j) :=
  has_dot hu (fun i => hm i j)

theorem has_frame (loaded : Bool) (i j : Fin 5) :
    (frame loaded i j).Has (realFrame loaded i j) := has_mid _

theorem has_back (loaded : Bool) (i j : Fin 5) :
    (back loaded i j).Has (realBack loaded i j) := has_mid _

end SAIF.Tube
