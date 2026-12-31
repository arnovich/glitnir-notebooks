import SAIF.Vector

/-! # Passing from one moving box to another

First combine the change of frame with the old inverse. This preserves
cancellation between coordinates before the old radii enter the estimate.
The shift between the centers is handled separately.
-/

namespace SAIF.Tube

private def projected (f g : Bool) (x r y : Row Ball) (i : Fin 5) : Ball :=
  let u := frame g i
  dot u (fun j => (x j).cut - (y j).cut) +
    dot (along u (back f)) (fun j => symmetric (r j))

/-- Require strict room in every coordinate of the receiving box. -/
def joins (f g : Bool) (x r y s : Row Ball) : Bool :=
  every fun i => ((s i).cut - (projected f g x r y i).mag).pos

private theorem projected_has {f : Bool} (g : Bool) {x r : Row Ball} (y : Row Ball)
    {v : State} (fromBox : inside f x r v) (i : Fin 5) :
    (projected f g x r y i).Has (mix (realFrame g) (v - mids y) i) := by
  have shift := has_dot (v := fun j => (x j).cut - (y j).cut) (b := mids x - mids y)
    (has_frame g i) (fun j => (x j).cut_has.sub (y j).cut_has)
  have spread := has_dot (v := fun j => symmetric (r j)) (b := mix (realFrame f) (v - mids x))
    (has_along (has_frame g i) (has_back f)) (fun j => has_symmetric (fromBox j))
  rw [dot_along, unmix] at spread
  have h := shift.add spread
  rw [dot_sub, dot_sub] at h
  change (projected f g x r y i).Has (dot (realFrame g i) (v - mids y))
  rw [dot_sub, ← sub_add_sub_cancel _ (dot (realFrame g i) (mids x)), add_comm]
  exact h

theorem joins_sound {f g : Bool} {x r y s : Row Ball} {v : State}
    (check : joins f g x r y s = true) (fromBox : inside f x r v) :
    inside g y s v := by
  intro i
  have gap := ((s i).cut_has.sub (has_mid (projected f g x r y i).mag)).pos
    (every_eq.mp check i)
  exact (projected_has g y fromBox i).mag.trans (sub_pos.mp gap).le

end SAIF.Tube
