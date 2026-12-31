import SAIF.LocalProof
import SAIF.Turn

/-! # Motion of the free output on a transition window

In addition to the output range we sometimes want the sign of its
derivative. Around the minimum we instead check that this derivative
increases strictly.
-/

namespace SAIF.Tube

inductive Direction
  | either
  | rising
  | falling
  | turning

namespace Direction

def holds (mode : Direction) (L : ℝ) (p : State) : Prop :=
  match mode with
  | either => True
  | rising => 0 < field L p 1
  | falling => field L p 1 < 0
  | turning => 0 < acceleration L p

private def one : Ball := ⟨scale, 0, 0⟩
private def supply : Ball := ⟨Nat.mul 316129 (Nat.mul 147261 10000000), 0, 0⟩
private def fifth : Ball := ⟨200000000000000000, 0, 0⟩

def check (mode : Direction) (L : Ball) (q : Row Ball) : Bool :=
  let b := q 1 * (L.cut - q 4) - q 4
  let v := q 0 - q 1 - b
  match mode with
  | either => true
  | rising => v.pos
  | falling => (-v).pos
  | turning =>
    let dx := supply * (totalZ q).inv - q 0
    let dc := b - fifth * q 4
    (totalZ q).pos && (dx + (one + q 1) * dc - (one + L.cut - q 4) * v).pos

theorem sound {mode : Direction} {L : Ball} {q : Row Ball} {p : State}
    (ok : mode.check L q = true) (cover : ∀ i, (q i).Has (coord p i)) :
    mode.holds L.mid p := by
  have hb := ((cover 1).mul (L.cut_has.sub (cover 4))).sub (cover 4)
  have fit := ((cover 0).sub (cover 1)).sub hb
  cases mode with
  | either => trivial
  | rising => exact fit.pos ok
  | falling => exact neg_pos.mp (fit.neg.pos ok)
  | turning =>
    simp only [check, Bool.and_eq_true] at ok
    have hc : supply.Has (alpha * kappa) := by
      norm_num [supply, Ball.scaled_has, alpha, kappa, scale]
    have ho : one.Has 1 := by norm_num [one, Ball.scaled_has, scale]
    have hf : fifth.Has (1/5) := by norm_num [fifth, Ball.scaled_has, scale]
    have dx := (hc.mul ((has_totalZ cover).inv ok.1)).sub (cover 0)
    have dc := hb.sub (hf.mul (cover 4))
    have step := ((dx.add ((ho.add (cover 1)).mul dc)).sub
      (((ho.add L.cut_has).sub (cover 4)).mul fit)).pos ok.2
    change 0 < acceleration L.mid p
    simp [coord, acceleration, field, flux, control, div_eq_mul_inv] at step ⊢
    linarith

end Direction
end SAIF.Tube
