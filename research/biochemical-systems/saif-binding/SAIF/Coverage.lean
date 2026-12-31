import SAIF.Routes
import SAIF.Rates

/-! # What each time interval must guarantee

Times and concentrations in the lists of bounds use thousandths.
The time windows are closed. To avoid a gap or an overlap ambiguity at shared
endpoints, each moving segment takes responsibility for its left endpoint
and the segment after it takes responsibility for its right endpoint.
-/

namespace SAIF.Tube.Strip
open Set

inductive Quantity
  | output
  | difference
  | sensor
  | total
  | rising
  | falling
  | turning
  | precursor
  deriving DecidableEq

def read {R : Type} [Neg R] (i : Quantity) (x : Snapshot R) : R :=
  match i with
  | .output => x.state 1
  | .difference => x.state 2
  | .sensor => x.state 3
  | .total => x.total
  | .rising => x.velocity
  | .falling => -x.velocity
  | .turning => x.curvature
  | .precursor => x.state 0

structure Window where
  start : ℕ
  stop : ℕ
  which : Quantity
  low : ℕ
  high : ℕ
  deriving DecidableEq

noncomputable def tick (n : ℕ) : ℝ := n / 1000

theorem tick_milli (n : ℕ) : (milli n).mid = tick n := mid_milli n

theorem tick_add (m n : ℕ) : tick (m+n) = tick m + tick n := by
  simp [tick, add_div]

theorem tick_mono {m n : ℕ} (h : m ≤ n) : tick m ≤ tick n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

def Meets (Q : List Window) (t : ℝ) (x : Snapshot ℝ) : Prop :=
  ∀ W ∈ Q, t ∈ Icc (tick W.start) (tick W.stop) →
    read W.which x ∈ Ioo (tick W.low) (tick W.high)

def covers (Q : List Window) (l r : ℕ) (v : Snapshot Ball) : Bool :=
  Q.all (fun W => Nat.ble r W.start || Nat.blt W.stop l ||
    ((read W.which v - milli W.low).pos && (milli W.high - read W.which v).pos))

theorem covers_ok {Q : List Window} {l r : ℕ} {v : Snapshot Ball} {x : Snapshot ℝ} {t : ℝ}
    (ok : covers Q l r v = true) (hv : Fits v x)
    (ht : t ∈ Ico (tick l) (tick r)) : Meets Q t x := by
  intro W hW hw
  have H := List.all_eq_true.mp ok W hW
  simp only [Bool.or_eq_true, Bool.and_eq_true] at H
  rcases H with (hs | hs) | ⟨hl, hr⟩
  · exact (ht.2.not_ge ((tick_mono (Nat.ble_eq.mp hs)).trans hw.1)).elim
  · have step := tick_mono (Nat.blt_eq.mp hs)
    rw [Nat.succ_eq_add_one, tick_add] at step
    linarith [ht.1, hw.2, show 0 < tick 1 by norm_num [tick]]
  · have observed : (read W.which v).Has (read W.which x) := by
      cases W.which
      · exact hv.1 1
      · exact hv.1 2
      · exact hv.1 3
      · exact hv.2.1
      · exact hv.2.2.1
      · exact hv.2.2.1.neg
      · exact hv.2.2.2
      · exact hv.1 0
    rw [← tick_milli, ← tick_milli]
    exact ⟨sub_pos.mp ((observed.sub (has_mid _)).pos hl),
      sub_pos.mp (((has_mid _).sub observed).pos hr)⟩

structure Pair where
  left : Row Ball
  right : Row Ball
  radius : Row Ball

noncomputable def Pair.center (p : Pair) (w : ℝ) : State :=
  chord w (mids p.left) (mids p.right)

def Pair.near (p : Pair) (f : Bool) (w : ℝ) (x : State) : Prop :=
  ∀ i, |mix (realFrame f) (x - p.center w) i| ≤ (p.radius i).mid

def Pair.same (x : Box) : Pair := ⟨x.center, x.center, x.radius⟩

theorem same_near {x : Box} {f : Bool} {v : State} (h : x.holds f v) (w : ℝ) :
    (Pair.same x).near f w v := by
  have he : (Pair.same x).center w = mids x.center := by
    funext j
    exact line_self w _
  unfold Pair.near
  rw [he]
  exact h

def transfer (f g : Bool) (p q : Pair) : Bool :=
  joins f g p.left p.radius q.left q.radius &&
  joins f g p.right p.radius q.right q.radius

theorem transfer_ok {f g : Bool} {p q : Pair} {w : ℝ} {x : State}
    (ok : transfer f g p q = true) (hw : w ∈ Icc (0:ℝ) 1) (hx : p.near f w x) :
    q.near g w x := by
  rw [transfer, Bool.and_eq_true] at ok
  let e := x - p.center w
  have aux (a : Row Ball) : inside f a p.radius (e + mids a) := by
    unfold inside
    rw [add_sub_cancel_right]
    exact hx
  intro i
  have hl := abs_le.mp (joins_sound ok.1 (aux p.left) i)
  have hr := abs_le.mp (joins_sound ok.2 (aux p.right) i)
  have he :
      mix (realFrame g) (x-q.center w) i =
        line w (mix (realFrame g) (e + mids p.left - mids q.left) i)
          (mix (realFrame g) (e + mids p.right - mids q.right) i) := by
    simp only [mix, dot_sub, e, Pair.center, dot_chord]
    simp only [dot, Pi.add_apply, Pi.sub_apply, chord, line]
    ring
  rw [he, line, abs_le]
  have hw' := sub_nonneg.mpr hw.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl.1 hw', mul_le_mul_of_nonneg_left hr.1 hw.1]
  · linarith [mul_le_mul_of_nonneg_left hl.2 hw', mul_le_mul_of_nonneg_left hr.2 hw.1]

end SAIF.Tube.Strip
