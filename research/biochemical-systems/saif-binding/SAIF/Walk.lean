import SAIF.Join
import SAIF.Segment

/-! # Chaining moving segments

A block uses the same duration, number of substeps and output bounds for each
segment. Only its first centre, first and last radii, and the receiving box
are specified. Each internal centre is chosen by the recurrence. Every arc
and the transfer into the next box must pass separately.
-/

namespace SAIF.Tube
open Set

structure Box where
  center : Row Ball
  radius : Row Ball

def Box.holds (q : Box) (f : Bool) (v : State) : Prop := inside f q.center q.radius v

structure Block where
  loaded : Bool
  L : Ball
  h : Ball
  substeps : ℕ
  low : Ball
  high : Ball
  target : Row Ball
  next : Box
  mode : Direction

/-- Move a fraction of the remaining distance in each radius. The final
step uses the requested endpoint directly. -/
def towards (n : ℕ) (r s : Row Ball) : Row Ball :=
  if n = 1 then s else
  let c : Ball := ⟨Nat.div scale n,0,0⟩
  fun i => (r i + c * (s i - r i)).cut

def Block.step (B : Block) (n : ℕ) (q : Box) : Box :=
  ⟨advance B.L B.h B.substeps q.center, towards n q.radius B.target⟩

def Block.check (B : Block) : ℕ → Box → Bool
  | 0, q => joins B.loaded B.loaded q.center q.radius B.next.center B.next.radius
  | n + 1, q =>
    let z := B.step (n + 1) q
    let p := arcs B.L B.h true q.center z.center
    test B.loaded B.L B.h B.low B.high p q.radius z.radius &&
      B.mode.check B.L (extent B.loaded (fun i => (p i).curve) q.radius z.radius) &&
      B.check n z

/-- Every checked block covers all real times, and ends inside the next box. -/
theorem Block.sound {B : Block} {n : ℕ} {q : Box} {a b l : ℝ} {X : ℝ → State}
    (ok : B.check (n+1) q = true) (hs : solves B.L.mid a b X)
    (hl : a ≤ l) (hr : l + (n+1 : ℝ) * B.h.mid ≤ b) (hh : 0 < B.h.mid)
    (start : q.holds B.loaded (coord (X l))) :
    (∀ t ∈ Icc l (l + (n+1 : ℝ) * B.h.mid), X t 1 ∈ Ioo B.low.mid B.high.mid ∧
      B.mode.holds B.L.mid (X t)) ∧
    B.next.holds B.loaded (coord (X (l + (n+1 : ℝ) * B.h.mid))) := by
  induction n generalizing q l with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul] at hr ⊢
    rw [Block.check, Bool.and_eq_true, Bool.and_eq_true] at ok
    have result := segment ok.1.1 ok.1.2 hs hl hr hh start
    exact ⟨result.1, joins_sound ok.2 result.2⟩
  | succ n ih =>
    rw [Block.check, Bool.and_eq_true, Bool.and_eq_true] at ok
    have split : l + (((n+1 : ℕ) : ℝ)+1) * B.h.mid =
        l + B.h.mid + ((n : ℝ)+1) * B.h.mid := by push_cast; ring
    rw [split] at hr ⊢
    have hpos : 0 ≤ ((n : ℝ)+1) * B.h.mid := by positivity
    have first := segment ok.1.1 ok.1.2 hs hl (le_trans (le_add_of_nonneg_right hpos) hr) hh start
    have rest := ih ok.2 (hl.trans (le_add_of_nonneg_right hh.le)) hr first.2
    refine ⟨?_, rest.2⟩
    intro t ht
    rcases le_total t (l + B.h.mid) with left | right
    · exact first.1 _ ⟨ht.1, left⟩
    · exact rest.1 _ ⟨right, ht.2⟩

end SAIF.Tube
