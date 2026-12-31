import SAIF.Walk

/-! # Giving a block its duration and its pointwise conclusion

All clocks below start at the actual entry time, which is an arbitrary real.
Integer step lengths denote thousandths of a model time unit. The equations do not prescribe a conversion to physical time.
-/

namespace SAIF.Tube
open Set

def milli (n : ℕ) : Ball := ⟨Nat.mul n 1000000000000000, 0, 0⟩
def load (f : Bool) : Ball := if f then milli 2000 else milli 0

theorem mid_milli (n : ℕ) : (milli n).mid = (n : ℝ) / 1000 := by
  change (((n * 1000000000000000 : ℕ) : ℝ) - (0 : ℕ)) / scale = _
  norm_num [scale]
  ring

theorem mid_load (f : Bool) : (load f).mid = if f then 2 else 0 := by
  cases f <;> norm_num [load, mid_milli]

theorem mid_minus (a : Ball) : (-a).mid = -a.mid := by
  change ((a.n : ℝ) - a.p) / scale = -(((a.p : ℝ) - a.n) / scale)
  ring

/-- A route transports one box into another while bounding the free output
at every instant, independently of the entry time. -/
def Route (f : Bool) (x y : Box) (d low high : ℝ) (mode : Direction) : Prop :=
  ∀ {a b l : ℝ} {X : ℝ → State}, solves (if f then 2 else 0) a b X →
    a ≤ l → l + d ≤ b → x.holds f (coord (X l)) →
    (∀ t ∈ Icc l (l + d), X t 1 ∈ Ioo low high ∧
      mode.holds (if f then 2 else 0) (X t)) ∧ y.holds f (coord (X (l+d)))

theorem route {mode : Direction} {f : Bool} {x y : Box} {target : Row Ball} {m n k : ℕ}
    {low high : Ball} {d lo hi : ℝ} (pos : 0 < m) (count : 0 < n)
    (time : (n : ℝ) * (milli m).mid = d) (lower : low.mid = lo) (upper : high.mid = hi)
    (ok : (Block.mk f (load f) (milli m) k low high target y mode).check n x = true) :
    Route f x y d lo hi mode := by
  let B := Block.mk f (load f) (milli m) k low high target y mode
  subst d lo hi
  intro a b l X hs hl hr start
  have hh : 0 < (milli m).mid := by rw [mid_milli]; positivity
  rw [← mid_load] at hs ⊢
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ] at hr ⊢
    exact Block.sound (B := B) (n := n) ok hs hl hr hh start

/-- A fixed box can be used up to any time in the remaining horizon. -/
theorem hold {f : Bool} {q : Box} {low high : Ball}
    {a b l : ℝ} {X : ℝ → State}
    (ok : test f (load f) (milli 100000) low high
      (arcs (load f) (milli 100000) false q.center q.center) q.radius q.radius = true)
    (hs : solves (if f then 2 else 0) a b X) (hl : a ≤ l) (hr : b ≤ l + 100)
    (start : q.holds f (coord (X l))) :
    ∀ t ∈ Icc l b, X t 1 ∈ Ioo low.mid high.mid ∧ q.holds f (coord (X t)) := by
  rw [← mid_load] at hs
  exact stationary ok hs hl (by norm_num [mid_milli]; exact hr)
    (by norm_num [mid_milli]) start

end SAIF.Tube
