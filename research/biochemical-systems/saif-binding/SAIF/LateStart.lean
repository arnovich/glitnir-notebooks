import SAIF.Waiting

/-! # The unloaded state at the last possible switch

For the longer wait we halve four radii every five time units. The same
stationary reference works at every step. A separate constant-radius
test covers the time left after the last halving.
-/

namespace SAIF.Tube.Strip
open Set

private def trill (n : ℕ) : Ball := ⟨Nat.mul n 1000000,0,0⟩

private def nearZero : Row Ball :=
  ![trill 1926416267711, trill 1926416267711, trill 2452791076296,
    trill 94397427876, trill 0]

def lateBox (n : ℕ) : Box :=
  let r (a : ℕ) : Ball := ⟨Nat.div (Nat.mul a 1000000000000) (2^n),0,0⟩
  ⟨nearZero, ![r 5200, r 832, r 333, r 16, trill 2000]⟩

private def shrinks (i : ℕ) : Bool :=
  test false (load false) (milli 5000) (milli 1900) (milli 1950)
    (arcs (load false) (milli 5000) false nearZero nearZero)
    (lateBox i).radius (lateBox (i+1)).radius

private theorem tested (i : ℕ) (hi : i < 14) : shrinks i = true := by
  have H : (List.range 14).all shrinks = true := by decide +kernel
  exact List.all_eq_true.mp H i (List.mem_range.mpr hi)

private theorem attained {L : ℝ} {X : ℝ → State} (hX : LoadBounds 87 L X)
    (i : ℕ) (hi : i ≤ 14) :
    (lateBox i).holds false (coord (X (14 + i*5))) := by
  induction i with
  | zero =>
    have H : joins false false waiting.center waiting.radius
        (lateBox 0).center (lateBox 0).radius = true := by decide +kernel
    have hwait := entry_waits (by norm_num) hX
    norm_num
    exact joins_sound H hwait
  | succ i ih =>
    have lt : i < 14 := hi
    have time : (i:ℝ) + 1 ≤ 14 := by exact_mod_cast hi
    have hs : solves (load false).mid 0 87 X := by rw [mid_load]; exact hX.run.left
    have len : (milli 5000).mid = 5 := by norm_num [mid_milli]
    have route := segment (mode := .either) (f := false) (L := load false)
      (h := milli 5000) (low := milli 1900) (high := milli 1950) (moving := false)
      (x := nearZero) (y := nearZero) (r := (lateBox i).radius) (s := (lateBox (i+1)).radius)
      (l := 14+i*5) (tested i lt) rfl hs (by positivity) (by linarith) (by linarith)
      (ih lt.le)
    rw [Nat.cast_succ, show 14+((i:ℝ)+1)*5 = 14+i*5+(milli 5000).mid by linarith]
    exact route.2

theorem at_eighty_seven {L : ℝ} {X : ℝ → State} (hX : LoadBounds 87 L X) :
    (lateBox 14).holds false (coord (X 87)) := by
  have start := attained hX 14 le_rfl
  norm_num at start
  have H : test false (load false) (milli 100000) (milli 1900) (milli 1950)
      (arcs (load false) (milli 100000) false nearZero nearZero)
      (lateBox 14).radius (lateBox 14).radius = true := by decide +kernel
  exact (hold (q := lateBox 14) H hX.run.left (by norm_num : (0:ℝ) ≤ 84)
    (by norm_num) start 87 ⟨by norm_num,le_rfl⟩).2

end SAIF.Tube.Strip
