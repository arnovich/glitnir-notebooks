import SAIF.Assemble
import SAIF.Capacity
import SAIF.Profiles

/-! # An enclosure at the start of the waiting period

Use the unloaded equations and coordinates with a width profile
refined at time 1.5. The last transfer goes into a rounded box
whose centre has no dependence on earlier knots. The inequalities include
that rounding explicitly. Radii below use units of 10⁻⁹.
-/

namespace SAIF.Tube.Sharp
open Set

private def nano (n : ℕ) : Ball := ⟨Nat.mul n 1000000000, 0, 0⟩

private def widths (d v u w : ℕ) : Row Ball :=
  ![nano d, nano v, nano u, nano w, ⟨10000000, 0, 0⟩]

private def nextBox (q : Box) (m k : ℕ) (r : Row Ball) : Box :=
  ⟨advance (load false) (milli m) k q.center, r⟩

private def first : Box := ⟨cold.center, widths 10 10 10 10⟩
private def half : Box := nextBox first 500 60 (widths 569 1327 3315 539)
private def one : Box := nextBox half 500 50 (widths 2559 5064 10706 971)
private def halfway : Box := nextBox one 500 40 (widths 6758 11028 18340 393)
private def two : Box := nextBox halfway 500 40 (widths 14513 21993 15648 385)
private def three : Box := nextBox two 1000 50 (widths 39115 21287 12724 379)
private def four : Box := nextBox three 1000 50 (widths 63715 20580 9798 372)
private def seven : Box := nextBox four 3000 108 (widths 40175 10426 4399 73)

/-- A terminal box in the unloaded frame at exactly time 14. -/
def entry : Box :=
  ⟨![nano 1927245750, nano 1927971005, nano 2456390205, nano 94341329, nano 0],
    ![nano 15000, nano 3000, nano 1100, nano 15, ⟨100000000, 0, 0⟩]⟩

private def lastWidth := widths 14213 2804 1039 10

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem to_half : Route false first half (1/2) (-1) 3 .either := by
  apply route (m := 25) (n := 20) (k := 3) (target := trimmed false half)
    (low := -milli 1000) (high := milli 3000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_minus, mid_milli]) (by norm_num [mid_milli])
  decide +kernel

private theorem to_one : Route false half one (1/2) (-1) 3 .either := by
  apply route (m := 50) (n := 10) (k := 5) (target := trimmed false one)
    (low := -milli 1000) (high := milli 3000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_minus, mid_milli]) (by norm_num [mid_milli])
  decide +kernel

private theorem to_halfway : Route false one halfway (1/2) (-1) 3 .either := by
  apply route (m := 100) (n := 5) (k := 8) (target := trimmed false halfway)
    (low := -milli 1000) (high := milli 3000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_minus, mid_milli]) (by norm_num [mid_milli])
  decide +kernel

private theorem to_two : Route false halfway two (1/2) (-1) 3 .either := by
  apply route (m := 100) (n := 5) (k := 8) (target := trimmed false two)
    (low := -milli 1000) (high := milli 3000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_minus, mid_milli]) (by norm_num [mid_milli])
  decide +kernel

private theorem to_three : Route false two three 1 (-1) 3 .either := by
  apply route (m := 100) (n := 10) (k := 5) (target := trimmed false three)
    (low := -milli 1000) (high := milli 3000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_minus, mid_milli]) (by norm_num [mid_milli])
  decide +kernel

private theorem to_four : Route false three four 1 (9/5) 2 .either := by
  apply route (m := 100) (n := 10) (k := 5) (target := trimmed false four)
    (low := milli 1800) (high := milli 2000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli])
  decide +kernel

private theorem to_seven : Route false four seven 3 (9/5) 2 .either := by
  apply route (m := 250) (n := 12) (k := 9) (target := trimmed false seven)
    (low := milli 1800) (high := milli 2000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli])
  decide +kernel

private theorem to_entry : Route false seven entry 7 (9/5) 2 .either := by
  apply route (m := 350) (n := 20) (k := 12) (target := lastWidth)
    (low := milli 1800) (high := milli 2000)
    (by decide) (by decide) (by norm_num [mid_milli])
    (by norm_num [mid_milli]) (by norm_num [mid_milli])
  decide +kernel

private theorem first_zero : first.holds false (coord 0) := by
  have check : every (fun i => (first.radius i).pos) = true := by decide +kernel
  intro i
  have zero : coord 0 - mids first.center = 0 := by
    funext j
    fin_cases j <;> norm_num [coord, mids, first, cold, mid_milli]
  rw [zero]
  simp only [mix, dot, Pi.zero_apply, mul_zero, add_zero, abs_zero]
  exact ((has_mid _).pos (every_eq.mp check i)).le

/-- All switch times in the admissible interval use this same initial path. -/
theorem from_start {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14 : ℝ) 87)
    (hX : LoadBounds τ L X) : (∀ t ∈ Icc (3:ℝ) 14, X t 1 ∈ Ioo (9/5:ℝ) 2) ∧
      entry.holds false (coord (X 14)) := by
  have d := hτ.1
  have start : first.holds false (coord (X 0)) := by rw [hX.run.start]; exact first_zero
  have hs := hX.run.left
  have a := (to_half.times (r := 1/2) hs le_rfl (by linarith) (by norm_num) start).2
  have b := (to_one.times (r := 1) hs (by norm_num) (by linarith) (by norm_num) a).2
  have c := (to_halfway.times (r := 3/2) hs (by norm_num) (by linarith) (by norm_num) b).2
  have e := (to_two.times (r := 2) hs (by norm_num) (by linarith) (by norm_num) c).2
  have f := (to_three.times (r := 3) hs (by norm_num) (by linarith) (by norm_num) e).2
  have short : Route false three seven 4 (9/5) 2 .either :=
    to_four.append to_seven (by norm_num) (by norm_num) (by norm_num)
  have last : Route false three entry 11 (9/5) 2 .either :=
    short.append to_entry (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨mid,exit⟩ := last.times (r := 14) hs (by norm_num) d (by norm_num) f
  exact ⟨fun t ht => (mid t ht).1,exit⟩

theorem at_fourteen {τ L : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (14:ℝ) 87)
    (hX : LoadBounds τ L X) : entry.holds false (coord (X 14)) := (from_start hτ hX).2

end SAIF.Tube.Sharp
