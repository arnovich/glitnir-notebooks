import SilentMoveNotebook
import TestCurve
import TestDynamics
import TestSharp
open SilentMove Real

#check well_posed
#check distance_limit
#check attainment
#check minimum_time
#print axioms minimum_time

example (T : ℝ) :
    (∃ u, Command T u ∧ Quiet 8 u ∧ distance u = π) ↔ 15*π/8 ≤ T := by
  rw [minimum_time (by decide) pi_pos (by unfold turn; linarith [pi_pos])]
  norm_num [turn]
  constructor <;> intro h <;> linarith

example {u : ℝ → ℝ} (hu : Command (5*π/3) u) (hq : Quiet 3 u)
    (hd : distance u = π) : residual u 3 = 4 := by
  have ht : Command (turn - (turn-π)/(↑(3:ℕ):ℝ)) u := by
    rw [show turn - (turn-π)/(↑(3:ℕ):ℝ) = 5*π/3 by norm_num [turn]; ring]
    exact hu
  have he := next_mode (by decide) pi_pos (by unfold turn; linarith [pi_pos]) ht hq hd
  norm_num [he]

example (n : ℕ) (hn : 0 < n) :
    Command (turn - (turn-0)/n) (comb n ((turn-0)/2)) ∧
    Quiet n (comb n ((turn-0)/2)) ∧ distance (comb n ((turn-0)/2)) = 0 :=
  attainment hn le_rfl two_pi_pos.le
