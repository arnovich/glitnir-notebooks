import SilentMove.Sharp
open SilentMove Real

example (T : ℝ) :
    (∃ u, Command T u ∧ Quiet 3 u ∧ distance u = π) ↔ 5*π/3 ≤ T := by
  rw [minimum_time (by decide) pi_pos (by unfold turn; linarith [pi_pos])]
  norm_num [turn]
  constructor <;> intro h <;> linarith

example (n : ℕ) (hn : 0 < n) :
    (∃ u, Command turn u ∧ Quiet n u ∧ distance u = turn) :=
  (minimum_time hn two_pi_pos le_rfl _).mpr (by simp)

#print axioms SilentMove.minimum_time
#print axioms SilentMove.rigidity
#print axioms SilentMove.deficit
