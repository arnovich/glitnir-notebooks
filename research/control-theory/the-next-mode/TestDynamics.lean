import SilentMove.Moments
open SilentMove Real
example (k : ℝ) : ∃ x y, Solution (fun _ => 0) k x y := by
  obtain ⟨x,y,h,_⟩ := well_posed (u := fun _ => 0) intervalIntegrable_const k
  exact ⟨x,y,h⟩
example (n : ℕ) : Quiet n (fun _ => 0) := by
  rw [quiet_iff intervalIntegrable_const]
  simp [C,S,cInt,sInt]
#print axioms SilentMove.well_posed
#print axioms SilentMove.quiet_iff
