import Checks
import OneBitNotebook

/-! # Boundary and nonvacuity tests -/

namespace OneBit.Checks
open MissingBit Set

/-- Production changes at the stated instants. -/
example : pulse 2.47 2.47 = 14.4 ∧ rest 2.47 3.76 4 3.76 = 0 ∧
    rest 2.47 3.76 4 4 = 9 := by norm_num [pulse, rest]

example (m δ : ℝ) : readLow (m - δ) m (-δ) = false := by
  simp [readLow, sub_eq_add_neg]

example : readLow 1.037 0.896 0.14 = true ∧ readLow 1.037 1.177 (-0.14) = false := by
  norm_num [readLow]

/-- At the latest step and weakest amplitude, allow the full positive error. -/
example : ∃ x, Run (MissingBit.Checks.examplePlant (1 / 20) (by norm_num))
      (load 0.9405 2 true) (fixed (pulse 2.47)) MissingBit.Checks.startState x ∧
    readLow 1.037 (x 3.76 3) 0.14 = true ∧ x 4 3 ∈ Icc (4 / 5) (6 / 5) ∧
    x 25 3 ∈ Icc (4 / 5) (6 / 5) := by
  have h := Notebook.late_reading (MissingBit.Checks.examplePlant (1 / 20) (by norm_num))
    MissingBit.Checks.initial (α := 0.9405) (τ := 2) (by norm_num) (by norm_num)
  obtain ⟨_, x, hrun, rfl, band, _⟩ := h true 0.14 (by norm_num)
  exact ⟨x, hrun.2, hrun.1, band 4 (by norm_num), band 25 (by norm_num)⟩

/-- On the other branch use the full negative error, with linear removal. -/
example : ∃ x, Run (MissingBit.Checks.examplePlant 0 (by norm_num))
      (load 1.01 1 false) (fixed (rest 0 3.42 4)) MissingBit.Checks.startState x ∧
    readLow 1.337 (x 3.42 3) (-0.285) = false ∧ Band x 4 25 := by
  have h := Notebook.larger_error (MissingBit.Checks.examplePlant 0 (by norm_num))
    MissingBit.Checks.initial (α := 1.01) (τ := 1) (by norm_num) (by norm_num)
  obtain ⟨_, x, hrun, rfl, band, _⟩ := h false (-0.285) (by norm_num)
  exact ⟨x, hrun.2, hrun.1, band⟩

/-- An arbitrary interior time of the window, with the earlier deadline. -/
example (p : Plant) : Success p MissingBit.Checks.startState 1 1.5 1.47 2.723 3 1.072 0.115 :=
  latest_three.guarantee (by norm_num) p MissingBit.Checks.initial (by norm_num) (by norm_num)

/-- All four endpoint choices of the two latest sampling windows. -/
example : OneBitLimits.Uniform 3.756 0.14 4 ∧ OneBitLimits.Uniform 3.76 0.14 4 ∧
    OneBitLimits.Uniform 2.722 0.115 3 ∧ OneBitLimits.Uniform 2.724 0.115 3 :=
  ⟨latest_four.uniform (by norm_num), latest_four.uniform (by norm_num),
   latest_three.uniform (by norm_num), latest_three.uniform (by norm_num)⟩

/-- At the same nominal threshold both extremes of the reserved error are allowed. -/
example (p : Plant) : ∃ c : ℝ,
    Success p MissingBit.Checks.startState 0.9405 2 0 3.43 4 (c - 0.00025) 0.336 ∧
    Success p MissingBit.Checks.startState 1.01 1 0 3.43 4 (c + 0.00025) 0.336 := by
  obtain ⟨c, h⟩ := margin_four p MissingBit.Checks.initial
  refine ⟨c, h _ ?_ _ (by norm_num) _ (by norm_num), h _ ?_ _ (by norm_num) _ (by norm_num)⟩
  all_goals rw [abs_le]; constructor <;> linarith

/-- Choosing the upper endpoint of the strict-comparison threshold interval works. -/
example {p : Plant} {x₀ : State} {α τ T δ : ℝ} (P : OneBitLimits.Trial p x₀ α τ T)
    (hd : 0 ≤ δ) (track : P.Assigned 4 25) (gap : 2 * δ < P.gap) :
    P.Robust δ (fun m => decide (m < P.reading false - δ)) 4 25 := by
  unfold OneBitLimits.Trial.gap at gap
  exact (strict_cutoff_iff P le_rfl hd).mpr ⟨track, by linarith, le_rfl⟩

end OneBit.Checks
