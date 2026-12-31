import FirstExitNotebook

open FirstExit.Notebook GimleLean.Probability
open GimleLean.Probability.Stepped ProbabilityTheory
open scoped NNReal

/-- At the comparison endpoint both the error and the prefix estimates apply. -/
example : LocalComparison (gaussianReal 0 (1 / 147)) (splitStep (fun x => x ^ 3) (1 / 147))
    (driftEuler (fun x => x ^ 3) (1 / 147)) 4 3 32896 ((1 / 147 : ℝ≥0) : ℝ) :=
  local_moment (by norm_num)

example (n : ℕ) :
    pathMeasure (gaussianReal 0 (1 / 49)) {d | ∃ k ≤ n,
      4 ≤ |run (driftEuler (fun x => x ^ 3) (1 / 49)) 1 d k|} ≤ ENNReal.ofReal (1 / 16) := by
  simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using
    prefix_safety (h := 1 / 49) (r := 4) (by norm_num) (by norm_num) le_rfl n

/-- Starting on the boundary freezes both coordinates immediately. -/
example (f g : ℝ → ℝ → ℝ) (d : ℝ) : stoppedPair 4 f g (1, -4) d = (1, -4) := by
  unfold stoppedPair
  apply stopped_of_le
  norm_num

/-- The exact value improves on the bound from the square at level four. -/
example : cubicScale 1 / cubicScale 4 < 1 / (4 : ℝ) ^ 2 :=
  chance_of_four.2.trans (by norm_num)
