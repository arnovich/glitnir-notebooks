import SilentMove.Exact

open Real Set SilentMove CircleGate

/-- The extra 1% uses a = 19π/120, A = π/2 and n = 3. -/
example : (residuals 3 π (101/100 * (5*π/3))) =
    Icc ((2*ratio 3 (π/2) (19*π/120))^2) 4 := by
  have h : Gap 3 (π/2) (19*π/120) := by
    constructor <;> norm_num <;> linarith [pi_pos]
  simpa [show (2:ℝ)^2=4 by norm_num,duration,turn,show 2*π-2*(π/2)=π by ring,
    show 2*π-2*(19*π/120)=101/100*(5*π/3) by ring] using range_gap h

#print axioms SilentMove.range_gap
#print axioms SilentMove.range_late

example : 1.464 < (2:ℝ)*sin (π/15)/sin (11*π/120) ∧
    (2:ℝ)*sin (π/15)/sin (11*π/120) < 1.465 := by
  exact one_percent_bracket
