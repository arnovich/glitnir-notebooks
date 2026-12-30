import PeriodicFlow.CrowdBudget
open PeriodicFlow

example (W Y P H : ℝ) (hy : 0 ≤ Y) (hp : 0 ≤ P) (hh : 0 ≤ H)
    (rate : W^2 ≤ 4 * P * Y * H) : 2*W ≤ P + 4*Y*H :=
  crowd_pay_rule W Y P H hy hp hh rate

example (F W Y P H : ℝ) (hy : 0 ≤ Y) (hp : 0 ≤ P) (hh : 0 ≤ H)
    (rate : W^2 ≤ 4 * P * Y * H) (miss : F ≤ W + P/4) :
    2*(F-P)+P/2 ≤ 4*Y*H :=
  crowd_reserve_rule F W Y P H hy hp hh rate miss

-- No positive lower bound on P is needed.
example (W Y H : ℝ) (hy : 0 ≤ Y) (hh : 0 ≤ H) (rate : W^2 ≤ 0) : 2*W ≤ 4*Y*H := by
  simpa using crowd_pay_rule W Y 0 H hy le_rfl hh (by simpa using rate)

-- Both bounds can be attained, with a quarter of P outside the selection.
example : 2*((5:ℝ)-4)+4/2 ≤ 4*1*1 :=
  crowd_reserve_rule 5 4 1 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

-- A signed W is also allowed.
example : 2*(-4:ℝ) ≤ 4+4*1*1 :=
  crowd_pay_rule (-4) 1 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms crowd_pay_rule
#print axioms crowd_reserve_rule
