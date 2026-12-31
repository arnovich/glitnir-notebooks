import PeriodicFlow.Integrate

/-! Heat decay envelopes and total budgets for the two reference shells.
The low shell has rate one and the high shell has rate four. -/

noncomputable section
namespace PeriodicFlow

def dualSize (L H s : ℝ) := L * Real.exp (-s) + H * Real.exp (-4 * s)
def dualForce (A B C s : ℝ) :=
  A * Real.exp (-2 * s) + B * Real.exp (-5 * s) + C * Real.exp (-8 * s)
def dualCost (L H : ℝ) := L ^ 2 / 4 + L * H / 5 + H ^ 2 / 16
def dualSeed (x A B C : ℝ) := x + A / 2 + B / 5 + C / 8

end PeriodicFlow
