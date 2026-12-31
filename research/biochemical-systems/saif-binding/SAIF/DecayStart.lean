import SAIF.Model

/-! # A cone for motion before the load

With no occupied sites the reversed rates of the precursor, free output,
controller difference and second pool are x − u, y − x, y + 0.03 d − 2
and 8 z₁ z₂ + 0.03 z₂ − y. Keep the third rate and take three linear
combinations of the others. This separates the motion of the controller
difference from the deviations in the remaining rates.
-/

namespace SAIF
open Set
noncomputable section

def decayD (p : State) : ℝ := p 1 + 0.03 * (p 2 - p 3) - 2

def decayV (p : State) : ℝ := p 1 - p 0 - 0.43 * decayD p

def decayW (p : State) : ℝ :=
  8 * p 2 * p 3 + 0.03 * p 3 - p 1 - 0.048 * (p 1 - p 0) + 0.036 * decayD p

def decayU (p : State) : ℝ :=
  p 0 - control p - 0.232 * decayD p + 0.2 * decayV p - 0.4 * decayW p

/-- A positive principal rate, an elliptical section and two flat faces. -/
def DecayCone (p : State) : Prop :=
  0 < decayD p ∧ (decayV p)^2 + 9 * (decayU p)^2 ≤ (0.08 * decayD p)^2 ∧
    |decayW p| ≤ 0.002 * decayD p

/-- Compare an earlier state to a later state by the drop in the controller
difference. The second pool changes in the opposite direction. -/
def WaitingOrder (p q : State) : Prop :=
  let d := p 2 - p 3 - (q 2 - q 3)
  0 < d ∧ (p 1 - q 1) / d ∈ Icc (0.35 : ℝ) 0.51 ∧
    (p 0 - q 0) / d ∈ Icc (0.185 : ℝ) 0.28 ∧
    (p 3 - q 3) / d ∈ Icc (-0.025 : ℝ) (-0.005)

end
end SAIF
