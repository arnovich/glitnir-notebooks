import PeriodicFlow.Integrate

/-! Heat envelopes for finitely many shells. The ordered pair (i,j)
contributes at the sum of the two heat rates. -/

noncomputable section
namespace PeriodicFlow

variable {N : ℕ}

def shellSize (d L : Fin N → ℝ) (s : ℝ) :=
  ∑ i, L i * Real.exp (-d i * s)

def shellForce (d : Fin N → ℝ) (B : Fin N → Fin N → ℝ) (s : ℝ) :=
  ∑ i, ∑ j, B i j * Real.exp (-(d i + d j) * s)

def shellCost (d L : Fin N → ℝ) :=
  ∑ i, ∑ j, L i * L j / (2 * (d i + d j))

def shellSeed (d : Fin N → ℝ) (B : Fin N → Fin N → ℝ) (x : ℝ) :=
  x + ∑ i, ∑ j, B i j / (d i + d j)

end PeriodicFlow
