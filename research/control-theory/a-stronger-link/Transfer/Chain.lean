import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Resonant transfer through a lossy pair

We use the real amplitudes of Eq. 13 in Yuan, Koch, Salamon and Tannor,
Physical Review A **85**, 033417 (2012). The normalization treats g as an
amplitude decay rate and uses the coupling coefficients of the equation
directly. A population is a squared amplitude. -/

namespace Chain
open Set
noncomputable section

/-- Input, first intermediate, second intermediate, output. -/
structure Amplitudes where
  x : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  y : ℝ → ℝ

/-- The measured initial preparation. -/
def Prepared (z : Amplitudes) (l : ℝ) : Prop :=
  z.x l = 1 ∧ z.a l = 0 ∧ z.b l = 0 ∧ z.y l = 0

/-- Continuous-time equations. p is the pump and s is the Stokes drive.
The derivatives at the two ends are taken within the interval. -/
structure Motion (g K : ℝ) (p s : ℝ → ℝ) (l r : ℝ) (z : Amplitudes) : Prop where
  input : ∀ t ∈ Icc l r, HasDerivWithinAt z.x (-(p t * z.a t)) (Icc l r) t
  first : ∀ t ∈ Icc l r, HasDerivWithinAt z.a
    (p t * z.x t - g * z.a t - K * z.b t) (Icc l r) t
  second : ∀ t ∈ Icc l r, HasDerivWithinAt z.b
    (K * z.a t - g * z.b t - s t * z.y t) (Icc l r) t
  output : ∀ t ∈ Icc l r, HasDerivWithinAt z.y (s t * z.b t) (Icc l r) t

/-- Coupling squared integrated over the actual pulse window. -/
def fluence (p : ℝ → ℝ) (l r : ℝ) : ℝ := ∫ t in l..r, (p t)^2

/-- Which one of the two outer controls has a budget? -/
inductive Side
  | pump
  | stokes

def Side.drive (side : Side) (p s : ℝ → ℝ) : ℝ → ℝ :=
  match side with
  | .pump => p
  | .stokes => s

/-- Terminal populations over all finite windows with just the indicated cap.
The other drive is free to be any continuous function. -/
def outputs (g K F : ℝ) (side : Side) : Set ℝ :=
  {u | ∃ (l r : ℝ) (p s : ℝ → ℝ) (z : Amplitudes),
    l ≤ r ∧ Continuous p ∧ Continuous s ∧ Prepared z l ∧ Motion g K p s l r z ∧
    fluence (side.drive p s) l r ≤ F ∧ (z.y r)^2 = u}

/-- The proposed supremum in the range F² ≤ 4(g²+K²). -/
def limit (g K F : ℝ) : ℝ :=
  (2*K^2*F) / ((F+2*g)*(2*K^2 + g*(F+2*g)))

end
end Chain
