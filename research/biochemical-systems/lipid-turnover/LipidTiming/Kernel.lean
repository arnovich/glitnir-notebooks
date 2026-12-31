import Mathlib.Analysis.Calculus.Deriv.Basic
import LipidTiming.Basis

/-! # Two normalized time profiles and their first moments

Time runs from zero to one within a gap. The functions F and G are
cumulative weights and P and Q are their first-moment primitives.
The density ratio is bounded in both directions by D. -/

namespace LipidTiming
noncomputable section

open Set

def reach (D : ℝ) (n : ℕ) : ℝ := (D * ((n : ℝ) + 1) + 1) / (D + (n : ℝ) + 1)

structure Kernel (D H : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  F : ℝ → ℝ
  G : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  first : ∀ t, HasDerivAt F (f t) t
  second : ∀ t, HasDerivAt G (g t) t
  momentPE : ∀ t, HasDerivAt P (t * f t) t
  momentPG : ∀ t, HasDerivAt Q (t * g t) t
  start : F 0 = 0 ∧ G 0 = 0 ∧ P 0 = 0 ∧ Q 0 = 0
  stop : F 1 = 1 ∧ G 1 = 1 ∧ P 1 = 1 / (H+1) ∧ Q 1 = H / (H+1)
  pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < f t ∧ 0 < g t
  compare : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ D * g t ∧ g t ≤ D * f t
  smooth : Continuous f ∧ Continuous g

end
end LipidTiming
