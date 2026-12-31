import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-! # A measured panel with an unmeasured remainder

Rows are indexed from 0 to n. Each class can have its own positive
scale on each row. Feature responses stay fixed across all rows.
-/

namespace LipidTiming
noncomputable section

/-- Two classes on matched channels. -/
structure Row (ι : Type*) where
  pe : ι → ℝ
  pg : ι → ℝ

variable {ι : Type*}

def Positive (x : Row ι) : Prop := ∀ i, 0 < x.pe i ∧ 0 < x.pg i

/-- The factor on an interval after absorbing its lower endpoint into
a common scale. -/
def factor (ε : ℝ) : ℝ := (1 + ε) / (1 - ε)

/-- Independent positive multipliers v and w for the two observed rows.
The same measurement-error factor k bounds every channel. -/
def Seen (k : ℝ) (a b : ι → ℝ) (m x : Row ι) : Prop :=
  ∃ v w : ℝ, 0 < v ∧ 0 < w ∧ ∀ i,
    (v * m.pe i ≤ a i * x.pe i ∧ a i * x.pe i ≤ k * (v * m.pe i)) ∧
    (w * m.pg i ≤ b i * x.pg i ∧ b i * x.pg i ≤ k * (w * m.pg i))

variable [Fintype ι]

/-- The unobserved background is the remainder to one in each class. -/
def Composition (x : Row ι) : Prop :=
  Positive x ∧ (∑ i, x.pe i) ≤ 1 ∧ (∑ i, x.pg i) ≤ 1

end
end LipidTiming
