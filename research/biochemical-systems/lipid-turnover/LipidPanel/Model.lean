import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-! # A measured panel with an unmeasured remainder

Rows are indexed from 0 to n. Each class can have its own positive
scale on each row. Feature responses stay fixed across all rows.
-/

namespace LipidPanel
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

/-- The corrected amounts grow by the same nonnegative additions in
each class, or there is a complete reset to one common composition. -/
def AddOrReset (x y : Row ι) : Prop :=
  (∀ i, x.pe i ≤ y.pe i ∧ y.pe i - x.pe i = y.pg i - x.pg i) ∨
    (∀ i, y.pe i = y.pg i)

/-- A reduced representation with one positive PG-to-PE correction per
feature, two scales per row and no requirement of exhaustive coverage. -/
def Reduced (n : ℕ) (k : ℝ) (α : ι → ℝ) (m : ℕ → Row ι) : Prop :=
  1 ≤ k ∧ (∀ i, 0 < α i) ∧ ∃ x : ℕ → Row ι,
    (∀ t, t ≤ n → Positive (x t) ∧
      ∃ v w : ℝ, 0 < v ∧ 0 < w ∧ ∀ i,
        (v * (m t).pe i ≤ (x t).pe i ∧ (x t).pe i ≤ k * (v * (m t).pe i)) ∧
        (α i * (w * (m t).pg i) ≤ (x t).pg i ∧
          (x t).pg i ≤ k * (α i * (w * (m t).pg i)))) ∧
    ∀ t, t < n → AddOrReset (x t) (x (t+1))

variable [Fintype ι]

/-- The unobserved background is the remainder to one in each class. -/
def Composition (x : Row ι) : Prop :=
  Positive x ∧ (∑ i, x.pe i) ≤ 1 ∧ (∑ i, x.pg i) ≤ 1

/-- Common retained fraction and common incoming shares. The incoming
unobserved share is 1 minus s and the sum of the measured additions. -/
def Step (x y : Row ι) : Prop :=
  ∃ (s : ℝ) (z : ι → ℝ), 0 ≤ s ∧ (∀ i, 0 ≤ z i) ∧ s + (∑ i, z i) ≤ 1 ∧
    ∀ i, y.pe i = s * x.pe i + z i ∧ y.pg i = s * x.pg i + z i

/-- A common replacement history for the given fixed feature gains. -/
def Fits (n : ℕ) (k : ℝ) (a b : ι → ℝ) (m : ℕ → Row ι) : Prop :=
  1 ≤ k ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ ∃ x : ℕ → Row ι,
    (∀ t, t ≤ n → Composition (x t) ∧ Seen k a b (m t) (x t)) ∧
    ∀ t, t < n → Step (x t) (x (t+1))

end
end LipidPanel
