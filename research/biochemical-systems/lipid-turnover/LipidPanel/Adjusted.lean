import LipidPanel.Flexible

/-! # A feature-specific error allowance

Represent each possible underlying signal by a row close to the given
row. The model then fits those signals exactly up to class scales and
fixed feature responses. -/

namespace LipidPanel
noncomputable section

/-- Position one (zero based) is the workbook label 14:0/17:1.
Only this feature has the second tolerance, in both classes. -/
def allowance (ε δ : ℝ) (i : Fin 10) : ℝ := if i = 1 then δ else ε

def Adjusted (ε δ : ℝ) (m u : Row (Fin 10)) : Prop :=
  ∀ i, ((1 - allowance ε δ i) * m.pe i ≤ u.pe i ∧
        u.pe i ≤ (1 + allowance ε δ i) * m.pe i) ∧
       ((1 - allowance ε δ i) * m.pg i ≤ u.pg i ∧
        u.pg i ≤ (1 + allowance ε δ i) * m.pg i)

/-- Allow errors before the row normalization and fit with k=1. -/
def Mixed (n : ℕ) (ε δ : ℝ) (a b : Fin 10 → ℝ) (m : ℕ → Row (Fin 10)) : Prop :=
  ∃ u, (∀ t, t ≤ n → Adjusted ε δ (m t) (u t)) ∧ Fits n 1 a b u

def MixedFlex (n : ℕ) (ε δ : ℝ) (a b : Fin 10 → ℝ) (m : ℕ → Row (Fin 10)) : Prop :=
  ∃ u, (∀ t, t ≤ n → Adjusted ε δ (m t) (u t)) ∧ FlexFits n 1 a b u

end
end LipidPanel
