import LipidTiming.Model

/-! # One replacement interval

The missing coordinate is one minus the sum of the displayed
coordinates. A positive remainder allows extra unobserved species.
Retention is the old composition's weight in the final pool.
-/

namespace LipidTiming
noncomputable section

variable {ι : Type*} [Fintype ι]

def Pool (x : ι → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1

def Inside (x : ι → ℝ) : Prop := (∀ i, 0 < x i) ∧ (∑ i, x i) < 1

def Interior (x : Row ι) : Prop := Inside x.pe ∧ Inside x.pg

def Replaced (r : ℝ) (x y z : Row ι) : Prop :=
  ∀ i, y.pe i = r * x.pe i + (1-r) * z.pe i ∧
       y.pg i = r * x.pg i + (1-r) * z.pg i

/-- At each feature the two class increments above baseline lie
within a factor D. No gain, scale or background is specified. -/
def Comparable (D r : ℝ) (x y : Row ι) : Prop :=
  ∀ i, 0 ≤ y.pe i - r * x.pe i ∧ 0 ≤ y.pg i - r * x.pg i ∧
    y.pe i - r * x.pe i ≤ D * (y.pg i - r * x.pg i) ∧
    y.pg i - r * x.pg i ≤ D * (y.pe i - r * x.pe i)

/-- The finite-dimensional necessary test for a bound on timing. -/
def Bounded (n : ℕ) (k D : ℝ) (m : ℕ → Row ι) : Prop :=
  ∃ (a b : ι → ℝ) (X : ℕ → Row ι) (r : ℕ → ℝ),
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
    (∀ t ≤ n, Composition (X t) ∧ Seen k a b (m t) (X t)) ∧
    ∀ t < n, 0 < r t ∧ r t ≤ 1 ∧ Comparable D (r t) (X t) (X (t+1))

end
end LipidTiming
