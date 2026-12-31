import LipidTiming.Basis

/-! # A strict ratio test for designs

On corrected unnormalized amounts require positive increments whose
ratios stay strictly below D in both directions. The missing coordinate
on the incoming compositions will satisfy the same inequalities after
normalization. -/

namespace LipidTiming
noncomputable section

variable {ι : Type*}

def Between (D x y : ℝ) : Prop := 0 < x ∧ 0 < y ∧ x < D*y ∧ y < D*x

def Increases (D : ℝ) (x y : Row ι) : Prop :=
  ∀ i, Between D (y.pe i - x.pe i) (y.pg i - x.pg i)

variable [Fintype ι]

def Matched (D : ℝ) (z : Row ι) : Prop :=
  (∀ i, Between D (z.pe i) (z.pg i)) ∧
  Between D (1 - ∑ i, z.pe i) (1 - ∑ i, z.pg i)

end
end LipidTiming
