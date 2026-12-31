import LipidPanel.Dual

/-! # Comparing feature gains within one gap

A lower bound on the change of row scale gives an inequality between
two feature increments. Applying it in opposite orders in PE and PG
removes both row scales and bounds the relative feature gains.
-/

namespace LipidPanel.Dual

variable {ι : Type*}

/-- For a new scale at least G times the old one, the lower increment
at i dominates h times the upper increment at j. The last two tests
check the slope and the value at the boundary. -/
def Rate (k : ℝ) (x y : ι → ℝ) (i j : ι) (G h : ℝ) : Prop :=
  0 ≤ h ∧ k * x i < G * y i ∧ h * (k * y j) ≤ y i ∧
    h * (k * G * y j - x j) ≤ G * y i - k * x i

variable {k G H v w V W gA gB : ℝ} {i j : ι} {α : ι → ℝ}
variable {a b : Row ι} {x y : ι → ℝ}

private theorem Rate.extend (p : Rate k x y i j G gA) (hv : 0 ≤ v) (scale : G * v ≤ V) :
    gA * (k * (V * y j) - v * x j) ≤ V * y i - k * (v * x i) := by
  linarith only [mul_le_mul_of_nonneg_left p.2.2.2 hv,
    mul_le_mul_of_nonneg_left p.2.2.1 (sub_nonneg.mpr scale)]

/-- A zero initial scale can arise from a reset. The final signal alone
then supplies the strict lower bound. -/
private theorem Rate.positive (p : Rate k x y i j G gA) (hi : 0 < y i)
    (hv : 0 ≤ v) (hV : 0 < V) (scale : G * v ≤ V) :
    0 < V * y i - k * (v * x i) := by
  rcases hv.eq_or_lt with zero | pos
  · simpa only [← zero, zero_mul, mul_zero, sub_zero] using mul_pos hV hi
  · linarith only [mul_lt_mul_of_pos_right p.2.1 pos, mul_le_mul_of_nonneg_right scale hi.le]

/-- Opposite comparisons on the same gap constrain the feature gains
without knowing either class scale. -/
theorem Gap.rate (g : Gap k α a b v w V W) (ha : ∀ i, 0 < α i)
    (hi : 0 < b.pe i) (hv : 0 ≤ v) (hw : 0 ≤ w) (hV : 0 < V)
    (x : G * v ≤ V) (y : H * w ≤ W)
    (p : Rate k a.pe b.pe i j G gA) (q : Rate k a.pg b.pg j i H gB) :
    gA * gB * α j ≤ α i := by
  have pos := pos_of_mul_pos_right ((p.positive hi hv hV x).trans_le (g.lower i)) (ha i).le
  apply (mul_le_mul_iff_left₀ pos).mp
  calc
    gA * gB * α j * (k * (W * b.pg i) - w * a.pg i) =
        gA * (α j * (gB * (k * (W * b.pg i) - w * a.pg i))) := by ring
    _ ≤ gA * (α j * (W * b.pg j - k * (w * a.pg j))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (q.extend hw y) (ha j).le) p.1
    _ ≤ gA * (k * (V * b.pe j) - v * a.pe j) :=
      mul_le_mul_of_nonneg_left (g.upper j) p.1
    _ ≤ α i * (k * (W * b.pg i) - w * a.pg i) := (p.extend hv x).trans (g.lower i)

end LipidPanel.Dual
