module

public import Budget.Credit
public import Budget.Ledger

/-! Chain equivalents in the two precursor pools. -/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Reserve Turnover Set

variable {B : ℝ → ℝ} {D T κ : ℝ} {y : ℝ → Y} {pre z : ℝ → X}
  (k : Budget.Run B D (pre 8000) T y) (h : Change κ pre z)
include k h

/-- Chain equivalents in LPA and PA. PL is excluded. -/
def waiting (x : X) := (warm x).L + 2 * (warm x).P

theorem Run.budget_waiting :
    2 * produced (pools y) T + waiting (pools y T) ≤
      50.00001 + waiting (pre 8000) + (D + B T - free B y T) := by
  have hs : 7 * waiting (pools y T) ≤ Z₇ (pools y T) :=
    stored (k.nonneg (right_mem_Icc.mpr k.plan.horizon))
  have hi : Z₇ (pre 8000) ≤ 7 * (50.00001 + waiting (pre 8000)) := by
    unfold waiting
    linarith only [initial_inventory h]
  linarith only [k.budget,hi,hs]

end Budget
