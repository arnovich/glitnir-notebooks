module

public import Budget.Capacity

/-!
# Replenishment after loss of malonyl-ACP production

All post-event clocks start at the donor step at 8000 seconds. The
fixed reference uses 5 µM throughout. In the alternative D is the
opening reserve in µM and B(t) is cumulative additional supply.
Its corrected state y has 70 coordinates. The physical free donor is
free B y t = y t none + B t. All model species are in pools y t.
The alternative always has ACC_FabD off.

Read realized for well-posedness, Credit.price for the complete curve,
from_five for numerical thresholds, and too_late for a counterexample
to sufficiency. See by_rate, many and InputPlan.add for examples.
-/
@[expose] public section
noncomputable section
namespace Budget
open Bridge Bridge.Reserve Turnover Set

variable {B : ℝ → ℝ} {D T κ : ℝ} {y : ℝ → Y} {pre z : ℝ → X}

/-- Every admissible cumulative addition admits a physical solution
from the actual switch state. For κ=0 both models have ACC_FabD off. -/
theorem realized (hb : InputPlan B T) (hd : 0 ≤ D) (hk : 0 ≤ κ) :
    ∃ p v u, Change κ p v ∧ Budget.Run B D (p 8000) T u ∧
      ∀ y', Budget.Run B D (p 8000) T y' → EqOn u y' (Icc 0 T) := by
  obtain ⟨p,v,h⟩ := change_exists hk
  obtain ⟨u,k⟩ := hb.exists_run hd (h.before 8000 (by norm_num)).1
  exact ⟨p,v,u,h,k,fun _ k' => k.unique k'⟩

/-- Initial 5 µM already deducted. These numbers concern additions. -/
theorem from_five (h : Change κ pre z) (k : Budget.Run B 5 (pre 8000) T y) :
    (0.9*produced z 600 ≤ produced (pools y) T → 586.93599 + free B y T ≤ B T) ∧
    (produced z 600 ≤ produced (pools y) T → 822.03999 + free B y T ≤ B T) := by
  constructor
  · intro ht
    linarith only [Credit.ninety h (k.cost h) ht]
  intro ht
  linarith only [Credit.full h (k.cost h) ht]

/-- Even the entire remaining transfer capacity cannot make up
an arbitrary earlier shortfall. No time continuity of supply is needed. -/
theorem cutoff (h : Change κ pre z) (k : Budget.Run B 5 (pre 8000) 600 y) :
    (0.9*produced z 600 ≤ produced (pools y) 600 → 71.93599 + free B y 575 ≤ B 575) ∧
    (produced z 600 ≤ produced (pools y) 600 → 101.03999 + free B y 565 ≤ B 565) := by
  constructor
  · intro ht
    linarith only [k.by_time h (by norm_num) (by norm_num) ht (t := 575) (by norm_num)]
  intro ht
  have ht' : 1 * produced z 600 ≤ produced (pools y) 600 := by simpa using ht
  linarith only [k.by_time h zero_le_one le_rfl ht' (t := 565) (by norm_num)]

end Budget
