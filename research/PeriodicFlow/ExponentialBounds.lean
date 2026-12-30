import PeriodicFlow.SimulationError

/-! The sufficient test uses a lower bound on exp(-C).
Excluding the original criterion requires a lower bound on exp(C). -/
namespace PeriodicFlow
set_option maxRecDepth 4096

def SupportPass (x D C : ℝ) : Prop := C < 256 ∧ x + D < (1 - C / 256) ^ 256

theorem support_exp_lower {c : ℝ} (n : ℕ) (hn : 0 < n) (hc : 0 ≤ 1 + c / n) :
    (1 + c / n) ^ n ≤ Real.exp c := by
  have cmp := pow_le_pow_left₀ hc (show 1 + c / n ≤ Real.exp (c / n) by
    rw [add_comm]
    exact Real.add_one_le_exp _) n
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [← Real.exp_nat_mul, show (n:ℝ) * (c/n) = c by field_simp] at cmp
  exact cmp

theorem guard_pass {x D C : ℝ} (h : SupportPass x D C) : (x+D) * Real.exp C < 1 := by
  obtain ⟨cap,pass⟩ := h
  have bound := support_exp_lower (c := -C) 256 (by decide) (by norm_num; linarith only [cap])
  norm_num only [Nat.cast_ofNat] at bound
  rw [neg_div, ← sub_eq_add_neg, Real.exp_neg, ← one_div] at bound
  exact (lt_div_iff₀ (Real.exp_pos _)).mp (pass.trans_le bound)

theorem guard_miss {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (test : 1 < s * (1 + c / 256) ^ 256) : 1 < s * Real.exp c := by
  have bound := support_exp_lower (c := c) 256 (by decide) (by positivity)
  norm_num only [Nat.cast_ofNat] at bound
  exact test.trans_le (mul_le_mul_of_nonneg_left bound hs)

end PeriodicFlow
