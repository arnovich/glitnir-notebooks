import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith

/-! A logarithmic obstruction at every large cutoff imposes a lower limit.
Use extended reals so that a ratio tending to positive infinity cannot pass. -/
namespace PeriodicFlow
open Filter
open scoped Topology

variable {B : ℕ → ℝ} {R : ℝ}

/-- The induced ratio has lower limit at least four, even when it diverges. -/
theorem log_growth_lower (pos : 0 < R)
    (blocked : ∀ n : ℕ, R < (n:ℝ) → 4*Real.log ((n:ℝ)/R) - 2 + 2*R/n ≤ B n) :
    4 ≤ liminf (fun n : ℕ => ((B n / Real.log (n:ℝ) : ℝ) : EReal)) atTop := by
  have large := tendsto_natCast_atTop_atTop (R := ℝ)
  have lim : Tendsto (fun n : ℕ => 4 - (4*Real.log R + 2)/Real.log (n:ℝ)) atTop (𝓝 (4:ℝ)) := by
    simpa only [Function.comp_def,sub_zero] using
      ((Real.tendsto_log_atTop.comp large).const_div_atTop (4*Real.log R + 2)).const_sub 4
  have eq := (EReal.tendsto_coe.mpr lim).liminf_eq
  rw [show ((4:ℝ):EReal) = 4 from EReal.coe_natCast (n := 4)] at eq
  rw [← eq]
  refine liminf_le_liminf ?_
  filter_upwards [large.eventually_gt_atTop R, large.eventually_gt_atTop 1] with n hn h1
  have bound := blocked n hn
  rw [Real.log_div (pos.trans hn).ne' pos.ne'] at bound
  have hl := Real.log_pos h1
  rw [EReal.coe_le_coe_iff, le_div_iff₀ hl, sub_mul, div_mul_cancel₀ _ hl.ne']
  linarith only [bound, show 0 ≤ 2*R/n by positivity]

/-- A lower limit strictly below four supplies a finite passing cutoff. -/
theorem log_growth_cut (pos : 0 < R)
    (growth : liminf (fun n : ℕ => ((B n / Real.log (n:ℝ) : ℝ) : EReal)) atTop < 4) :
    ∃ n : ℕ, R < (n:ℝ) ∧ B n < 4*Real.log ((n:ℝ)/R) - 2 + 2*R/n := by
  by_contra! h
  exact (not_le.mpr growth) (log_growth_lower pos h)

end PeriodicFlow
