import PeriodicFlow.ViscTight

/-! Failure forces each sufficiently large cutoff to cross the interval
from i/2 to i while dissipating arbitrarily little kinetic energy. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

def viscWindow (z : ℕ → ℝ → Spectrum) (T : ℝ) (i : ℕ) (s t : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ logBudget (z i) s = (i:ℝ)/2 ∧ logBudget (z i) t = i

private theorem visc_hit {N T y : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut N T Z z g) (ht : 0 ≤ T) (hy : 0 ≤ y) (reach : y ≤ logBudget z T) :
    ∃ t ∈ Icc (0:ℝ) T, logBudget z t = y := by
  have cont : ContinuousOn (logBudget z) (Icc 0 T) := by
    have prim := intervalIntegral.continuousOn_primitive_interval'
      ((cut.path.vel.total.pow 2).intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rwa [uIcc_of_le ht] at prim
  exact intermediate_value_Icc ht cont (show y ∈ Icc (logBudget z 0) (logBudget z T) from
    ⟨by simpa [logBudget] using hy, reach⟩)

theorem visc_window_of_high {T : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum} {i : ℕ}
    (cut : LogCut (2^i) T Z (z i) (g i)) (ht : 0 ≤ T) (reach : (i:ℝ) ≤ logBudget (z i) T) :
    ∃ s t : ℝ, viscWindow z T i s t := by
  obtain ⟨t,mem,hit⟩ := visc_hit cut ht (Nat.cast_nonneg i) reach
  obtain ⟨s,sub,first⟩ := visc_hit (cut.shorten mem.2) mem.1
    (by positivity : 0 ≤ (i:ℝ)/2) (by linarith only [hit,Nat.cast_nonneg (α := ℝ) i])
  exact ⟨s,t,sub.1,sub.2,mem.2,first,hit⟩

variable {Z : Spectrum} {T : ℝ} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T)

include cuts data ht

theorem visc_cross (fail : ¬ LogRegular Z T) :
    ∀ᶠ i : ℕ in atTop, ∃ s t : ℝ, viscWindow z T i s t := by
  let R := mass Z + 1
  have hr := add_pos_of_nonneg_of_pos (mass_nonneg Z) zero_lt_one
  have big := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop R
  filter_upwards [big, tendsto_natCast_atTop_atTop.eventually_ge_atTop (4*Real.log R + 2)]
    with i large wide
  have cmp := log_obstruction data ht hr (le_add_of_nonneg_right zero_le_one) large fail
  rw [gal_budget_eq data (by positivity) ht.le (cuts i),
    Real.log_div (by positivity) hr.ne',Real.log_pow] at cmp
  have half : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have reach : (i:ℝ) ≤ logBudget (z i) T := by
    unfold R at wide
    linarith only [cmp,wide,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) i),
      show (0:ℝ) ≤ 2*(mass Z + 1)/2^i by positivity]
  exact visc_window_of_high (cuts i) ht.le reach

end PeriodicFlow
