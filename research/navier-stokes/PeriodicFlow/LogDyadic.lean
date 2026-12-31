import PeriodicFlow.LogObstruction

/-! A bound on the increase in Galerkin budget when doubling the cutoff
can be tested independently of the size of the first budget. -/
namespace PeriodicFlow
open Filter

variable {Z : Spectrum} {T c : ℝ}

/-- Any eventual increase strictly below the critical logarithmic slope,
with one fixed margin, gives continuation past the observation time. -/
theorem log_dyadic_continue (data : PhysicalData Z) (ht : 0 < T)
    (hc : c < 4 * Real.log 2) (n₀ : ℕ)
    (step : ∀ n ≥ n₀, galBudgetAt Z (2^(n+1)) T ≤ galBudgetAt Z (2^n) T + c) :
    LogRegular Z T := by
  let B := fun n : ℕ => galBudgetAt Z (2^n) T
  have bound (n : ℕ) (hn : n₀ ≤ n) : B n ≤ B n₀ + ((n : ℝ) - n₀) * c := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      apply (step n hn).trans
      change B n + c ≤ _
      rw [Nat.cast_succ]
      linarith only [ih]
  by_contra fail
  let R := mass Z + 1
  have pos : 0 < R := add_pos_of_nonneg_of_pos (mass_nonneg Z) zero_lt_one
  let offset := B n₀ - n₀ * c + 4 * Real.log R + 2
  have large := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop R
  have wide := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (offset / (4 * Real.log 2 - c))
  obtain ⟨n,hn,high,gap⟩ := ((eventually_ge_atTop n₀).and (large.and wide)).exists
  have low := log_obstruction data ht pos (le_add_of_nonneg_right zero_le_one) high fail
  rw [Real.log_div (pos.trans high).ne' pos.ne',Real.log_pow] at low
  rw [div_lt_iff₀ (sub_pos.mpr hc)] at gap
  unfold offset at gap
  unfold B at *
  linarith only [gap,low,bound n hn,show 0 ≤ 2 * R / 2^n by positivity]

/-- Every tail must have a doubling that beats any fixed subcritical increase. -/
theorem log_dyadic_obstruction (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hc : c < 4 * Real.log 2) (n₀ : ℕ) :
    ∃ n ≥ n₀, galBudgetAt Z (2^n) T + c < galBudgetAt Z (2^(n+1)) T := by
  by_contra! step
  exact fail (log_dyadic_continue data ht hc n₀ step)

end PeriodicFlow
