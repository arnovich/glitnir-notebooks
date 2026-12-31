import PeriodicFlow.SecondSlab

/-! A finite Hardy inequality for the dyadic budgets. The change in
four times the budget divided by the index pays for the square weight. -/
namespace PeriodicFlow

private theorem peak_hardy_step {i b d e : ℝ} (hi : 1 ≤ i) (hb : 0 ≤ b) (he : 0 ≤ e)
    (step : 2*i*d ≤ (2*i+1)*b + (2*i)*(2*i+1)*e) :
    b/i^2 + 4*d/(i+1) ≤ 8*e + 4*b/i := by
  have pos := zero_lt_one.trans_le hi
  field_simp
  linarith only [mul_le_mul_of_nonneg_left step pos.le,
    mul_nonneg (sub_nonneg.mpr hi) hb, mul_nonneg (sq_nonneg i) he]

/-- Summing over the positive indices up to n uses square costs through n. -/
theorem peak_hardy {T : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i)) (ht : 0 ≤ T) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, logBudget (z i) T / (i:ℝ)^2) ≤
      8 * (secondTotal z (n+1) T + logBudget (z 1) T) := by
  have nn (i : ℕ) : 0 ≤ logBudget (z i) T :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  have en (i : ℕ) : 0 ≤ bandSquare (z (i+1)) (z i) T :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  have bound (m : ℕ) :
      (∑ i ∈ Finset.Icc 1 m, logBudget (z i) T / (i:ℝ)^2) +
        4 * logBudget (z (m+1)) T / ((m:ℝ)+1) ≤
        8 * secondTotal z (m+1) T + 4 * logBudget (z 1) T := by
    induction m with
    | zero =>
      simp [secondTotal]
      exact add_nonneg (nn 0) (en 0)
    | succ m ih =>
      have hi : 1 ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
      have step := peak_hardy_step hi (nn (m+1)) (en (m+1))
        (band_square_step (cuts (m+1)) (cuts (m+1+1)) ht (zero_lt_one.trans_le hi))
      have total : secondTotal z (m+1+1) T =
          secondTotal z (m+1) T + bandSquare (z (m+1+1)) (z (m+1)) T := by
        unfold secondTotal
        rw [Finset.sum_range_succ, ← add_assoc]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), total]
      simp only [Nat.cast_succ] at step ⊢
      linarith only [ih, step]
  have last : 0 ≤ 4 * logBudget (z (n+1)) T / ((n:ℝ)+1) :=
    div_nonneg (mul_nonneg (by norm_num) (nn _)) (by positivity)
  linarith only [bound n, last, nn 1]

end PeriodicFlow
