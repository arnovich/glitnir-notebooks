import PeriodicFlow.LogDyadic

/-! A scalar lower bound for costs across successive doublings. The
budget divided by twice the scale index makes the recurrence telescope. -/
namespace PeriodicFlow

private theorem scale_step {i a C b d e : ℝ} (hi : 0 < i) (ha : 0 ≤ a) (he : 0 ≤ e)
    (growth : 4*a*i - 4*C ≤ b) (step : 2*i*d ≤ (2*i+1)*b + (2*i)*(2*i+1)*e) :
    a*(Real.log (i+2) - Real.log (i+1)) + d/(2*(i+1)) + C/(i+1) ≤
      e + b/(2*i) + C/i := by
  have lg : Real.log (i+2) - Real.log (i+1) ≤ 1/(i+1) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have cost : a*(1/(i+1)) + d/(2*(i+1)) + C/(i+1) ≤ e + b/(2*i) + C/i := by
    field_simp
    linarith only [step,growth,mul_nonneg hi.le he]
  linarith only [cost,mul_le_mul_of_nonneg_left lg ha]

/-- Linear budget growth and the one-step estimate force at least
logarithmic growth of the total cost in the number of doublings. -/
theorem band_scale {B E : ℕ → ℝ} {a C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (nn : ∀ i, 0 ≤ B i) (en : ∀ i, 0 ≤ E i)
    (growth : ∀ i : ℕ, 4*a*(i:ℝ) - 4*C ≤ B i)
    (step : ∀ i : ℕ, 0 < i →
      2*(i:ℝ) * B (i+1) ≤ (2*(i:ℝ)+1)*B i + (2*(i:ℝ))*(2*(i:ℝ)+1) * E i)
    (n : ℕ) :
    a*(Real.log ((n:ℝ)+2) - Real.log 2) ≤ (∑ j ∈ Finset.range n, E (j+1)) + C + B 1/2 := by
  have bound (m : ℕ) :
      a*(Real.log ((m:ℝ)+2) - Real.log 2) + B (m+1)/(2*((m:ℝ)+1)) + C/((m:ℝ)+1) ≤
        (∑ j ∈ Finset.range m, E (j+1)) + C + B 1/2 := by
    induction m with
    | zero => simp [add_comm]
    | succ m ih =>
      have inc := scale_step (by positivity : 0 < ((m+1:ℕ):ℝ)) ha (en (m+1))
        (growth (m+1)) (step (m+1) (Nat.succ_pos m))
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_succ,add_assoc,one_add_one_eq_two] at inc ⊢
      linarith only [ih,inc]
  exact (le_add_of_nonneg_right (div_nonneg (nn (n+1)) (by positivity))).trans
    ((le_add_of_nonneg_right (div_nonneg hc (by positivity))).trans (bound n))

end PeriodicFlow
