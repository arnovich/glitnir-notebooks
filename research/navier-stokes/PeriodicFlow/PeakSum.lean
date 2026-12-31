import PeriodicFlow.PeakHardy

/-! Each arithmetic progression selects distinct terms of the Hardy sum.
The two progressions can meet, so we pay for each of them separately. -/
namespace PeriodicFlow

private theorem peak_progression {B : ℕ → ℝ} (nn : ∀ i, 0 ≤ B i)
    {r D n m : ℕ} (hr : 0 < r) (le : r ≤ D+1) (hm : (D+1)*m ≤ n) :
    (∑ k ∈ Finset.range m, B (r*(k+1)) / (((D:ℝ)+1)^2 * ((k:ℝ)+1)^2)) ≤
      ∑ i ∈ Finset.Icc 1 n, B i / (i:ℝ)^2 := by
  let f (k : ℕ) := r*(k+1)
  have inj : Function.Injective f := fun _ _ h => Nat.succ.inj (Nat.mul_left_cancel hr h)
  have sub : (Finset.range m).image f ⊆ Finset.Icc 1 n := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hr (Nat.succ_pos k),
      (Nat.mul_le_mul le (Finset.mem_range.mp hk)).trans hm⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => div_nonneg (nn i) (sq_nonneg _)))
  rw [Finset.sum_image inj.injOn]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold f
  refine div_le_div_of_nonneg_left (nn _) (by positivity) ?_
  rw [Nat.cast_mul, Nat.cast_succ, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) 2) (sq_nonneg _)

/-- Both endpoint budgets are charged to the square costs through n. -/
theorem peak_sum {T : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i)) (ht : 0 ≤ T)
    {D n m : ℕ} (hd : 2 ≤ D) (hm : (D+1)*m ≤ n) :
    (∑ k ∈ Finset.range m, (logBudget (z ((D-1)*(k+1))) T +
      logBudget (z ((D+1)*(k+1))) T) / (((D:ℝ)+1)^2 * ((k:ℝ)+1)^2)) ≤
      16 * (secondTotal z (n+1) T + logBudget (z 1) T) := by
  have nn (i : ℕ) : 0 ≤ logBudget (z i) T :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  have low := peak_progression nn (by omega : 0 < D-1) (by omega) hm
  have high := peak_progression nn (Nat.succ_pos D) le_rfl hm
  simp only [add_div, Finset.sum_add_distrib]
  linarith only [low, high, peak_hardy cuts ht n]

end PeriodicFlow
