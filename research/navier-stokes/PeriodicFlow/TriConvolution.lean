import PeriodicFlow.TransitFlux

/-! Squaring after summing the absolute interactions costs the velocity
mass twice. The derivative stays on the transported mode throughout. -/
namespace PeriodicFlow

/-- Finite convolution estimate before projection or any sign cancellation. -/
theorem tri_convolution {V : Spectrum} (S : Finset RefGrid) (off : ∀ k ∉ S, V k = 0) :
    (∑ k ∈ S, (∑ q ∈ S, ‖V (k-q)‖ * (frequency q * ‖V q‖)) ^ 2) ≤
      mass V ^ 2 * ∑ k ∈ S, frequency k ^ 2 * ‖V k‖ ^ 2 := by
  let e := fun q => frequency q ^ 2 * ‖V q‖ ^ 2
  have nn (q : RefGrid) : 0 ≤ e q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have summ : Summable fun k => ‖V k‖ :=
    summable_of_ne_finset_zero (s := S) fun k hk => by simp [off k hk]
  have shift (f : RefGrid ≃ RefGrid) : (∑ k ∈ S, ‖V (f k)‖) ≤ mass V := by
    have move : Summable fun k => ‖V (f k)‖ := f.summable_iff.mpr summ
    exact (move.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans_eq (f.tsum_eq fun k => ‖V k‖)
  have row (k : RefGrid) :
      (∑ q ∈ S, ‖V (k-q)‖ * (frequency q * ‖V q‖)) ^ 2 ≤
        mass V * ∑ q ∈ S, ‖V (k-q)‖ * e q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (shift (Equiv.subLeft k))
      (Finset.sum_nonneg fun q _ => mul_nonneg (norm_nonneg _) (nn q)))
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => norm_nonneg _)
      (fun q _ => mul_nonneg (norm_nonneg _) (nn q)) (fun q _ => ?_)
    rw [Equiv.subLeft_apply]
    unfold e
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum (fun k _ => row k)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq (mass V), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (shift (Equiv.subRight q)) (nn q)

end PeriodicFlow
