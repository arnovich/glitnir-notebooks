import PeriodicFlow.TriBound

/-! Discard the pairs with a low input or a narrow radial gap. On those
pairs either incompressibility or the gap saves one derivative. -/
namespace PeriodicFlow

theorem far_legs {k q : RefGrid} {h : ℝ} (hq : h < frequency q)
    (gap : h < frequency k - frequency q) :
    h < frequency k ∧ h < frequency q ∧ h < frequency (k-q) := by
  have triangle : frequency k ≤ frequency q + frequency (k-q) := ref_length_add k q
  exact ⟨gap.trans_le (sub_le_self _ (frequency_nonneg _)), hq, by linarith only [triangle,gap]⟩

private theorem far_factor {u v h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (lt : v^2 < u^2) (excluded : ¬ (h < v ∧ h < u-v)) :
    (u^2-v^2)*v ≤ 2*h*u^2 := by
  have le : v ≤ u := le_of_not_gt fun bad => lt.not_ge (pow_le_pow_left₀ hu bad.le 2)
  by_cases small : v ≤ h
  · have step := mul_le_mul (sub_le_self (u^2) (sq_nonneg v)) small hv (sq_nonneg _)
    linarith only [step,mul_nonneg hh (sq_nonneg u)]
  have gap := le_of_not_gt (fun big => excluded ⟨lt_of_not_ge small,big⟩)
  have size := mul_le_mul gap (show u+v ≤ 2*u by linarith only [le])
    (add_nonneg hu hv) hh
  linarith only [mul_le_mul size le hv (by positivity)]

/-- Compare the oriented exchange with the retained signed term. -/
theorem far_pair {V : Spectrum} (data : PhysicalData V) {h : ℝ} (hh : 0 ≤ h)
    (k q : RefGrid) :
    (if frequency q ^ 2 < frequency k ^ 2 then
      (frequency k ^ 2 - frequency q ^ 2) * triExchange V k q else 0) ≤
    (if h < frequency q ∧ h < frequency k - frequency q then
      (frequency k ^ 2 - frequency q ^ 2) * triExchange V k q else 0) +
      (2*h * frequency k^2 * ‖V k‖) * (‖V (k-q)‖ * ‖V q‖) := by
  have pos : 0 ≤ (2*h * frequency k^2 * ‖V k‖) * (‖V (k-q)‖ * ‖V q‖) := by positivity
  split_ifs with lt far far
  · exact le_add_of_nonneg_right pos
  · rw [zero_add]
    have bound := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (tri_kernel data k q))
      (sub_nonneg.mpr lt.le)
    have factor := far_factor (frequency_nonneg k) (frequency_nonneg q) hh lt far
    refine bound.trans ?_
    linarith only [mul_le_mul_of_nonneg_right factor
      (show 0 ≤ ‖V k‖ * ‖V (k-q)‖ * ‖V q‖ by positivity)]
  · have strict : frequency q < frequency k := by linarith only [hh,far.2]
    exact False.elim (lt (pow_lt_pow_left₀ strict (frequency_nonneg q) (by decide)))
  · exact le_add_of_nonneg_right pos

/-- The unweighted convolution costs the mass squared times kinetic energy. -/
theorem far_convolution {V : Spectrum} (S : Finset RefGrid) (summ : Summable fun k => ‖V k‖) :
    (∑ k ∈ S, (∑ q ∈ S, ‖V (k-q)‖ * ‖V q‖) ^ 2) ≤
      mass V ^ 2 * ∑ k ∈ S, ‖V k‖ ^ 2 := by
  have shift (f : RefGrid ≃ RefGrid) : (∑ k ∈ S, ‖V (f k)‖) ≤ mass V := by
    have move : Summable fun k => ‖V (f k)‖ := f.summable_iff.mpr summ
    exact (move.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans_eq (f.tsum_eq fun k => ‖V k‖)
  have row (k : RefGrid) :
      (∑ q ∈ S, ‖V (k-q)‖ * ‖V q‖) ^ 2 ≤
        mass V * ∑ q ∈ S, ‖V (k-q)‖ * ‖V q‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (shift (Equiv.subLeft k))
      (Finset.sum_nonneg fun q _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => norm_nonneg _)
      (fun q _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun q _ => ?_)
    rw [Equiv.subLeft_apply]
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum (fun k _ => row k)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq (mass V), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (shift (Equiv.subRight q)) (sq_nonneg _)

end PeriodicFlow
