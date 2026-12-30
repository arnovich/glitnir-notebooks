import PeriodicFlow.ViscLoss

/-! Compare the dissipations over the very same time interval. The
discrepancy is multiplied by the squared *coarse* cutoff. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N K T s t : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

private theorem visc_rate_le (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (nested : N ≤ K) (hr : s ∈ Icc (0:ℝ) T) :
    viscRate N z s ≤ 2 * viscRate K u s +
      2 * N^2 * mass (velocity frequency (u s - z s))^2 := by
  let S := (log_finite N).toFinset
  let a := velocity frequency (u s)
  let b := velocity frequency (z s)
  let d := velocity frequency (u s - z s)
  have incl : S ⊆ (log_finite K).toFinset := fun k hk =>
    (log_finite K).mem_toFinset.mpr ((show frequency k ≤ N from
      (log_finite N).mem_toFinset.mp hk).trans nested)
  have part : (∑ k ∈ S, frequency k ^ 2 * ‖a k‖ ^ 2) ≤ viscRate K u s :=
    Finset.sum_le_sum_of_subset_of_nonneg incl fun _ _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have err := visc_squares S ((band_velocity low high).series s hr)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left part (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left err (by positivity : 0 ≤ 2 * N^2)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have eq : d k = a k - b k := by simp [a,b,d,velocity,smul_sub]
  have sub : ‖b k‖ ≤ ‖a k‖ + ‖d k‖ := by
    rw [eq, norm_sub_rev]
    exact (norm_le_norm_sub_add (b k) (a k)).trans_eq (add_comm _ _)
  have sq : ‖b k‖^2 ≤ 2*‖a k‖^2 + 2*‖d k‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) sub 2,sq_nonneg (‖a k‖-‖d k‖)]
  have bound : frequency k ≤ N := (log_finite N).mem_toFinset.mp hk
  have term := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (frequency_nonneg _) bound 2) (sq_nonneg ‖d k‖)
  change frequency k ^ 2 * ‖b k‖ ^ 2 ≤ 2 * (frequency k ^ 2 * ‖a k‖ ^ 2) +
    2 * N ^ 2 * ‖d k‖ ^ 2
  linarith only [term,mul_le_mul_of_nonneg_left sq (sq_nonneg (frequency k))]

theorem visc_transfer (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (_hn : 0 < N) (nested : N ≤ K) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    viscLoss N z t - viscLoss N z s ≤
      2 * (viscLoss K u t - viscLoss K u s) + 2 * N^2 * bandSquare u z t := by
  have sub := Icc_subset_Icc hs ht
  have a := ((visc_rate_cont low).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have b := ((visc_rate_cont high).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have c := (band_velocity low high).total.pow 2
  have d := (c.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have err : (∫ r in s..t, mass (velocity frequency (u r - z r))^2) ≤ bandSquare u z t :=
    intervalIntegral.integral_mono_interval hs st le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((c.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans st))
  rw [visc_loss_eq low hs st ht, visc_loss_eq high hs st ht]
  have cmp := intervalIntegral.integral_mono_on st a ((b.const_mul 2).add (d.const_mul (2*N^2)))
    (fun _ h => visc_rate_le low high nested (sub h))
  rw [intervalIntegral.integral_add (b.const_mul 2) (d.const_mul (2*N^2)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at cmp
  exact cmp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left err (by positivity)))

end PeriodicFlow
