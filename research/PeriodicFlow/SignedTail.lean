import PeriodicFlow.SignedCost
import PeriodicFlow.LogPackTail

/-! The truncated exchange retains both directions of every measured pair.
Only rows below 2K can contribute to the difference from the full flow. -/
namespace PeriodicFlow
open Set

private theorem signed_rows_low {v : Spectrum} (phys : PhysicalData v) {N K : ℝ} (kn : 2*K ≤ N) :
    signedExchange N K v = 2 * ∑ k ∈ (log_finite (2*K)).toFinset,
      signedWeight K k * ∑ q ∈ (log_finite N).toFinset, triExchange v k q := by
  rw [signed_exchange_rows phys]
  simp only [← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_subset (pack_grid_subset kn) ?_
  intro k _ h
  have high : 2*K < frequency k :=
    lt_of_not_ge (fun le => h ((log_finite _).mem_toFinset.mpr le))
  rw [signed_weight_high high.le,zero_mul]

private theorem signed_row_tail {v : Spectrum} (phys : PhysicalData v) {N H R : ℝ}
    (off : ∀ k ∉ (log_finite N).toFinset, v k = 0)
    (hr : 0 < R) (kh : 2*R ≤ H) (hn : H ≤ N) (k : RefGrid) (small : frequency k ≤ R) :
    (∑ q ∈ (log_finite N).toFinset, triExchange v k q) -
      (∑ q ∈ (log_finite H).toFinset, triExchange v k q) ≤
      ‖v k‖ * (frequency k *
        (∑ p ∈ (log_finite N).toFinset, frequency p ^ 4 * ‖v p‖ ^ 2) / R^4) := by
  have diff := sub_le_iff_le_add'.mpr (pack_high_input off hr kh hn k small)
  rw [triadInput,triadInput,← Finset.sum_sdiff_eq_sub (pack_grid_subset hn)] at diff
  rw [← Finset.sum_sdiff_eq_sub (pack_grid_subset hn)]
  exact (le_abs_self _).trans ((signed_row_bound phys k _).trans
    (mul_le_mul_of_nonneg_left diff (norm_nonneg _)))

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t K H : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
include cut data

theorem signed_tail (ht : t ∈ Icc (0:ℝ) T) (hk : 1 ≤ K) (kh : 4*K ≤ H) (hn : H ≤ (2:ℝ)^n)
    (low : 5000*(1+viscRate (2^n) u t) ≤ K) :
    2 * triFlow (2^n) u (fun k => signedRoot K k ^ 2) t ≤
      signedExchange H K (velocity frequency (u t)) + residenceViscosity (2^n) u t / (2*K) := by
  let v := velocity frequency (u t)
  have phys : PhysicalData v := cut.physical data (by positivity) t ht
  have off (p : RefGrid) (hp : p ∉ (log_finite ((2:ℝ)^n)).toFinset) : v p = 0 := by
    have above : (2:ℝ)^n < frequency p :=
      lt_of_not_ge (fun h => hp ((log_finite _).mem_toFinset.mpr h))
    simp [v,velocity,cut.support t ht p above]
  have mid : 2*K ≤ H := by linarith only [hk,kh]
  have kn := mid.trans hn
  simp only [signed_root_sq]
  rw [signed_exchange cut data (by positivity) ht,signed_rows_low phys kn,
    signed_rows_low phys mid,← sub_le_iff_le_add',← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine le_trans ?_ (pack_tail_payment (by linarith only [hk] : 1 ≤ 2*K) kn
    (by linarith only [low,hk] : 5000*(1+viscRate (2^n) u t) ≤ 2*K))
  refine Finset.sum_le_sum fun k mem => ?_
  have small : frequency k ≤ 2*K := (log_finite _).mem_toFinset.mp mem
  rw [← mul_sub]
  have row := signed_row_tail phys off (by positivity : 0 < 2*K)
    (by linarith only [kh]) hn k small
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left row
    (signed_weight_nonneg K k)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have pos := frequency_nonneg k
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (signed_weight_le K k) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)) ?_
  unfold residenceViscosity v
  exact le_of_eq (by ring)

end PeriodicFlow
