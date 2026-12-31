import Mathlib.Tactic.NormNum.RealSqrt
import PeriodicFlow.TriGap
import PeriodicFlow.TriFixedPenalty
import PeriodicFlow.SignedTransfer

/-! Apply the fixed penalty at 16 A, halving it to pay for the threshold
at A. The resulting estimate retains half a viscous term. -/
namespace PeriodicFlow
open Set

theorem twice_rate {n : ℕ} {T t A : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (ha : 0 ≤ A) :
    2 * (residenceTransfer (2^n) z t - residenceViscosity (2^n) z t) +
      residenceViscosity (2^n) z t / 2 ≤ (1 + viscRate (2^n) z t) *
        (triPrefixRate (2^n) z A t + (500000 + 4*A) * viscRate (2^n) z t) := by
  let S := (log_finite (2^n)).toFinset
  let v := velocity frequency (z t)
  let p := fun k q => Real.sqrt (Real.sqrt (A / frequency k ^ 2)) *
    frequency k ^ 2 * triKernel v k q
  have nn (k q : RefGrid) : 0 ≤ p k q :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (tri_kernel_nonneg _ _ _)
  have pay : residenceTransfer (2^n) z t ≤ triNetPower (2^n) z A t +
      ∑ k ∈ S, ∑ q ∈ S, p k q := by
    change triFlow (2^n) z (fun k => frequency k ^ 2) t ≤ _
    rw [tri_gap cut data (by positivity) ht]
    unfold triNetPower
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    let F := S.filter fun q => frequency q ^ 2 < frequency k ^ 2
    have le : (∑ q ∈ F, p k q) ≤ ∑ q ∈ S, p k q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => nn k q
    refine le_trans ?_ (add_le_add le_rfl le)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    unfold triTerm
    rw [max_eq_left (sq_nonneg (frequency k)), max_eq_left (sq_nonneg (frequency q))]
    exact tri_trim_le _ (nn k q)
  have scale (k : RefGrid) : Real.sqrt (Real.sqrt (16*A / frequency k ^ 2)) =
      2 * Real.sqrt (Real.sqrt (A / frequency k ^ 2)) := by
    rw [mul_div_assoc,Real.sqrt_mul (by norm_num),show Real.sqrt 16 = 4 by norm_num,
      Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num]
  have total : 2 * (∑ k ∈ S, ∑ q ∈ S, 2 * p k q) ≤ residenceViscosity (2^n) z t +
      (1000000 + 16*A/2) * (1 + viscRate (2^n) z t) * viscRate (2^n) z t := by
    have big := tri_fixed_penalty cut ht (show 0 ≤ 16*A by positivity)
    simpa only [p,S,v,scale,mul_assoc] using big
  simp only [← Finset.mul_sum] at total
  have den := add_pos_of_pos_of_nonneg zero_lt_one (visc_rate_nonneg (2^n) z t)
  rw [triPrefixRate,mul_add,mul_div_cancel₀ _ den.ne']
  linarith only [pay,total]

end PeriodicFlow
