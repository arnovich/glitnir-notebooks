import PeriodicFlow.FullEnergy
import PeriodicFlow.WalkEstimates
import Mathlib.Analysis.Real.Sqrt

/-! Sobolev norms for the transported band with its two conjugate modes
combined. The common volume factor is left out of this scalar norm. -/
noncomputable section
namespace PeriodicFlow
open Real

def verticalNorm (a : ℝ) (n j : ℕ) (t : ℝ) :=
  √(∑ k ∈ bandKeys n, bandRate k ^ j * (shearSum a n k t)^2)

theorem verticalNorm_cont (a : ℝ) (n j : ℕ) : Continuous (verticalNorm a n j) := by
  apply Continuous.sqrt
  refine continuous_finsetSum _ fun k _ => ?_
  have h : Continuous (shearSum a n k) :=
    continuous_iff_continuousAt.mpr fun t => (shear_sum_deriv a n k t).continuousAt
  exact continuous_const.mul (h.pow 2)

theorem verticalNorm_three_le_four (a : ℝ) (n : ℕ) (t : ℝ) :
    verticalNorm a n 3 t ≤ verticalNorm a n 4 t := by
  apply sqrt_le_sqrt
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_right₀ (show 1 ≤ bandRate k by unfold bandRate; exact le_add_of_nonneg_right (sq_nonneg _)) (by decide)

theorem vertical_rate_bound {k : ℤ} {n : ℕ} (h : k ∈ bandKeys n) :
    bandRate k ≤ 1 + (n:ℝ)^2 := by
  rw [bandKeys, Finset.mem_Icc] at h
  have b : |(k:ℝ)| ≤ n := by exact_mod_cast abs_le.mpr h
  have d := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at d
  exact add_le_add_right d 1

theorem verticalNorm_fourth (a : ℝ) (n : ℕ) (t : ℝ) :
    (verticalNorm a n 4 t)^2 ≤ (1+(n:ℝ)^2)^2 *
      ∑ k ∈ bandKeys n, bandRate k ^ 2 * (shearSum a n k t)^2 := by
  rw [verticalNorm, Real.sq_sqrt (Finset.sum_nonneg fun k _ => by positivity),Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h := pow_le_pow_left₀ (show 0 ≤ bandRate k by unfold bandRate; positivity)
    (vertical_rate_bound hk) 2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
    (show 0 ≤ bandRate k ^ 2 * (shearSum a n k t)^2 by positivity))
  ring

end PeriodicFlow
