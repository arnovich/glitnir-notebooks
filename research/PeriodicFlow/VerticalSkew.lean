import PeriodicFlow.VerticalNorm

/-! Skew transport on the finite signed sum, with one derivative of
the Fourier weight placed on the two adjacent coefficients. -/
noncomputable section
namespace PeriodicFlow
open Real

def verticalWeight (a : ℝ) (k : ℤ) := 8*a + bandRate k

theorem vertical_skew {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    (∑ k ∈ bandKeys n, 2 * verticalWeight a k * shearSum a n k t *
      shearAction a (shearSum a n) k t) ≤
      a * ∑ k ∈ bandKeys n, bandRate k * (shearSum a n k t)^2 := by
  let f (k : ℤ) := shearSum a n k t
  let w := verticalWeight a
  let d (k : ℤ) := bandRate k * (f k)^2
  have inside (k : ℤ) (h : f k ≠ 0) : k ∈ bandKeys n := by
    by_contra hk
    exact h (shear_sum_off_band a n k hk t)
  have terms : ∑ k ∈ bandKeys n, w (k+1) * (f k * f (k+1)) =
      ∑ k ∈ bandKeys n, w k * (f k * f (k-1)) := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => k+1) ?_ ?_ ?_ ?_
    · intro k _ h
      exact inside _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))
    · intro i _ _ j _ _ he
      exact add_right_cancel he
    · intro j _ hj
      refine ⟨j-1, inside _ (right_ne_zero_of_mul (right_ne_zero_of_mul hj)), ?_,
        sub_add_cancel _ _⟩
      rw [sub_add_cancel,mul_comm (f (j-1))]
      exact hj
    intro k _ _
    rw [add_sub_cancel_right,mul_comm (f k)]
  have nn (k : ℤ) : 0 ≤ d k := by unfold d bandRate; positivity
  have off (k : ℤ) (hk : k ∉ bandKeys n) : d k = 0 := by
    simp [d,f,shear_sum_off_band a n k hk t]
  have shift : (∑ k ∈ bandKeys n, d (k+1)) ≤ ∑ k ∈ bandKeys n, d k := by
    let e := Equiv.addRight (1:ℤ)
    have summ : Summable d := summable_of_ne_finset_zero off
    have sm := e.summable_iff.mpr summ
    exact (sm.sum_le_tsum (bandKeys n) (fun k _ => nn _)).trans_eq
      ((e.tsum_eq d).trans (tsum_eq_sum off))
  have edge (k : ℤ) :
      (w k - w (k+1)) * (f k * f (k+1)) ≤ (d k + d (k+1))/2 := by
    unfold w verticalWeight d bandRate
    push_cast
    linarith only [sq_nonneg ((k:ℝ)*f k + f (k+1)),sq_nonneg (f k + (k+1:ℝ)*f (k+1))]
  calc
    _ = a * exp (-t) * ∑ k ∈ bandKeys n,
        (w k * (f k * f (k+1)) - w k * (f k * f (k-1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold w f shearAction
      ring
    _ = a * exp (-t) * ∑ k ∈ bandKeys n, (w k - w (k+1)) * (f k * f (k+1)) := by
      simp only [sub_mul, Finset.sum_sub_distrib,terms]
    _ ≤ a * exp (-t) * ∑ k ∈ bandKeys n, (d k + d (k+1))/2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => edge k) (by positivity)
    _ ≤ a * ∑ k ∈ bandKeys n, d k := by
      rw [← Finset.sum_div,Finset.sum_add_distrib]
      exact mul_le_mul (mul_le_of_le_one_right ha (exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
        (by linarith only [shift]) (div_nonneg (add_nonneg
          (Finset.sum_nonneg fun k _ => nn k) (Finset.sum_nonneg fun k _ => nn _))
          (by norm_num)) ha

end PeriodicFlow
