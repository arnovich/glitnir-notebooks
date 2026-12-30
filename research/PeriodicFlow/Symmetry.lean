import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The Fourier multiplier for one pair of modes after symmetrization.
The wave direction is normalized. The magnitude of the wavevector is external. -/

namespace PeriodicFlow

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : E}

/-- Orthogonal projection onto the transverse space when the direction is a unit vector. -/
noncomputable def leray (n a : E) : E := a - ⟪n, a⟫_ℂ • n

/-- Longitudinal and transverse components account for the full squared norm. -/
theorem leray_split (hn : ‖n‖ = 1) (a : E) :
    ‖⟪n, a⟫_ℂ‖ ^ 2 + ‖leray n a‖ ^ 2 = ‖a‖ ^ 2 := by
  have transverse : ⟪n, leray n a⟫_ℂ = 0 := by
    simp [leray, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  have orthogonal : ⟪⟪n, a⟫_ℂ • n, leray n a⟫_ℂ = 0 := by
    rw [inner_smul_left, transverse, mul_zero]
  have reconstruct : ⟪n, a⟫_ℂ • n + leray n a = a := add_sub_cancel _ _
  simpa only [reconstruct, norm_smul, hn, mul_one, sq] using
    (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orthogonal).symm

/-- Pair the two orders of the convolution before applying the triangle inequality. -/
theorem leray_pair (hn : ‖n‖ = 1) (a b : E) :
    ‖⟪n, a⟫_ℂ • leray n b + ⟪n, b⟫_ℂ • leray n a‖ ≤ ‖a‖ * ‖b‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, mul_comm ‖⟪n, b⟫_ℂ‖]
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, ← leray_split hn a, ← leray_split hn b, sq_add_sq_mul_sq_add_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The average of the two orders costs half the product of the mode norms. -/
theorem leray_average (hn : ‖n‖ = 1) (a b : E) :
    ‖(1 / 2 : ℂ) • (⟪n, a⟫_ℂ • leray n b + ⟪n, b⟫_ℂ • leray n a)‖ ≤ ‖a‖ * ‖b‖ / 2 := by
  rw [norm_smul, norm_div, norm_one, Complex.norm_ofNat, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (leray_pair hn a b) (by norm_num)

end PeriodicFlow
