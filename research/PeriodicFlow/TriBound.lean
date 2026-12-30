import PeriodicFlow.LogEnergy

/-! Divergence freedom moves the derivative from the output to the
transported mode before taking the absolute value. -/
namespace PeriodicFlow
open scoped InnerProductSpace

theorem tri_kernel {a : Spectrum} (data : PhysicalData a) (k q : RefGrid) :
    |triExchange a k q| ≤ ‖a k‖ * (‖a (k-q)‖ * (frequency q * ‖a q‖)) := by
  have shift : ⟪refVector k, a (k-q)⟫_ℂ = ⟪refVector q, a (k-q)⟫_ℂ := by
    conv_lhs => arg 2; rw [← sub_add_cancel k q, ref_add]
    rw [inner_add_left, data.div, zero_add]
  change |-(Complex.I * ⟪refVector k, a (k-q)⟫_ℂ * ⟪a k, a q⟫_ℂ).re| ≤ _
  rw [shift, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, frequency]
  refine (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

end PeriodicFlow
