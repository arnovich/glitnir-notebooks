import PeriodicFlow.OctaveRule

/-! An affine majorant in the total octave exposure. Its free
parameter can be chosen after integration. -/
namespace PeriodicFlow

def OctaveTangentRule : Prop :=
  ∀ z y k a : ℝ, 0 ≤ z → 0 ≤ k → (1+z)*y ≤ z*k →
    y ≤ k*((1-a)^2 + a^2*z)

theorem octave_tangent_rule : OctaveTangentRule := by
  intro z y k a hz hk clip
  apply le_of_mul_le_mul_left _ (show 0 < 1+z by positivity)
  linarith only [clip,mul_nonneg hk (sq_nonneg (1-a*(1+z)))]

theorem octave_optimized {z y k d : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (test : ∀ a : ℝ, y ≤ k*((1-a)^2*d + a^2*z)) :
    y*(d+z) ≤ k*d*z := by
  rcases (add_nonneg hd hz).eq_or_lt with h|h
  · have zero : d = 0 := by linarith
    rw [← h,zero]
    simp
  have bound := test (d/(d+z))
  apply le_of_mul_le_mul_right _ h
  field_simp at bound
  linarith only [bound]

end PeriodicFlow
