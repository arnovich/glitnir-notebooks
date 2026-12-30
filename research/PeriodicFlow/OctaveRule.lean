import PeriodicFlow.BurstExcess

/-! A pointwise upper estimate for the clipped joint integral. The
positive factor on the left retains the loss from clipping. -/
namespace PeriodicFlow

def OctaveJointRule : Prop :=
  ∀ b f p k W : ℝ, 0 ≤ p → 0 ≤ k → 0 ≤ W → 8192000000*f^2 = 1 →
    b*(b-f) ≤ W →
    (1+16384000000*W) * max 0 (min ((8192000000*b^2-1)*p) (k-p)) ≤
      16384000000*W*k

theorem octave_joint_rule : OctaveJointRule := by
  intro b f p k W hp hk hw floor bound
  let y := min ((8192000000*b^2-1)*p) (k-p)
  have cap : y ≤ k-p := min_le_right _ _
  have low : y ≤ (8192000000*b^2-1)*p := min_le_left _ _
  have weight : 8192000000*b^2-1 ≤ 16384000000*W := by
    linarith only [floor,bound,sq_nonneg (b-f)]
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le (by rw [mul_zero]; positivity) ?_
  linarith only [low.trans (mul_le_mul_of_nonneg_right weight hp),
    mul_le_mul_of_nonneg_left cap hw]

end PeriodicFlow
