import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LipidTiming.Increases

/-! # The joint timing and source bound

Here D bounds the ratio of inflow densities and H bounds the change
in a source coordinate. The mean ratio cannot exceed their combined
factor. The pointwise excess is an exact sum of nonnegative terms.
-/

namespace LipidTiming
noncomputable section

def trade (D H : ℝ) : ℝ := (D*H + 1)/(D+H)

theorem local_trade {D H l f g z : ℝ}
    (a : f ≤ D*g) (b : g ≤ D*f) (lo : l ≤ z) (hi : z ≤ H*l) (hH : 0 ≤ H) :
    (D+H)*(f*z) - (D*H+1)*(g*z) ≤ H*(D+1)*l*(f-g) := by
  linarith only [
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr hi),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr a) hH) (sub_nonneg.mpr lo)]

end
end LipidTiming
