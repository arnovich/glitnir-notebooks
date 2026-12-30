import PeriodicFlow.CubicPath
import PeriodicFlow.OrderEarly
import PeriodicFlow.OrderGeometry

/-! A free cubic correction cannot lower the endpoint mass enough for
a restart when the leading mode still has mass at least 33/16. The
accumulated error pays for the part of that correction exceeding the
mixed flux. -/
namespace PeriodicFlow

private theorem recover_mass {X Y : Spectrum} (sx : Summable fun k => ‖X k‖)
    (sy : Summable fun k => ‖Y k‖) : mass X ≤ mass Y + mass (Y - X) := by
  have bound := (mass_add Y (-(Y-X)) sy (sy.of_norm.sub sx.of_norm).neg.norm).2
  rw [← sub_eq_add_neg, sub_sub_cancel, show mass (-(Y-X)) = mass (Y-X) by
    simp only [mass, Pi.neg_apply, norm_neg]] at bound
  exact bound

private theorem cubic_weight {t : ℝ} (ht : 0 ≤ t) : t^2 * Real.exp (-3*t) ≤ 1/9 := by
  have lower := support_exp_lower (c := 3*t/2) 2 (by decide) (by positivity)
  norm_num only [Nat.cast_ofNat] at lower
  have linear : 3*t ≤ Real.exp (3*t/2) := by
    linarith only [lower, sq_nonneg (1-3*t/4)]
  have square := pow_le_pow_left₀ (by positivity) linear 2
  rw [pow_two (Real.exp _), ← Real.exp_add, show 3*t/2 + 3*t/2 = 3*t by ring] at square
  rw [show -3*t = -(3*t) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 9)]
  linarith only [square]

theorem cubic_endpoint {S T : Finset RefGrid} {A B P : Spectrum} {m l t r : ℝ}
    (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ S, B k = 0) (sp : ∀ k ∉ T, P k = 0)
    (la : supportLap A = A) (lb : supportLap B = (2:ℝ) • B) (ma : mass A = m)
    (upper : mass (drivenCross A B) ≤ 1) (hl : mass (drivenCross A B - (2:ℝ) • P) ≤ l)
    (ht : 0 ≤ t) (paid : l * (t^2 * Real.exp (-3*t)) / 2 ≤ r)
    (cases : 2 ≤ r ∨ 33/16 ≤ m * Real.exp (-t)) :
    2 ≤ r + mass (cubicPath A B P t) := by
  rcases cases with large | early
  · exact large.trans (le_add_of_nonneg_right (mass_nonneg _))
  have scaled (c : ℝ) : Summable fun k => ‖(c • P) k‖ :=
    summable_of_ne_finset_zero (s := T) fun k hk => by simp [sp k hk]
  have size := (recover_mass (scaled 2) (driven_cross_series sa sb)).trans (add_le_add upper hl)
  rw [mass_scale P (by norm_num : (0:ℝ) ≤ 2)] at size
  have nonneg := mul_nonneg (sq_nonneg t) (Real.exp_pos (-3*t)).le
  have correction := scaled (t^2 * Real.exp (-3*t))
  have driven : Summable fun k => ‖drivenPath A B t k‖ :=
    summable_of_ne_finset_zero (s := S) fun k hk => by simp [drivenPath, sa k hk, sb k hk]
  have floor := driven_floor sa sb la lb t
  rw [ma] at floor
  have bound := recover_mass driven (mass_add _ _ driven correction).1
  rw [add_sub_cancel_left, mass_scale P nonneg] at bound
  unfold cubicPath
  linarith only [early, floor, bound, mul_le_mul_of_nonneg_left size nonneg, paid, cubic_weight ht]

end PeriodicFlow
