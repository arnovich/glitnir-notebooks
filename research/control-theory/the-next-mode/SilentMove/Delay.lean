import SilentMove.Resonance

/-! # What can extra time buy?

An exact optimizer is interesting, but a small delay may change its residual.
The displacement estimate below charges the loss of distance at fixed time.
-/
noncomputable section
namespace SilentMove
open Real MeasureTheory Set

def price (n : ℕ) (a : ℝ) :=
  (1 + cos a) * sin (n*a) - sin a * cos (n*a)

variable {u : ℝ → ℝ} {a D T : ℝ} {n : ℕ}

private theorem budget (hn : 0 < n) (ha : 0 < a) (hp : (n:ℝ)*a < π)
    (hu : Command (duration a) u) :
    (∫ t in (0:ℝ)..turn, (cos a - cos t) * penalty n a u t) =
       sin a * (cos (n*a)*(turn-2*(n*a)-distance u) + 2*sin (n*a) + C u n) := by
  let v := comb n (n*a)
  have hv := (matching hn hp.le).integrable
  have hc : ContinuousOn (fun t => cos (n*t)) window := by fun_prop
  have hs : EqOn (fun t => (cos a - cos t) * penalty n a u t)
      (fun t => sin a * (cos (n*a) * (v t - u t) - v t * cos (n*t) + u t * cos (n*t))) window := by
    intro t ht
    rw [window,uIcc_of_le two_pi_pos.le] at ht
    simp only [pointwise hn ha hp hu ht, v]
    linear_combination (comb n (n*a) t - u t) * factor hn a t
  rw [intervalIntegral.integral_congr hs,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hv.sub hu.integrable).const_mul _).sub
      (hv.mul_continuousOn hc)) (hu.integrable.mul_continuousOn hc),
    intervalIntegral.integral_sub ((hv.sub hu.integrable).const_mul _) (hv.mul_continuousOn hc),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hv hu.integrable]
  change sin a * (cos (n*a) * (distance v - distance u) - C v n + C u n) = _
  unfold v
  rw [comb_distance hn (by positivity) hp.le,comb_next hn (by positivity) hp.le]
  ring

/-- An upper bound for the next mode's signed position at any admissible
distance. It is exact at the maximal distance for this window. -/
theorem delay (hn : 0 < n) (ha : 0 < a) (hp : (n:ℝ)*a < π)
    (hu : Command (duration a) u) (hq : Quiet n u) :
    sin a * (C u n + 2*sin (n*a)) ≤ price n a * (turn-2*(n*a)-distance u) := by
  have hi := penalty_int hn hp hu
  have h := intervalIntegral.integral_mono_on two_pi_pos.le
    (hi.continuousOn_mul (g := fun t => cos a - cos t) (by fun_prop))
    (hi.const_mul (1+cos a)) (by
      intro t _
      exact mul_le_mul_of_nonneg_right (by linarith [neg_one_le_cos t])
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [budget hn ha hp hu,intervalIntegral.integral_const_mul,deficit hn ha hp hu,
    silent_leakage hu.integrable hq] at h
  unfold price
  linarith

end SilentMove
