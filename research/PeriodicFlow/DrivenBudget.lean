import PeriodicFlow.ExponentialBounds

/-! Exact integral bounds for the resonant response on shells one and two.
The tail primitives vanish at infinity and are nonnegative for nonnegative time. -/
noncomputable section
namespace PeriodicFlow

private def mixedTail (t : ℝ) : ℝ := (1 + 3*t) * Real.exp (-3*t)

private theorem mixed_deriv (t : ℝ) :
    HasDerivAt mixedTail (-9 * t * Real.exp (-3*t)) t := by
  have hp := ((hasDerivAt_id' t).const_mul 3).const_add 1
  have he := ((hasDerivAt_id' t).const_mul (-3)).exp
  convert hp.mul he using 1
  · rfl
  ring

private def costTail (m n t : ℝ) : ℝ :=
  (m^2/4) * Real.exp (-2*t) + (m*n/9) * mixedTail t +
    (n^2/64) * ((1 + 4*t + 8*t^2) * Real.exp (-4*t))

private theorem cost_deriv (m n t : ℝ) :
    HasDerivAt (fun s => -costTail m n s)
      ((m * Real.exp (-t) + n * (t * Real.exp (-2*t))) ^ 2 / 2) t := by
  have d := hasDerivAt_id' t
  have first := ((d.const_mul (-2)).exp).const_mul (m^2/4)
  have middle := (mixed_deriv t).const_mul (m*n/9)
  have poly := ((d.const_mul 4).const_add 1).add ((d.pow 2).const_mul 8)
  have last := (poly.mul ((d.const_mul (-4)).exp)).const_mul (n^2/64)
  convert ((first.add middle).add last).neg using 1
  · rfl
  have exp_n (k : ℕ) : Real.exp (-(k : ℝ)*t) = Real.exp (-t)^k := by
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  have e2 := exp_n 2
  have e3 := exp_n 3
  have e4 := exp_n 4
  norm_num only [Nat.cast_ofNat] at e2 e3 e4
  simp only [e2, e3, e4, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat]
  ring

theorem driven_cost {m n T : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, (m * Real.exp (-t) + n * (t * Real.exp (-2*t))) ^ 2 / 2)
      ≤ m^2/4 + m*n/9 + n^2/64 := by
  have hc : Continuous (fun t => (m * Real.exp (-t) + n * (t * Real.exp (-2*t))) ^ 2 / 2) :=
    by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => cost_deriv m n t)
    (hc.intervalIntegrable _ _), sub_neg_eq_add]
  have tail : 0 ≤ costTail m n T := by
    unfold costTail mixedTail
    positivity
  simpa [costTail, mixedTail] using
    (add_le_of_nonpos_left (a := costTail m n 0) (neg_nonpos.mpr tail))

theorem driven_loss {l T : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, t * Real.exp (-3*t) * l) ≤ l/9 := by
  have deriv (t : ℝ) : HasDerivAt (fun s => -(l/9) * mixedTail s)
      (t * Real.exp (-3*t) * l) t := by
    convert (mixed_deriv t).const_mul (-(l/9)) using 1
    ring
  have hc : Continuous (fun t => t * Real.exp (-3*t) * l) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (hc.intervalIntegrable _ _), show mixedTail 0 = 1 by simp [mixedTail],
    mul_one, sub_neg_eq_add]
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (by unfold mixedTail; positivity))

end PeriodicFlow
