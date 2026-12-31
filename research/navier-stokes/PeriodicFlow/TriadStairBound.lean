import PeriodicFlow.TriadDirection

/-! A unit step with unit amplitudes and the stated work identity loses at
most the reciprocal of the sum of the two squared radii. -/
namespace PeriodicFlow

theorem triad_stair_bound {v : Spectrum} {k q : RefGrid} {n K : ℝ} (hn : 0 < n)
    (size : (2*n)^2 ≤ frequency k^2 + frequency q^2) (pos : 0 < frequency q)
    (inc : frequency q < frequency k) (fit : frequency k ≤ K) (unit : frequency (k-q) = 1)
    (vk : ‖v k‖ = 1) (vp : ‖v (k-q)‖ = 1) (vq : ‖v q‖ = 1) (work : 0 < triExchange v k q)
    (balance : frequency k^2 + frequency q^2 = 2*triExchange v k q * (frequency k^2 - frequency q^2) + 1) :
    0 < (signedWeight K k - signedWeight K q)*triExchange v k q ∧
    1 - 1/(2*n)^2 ≤ triadEfficiency K v k q := by
  have x := pos.trans inc
  have fwd := mul_pos (sub_pos.mpr inc) work
  rw [triadEfficiency,triadDenominator,signed_weight_low fit,signed_weight_low (inc.le.trans fit),
    unit,vk,vp,vq,one_mul,mul_one,mul_one,mul_one,abs_of_pos fwd]
  refine ⟨fwd,?_⟩
  generalize frequency k = r, frequency q = s, triExchange v k q = z at *
  have den : 0 < r^2+s^2 := by positivity
  have low : 1 - 1/(2*n)^2 ≤ 1 - 1/(r^2+s^2) :=
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) size) _
  apply low.trans
  have avg : 2*Real.sqrt (r*s) ≤ r+s := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (r-s)]
  have scale : Real.sqrt (r*s)*(r+s) ≤ r^2+s^2 := by
    linarith only [mul_le_mul_of_nonneg_right avg (show 0 ≤ r+s by positivity),sq_nonneg (r-s)]
  have id : 1 - 1/(r^2+s^2) = 2*z*(r^2-s^2)/(r^2+s^2) := by
    apply (eq_div_iff den.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ den.ne']
    linarith only [balance]
  rw [id,div_le_div_iff₀ den (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left scale fwd.le]
end PeriodicFlow
