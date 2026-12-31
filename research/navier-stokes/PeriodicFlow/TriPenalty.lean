import PeriodicFlow.FrequencySplit
import PeriodicFlow.TriConvolution

/-! Absorb a uniform relative error in the absolute triad sum at the cost
of a quartic correction to the cubic enstrophy estimate. -/
namespace PeriodicFlow

/-- Completing a square costs half the viscosity. The other half pays
for the velocity mass at scale four times the squared error times enstrophy. -/
theorem tri_penalty {n : ℕ} {T t δ : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (ht : t ∈ Set.Icc (0:ℝ) T) :
    let S := (log_finite (2^n)).toFinset
    let v := velocity frequency (z t)
    2 * (∑ k ∈ S, ∑ q ∈ S, δ * frequency k ^ 2 *
      (‖v k‖ * (‖v (k-q)‖ * (frequency q * ‖v q‖)))) ≤
        residenceViscosity (2^n) z t + 4000000 * δ ^ 4 * viscRate (2^n) z t ^ 3 := by
  intro S v
  let C := fun k => ∑ q ∈ S, ‖v (k-q)‖ * (frequency q * ‖v q‖)
  have off (k : RefGrid) (hk : k ∉ S) : v k = 0 := by
    have out := lt_of_not_ge (fun h : frequency k ≤ 2^n => hk ((log_finite _).mem_toFinset.mpr h))
    simp [v, velocity, cut.support t ht k out]
  have conv : (∑ k ∈ S, C k ^ 2) ≤ logSize z t ^ 2 * viscRate (2^n) z t :=
    tri_convolution S off
  refine le_trans (b := residenceViscosity (2^n) z t / 2 + 2 * δ ^ 2 * ∑ k ∈ S, C k ^ 2) ?_ ?_
  · unfold residenceViscosity
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change 2 * (δ * frequency k ^ 2 * (‖v k‖ * C k)) ≤
      frequency k ^ 4 * ‖v k‖ ^ 2 / 2 + 2 * δ ^ 2 * C k ^ 2
    linarith only [sq_nonneg (frequency k ^ 2 * ‖v k‖ - 2 * δ * C k)]
  have scale := rise_absorb cut ht
    (mul_nonneg (show 0 ≤ 4 * δ ^ 2 by positivity) (visc_rate_nonneg (2^n) z t))
  linarith only [scale, mul_le_mul_of_nonneg_left conv (sq_nonneg δ)]

end PeriodicFlow
