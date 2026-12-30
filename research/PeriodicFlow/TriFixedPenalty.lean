import PeriodicFlow.TrimmedKernel
import PeriodicFlow.TriPenalty

/-! A fixed output-frequency threshold saves half a derivative. This makes
the error integrable against the energy loss after division by one plus
the enstrophy, with no restriction on the enstrophy during the interval. -/
namespace PeriodicFlow

/-- Two applications of Young's inequality at one output frequency.
The cost of the trimmed part vanishes at the zero mode as well. -/
private theorem fixed_row {A η : ℝ} (ha : 0 ≤ A) (he : 0 < η) (f b c : ℝ) :
    2 * (Real.sqrt (Real.sqrt (A / f^2)) * f^2 * (b*c)) ≤
      f^4 * b^2 / 2 + A/2 * η^2 * (f^2 * b^2) + c^2 / η := by
  let δ := Real.sqrt (Real.sqrt (A / f^2))
  have cancel : δ^4 * f^4 = A * f^2 := by
    by_cases zero : f = 0
    · simp [zero]
    unfold δ
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg ha (sq_nonneg _)),pow_mul,sq (f^2),← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ zero)]
  refine le_trans (b := η * (δ * f^2 * b)^2 + c^2 / η) ?_ (add_le_add ?_ le_rfl)
  · change 2 * (δ * f^2 * (b*c)) ≤ _
    rw [← sub_le_iff_le_add',le_div_iff₀ he]
    linarith only [sq_nonneg (η * δ * f^2 * b - c)]
  linarith only [sq_nonneg (f^2 * b - η * δ^2 * f^2 * b),
    congrArg (fun x => η^2 * b^2 * x) cancel]

/-- At scale η = √(1+D), half the viscosity absorbs the output factor.
The remaining half absorbs the convolution by the Fourier mass bound. -/
theorem tri_fixed_penalty {n : ℕ} {T t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (ht : t ∈ Set.Icc (0:ℝ) T) {A : ℝ} (ha : 0 ≤ A) :
    let S := (log_finite (2^n)).toFinset
    let v := velocity frequency (z t)
    2 * (∑ k ∈ S, ∑ q ∈ S, Real.sqrt (Real.sqrt (A / frequency k ^ 2)) *
      frequency k ^ 2 * triKernel v k q) ≤
        residenceViscosity (2^n) z t +
          (1000000 + A/2) * (1 + viscRate (2^n) z t) * viscRate (2^n) z t := by
  intro S v
  let C := fun k => ∑ q ∈ S, ‖v (k-q)‖ * (frequency q * ‖v q‖)
  let D := viscRate (2^n) z t
  let η := Real.sqrt (1 + D)
  have pos : 0 < 1 + D := add_pos_of_pos_of_nonneg zero_lt_one (visc_rate_nonneg _ _ _)
  have he : 0 < η := Real.sqrt_pos.mpr pos
  have eq : η^2 = 1 + D := Real.sq_sqrt pos.le
  have off (k : RefGrid) (hk : k ∉ S) : v k = 0 := by
    have out := lt_of_not_ge (fun h : frequency k ≤ 2^n => hk ((log_finite _).mem_toFinset.mpr h))
    simp [v, velocity, cut.support t ht k out]
  have conv : (∑ k ∈ S, C k ^ 2) ≤ logSize z t ^ 2 * D := tri_convolution S off
  have cost : (∑ k ∈ S, C k ^ 2) / η ≤ logSize z t ^ 2 * η := by
    rw [div_le_iff₀ he,mul_assoc,← sq,eq]
    exact conv.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
  refine le_trans (b := residenceViscosity (2^n) z t / 2 + A/2 * η^2 * D +
    (∑ k ∈ S, C k ^ 2) / η) ?_ ?_
  · unfold residenceViscosity D viscRate triKernel
    rw [Finset.mul_sum,Finset.sum_div,Finset.mul_sum,Finset.sum_div,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum,← Finset.mul_sum]
    exact fixed_row ha he (frequency k) ‖v k‖ (C k)
  have scale := rise_absorb cut ht (show 0 ≤ 2 * η by positivity)
  rw [mul_pow,eq] at scale
  rw [eq]
  linarith only [scale,cost]

end PeriodicFlow
