import PeriodicFlow.InitialSpectrum

/-! Free heat evolution of two velocity shells. The variable in the evolution
equation divides velocity by frequency, hence a factor one half on shell two. -/

noncomputable section
namespace PeriodicFlow
open Set

def dualHeat (a b : Spectrum) (s : ℝ) := heat a s + heat b (4 * s)

def dualBase (a b : Spectrum) (s : ℝ) :=
  heat a s + (1 / 2 : ℝ) • heat b (4 * s)

variable {a b : Spectrum}

theorem dual_velocity (sa : ∀ k, a k ≠ 0 → frequency k = 1)
    (sb : ∀ k, b k ≠ 0 → frequency k = 2) (s : ℝ) :
    velocity frequency (dualBase a b s) = dualHeat a b s := by
  funext k
  have ea := congrFun (heat_velocity frequency a sa s) k
  rw [velocity] at ea
  have eb : frequency k • (1 / 2 : ℝ) • heat b (4 * s) k = heat b (4 * s) k := by
    by_cases h : b k = 0
    · simp [heat, h]
    rw [sb k h, smul_smul, mul_one_div, div_self (by norm_num), one_smul]
  rw [velocity, dualBase, Pi.add_apply, Pi.smul_apply, smul_add, eb, dualHeat, Pi.add_apply, ea]

theorem dual_initial (sa : ∀ k, a k ≠ 0 → frequency k = 1)
    (sb : ∀ k, b k ≠ 0 → frequency k = 2) (w : Spectrum) :
    inverseWeight (a + b + w) - dualBase a b 0 = inverseWeight w := by
  funext k
  have ea : (frequency k)⁻¹ • a k = a k := by
    by_cases h : a k = 0
    · simp [h]
    rw [sa k h, inv_one, one_smul]
  have eb : (frequency k)⁻¹ • b k = (1 / 2 : ℝ) • b k := by
    by_cases h : b k = 0
    · simp [h]
    rw [sb k h, one_div]
  simp only [inverseWeight, dualBase, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, heat, mul_zero,
    neg_zero, Real.exp_zero, one_smul, smul_add, ea, eb, add_sub_cancel_left]

theorem dual_lap (sa : ∀ k, a k ≠ 0 → frequency k = 1)
    (sb : ∀ k, b k ≠ 0 → frequency k = 2) (s : ℝ) (k : RefGrid) :
    (frequency k ^ 2) • dualBase a b s k = heat a s k + (2 : ℝ) • heat b (4 * s) k := by
  rw [dualBase, Pi.add_apply, smul_add, heat_lap frequency a sa, Pi.smul_apply]
  by_cases h : b k = 0
  · simp [heat, h]
  rw [sb k h, smul_smul, show (2 : ℝ) ^ 2 * (1 / 2) = 2 by norm_num]

theorem dual_heat_deriv (sa : ∀ k, a k ≠ 0 → frequency k = 1)
    (sb : ∀ k, b k ≠ 0 → frequency k = 2) (s : ℝ) (k : RefGrid) :
    HasDerivAt (fun t => dualBase a b t k) (-((frequency k ^ 2) • dualBase a b s k)) s := by
  have lo : HasDerivAt (fun t => heat a t k) (-(heat a s k)) s := by
    simpa [heat] using ((hasDerivAt_id' s).neg.exp.smul_const (a k))
  have hi : HasDerivAt (fun t => (1 / 2 : ℝ) • heat b (4 * t) k)
      (-((2 : ℝ) • heat b (4 * s) k)) s := by
    have d := ((((hasDerivAt_id' s).const_mul 4).neg.exp).const_mul (1 / 2)).smul_const (b k)
    simp only [Pi.neg_apply, mul_one] at d
    rw [show (1 / 2 : ℝ) * (Real.exp (-(4 * s)) * -4) = -(2 * Real.exp (-(4 * s))) by ring,
      neg_smul] at d
    simp only [heat, smul_smul]
    exact d
  rw [dual_lap sa sb, neg_add]
  exact lo.add hi

private theorem scaled_high (b : Spectrum) (hb : Summable fun k => ‖b k‖) (T c : ℝ) :
    Regular T (fun s => c • heat b (4 * s)) := by
  refine ⟨?_, fun k => ‖c‖ * ‖b k‖, fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _),
    hb.mul_left _, ?_⟩
  · intro k
    simp only [Pi.smul_apply, heat]
    have hc : Continuous (fun t : ℝ => Real.exp (-(4 * t))) := by fun_prop
    exact ((continuous_const (y := c)).smul (hc.smul (continuous_const (y := b k)))).continuousOn
  intro s hs k
  rw [Pi.smul_apply, norm_smul, heat, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (by norm_num) hs.1)))) (norm_nonneg _)

theorem dual_base_regular (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    (T : ℝ) : Regular T (dualBase a b) :=
  (Regular.heatFlow a ha T).add (scaled_high b hb T (1 / 2))

theorem dual_lap_regular (sa : ∀ k, a k ≠ 0 → frequency k = 1)
    (sb : ∀ k, b k ≠ 0 → frequency k = 2)
    (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖) (T : ℝ) :
    Regular T (fun s k => (frequency k ^ 2) • dualBase a b s k) := by
  simp only [dual_lap sa sb]
  exact (Regular.heatFlow a ha T).add (scaled_high b hb T 2)

end PeriodicFlow
