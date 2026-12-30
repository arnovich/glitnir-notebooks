import PeriodicFlow.LadderUnit

/-! Exact center size and response size for either sign of each amplitude.
The forcing bounds depend only on the monomial |a|² |b|. -/
namespace PeriodicFlow

theorem ladder_mass (a b : ℝ) : mass (ladderCenter a b) = |a|+|b| := by
  rw [mass,tsum_eq_sum (s := ladderAxes)]
  · simp +decide [ladderAxes,ladderCenter,axisWave,axisMode,EuclideanSpace.single,
      Finset.insert_union,Finset.singleton_union]
    ring
  intro k hk
  rw [(ladder_support a b).1 k hk,norm_zero]

private theorem scale_mass (v : Spectrum) (c : ℝ) : mass (c • v) = |c| * mass v := by
  simp only [mass,Pi.smul_apply,norm_smul,Real.norm_eq_abs,tsum_mul_left]

theorem ladder_size (a b : ℝ) : mass (velocity frequency (ladderResponse a b)) = |a*b| := by
  rw [ladder_response,order_vel_scale,scale_mass,ladder_unit_size,mul_one]

theorem ladder_mixed {a b : ℝ} (low : 1/2 ≤ |a|^2*|b|) (high : |a|^2*|b| ≤ 1) :
    1/3 ≤ mass (drivenCross (ladderCenter a b) (ladderResponse a b)) ∧
    mass (drivenCross (ladderCenter a b) (ladderResponse a b)) ≤ 1 := by
  rw [ladder_scale,scale_mass,abs_mul,abs_pow]
  obtain ⟨floor,cap⟩ := ladder_unit_bounds
  constructor
  · exact (show (1:ℝ)/3 ≤ 1/2*(2/3) by norm_num).trans
      (mul_le_mul low floor (by norm_num) (by positivity))
  exact (mul_le_mul high cap (mass_nonneg _) (by norm_num)).trans (by norm_num)

theorem ladder_shells (a b : ℝ) (k : RefGrid)
    (nz : drivenCross (ladderCenter a b) (ladderResponse a b) k ≠ 0) :
    frequency k ^ 2 = 1 ∨ frequency k ^ 2 = 5 := by
  apply ladder_unit_shells
  intro h
  exact nz (by rw [ladder_scale,Pi.smul_apply,h,smul_zero])

theorem ladder_laps (a b : ℝ) :
    supportLap (ladderCenter a b) = ladderCenter a b ∧
    supportLap (ladderResponse a b) = (2:ℝ) • ladderResponse a b := by
  constructor
  · funext k
    by_cases zero : ladderCenter a b k = 0
    · simp [supportLap,zero]
    have unit : frequency k = 1 := by
      by_cases h : axisWave 0 1 1 a k = 0
      · have nz : axisWave 1 2 1 b k ≠ 0 := by simpa [ladderCenter,h] using zero
        simpa using axis_support _ _ _ _ (by decide) k nz
      simpa using axis_support _ _ _ _ (by decide) k h
    simp [supportLap,unit]
  rw [ladder_response]
  funext k
  have h := congrFun ladder_unit_lap k
  simp only [supportLap,Pi.smul_apply] at h ⊢
  rw [smul_comm (frequency k ^ 2),h,smul_comm]

end PeriodicFlow
