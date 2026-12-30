import PeriodicFlow.ResidenceFlux

/-! A logarithmic weight on the number of outputs can be paid from
enstrophy and a fraction of the palinstrophy. The constants are independent
of the Fourier cutoff and the size of the solution. -/
noncomputable section
namespace PeriodicFlow
open Set

def crowdLog (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) : ℝ :=
  ∑ q ∈ (log_finite N).toFinset,
    frequency q ^ 2 * Real.log (1 + frequency q ^ 2) * ‖velocity frequency (u t) q‖ ^ 2

def crowdFactor (B : ℝ) : ℝ := 4 * B * (2 + Real.log (1 + 16 * B))

theorem crowd_factor_nonneg {B : ℝ} (hb : 0 ≤ B) : 0 ≤ crowdFactor B := by
  have h := Real.log_nonneg (show 1 ≤ 1 + 16 * B by linarith)
  unfold crowdFactor
  positivity

theorem crowd_log_nonneg (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) : 0 ≤ crowdLog N u t := by
  refine Finset.sum_nonneg fun q _ => ?_
  have h := Real.log_nonneg (le_add_of_nonneg_right (a := (1:ℝ)) (sq_nonneg (frequency q)))
  positivity

theorem crowd_log_cont {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) : ContinuousOn (crowdLog (2^n) u) (Icc 0 T) :=
  continuousOn_finsetSum _ fun q _ => continuousOn_const.mul ((cut.path.vel.cont q).norm.pow 2)

/-- Take a tangent to the logarithm at a scale depending on the total
enstrophy Y. The slope leaves a uniform reserve even for large B. -/
private theorem crowd_log_scale {B Y : ℝ} (hb : 0 ≤ B) (hy : 0 ≤ Y) (x : ℝ) :
    4 * B * Real.log (1 + x ^ 2) ≤
      crowdFactor B * (1 + Real.log (1 + Y)) + x ^ 2 / (4 * (1 + Y)) := by
  let C := 1 + 16 * B
  have hc : 1 ≤ C := by unfold C; linarith
  have cp : 0 < C := zero_lt_one.trans_le hc
  have cy : 1 ≤ C * (1 + Y) := one_le_mul_of_one_le_of_one_le hc (by linarith)
  have tangent := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (1 + x ^ 2) / (C * (1 + Y)))
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul cp.ne' (by positivity)] at tangent
  have slope : (1 + x ^ 2) / (C * (1 + Y)) - 1 ≤ x ^ 2 / (C * (1 + Y)) := by
    rw [add_div]
    linarith only [(div_le_one (by positivity : 0 < C * (1 + Y))).mpr cy]
  have logY := Real.log_nonneg (show 1 ≤ 1 + Y by linarith)
  have term : Real.log (1 + x ^ 2) ≤
      (2 + Real.log C) * (1 + Real.log (1 + Y)) + x ^ 2 / (C * (1 + Y)) := by
    linarith only [tangent,slope,logY,mul_nonneg (Real.log_nonneg hc) logY]
  refine (mul_le_mul_of_nonneg_left term (by positivity : 0 ≤ 4 * B)).trans ?_
  rw [mul_add,← mul_assoc (4 * B) (2 + Real.log C)]
  apply add_le_add le_rfl
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold C
  linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + Y by positivity)]

theorem crowd_log_bound (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) {B : ℝ} (hb : 0 ≤ B) :
    let Y := viscRate N u t
    4 * B * crowdLog N u t ≤ crowdFactor B * (1 + Real.log (1 + Y)) * Y +
      residenceViscosity N u t / (4 * (1 + Y)) := by
  intro Y
  have hy : 0 ≤ Y := visc_rate_nonneg _ _ _
  let D := crowdFactor B * (1 + Real.log (1 + Y))
  change 4 * B * crowdLog N u t ≤ D * viscRate N u t + residenceViscosity N u t / (4 * (1 + Y))
  rw [crowdLog,viscRate,residenceViscosity,Finset.mul_sum,Finset.mul_sum,
    Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have le := mul_le_mul_of_nonneg_right (crowd_log_scale hb hy (frequency q))
    (mul_nonneg (sq_nonneg (frequency q)) (sq_nonneg ‖velocity frequency (u t) q‖))
  unfold D
  convert le using 1 <;> ring

end PeriodicFlow
