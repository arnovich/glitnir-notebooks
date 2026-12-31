import PeriodicFlow.BandDistance

/-! The squared velocity discrepancy has no weight from either budget.
Young's inequality compares successive budgets with a freely chosen positive
parameter, without a smallness assumption on the initial spectrum. -/
noncomputable section
namespace PeriodicFlow
open MeasureTheory

def bandSquare (u z : ℝ → Spectrum) (T : ℝ) :=
  ∫ s in (0:ℝ)..T, mass (velocity frequency (u s - z s)) ^ 2

variable {N K T i : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

theorem band_square_step (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (ht : 0 ≤ T) (hi : 0 < i) :
    2*i * logBudget u T ≤ (2*i+1)*logBudget z T + (2*i)*(2*i+1) * bandSquare u z T := by
  have a : IntervalIntegrable (fun s => logSize u s ^ 2) volume 0 T :=
    (high.path.vel.total.pow 2).intervalIntegrable_of_Icc ht
  have b : IntervalIntegrable (fun s => logSize z s ^ 2) volume 0 T :=
    (low.path.vel.total.pow 2).intervalIntegrable_of_Icc ht
  have d : IntervalIntegrable (fun s => mass (velocity frequency (u s - z s)) ^ 2)
      volume 0 T := ((band_velocity low high).total.pow 2).intervalIntegrable_of_Icc ht
  have ib := b.const_mul (2*i+1)
  have idiff := d.const_mul ((2*i)*(2*i+1))
  unfold logBudget bandSquare
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ib idiff]
  refine intervalIntegral.integral_mono_on ht (a.const_mul (2*i)) (ib.add idiff) ?_
  intro s hs
  let v := mass (velocity frequency (u s - z s))
  have cmp := sim_mass_error (high.path.vel.series s hs) (low.path.vel.series s hs) le_rfl
  have eq : velocity frequency (u s - z s) =
      velocity frequency (u s) - velocity frequency (z s) := by
    funext k
    simp only [velocity,Pi.sub_apply,smul_sub]
  rw [← eq] at cmp
  change |logSize u s - logSize z s| ≤ v at cmp
  have cap : logSize u s ≤ logSize z s + v := by linarith only [(abs_le.mp cmp).2]
  have sq : logSize u s ^ 2 ≤ (logSize z s + v) ^ 2 := pow_le_pow_left₀ (mass_nonneg _) cap 2
  change 2*i * logSize u s ^ 2 ≤ (2*i+1) * logSize z s ^ 2 + (2*i)*(2*i+1) * v ^ 2
  linarith only [mul_le_mul_of_nonneg_left sq hi.le, sq_nonneg (logSize z s - 2*i*v)]

theorem band_square_bound (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (ht : 0 ≤ T) : bandSquare u z T ≤ 2 * bandDistance u z T := by
  have d := band_velocity low high
  unfold bandSquare bandDistance
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht ((d.total.pow 2).intervalIntegrable_of_Icc ht)
    ((((band_mean_cont low high).mul d.total).intervalIntegrable_of_Icc ht).const_mul 2) ?_
  intro s hs
  have a := high.path.vel.series s hs
  have b := low.path.vel.series s hs
  have cmp : mass (velocity frequency (u s - z s)) ≤ logSize u s + logSize z s := by
    unfold logSize mass
    rw [← a.tsum_add b]
    refine (d.series s hs).tsum_le_tsum (fun k => ?_) (a.add b)
    simp only [velocity,Pi.sub_apply,smul_sub]
    exact norm_sub_le _ _
  unfold bandMean
  have nn := mass_nonneg (velocity frequency (u s - z s))
  linarith only [mul_le_mul_of_nonneg_right cmp nn]

end PeriodicFlow
