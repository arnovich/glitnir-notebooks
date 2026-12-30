import PeriodicFlow.BandCompare
import PeriodicFlow.SimIntegral

/-! A weighted distance between two exact velocity trajectories.
Its weight is the mean of their two absolute Fourier sums. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def bandDistance (u z : ℝ → Spectrum) (T : ℝ) :=
  ∫ s in (0:ℝ)..T, bandMean u z s * mass (velocity frequency (u s - z s))

def bandCost (u z : ℝ → Spectrum) (T : ℝ) :=
  ∫ s in (0:ℝ)..T, bandMean u z s ^ 2

variable {N K T t : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

theorem band_mean_nonneg (u z : ℝ → Spectrum) (s : ℝ) : 0 ≤ bandMean u z s :=
  div_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (by norm_num)

theorem band_mean_cont (low : LogCut N T Z z g) (high : LogCut K T Z u f) :
    ContinuousOn (bandMean u z) (Icc 0 T) :=
  (high.path.vel.total.add low.path.vel.total).div_const 2

theorem band_velocity (low : LogCut N T Z z g) (high : LogCut K T Z u f) :
    Regular T (fun s => velocity frequency (u s - z s)) := by
  convert high.path.vel.sub low.path.vel using 1
  funext s k
  simp only [velocity,Pi.sub_apply,smul_sub]

theorem band_distance_prefix (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (ht : t ∈ Icc (0:ℝ) T) : bandDistance u z t ≤ bandDistance u z T :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun s => mul_nonneg (band_mean_nonneg u z s) (mass_nonneg _))
    (((band_mean_cont low high).mul (band_velocity low high).total).intervalIntegrable_of_Icc
      (ht.1.trans ht.2))

theorem band_distance_nonneg (u z : ℝ → Spectrum) (ht : 0 ≤ T) : 0 ≤ bandDistance u z T :=
  intervalIntegral.integral_nonneg ht fun s _ =>
    mul_nonneg (band_mean_nonneg u z s) (mass_nonneg _)

theorem band_cost (low : LogCut N T Z z g) (high : LogCut K T Z u f) (ht : 0 ≤ T) :
    bandCost u z T ≤ (logBudget u T + logBudget z T)/2 := by
  have a : IntervalIntegrable (fun s => logSize u s ^ 2) volume 0 T :=
    (high.path.vel.total.pow 2).intervalIntegrable_of_Icc ht
  have b : IntervalIntegrable (fun s => logSize z s ^ 2) volume 0 T :=
    (low.path.vel.total.pow 2).intervalIntegrable_of_Icc ht
  unfold logBudget
  rw [← intervalIntegral.integral_add a b,← intervalIntegral.integral_div]
  refine intervalIntegral.integral_mono_on ht
    (((band_mean_cont low high).pow 2).intervalIntegrable_of_Icc ht)
    ((a.add b).div_const 2) ?_
  intro s _
  change ((logSize u s + logSize z s)/2)^2 ≤ (logSize u s^2 + logSize z s^2)/2
  linarith only [sq_nonneg (logSize u s - logSize z s)]

theorem band_gap (low : LogCut N T Z z g) (high : LogCut K T Z u f) (ht : 0 ≤ T) :
    |logBudget u T - logBudget z T| ≤ 2 * bandDistance u z T := by
  have a : IntervalIntegrable (fun s => logSize u s ^ 2) volume 0 T :=
    (high.path.vel.total.pow 2).intervalIntegrable_of_Icc ht
  have b : IntervalIntegrable (fun s => logSize z s ^ 2) volume 0 T :=
    (low.path.vel.total.pow 2).intervalIntegrable_of_Icc ht
  unfold logBudget bandDistance
  rw [← intervalIntegral.integral_sub a b,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
  refine intervalIntegral.integral_mono_on ht (a.sub b).abs
    ((((band_mean_cont low high).mul (band_velocity low high).total).intervalIntegrable_of_Icc
      ht).const_mul 2) ?_
  intro s hs
  have cmp := sim_mass_error (high.path.vel.series s hs) (low.path.vel.series s hs) le_rfl
  have eq : velocity frequency (u s - z s) =
      velocity frequency (u s) - velocity frequency (z s) := by
    funext k
    simp only [velocity,Pi.sub_apply,smul_sub]
  rw [← eq] at cmp
  change |logSize u s - logSize z s| ≤ _ at cmp
  have pos : 0 ≤ logSize u s + logSize z s := add_nonneg (mass_nonneg _) (mass_nonneg _)
  rw [sq_sub_sq,abs_mul,abs_of_nonneg pos]
  refine (mul_le_mul_of_nonneg_left cmp pos).trans_eq ?_
  unfold bandMean
  ring

end PeriodicFlow
