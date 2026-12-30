import PeriodicFlow.BandDistance
import PeriodicFlow.BandLow

/-! A signed comparison. Above the smaller cutoff the gain in absolute
mass is exact. Only the difference on common modes can reduce it. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N K T t c : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

private theorem shared_velocity (low : LogCut N T Z z g) (high : LogCut K T Z u f) :
    Regular T (fun s => velocity frequency (bandLow N u z s)) := by
  apply log_regular_on (N := N)
  · intro k
    exact ((band_low_regular low high).cont k).const_smul (frequency k)
  intro s hs k hk
  simp [velocity,bandLow,logProject,not_le.mpr hk,low.support s hs k hk]

private theorem retain_gain (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (ht : t ∈ Icc (0:ℝ) T) :
    mass (velocity frequency (u t - z t)) + logSize z t ≤
      logSize u t + 2 * mass (velocity frequency (bandLow N u z t)) := by
  have v := (band_velocity low high).series t ht
  have l := low.path.vel.series t ht
  have h := high.path.vel.series t ht
  have d := (shared_velocity low high).series t ht
  unfold logSize mass
  rw [← v.tsum_add l, ← tsum_mul_left, ← h.tsum_add (d.mul_left 2)]
  refine (v.add l).tsum_le_tsum (fun k => ?_) (h.add (d.mul_left 2))
  by_cases keep : frequency k ≤ N
  · simp only [bandLow,logProject,ite_eq_left keep,velocity,Pi.sub_apply,smul_sub]
    have cmp := norm_le_norm_sub_add (frequency k • z t k) (frequency k • u t k)
    rw [norm_sub_rev] at cmp
    linarith only [cmp]
  simp [velocity,bandLow,logProject,keep,low.support t ht k (not_le.mp keep)]

/-- The common-mode allowance decreases with accumulated dissipation J.
Integrating (D - J) J' saves a factor of two over a constant allowance. -/
private theorem shared_limit {v y : ℝ → ℝ} {D : ℝ} (ht : 0 ≤ T)
    (cv : ContinuousOn v (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (bound : ∀ s ∈ Icc (0:ℝ) T, v s ^ 2 ≤ (D - ∫ r in (0:ℝ)..s, y r) * y s) :
    (∫ s in (0:ℝ)..T, v s ^ 2) ≤ D^2/2 := by
  let J := fun s => ∫ r in (0:ℝ)..s, y r
  let F := fun s => D * J s - J s ^ 2 / 2
  let f := fun s => (D - J s) * y s
  have cj : ContinuousOn J (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (cy.intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rwa [uIcc_of_le ht] at h
  have cF : ContinuousOn F (Icc 0 T) :=
    (cj.const_mul D).sub ((cj.pow 2).div_const 2)
  have cf : ContinuousOn f (Icc 0 T) :=
    (continuousOn_const.sub cj).mul cy
  have deriv (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) : HasDerivAt F (f s) s := by
    have d : HasDerivAt J (y s) s := intervalIntegral.integral_hasDerivAt_right
      ((cy.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((cy.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (cy.continuousAt (Icc_mem_nhds hs.1 hs.2))
    convert (d.const_mul D).sub ((d.pow 2).div_const 2) using 1
    ring
  have i := cf.intervalIntegrable_of_Icc (μ := volume) ht
  refine le_trans (intervalIntegral.integral_mono_on ht
    ((cv.pow 2).intervalIntegrable_of_Icc ht) i bound) ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht cF deriv i,
    show F 0 = 0 by simp [F,J],sub_zero]
  unfold F
  linarith only [sq_nonneg (D - J T)]

/-- A bound on the joint cost controls the fraction of the discrepancy
which may be spent altering the shared modes, uniformly in both radii. -/
theorem band_signed (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (nested : N ≤ K) (ht : 0 ≤ T) (hc : 0 < c) (budget : bandCost u z T ≤ 2*c^2) :
    2*(1-2*c) * bandDistance u z T ≤ logBudget u T - logBudget z T := by
  let D := bandDistance u z T
  let m := bandMean u z
  let v := fun s => mass (velocity frequency (u s - z s))
  let d := fun s => mass (velocity frequency (bandLow N u z s))
  rcases (band_distance_nonneg u z ht).eq_or_lt with zero|pos
  · have gap := band_gap low high ht
    rw [← zero] at gap ⊢
    linarith only [(abs_le.mp gap).1]
  have modes := low_modes (band_low_regular low high) (shared_velocity low high)
    (band_low_lap low high)
  have shared : (∫ s in (0:ℝ)..T, d s ^ 2) ≤ D^2/2 := by
    apply shared_limit ht modes.speed modes.drag
    intro s hs
    have step := (band_low_balance low high nested hs).trans (band_distance_prefix low high hs)
    exact (modes.interp s hs).trans
      (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr step) (drag_nonneg _ _))
  have point (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      (2*c*D)*(m s*v s) ≤ (c*D)*(logSize u s ^ 2 - logSize z s ^ 2) +
        ((m s)^2 * D^2 + (4*c^2) * d s ^ 2) := by
    have gain := mul_le_mul_of_nonneg_left (retain_gain low high hs)
      (mul_nonneg (mul_pos hc pos).le (band_mean_nonneg u z s))
    have cross := sq_nonneg (m s*D - 2*c*d s)
    dsimp only [m,bandMean,v,d,D] at gain cross ⊢
    linarith only [gain,cross]
  have cm : ContinuousOn m (Icc 0 T) := band_mean_cont low high
  have iv : IntervalIntegrable (fun s => m s * v s) volume 0 T :=
    (cm.mul (band_velocity low high).total).intervalIntegrable_of_Icc ht
  have im : IntervalIntegrable (fun s => m s ^ 2) volume 0 T :=
    (cm.pow 2).intervalIntegrable_of_Icc ht
  have id2 : IntervalIntegrable (fun s => d s ^ 2) volume 0 T :=
    (modes.speed.pow 2).intervalIntegrable_of_Icc ht
  have ia : IntervalIntegrable (fun s => logSize u s ^ 2) volume 0 T :=
    (high.path.vel.total.pow 2).intervalIntegrable_of_Icc ht
  have ib : IntervalIntegrable (fun s => logSize z s ^ 2) volume 0 T :=
    (low.path.vel.total.pow 2).intervalIntegrable_of_Icc ht
  have cmp := intervalIntegral.integral_mono_on ht (iv.const_mul (2*c*D))
    (((ia.sub ib).const_mul (c*D)).add ((im.mul_const (D^2)).add (id2.const_mul (4*c^2))))
    point
  rw [intervalIntegral.integral_add ((ia.sub ib).const_mul (c*D))
      ((im.mul_const (D^2)).add (id2.const_mul (4*c^2))),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ia ib,
    intervalIntegral.integral_add (im.mul_const (D^2)) (id2.const_mul (4*c^2)),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul] at cmp
  change (2*c*D)*D ≤ (c*D)*(logBudget u T - logBudget z T) +
    (bandCost u z T * D^2 + (4*c^2)*(∫ s in (0:ℝ)..T, d s ^ 2)) at cmp
  change 2*(1-2*c)*D ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < c*D from mul_pos hc pos)
  linarith only [cmp,mul_le_mul_of_nonneg_right budget (sq_nonneg D),
    mul_le_mul_of_nonneg_left shared (sq_nonneg c)]

end PeriodicFlow
