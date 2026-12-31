import PeriodicFlow.LogObstruction

/-! Project the larger Galerkin solution before comparing it to the smaller
one. The initial difference on the common modes is zero. Only the change
in flux can force a difference on those modes. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def bandLow (N : ℝ) (u z : ℝ → Spectrum) (s : ℝ) : Spectrum :=
  logProject N (u s) - z s

variable {N K T t : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

private theorem band_low_project (N : ℝ) (reg : Regular T u) :
    Regular T (fun s => logProject N (u s)) := by
  apply log_regular_on (N := N)
  · intro k
    by_cases keep : frequency k ≤ N
    · simp only [logProject,ite_eq_left keep]
      exact reg.cont k
    simp only [logProject,ite_eq_right keep]
    exact continuousOn_const
  intro _ _ _ outside
  exact ite_eq_right (not_le.mpr outside)

theorem band_low_regular (low : LogCut N T Z z g) (high : LogCut K T Z u f) :
    Regular T (bandLow N u z) :=
  (band_low_project N high.path.reg).sub low.path.reg

theorem band_low_lap (low : LogCut N T Z z g) (high : LogCut K T Z u f) :
    Regular T (fun s k => frequency k ^ 2 • bandLow N u z s k) := by
  convert (band_low_project N high.path.lap).sub low.path.lap using 1
  funext s k
  by_cases keep : frequency k ≤ N <;>
    simp [bandLow,logProject,keep,smul_sub]

private theorem band_low_deriv (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun r => bandLow N u z r k)
      (bandLow N f g s k - frequency k ^ 2 • bandLow N u z s k) s := by
  have proj : HasDerivAt (fun r => logProject N (u r) k)
      (logProject N (f s) k - frequency k ^ 2 • logProject N (u s) k) s := by
    by_cases keep : frequency k ≤ N
    · simp only [logProject,ite_eq_left keep]
      exact high.path.eqn k s hs
    simpa [logProject,keep] using hasDerivAt_const s (0 : RefSpace)
  convert proj.sub (low.path.eqn k s hs) using 1
  · funext r
    rfl
  simp only [bandLow,Pi.sub_apply,smul_sub]
  abel

private theorem band_low_source (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (nested : N ≤ K) (ht : t ∈ Icc (0:ℝ) T) :
    mass (bandLow N f g t) ≤ (logSize u t + logSize z t) / 2 *
      mass (velocity frequency (u t - z t)) := by
  have diff : velocity frequency (u t - z t) =
      velocity frequency (u t) - velocity frequency (z t) := by
    funext k
    simp only [velocity,Pi.sub_apply,smul_sub]
  rw [diff]
  refine le_trans ?_ (flux_difference _ _ ref_direction_unit (high.path.vel.series t ht)
    (low.path.vel.series t ht) ((high.path.vel.sub low.path.vel).series t ht))
  have force := (band_low_project N high.path.forcing).sub low.path.forcing
  have full := (high.path.vel.accel refDirection ref_direction_unit).sub
    (low.path.vel.accel refDirection ref_direction_unit)
  refine (force.series t ht).tsum_le_tsum (fun k => ?_) (full.series t ht)
  by_cases keep : frequency k ≤ N
  · simp [bandLow,logProject,keep,keep.trans nested,high.source t ht,low.source t ht]
  simp [bandLow,logProject,keep,low.source t ht]

/-- Every closed prefix admits a common-mode balance without an initial
error or a contribution from the omitted modes of the smaller flux. -/
theorem band_low_balance (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (nested : N ≤ K) (ht : t ∈ Icc (0:ℝ) T) :
    mass (bandLow N u z t) + (∫ s in (0:ℝ)..t, drag frequency (bandLow N u z s)) ≤
      ∫ s in (0:ℝ)..t, (logSize u s + logSize z s) / 2 *
        mass (velocity frequency (u s - z s)) := by
  have force : Regular T (bandLow N f g) :=
    (band_low_project N high.path.forcing).sub low.path.forcing
  have bal := spectral_balance frequency _ _ (band_low_regular low high) force
    (band_low_lap low high) (band_low_deriv low high) t ht
  have init : bandLow N u z 0 = 0 := by
    funext k
    by_cases keep : frequency k ≤ N
    · simp [bandLow,logProject,keep,keep.trans nested,high.init,low.init]
    simp [bandLow,logProject,keep,low.init]
  rw [init,show mass (0 : Spectrum) = 0 by simp [mass],zero_add] at bal
  have vel : Regular T (fun s => velocity frequency (u s - z s)) := by
    convert high.path.vel.sub low.path.vel using 1
    funext s k
    simp only [velocity,Pi.sub_apply,smul_sub]
  have major : ContinuousOn (fun s => (logSize u s + logSize z s) / 2 *
      mass (velocity frequency (u s - z s))) (Icc 0 T) :=
    ((high.path.vel.total.add low.path.vel.total).div_const 2).mul vel.total
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  exact bal.trans (intervalIntegral.integral_mono_on ht.1
    ((force.total.mono sub).intervalIntegrable_of_Icc ht.1)
    ((major.mono sub).intervalIntegrable_of_Icc ht.1)
    (fun _ hs => band_low_source low high nested (sub hs)))

end PeriodicFlow
