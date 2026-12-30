import PeriodicFlow.LogObstruction

/-! Compare two exact Galerkin paths by applying both projections to the
same low-cutoff flux. Only their difference contributes a source term. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def bandDefect (N K : ℝ) (z : ℝ → Spectrum) (s : ℝ) :=
  mass (logProject K (flux refDirection (velocity frequency (z s))) -
    logProject N (flux refDirection (velocity frequency (z s))))

def bandMean (u z : ℝ → Spectrum) (s : ℝ) := (logSize u s + logSize z s) / 2

variable {N K T t : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

theorem band_initial (low : LogCut N T Z z g) (high : LogCut K T Z u f) :
    mass (u 0 - z 0) = mass (logProject K (inverseWeight Z) - logProject N (inverseWeight Z)) := by
  rw [show u 0 = logProject K (inverseWeight Z) from funext high.init,
    show z 0 = logProject N (inverseWeight Z) from funext low.init]

private theorem band_project (low : LogCut N T Z z g) (K : ℝ) :
    Regular T (fun s => logProject K (flux refDirection (velocity frequency (z s)))) := by
  apply log_regular_on (N := K)
  · intro k
    by_cases keep : frequency k ≤ K
    · simp only [logProject,ite_eq_left keep]
      exact (low.path.vel.accel refDirection ref_direction_unit).cont k
    simp only [logProject,ite_eq_right keep]
    exact continuousOn_const
  intro s _ k outside
  exact ite_eq_right (not_le.mpr outside)

theorem band_defect_cont (low : LogCut N T Z z g) (K : ℝ) :
    ContinuousOn (bandDefect N K z) (Icc 0 T) :=
  ((band_project low K).sub (band_project low N)).total

private theorem band_source (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (ht : t ∈ Icc (0:ℝ) T) :
    mass (f t - g t) ≤ bandDefect N K z t +
      bandMean u z t * mass (velocity frequency (u t - z t)) := by
  have full := flux_difference _ _ ref_direction_unit (high.path.vel.series t ht)
    (low.path.vel.series t ht) ((high.path.vel.sub low.path.vel).series t ht)
  have diff : velocity frequency (u t - z t) =
      velocity frequency (u t) - velocity frequency (z t) := by
    funext k
    simp only [velocity,Pi.sub_apply,smul_sub]
  rw [diff]
  refine le_trans ?_ (add_le_add le_rfl full)
  have defect := ((band_project low K).sub (band_project low N)).series t ht
  have change := ((high.path.vel.accel refDirection ref_direction_unit).sub
    (low.path.vel.accel refDirection ref_direction_unit)).series t ht
  unfold bandDefect mass
  rw [← defect.tsum_add change]
  refine ((high.path.forcing.sub low.path.forcing).series t ht).tsum_le_tsum
    (fun k => ?_) (defect.add change)
  simp only [Pi.sub_apply,high.source t ht,low.source t ht,logProject]
  by_cases keep : frequency k ≤ K
  · simp only [ite_eq_left keep]
    rw [add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  simp only [ite_eq_right keep]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The difference dissipates on every closed prefix, with no smallness
or ordering assumption on the cutoffs. -/
theorem band_balance (low : LogCut N T Z z g) (high : LogCut K T Z u f)
    (ht : t ∈ Icc (0:ℝ) T) :
    mass (u t - z t) + (∫ s in (0:ℝ)..t, drag frequency (u s - z s)) ≤
      mass (u 0 - z 0) + (∫ s in (0:ℝ)..t, bandDefect N K z s) +
        ∫ s in (0:ℝ)..t, bandMean u z s * mass (velocity frequency (u s - z s)) := by
  let w := fun s => u s - z s
  let h := fun s => f s - g s
  have hw : Regular T w := high.path.reg.sub low.path.reg
  have hh : Regular T h := high.path.forcing.sub low.path.forcing
  have lap : Regular T (fun s k => frequency k ^ 2 • w s k) := by
    simp only [w,Pi.sub_apply,smul_sub]
    exact high.path.lap.sub low.path.lap
  have deriv (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
      HasDerivAt (fun r => w r k) (h s k - frequency k ^ 2 • w s k) s := by
    convert (high.path.eqn k s hs).sub (low.path.eqn k s hs) using 1
    simp only [w,h,Pi.sub_apply,smul_sub]
    abel
  have bal := spectral_balance frequency w h hw hh lap deriv t ht
  have vel : Regular T (fun s => velocity frequency (w s)) := by
    convert high.path.vel.sub low.path.vel using 1
    funext s k
    simp only [w,velocity,Pi.sub_apply,smul_sub]
  have mean : ContinuousOn (bandMean u z) (Icc 0 T) :=
    (high.path.vel.total.add low.path.vel.total).div_const 2
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have ia := ((band_defect_cont low K).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have ib := ((mean.mul vel.total).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have cmp := intervalIntegral.integral_mono_on ht.1
    ((hh.total.mono sub).intervalIntegrable_of_Icc ht.1) (ia.add ib)
    (fun _ hs => band_source low high (sub hs))
  rw [intervalIntegral.integral_add ia ib] at cmp
  exact (bal.trans (add_le_add_right cmp _)).trans_eq (add_assoc _ _ _).symm

end PeriodicFlow
