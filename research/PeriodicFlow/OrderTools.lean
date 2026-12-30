import PeriodicFlow.DrivenPath
import PeriodicFlow.AxisData

/-! Closure of finite trials under addition and the full defect map.
The latter retains every member of S+S before taking a heat response. -/
noncomputable section
namespace PeriodicFlow

variable {S T : Finset RefGrid} {z g w f : ℝ → Spectrum}

theorem FiniteTrial.combine (hz : FiniteTrial S z g) (hw : FiniteTrial T w f) :
    FiniteTrial (S ∪ T) (z + w) (g + f) := by
  refine ⟨?_, ?_, fun k => (hz.continuous k).add (hw.continuous k),
    fun k => (hz.forcing k).add (hw.forcing k), ?_⟩
  · intro t k hk
    simp only [Finset.mem_union, not_or] at hk
    simp [hz.support t _ hk.1, hw.support t _ hk.2]
  · intro t k hk
    simp only [Finset.mem_union, not_or] at hk
    simp [hz.source t _ hk.1, hw.source t _ hk.2]
  intro k t
  convert (hz.eqn k t).add (hw.eqn k t) using 1
  simp only [Pi.add_apply, smul_add]
  abel

theorem FiniteTrial.continuous_defect (hz : FiniteTrial S z g) (k : RefGrid) :
    Continuous (fun t => residualDefect (z t) (g t) k) := by
  simp only [residualDefect, Pi.sub_apply, hz.flux_eval]
  let term (p : RefGrid) (t : ℝ) :=
    weightedPair refDirection (velocity frequency (z t)) (velocity frequency (z t)) k p
  suffices hs : Continuous (fun t => ∑ p ∈ S, term p t) from
    (hs.const_smul (-Complex.I)).sub (hz.forcing k)
  refine continuous_finsetSum S (fun p _ => ?_)
  unfold term
  by_cases hk : k = 0
  · simp [weightedPair, hk]
    exact continuous_const
  have hv (r : RefGrid) : Continuous (fun t => velocity frequency (z t) r) :=
    (hz.continuous r).const_smul _
  simp only [weightedPair, hk, ↓reduceIte, leray]
  have := hv (k-p)
  have := hv p
  fun_prop

theorem axis_trial (i j : Fin 3) (a : ℝ) :
    FiniteTrial {axisKey i 1, axisKey i (-1)}
      (fun t => Real.exp (-t) • axisWave i j 1 a) (fun _ => 0) := by
  refine ⟨?_, by simp, ?_, fun _ => continuous_const, ?_⟩
  · intro t k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [axisWave, axisMode, hk.1, hk.2]
  · intro k
    simp only [Pi.smul_apply]
    fun_prop
  intro k t
  by_cases hk : axisWave i j 1 a k = 0
  · simp [hk]
    exact hasDerivAt_const _ _
  have freq : frequency k = 1 := by simpa using axis_support i j 1 a (by decide) k hk
  simpa [freq] using ((hasDerivAt_id' t).neg.exp.smul_const (axisWave i j 1 a k))

theorem order_vel_add (A B : Spectrum) :
    velocity frequency (A + B) = velocity frequency A + velocity frequency B := by
  funext k
  simp [velocity, smul_add]

theorem order_vel_scale (A : Spectrum) (c : ℝ) :
    velocity frequency (c • A) = c • velocity frequency A := by
  funext k
  simp only [velocity, Pi.smul_apply, smul_comm (frequency k) c]

theorem order_vel_bound (hz : FiniteTrial S z g) (hw : FiniteTrial T w f) (t : ℝ) :
    mass (velocity frequency ((z+w) t)) ≤
      mass (velocity frequency (z t)) + mass (velocity frequency (w t)) := by
  rw [Pi.add_apply, order_vel_add]
  exact (mass_add _ _ (velocity_series (hz.support t)) (velocity_series (hw.support t))).2

theorem order_cross_add {A B C : Spectrum} {U : Finset RefGrid}
    (sa : ∀ k ∉ S, A k = 0) (sb : ∀ k ∉ T, B k = 0) (sc : ∀ k ∉ U, C k = 0) :
    drivenCross A (B + C) = drivenCross A B + drivenCross A C := by
  have ha := velocity_series sa
  have hb := velocity_series sb
  have hc := velocity_series sc
  funext k
  simp only [drivenCross, order_vel_add, Pi.smul_apply, Pi.add_apply,
    bilinear_add_left _ _ _ _ ref_direction_unit hb hc ha,
    bilinear_add_right _ _ _ _ ref_direction_unit ha hb hc, smul_add]
  abel

end PeriodicFlow
