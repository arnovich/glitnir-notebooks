import PeriodicFlow.LogObstruction

/-! A uniform Galerkin budget from small inverse-frequency mass. Keeping
the accumulated dissipation in the comparison yields a quadratic primitive
for the squared velocity integral. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

private theorem band_force (cut : LogCut N T Z z g) (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
    mass (g s) ≤ logSize z s ^ 2 / 2 := by
  let v := velocity frequency (z s)
  have vs := cut.path.vel.series s hs
  obtain ⟨sum,eq⟩ := flux_series refDirection v ref_direction_unit vs
  have cmp : mass (g s) ≤ mass (flux refDirection v) := by
    refine (cut.path.forcing.series s hs).tsum_le_tsum (fun k => ?_) sum
    by_cases keep : frequency k ≤ N <;> simp [cut.source s hs,keep,v]
  rw [eq] at cmp
  rw [logSize,sq]
  exact cmp.trans (convolution_bound refDirection v v ref_direction_unit vs vs).2.2

/-- Apply Gronwall to the excess above the decreasing mass allowance. -/
private theorem band_allowance {q f y : ℝ → ℝ} (ht : 0 ≤ T)
    (cq : ContinuousOn q (Icc 0 T)) (cf : ContinuousOn f (Icc 0 T))
    (cy : ContinuousOn y (Icc 0 T)) (nn : ∀ s, 0 ≤ y s)
    (force : ∀ s ∈ Icc (0:ℝ) T, f s ≤ q s * y s / 2)
    (bal : ∀ s ∈ Icc (0:ℝ) T, q s + (∫ r in (0:ℝ)..s, y r) ≤
      1/2 + ∫ r in (0:ℝ)..s, f r) :
    ∀ t ∈ Icc (0:ℝ) T, q t ≤ 1/2 - 3/4 * (∫ s in (0:ℝ)..t, y s) := by
  let J := fun s => ∫ r in (0:ℝ)..s, y r
  let e := fun s => q s - 1/2 + 3/4 * J s
  let k := fun s => y s / 2
  have cj : ContinuousOn J (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (cy.intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rwa [uIcc_of_le ht] at h
  have ce : ContinuousOn e (Icc 0 T) :=
    (cq.sub continuousOn_const).add (continuousOn_const.mul cj)
  have ck : ContinuousOn k (Icc 0 T) := cy.div_const 2
  have step (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      e s ≤ 0 + ∫ r in (0:ℝ)..s, k r * e r := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
    have ia : IntervalIntegrable (fun r => k r * e r) volume 0 s :=
      ((ck.mul ce).mono sub).intervalIntegrable_of_Icc hs.1
    have ib := ((cy.mono sub).div_const 4).intervalIntegrable_of_Icc (μ := volume) hs.1
    have cmp := intervalIntegral.integral_mono_on hs.1
      ((cf.mono sub).intervalIntegrable_of_Icc hs.1) (ia.add ib) (by
        intro r hr
        have pos : 0 ≤ J r := intervalIntegral.integral_nonneg hr.1 (fun t _ => nn t)
        change f r ≤ k r * e r + y r / 4
        unfold k e
        linarith only [force r (sub hr),mul_nonneg pos (nn r)])
    rw [intervalIntegral.integral_add ia ib,intervalIntegral.integral_div] at cmp
    change q s - 1/2 + 3/4 * (∫ r in (0:ℝ)..s, y r) ≤ _
    linarith only [bal s hs,cmp]
  intro t mem
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) mem.2
  have le := integral_comparison (a := 0) le_rfl mem.1 (ce.mono sub) (ck.mono sub)
    (fun s _ => div_nonneg (nn s) (by norm_num)) (fun s hs => step s (sub hs))
  rw [zero_mul] at le
  unfold e J at le
  linarith only [le]

private theorem band_primitive {v y : ℝ → ℝ} (ht : 0 ≤ T)
    (cv : ContinuousOn v (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (bound : ∀ s ∈ Icc (0:ℝ) T, v s ^ 2 ≤ (1/2 - 3/4 * (∫ r in (0:ℝ)..s, y r)) * y s) :
    (∫ s in (0:ℝ)..T, v s ^ 2) ≤ 1/6 := by
  let J := fun s => ∫ r in (0:ℝ)..s, y r
  let F := fun s => J s / 2 - 3/8 * J s ^ 2
  let f := fun s => (1/2 - 3/4 * J s) * y s
  have cj : ContinuousOn J (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (cy.intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rwa [uIcc_of_le ht] at h
  have cF : ContinuousOn F (Icc 0 T) :=
    (cj.div_const 2).sub (continuousOn_const.mul (cj.pow 2))
  have cf : ContinuousOn f (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_const.mul cj)).mul cy
  have deriv (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) : HasDerivAt F (f s) s := by
    have d : HasDerivAt J (y s) s := intervalIntegral.integral_hasDerivAt_right
      ((cy.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((cy.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (cy.continuousAt (Icc_mem_nhds hs.1 hs.2))
    unfold F f
    convert (d.div_const 2).sub ((d.pow 2).const_mul (3/8)) using 1
    ring
  have i := cf.intervalIntegrable_of_Icc (μ := volume) ht
  refine le_trans (intervalIntegral.integral_mono_on ht
    ((cv.pow 2).intervalIntegrable_of_Icc ht) i bound) ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht cF deriv i,
    show F 0 = 0 by simp [F,J],sub_zero]
  unfold F
  linarith only [sq_nonneg (3 * J T - 2)]

/-- The budget is independent of the cutoff and of the length of the interval. -/
theorem band_small (cut : LogCut N T Z z g) (data : PhysicalData Z) (ht : 0 ≤ T)
    (small : mass (inverseWeight Z) ≤ 1/2) : logBudget z T ≤ 1/6 := by
  have start : mass (z 0) ≤ 1/2 := by
    rw [show z 0 = logProject N (inverseWeight Z) from funext cut.init]
    exact (log_project_mass (inverse_data (x := 1/2)
      ⟨data.rapid,data.real,data.div,data.mean,small⟩)).trans small
  have modes := low_modes cut.path.reg cut.path.vel cut.path.lap
  have cap := band_allowance ht modes.size cut.path.forcing.total modes.drag
    (fun s => drag_nonneg frequency (z s))
    (fun s hs => (band_force cut s hs).trans (div_le_div_of_nonneg_right
      (modes.interp s hs) (by norm_num)))
    (fun s hs => (spectral_balance frequency z g cut.path.reg cut.path.forcing
      cut.path.lap cut.path.eqn s hs).trans (add_le_add start le_rfl))
  exact band_primitive ht modes.speed modes.drag (fun s hs =>
    (modes.interp s hs).trans (mul_le_mul_of_nonneg_right (cap s hs) (drag_nonneg _ _)))

end PeriodicFlow
