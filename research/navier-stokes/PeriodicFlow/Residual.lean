import PeriodicFlow.ResidualFlux

/-! A posteriori control on a closed interval from the integrated residual,
the initial discrepancy and the observed velocity size. -/
namespace PeriodicFlow
open Set MeasureTheory

private theorem absorb_increment {a b q y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hy : 0 ≤ y) (hi : b ≤ Real.sqrt (q * y)) (guard : q ≤ 1) :
    a * b + b ^ 2 / 2 ≤ a ^ 2 / 2 * q + y := by
  have sq := pow_le_pow_left₀ hb hi 2
  rw [Real.sq_sqrt (mul_nonneg hq hy)] at sq
  have young := mixed_term a 0 hq hy
  simp only [neg_zero, mul_zero, Real.exp_zero, mul_one] at young
  linarith only [young, mul_le_mul_of_nonneg_left hi ha, sq, mul_le_of_le_one_left hy guard]

private theorem residual_source {T : ℝ} {u z g : ℝ → Spectrum}
    (hu : Evolution refDirection frequency T u) (hz : ResidualPath T z g)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
    (diff : Summable fun k => ‖(u t - z t) k‖)
    (lap : Summable fun k => frequency k ^ 2 * ‖(u t - z t) k‖)
    (guard : mass (u t - z t) ≤ 1) :
    mass (flux refDirection (velocity frequency (u t)) - g t) ≤
      mass (residualDefect (z t) (g t)) + mass (velocity frequency (z t)) ^ 2 / 2 *
        mass (u t - z t) + drag frequency (u t - z t) := by
  obtain ⟨hb, hi⟩ := interpolate_modes frequency (u t - z t) frequency_nonneg diff lap
  have inc := flux_increment (hz.vel.series t ht) hb
  have eq : velocity frequency (z t) + velocity frequency (u t - z t) =
      velocity frequency (u t) := by
    funext k
    simp only [velocity, Pi.add_apply, Pi.sub_apply, smul_sub, add_sub_cancel]
  rw [eq] at inc
  have est := inc.trans (absorb_increment (mass_nonneg _) (mass_nonneg _)
    (mass_nonneg _) (drag_nonneg _ _) hi guard)
  have change := (hu.vel.accel refDirection ref_direction_unit).sub
    (hz.vel.accel refDirection ref_direction_unit)
  have triangle := (mass_add _ _ (change.series t ht) (hz.residual.series t ht)).2
  unfold residualDefect at triangle
  rw [sub_add_sub_cancel] at triangle
  refine triangle.trans ((add_le_add_left est _).trans_eq ?_)
  unfold residualDefect
  ring

/-- Use the integrated squared velocity of the comparison path, with no
assumption about its growth beyond the given interval. -/
theorem residual_error_of_cost {T x C D : ℝ} {u z g : ℝ → Spectrum}
    (hu : Evolution refDirection frequency T u) (hz : ResidualPath T z g)
    (init : mass (u 0 - z 0) ≤ x)
    (cost : (∫ s in (0 : ℝ)..T, mass (velocity frequency (z s)) ^ 2 / 2) ≤ C)
    (budget : (∫ s in (0 : ℝ)..T, mass (residualDefect (z s) (g s))) ≤ D)
    (ok : (x + D) * Real.exp C < 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    mass (u t - z t) ≤ (x + D) * Real.exp C := by
  let w := fun s => u s - z s
  let f := fun s => flux refDirection (velocity frequency (u s)) - g s
  let F := fun s => mass (residualDefect (z s) (g s))
  let K := fun s => mass (velocity frequency (z s)) ^ 2 / 2
  have hw : Regular T w := hu.reg.sub hz.reg
  have hf : Regular T f := (hu.vel.accel refDirection ref_direction_unit).sub hz.forcing
  have lap : Regular T (fun s k => frequency k ^ 2 • w s k) := by
    simp only [w, Pi.sub_apply, smul_sub]
    exact hu.lap.sub hz.lap
  have deriv (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (fun r => w r k) (f s k - frequency k ^ 2 • w s k) s := by
    convert (hu.eqn k s hs).sub (hz.eqn k s hs) using 1
    simp only [w, f, Pi.sub_apply, smul_sub]
    abel
  have step := spectral_balance frequency w f hw hf lap deriv
  have hT := ht.1.trans ht.2
  have cf : ContinuousOn F (Icc 0 T) := hz.residual.total
  have ck : ContinuousOn K (Icc 0 T) := (hz.vel.total.pow 2).div_const 2
  have hk (s : ℝ) : 0 ≤ K s := by unfold K; positivity
  have force (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : (∫ r in (0 : ℝ)..s, F r) ≤ D :=
    (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall (fun _ => mass_nonneg _))
      (cf.intervalIntegrable_of_Icc hT)).trans budget
  have cap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : (∫ r in (0 : ℝ)..s, K r) ≤ C :=
    (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall hk) (ck.intervalIntegrable_of_Icc hT)).trans cost
  have hc : 0 ≤ C := by simpa using cap 0 (left_mem_Icc.mpr hT)
  have hd : 0 ≤ D := by simpa using force 0 (left_mem_Icc.mpr hT)
  have start : mass (w 0) ≤ x + D := init.trans (le_add_of_nonneg_right hd)
  refine dual_barrier_on ((mass_nonneg _).trans start) hc hw.total ck hk cap start ok ?_ t ht
  intro s hs guard
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) hs.2
  have ia := (cf.mono sub).intervalIntegrable_of_Icc (μ := volume) hs.1
  have ib := ((ck.mul hw.total).mono sub).intervalIntegrable_of_Icc (μ := volume) hs.1
  have iy := ((continuous_drag frequency w lap).mono sub).intervalIntegrable_of_Icc
    (μ := volume) hs.1
  have cmp := intervalIntegral.integral_mono_on hs.1
    ((hf.total.mono sub).intervalIntegrable_of_Icc hs.1) ((ia.add ib).add iy)
    (fun r hr => residual_source hu hz r (sub hr) (hw.series r (sub hr))
      (summable_drag frequency w lap r (sub hr)) (guard r hr))
  rw [intervalIntegral.integral_add (ia.add ib) iy, intervalIntegral.integral_add ia ib] at cmp
  simp only [Pi.mul_apply] at cmp
  have bal := step s hs
  change mass (w 0) ≤ x at init
  linarith only [bal, cmp, init, force s hs]

/-- A uniform velocity cap gives a readily checkable constant cost. -/
theorem residual_error {T x L D : ℝ} {u z g : ℝ → Spectrum}
    (hu : Evolution refDirection frequency T u) (hz : ResidualPath T z g)
    (init : mass (u 0 - z 0) ≤ x)
    (size : ∀ t ∈ Icc (0 : ℝ) T, mass (velocity frequency (z t)) ≤ L)
    (budget : (∫ s in (0 : ℝ)..T, mass (residualDefect (z s) (g s))) ≤ D)
    (ok : (x + D) * Real.exp (T * (L ^ 2 / 2)) < 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    mass (u t - z t) ≤ (x + D) * Real.exp (T * (L ^ 2 / 2)) := by
  refine residual_error_of_cost hu hz init ?_ budget ok t ht
  have hT := ht.1.trans ht.2
  have ci := ((hz.vel.total.pow 2).div_const 2).intervalIntegrable_of_Icc (μ := volume) hT
  have cmp := intervalIntegral.integral_mono_on hT ci
    (intervalIntegrable_const (c := L ^ 2 / 2)) fun s hs =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg _) (size s hs) 2) (by norm_num)
  simpa only [Pi.pow_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using cmp

open Filter

/-- Bounded accumulated cost turns vanishing initial error plus residual
into uniform convergence in the inverse-frequency mass on the whole slab. -/
theorem residual_uniform {T C : ℝ} {u : ℝ → Spectrum} {z g : ℕ → ℝ → Spectrum}
    (hu : Evolution refDirection frequency T u) (hz : ∀ n, ResidualPath T (z n) (g n))
    (cost : ∀ n, (∫ s in (0 : ℝ)..T, mass (velocity frequency (z n s)) ^ 2 / 2) ≤ C)
    (vanish : Tendsto (fun n => mass (u 0 - z n 0) +
      ∫ s in (0 : ℝ)..T, mass (residualDefect (z n s) (g n s))) atTop (nhds 0)) :
    TendstoUniformlyOn (fun n t => mass (u t - z n t)) (fun _ => 0) atTop (Icc 0 T) := by
  have limit := vanish.mul_const (Real.exp C)
  rw [zero_mul] at limit
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [limit.eventually_lt_const zero_lt_one, limit.eventually_lt_const hε]
    with n ok small
  intro t ht
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (mass_nonneg _)]
  exact (residual_error_of_cost hu (hz n) le_rfl (cost n) le_rfl ok t ht).trans_lt small

end PeriodicFlow
