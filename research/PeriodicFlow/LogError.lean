import PeriodicFlow.Interpolation

/-! The projected increment on a full PDE prefix. Keep the error-dependent
denominator for the logarithmic test, but reserve a quarter of the dissipation
when bounding the velocity needed for continuation. -/
namespace PeriodicFlow
open Set MeasureTheory

theorem log_absorb {M v Y q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) (hy : 0 ≤ Y)
    (interp : v^2 ≤ q*Y) (guard : q+m ≤ 1) :
    M*v + v^2/2 - Y + M^2*m/4 ≤ M^2*(q+m)/(4-2*(q+m)) := by
  let a := 2-(q+m)
  have ha : 0 < a := by unfold a; linarith
  have mixed : 2*a*M*v ≤ M^2*q + a^2*Y := by
    rcases hq.eq_or_lt with h|h
    · have zero : v = 0 := by nlinarith
      rw [← h,zero]
      nlinarith [mul_nonneg (sq_nonneg a) hy]
    apply le_of_mul_le_mul_left _ h
    linarith only [sq_nonneg (M*q-a*v),mul_le_mul_of_nonneg_left interp (sq_nonneg a)]
  have vv : a * v^2 ≤ a * ((q+m)*Y) :=
    mul_le_mul_of_nonneg_left (interp.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hm) hy)) ha.le
  have rem := mul_nonneg (mul_nonneg (sq_nonneg M) hm) (add_nonneg hq hm)
  unfold a at mixed vv
  rw [le_div_iff₀ (by linarith : 0 < 4-2*(q+m))]
  linarith only [mixed,vv,rem]

variable {T t : ℝ} {u z g : ℝ → Spectrum}

theorem log_error_sum (hu : Evolution refDirection frequency T u)
    (hp : ResidualPath T z g) (ht : t ∈ Icc (0:ℝ) T)
    {b : ℝ → ℝ} (cb : ContinuousOn b (Icc 0 t))
    (major : ∀ s ∈ Icc (0:ℝ) t, ∀ v : ℝ, v^2 ≤ mass (u s - z s) * drag frequency (u s - z s) →
      mass (residualDefect (z s) (g s)) + mass (velocity frequency (z s))*v + v^2/2 ≤
        drag frequency (u s - z s) + b s) :
    mass (u t - z t) ≤ mass (u 0 - z 0) + ∫ s in (0:ℝ)..t, b s := by
  let w := fun s => u s - z s
  let f := fun s => flux refDirection (velocity frequency (u s)) - g s
  have hw : Regular T w := hu.reg.sub hp.reg
  have hf : Regular T f := (hu.vel.accel refDirection ref_direction_unit).sub hp.forcing
  have lap : Regular T (fun s k => frequency k ^ 2 • w s k) := by
    simp only [w, Pi.sub_apply, smul_sub]
    exact hu.lap.sub hp.lap
  have deriv (k : RefGrid) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (fun r => w r k) (f s k - frequency k ^ 2 • w s k) s := by
    convert (hu.eqn k s hs).sub (hp.eqn k s hs) using 1
    simp only [w, f, Pi.sub_apply, smul_sub]
    abel
  have vel : Regular T (fun s => velocity frequency (w s)) := by
    convert hu.vel.sub hp.vel using 1
    funext s k
    simp only [w,velocity,Pi.sub_apply,smul_sub]
  have modes := low_modes hw vel lap
  have bal := spectral_balance frequency w f hw hf lap deriv t ht
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have iy := (modes.drag.mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have ib := cb.intervalIntegrable_of_Icc (μ := volume) ht.1
  have inc_bound (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      mass (f s) ≤ drag frequency (w s) + b s := by
    have inc := flux_increment (hp.vel.series s (sub hs)) (vel.series s (sub hs))
    have eq : velocity frequency (z s) + velocity frequency (w s) =
        velocity frequency (u s) := by
      funext k
      simp only [velocity,w,Pi.add_apply,Pi.sub_apply,smul_sub,add_sub_cancel]
    rw [eq] at inc
    have change := (hu.vel.accel refDirection ref_direction_unit).sub
      (hp.vel.accel refDirection ref_direction_unit)
    have tri := (mass_add _ _ (change.series s (sub hs)) (hp.residual.series s (sub hs))).2
    unfold residualDefect at tri
    rw [sub_add_sub_cancel] at tri
    refine (tri.trans (add_le_add inc le_rfl)).trans ?_
    have h := major s hs _ (modes.interp s (sub hs))
    unfold residualDefect at h
    linarith only [h]
  have cmp := intervalIntegral.integral_mono_on ht.1
    ((hf.total.mono sub).intervalIntegrable_of_Icc ht.1) (iy.add ib) inc_bound
  rw [intervalIntegral.integral_add iy ib] at cmp
  change mass (w t) ≤ mass (w 0) + _
  linarith only [bal,cmp]

noncomputable def logSize (z : ℝ → Spectrum) (s : ℝ) :=
  mass (velocity frequency (z s))

noncomputable def logTotal (u z : ℝ → Spectrum) (N s : ℝ) :=
  mass (u s - z s) + logSize z s / N

theorem log_total_cont {N : ℝ} (hu : Evolution refDirection frequency T u)
    (hz : ResidualPath T z g) : ContinuousOn (logTotal u z N) (Icc 0 T) :=
  (hu.reg.sub hz.reg).total.add (hz.vel.total.div_const _)

/-- Subtract the part of the scalar budget charged to retained velocity.
The cutoff balance pays exactly this amount back, together with the residual. -/
theorem log_error {N : ℝ} (hu : Evolution refDirection frequency T u)
    (hz : ResidualPath T z g) (ht : t ∈ Icc (0:ℝ) T) (hn : 0 < N)
    (guard : ∀ s ∈ Icc (0:ℝ) t, logTotal u z N s ≤ 1) :
    mass (u t - z t) ≤ mass (u 0 - z 0) +
      (∫ s in (0:ℝ)..t, mass (residualDefect (z s) (g s))) +
      (∫ s in (0:ℝ)..t, logSize z s ^ 2 * logTotal u z N s / (4 - 2*logTotal u z N s)) -
      (∫ s in (0:ℝ)..t, logSize z s ^ 2 * (logSize z s/N) / 4) := by
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have cm : ContinuousOn (logSize z) (Icc 0 t) := hz.vel.total.mono sub
  have cq : ContinuousOn (logTotal u z N) (Icc 0 t) := (log_total_cont hu hz).mono sub
  have den (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : 4 - 2*logTotal u z N s ≠ 0 := by
    linarith only [guard s hs]
  have cb : ContinuousOn (fun s => mass (residualDefect (z s) (g s)) +
      logSize z s ^ 2 * logTotal u z N s / (4 - 2*logTotal u z N s) -
      logSize z s ^ 2 * (logSize z s/N) / 4) (Icc 0 t) := (((hz.residual.total.mono sub).add (((cm.pow 2).mul cq).div
    (continuousOn_const.sub (continuousOn_const.mul cq)) den))).sub
      (((cm.pow 2).mul (cm.div_const N)).div_const 4)
  have bound := log_error_sum hu hz ht cb (by
    intro s hs v interp
    have est := log_absorb (M := logSize z s) (mass_nonneg _) (div_nonneg (mass_nonneg _) hn.le)
      (drag_nonneg _ _) interp (guard s hs)
    unfold logTotal logSize
    unfold logSize at est
    linarith only [est])
  have ia := (hz.residual.total.mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have ib : IntervalIntegrable (fun s => logSize z s ^ 2 * logTotal u z N s /
      (4 - 2*logTotal u z N s)) volume 0 t := (((cm.pow 2).mul cq).div (continuousOn_const.sub
    (continuousOn_const.mul cq)) den).intervalIntegrable_of_Icc (μ := volume) ht.1
  have ic : IntervalIntegrable (fun s => logSize z s ^ 2 * (logSize z s/N) / 4)
      volume 0 t := (((cm.pow 2).mul (cm.div_const N)).div_const 4).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  rw [intervalIntegral.integral_sub (ia.add ib) ic,intervalIntegral.integral_add ia ib] at bound
  linarith only [bound]

/-- A unit error cap already leaves enough dissipation to restart. -/
theorem log_drag (hu : Evolution refDirection frequency T u) (hz : ResidualPath T z g)
    (ht : t ∈ Icc (0:ℝ) T) (guard : ∀ s ∈ Icc (0:ℝ) t, mass (u s - z s) ≤ 1) :
    (∫ s in (0:ℝ)..t, drag frequency (u s)) ≤ 4 * (mass (u 0 - z 0) +
      (∫ s in (0:ℝ)..t, mass (residualDefect (z s) (g s)) +
        mass (velocity frequency (z s))^2 + drag frequency (z s)/4)) := by
  let b := fun s => mass (residualDefect (z s) (g s)) +
    mass (velocity frequency (z s))^2 + drag frequency (z s)/4
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have cb : ContinuousOn b (Icc 0 t) := ((hz.residual.total.add
    (hz.vel.total.pow 2)).add ((continuous_drag frequency _ hz.lap).div_const 4)).mono sub
  have cd := (continuous_drag frequency _ hu.lap).mono sub
  have cf : ContinuousOn (fun s => b s - drag frequency (u s)/4) (Icc 0 t) :=
    cb.sub (cd.div_const 4)
  have bound := log_error_sum hu hz ht cf (by
    intro s hs v interp
    have hu' := summable_drag frequency u hu.lap s (sub hs)
    have hz' := summable_drag frequency z hz.lap s (sub hs)
    have lap : Regular T (fun r k => frequency k ^ 2 • (u r - z r) k) := by
      simp only [Pi.sub_apply,smul_sub]
      exact hu.lap.sub hz.lap
    have hw := summable_drag frequency (fun r => u r - z r) lap s (sub hs)
    have tri : drag frequency (u s) ≤ drag frequency (u s - z s) + drag frequency (z s) := by
      unfold drag
      rw [← hw.tsum_add hz']
      refine hu'.tsum_le_tsum (fun k => ?_) (hw.add hz')
      rw [← mul_add,Pi.sub_apply]
      exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (sq_nonneg _)
    have sq := interp.trans (mul_le_of_le_one_left (drag_nonneg _ _) (guard s hs))
    unfold b
    linarith only [tri,sq,sq_nonneg (mass (velocity frequency (z s)) - v/2)])
  have ib := cb.intervalIntegrable_of_Icc (μ := volume) ht.1
  have idr := cd.intervalIntegrable_of_Icc (μ := volume) ht.1
  rw [intervalIntegral.integral_sub ib (idr.div_const 4),
    intervalIntegral.integral_div] at bound
  unfold b at bound
  linarith only [bound,mass_nonneg (u t - z t)]

end PeriodicFlow
