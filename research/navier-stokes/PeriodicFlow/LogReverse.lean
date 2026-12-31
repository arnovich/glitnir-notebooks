import PeriodicFlow.LogControl

/-! A true evolution through the target time bounds the integrated
velocity cost of every sufficiently large Galerkin cutoff. -/
namespace PeriodicFlow
open Set MeasureTheory

private theorem reverse_absorb {U M q m v Y : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hy : 0 ≤ Y) (small : q + m ≤ 1/8) (interp : v^2 ≤ q*Y)
    (close : M^2 ≤ 2*U^2 + Y/4) :
    M*v + v^2/2 + M^2*m/4 ≤ Y/2 + 2*U^2*(q+m) := by
  have mixed : M*v ≤ M^2*q + Y/4 := by
    rcases hq.eq_or_lt with h|h
    · have zero : v = 0 := by nlinarith
      rw [← h,zero]
      linarith
    apply le_of_mul_le_mul_left _ h
    linarith only [sq_nonneg (2*M*q-v),interp]
  have e := mul_le_mul_of_nonneg_right close (add_nonneg hq hm)
  have f := mul_le_mul_of_nonneg_right small hy
  linarith only [e,f,mixed,interp,mul_nonneg hm hy,mul_nonneg (sq_nonneg M) hm,hy]

variable {Z : Spectrum} {u z g : ℝ → Spectrum} {T N t : ℝ}

private theorem reverse_close (hu : Evolution refDirection frequency T u)
    (cut : LogCut N T Z z g) (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) T)
    (small : logTotal u z N t ≤ 1/8) :
    logSize z t ^ 2 ≤ 2 * logSize u t ^ 2 + drag frequency (u t - z t)/4 := by
  let w := fun s => u s - z s
  have lap : Regular T (fun s k => frequency k ^ 2 • w s k) := by
    simp only [w, Pi.sub_apply, smul_sub]
    exact hu.lap.sub cut.path.lap
  obtain ⟨sv,v⟩ := interpolate_modes frequency (w t) frequency_nonneg
    ((hu.reg.sub cut.path.reg).series t ht) (summable_drag frequency w lap t ht)
  have q : mass (w t) ≤ 1/8 :=
    (le_add_of_nonneg_right (div_nonneg (mass_nonneg _) hn.le)).trans small
  have y := drag_nonneg frequency (w t)
  have sq := pow_le_pow_left₀ (mass_nonneg _) v 2
  rw [Real.sq_sqrt (mul_nonneg (mass_nonneg _) y)] at sq
  have bound : logSize z t ≤ logSize u t + mass (velocity frequency (w t)) := by
    unfold logSize mass
    rw [← (hu.vel.series t ht).tsum_add sv]
    apply (cut.path.vel.series t ht).tsum_le_tsum _ ((hu.vel.series t ht).add sv)
    intro k
    have eq : velocity frequency (w t) k =
        velocity frequency (u t) k - velocity frequency (z t) k := by
      simp only [velocity,w,Pi.sub_apply,smul_sub]
    rw [eq, norm_sub_rev, add_comm]
    exact norm_le_norm_sub_add _ _
  have top := pow_le_pow_left₀ (show 0 ≤ logSize z t from mass_nonneg _) bound 2
  change _ ≤ _ + drag frequency (w t)/4
  linarith only [top,sq,mul_le_mul_of_nonneg_right q y,
    sq_nonneg (logSize u t - mass (velocity frequency (w t)))]

private theorem reverse_drag (hu : Evolution refDirection frequency T u)
    (hz : ResidualPath T z g) :
    ContinuousOn (fun s => drag frequency (u s - z s)) (Icc 0 T) := by
  apply continuous_drag frequency (fun s => u s - z s)
  simp only [Pi.sub_apply,smul_sub]
  exact hu.lap.sub hz.lap

private theorem reverse_step (hu : Evolution refDirection frequency T u)
    (cut : LogCut N T Z z g) (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) T)
    (guard : ∀ s ∈ Icc (0:ℝ) t, logTotal u z N s ≤ 1/8) :
    logTotal u z N t + (∫ s in (0:ℝ)..t, drag frequency (u s - z s))/2 ≤
      logTotal u z N 0 + ∫ s in (0:ℝ)..t, 2 * logSize u s ^ 2 * logTotal u z N s := by
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have ca := cut.path.residual.total.mono sub
  have cb : ContinuousOn (fun s => 2 * logSize u s ^ 2 * logTotal u z N s) (Icc 0 t) :=
    (continuousOn_const.mul ((hu.vel.total.mono sub).pow 2)).mul
      ((log_total_cont hu cut.path).mono sub)
  have cm : ContinuousOn (logSize z) (Icc 0 t) := cut.path.vel.total.mono sub
  have cc : ContinuousOn (fun s => logSize z s ^ 2 * (logSize z s/N) / 4) (Icc 0 t) :=
    ((cm.pow 2).mul (cm.div_const N)).div_const 4
  have cd := (reverse_drag hu cut.path).mono sub
  have est := log_error_sum hu cut.path ht (((ca.add cb).sub cc).sub (cd.div_const 2)) (by
    intro s hs v interp
    have hh := reverse_absorb (M := logSize z s) (mass_nonneg _) (div_nonneg (mass_nonneg _) hn.le)
      (drag_nonneg _ _) (guard s hs) interp (reverse_close hu cut hn (sub hs) (guard s hs))
    simp only [Pi.add_apply,Pi.sub_apply,logTotal,logSize]
    unfold logSize at hh
    linarith only [hh])
  have ia := ca.intervalIntegrable_of_Icc (μ := volume) ht.1
  have ib := cb.intervalIntegrable_of_Icc (μ := volume) ht.1
  have ic := cc.intervalIntegrable_of_Icc (μ := volume) ht.1
  have idr := cd.intervalIntegrable_of_Icc (μ := volume) ht.1
  simp only [Pi.add_apply,Pi.sub_apply] at est
  rw [intervalIntegral.integral_sub ((ia.add ib).sub ic) (idr.div_const 2),
    intervalIntegral.integral_sub (ia.add ib) ic, intervalIntegral.integral_add ia ib,
    intervalIntegral.integral_div (2:ℝ)] at est
  unfold logTotal logSize at est ⊢
  linarith only [est,cut.balance hn t ht]

private theorem reverse_barrier (hu : Evolution refDirection frequency T u)
    (cut : LogCut N T Z z g) (ht : 0 ≤ T) (hn : 0 < N) (hc : 0 ≤ logBudget u T)
    (small : 8 * logTotal u z N 0 * Real.exp (2 * logBudget u T) < 1) :
    ∀ t ∈ Icc (0:ℝ) T, logTotal u z N t ≤ 1/8 := by
  let k := fun s => 2 * logSize u s ^ 2
  let q := fun s => 8 * logTotal u z N s
  have ha : 0 ≤ q 0 := mul_nonneg (by norm_num)
    (add_nonneg (mass_nonneg _) (div_nonneg (mass_nonneg _) hn.le))
  have cq : ContinuousOn q (Icc 0 T) := continuousOn_const.mul (log_total_cont hu cut.path)
  have ck : ContinuousOn k (Icc 0 T) := continuousOn_const.mul (hu.vel.total.pow 2)
  have nn (s : ℝ) : 0 ≤ k s := by unfold k; positivity
  have cap (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) : (∫ s in (0:ℝ)..t, k s) ≤ 2 * logBudget u T := by
    refine le_trans (intervalIntegral.integral_mono_interval le_rfl mem.1 mem.2
      (Filter.Eventually.of_forall nn) (ck.intervalIntegrable_of_Icc ht)) ?_
    unfold k logBudget
    rw [intervalIntegral.integral_const_mul]
  have step (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) (guard : ∀ s ∈ Icc (0:ℝ) t, q s ≤ 1) :
      q t ≤ q 0 + ∫ s in (0:ℝ)..t, k s * q s := by
    have est := reverse_step hu cut hn mem (by
      intro s hs
      have := guard s hs
      unfold q at this
      linarith only [this])
    have pos := intervalIntegral.integral_nonneg (μ := volume) mem.1
      (fun s _ => drag_nonneg frequency (u s - z s))
    unfold q
    simp_rw [mul_left_comm (k _) 8, intervalIntegral.integral_const_mul]
    unfold k
    linarith only [est,pos]
  intro t mem
  have cmp := dual_barrier_on ha (mul_nonneg (by norm_num) hc) cq ck nn cap
    le_rfl small step t mem
  have lt : q t < 1 := cmp.trans_lt small
  unfold q at lt
  linarith only [lt]

private theorem reverse_budget (hu : Evolution refDirection frequency T u)
    (cut : LogCut N T Z z g) (ht : 0 ≤ T) (hn : 0 < N)
    (guard : ∀ s ∈ Icc (0:ℝ) T, logTotal u z N s ≤ 1/8) :
    logBudget z T ≤ 3 * logBudget u T + 1 := by
  have ib : IntervalIntegrable (fun s => logSize u s ^ 2) volume 0 T :=
    (hu.vel.total.pow 2).intervalIntegrable_of_Icc ht
  have iy := (reverse_drag hu cut.path).intervalIntegrable_of_Icc (μ := volume) ht
  have iz : IntervalIntegrable (fun s => logSize z s ^ 2) volume 0 T :=
    (cut.path.vel.total.pow 2).intervalIntegrable_of_Icc ht
  have cmp := intervalIntegral.integral_mono_on ht iz ((ib.const_mul 2).add (iy.div_const 4))
    (fun s hs => reverse_close hu cut hn hs (guard s hs))
  rw [intervalIntegral.integral_add (ib.const_mul 2) (iy.div_const 4),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div] at cmp
  have step := reverse_step hu cut hn (right_mem_Icc.mpr ht) guard
  have ci : ContinuousOn (fun s => 2 * logSize u s ^ 2 * logTotal u z N s) (Icc 0 T) :=
    (continuousOn_const.mul (hu.vel.total.pow 2)).mul (log_total_cont hu cut.path)
  have high := intervalIntegral.integral_mono_on ht (ci.intervalIntegrable_of_Icc ht)
    (ib.const_mul 2) (fun s hs => mul_le_of_le_one_right (by positivity)
      ((guard s hs).trans (by norm_num)))
  rw [intervalIntegral.integral_const_mul] at high
  have nn : 0 ≤ logTotal u z N T :=
    add_nonneg (mass_nonneg _) (div_nonneg (mass_nonneg _) hn.le)
  unfold logBudget
  linarith only [cmp,step,high,nn,guard 0 (left_mem_Icc.mpr ht)]

/-- A fixed true evolution gives a bound independent of the chosen high cutoff. -/
theorem log_reverse (data : PhysicalData Z) (ht : 0 < T)
    (hu : Evolution refDirection frequency T u) (init : u 0 = inverseWeight Z) :
    ∃ K : ℝ, ∀ N : ℝ, K < N → ∀ z g, LogCut N T Z z g → logBudget z T ≤ K := by
  let A := 8 * mass Z * Real.exp (2 * logBudget u T)
  have nonneg : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) (mass_nonneg _))
    (Real.exp_pos _).le
  have hc : 0 ≤ logBudget u T := intervalIntegral.integral_nonneg ht.le
    (fun s _ => sq_nonneg (logSize u s))
  refine ⟨max A (3 * logBudget u T + 1),?_⟩
  intro N h z g cut
  have large := (le_max_left _ _).trans_lt h
  have hn := nonneg.trans_lt large
  have start : logTotal u z N 0 ≤ mass Z / N := by
    unfold logTotal logSize
    rw [init]
    exact cut.initial data hn
  refine (reverse_budget hu cut ht.le hn
    (reverse_barrier hu cut ht.le hn hc ?_)).trans (le_max_right _ _)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left start (by norm_num : (0:ℝ) ≤ 8)) (Real.exp_pos _).le) ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_one hn]
  exact large

end PeriodicFlow
