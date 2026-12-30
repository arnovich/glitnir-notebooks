import PeriodicFlow.EarlyGap

/-! Any large terminal mass requires a definite amount of squared Fourier mass
on every preceding interval. No first-hit assumption or lower bound at time
zero is needed. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N s t T a b L : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

/-- Restart the scalar comparison at the earlier time and solve for its mass. -/
theorem early_gap_lookback (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (hL : 0 ≤ L) (peak : L ≤ logSize z t) :
    L^2 / (1 + (t-s) * L^2 / 2) ≤ logSize z s ^ 2 := by
  have dt := sub_nonneg.mpr st
  have cap := early_gap_comparison (peak_translate cut hn hs st ht)
    (cut.physical data hn s ⟨hs,st.trans ht⟩) hn (right_mem_Icc.mpr dt)
  change logSize z (s+(t-s)) ^ 2 * (1-(t-s)*logSize z s^2/2) ≤ logSize z s^2 at cap
  rw [add_sub_cancel] at cap
  apply (div_le_iff₀ (by positivity)).mpr
  rcases le_total 0 (1-(t-s)*logSize z s^2/2) with pos|neg
  · linarith only [cap,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL peak 2) pos]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) neg,sq_nonneg (logSize z s)]

/-- The lower bound on cost applies even to windows ending before the peak. -/
theorem early_gap_band (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (ha : 0 ≤ a) (ab : a ≤ b) (bt : b ≤ t) (ht : t ≤ T)
    (hL : 0 ≤ L) (peak : L ≤ logSize z t) :
    2 * Real.log (1+(t-a)*L^2/2) - 2 * Real.log (1+(t-b)*L^2/2) ≤
      logBudget z b - logBudget z a := by
  let D := fun r => 1 + (t-r)*L^2/2
  let F := fun r => -2 * Real.log (D r)
  let f := fun r => L^2 / D r
  have cd : ContinuousOn D (Icc a b) := by unfold D; fun_prop
  have nz (r : ℝ) (hr : r ∈ Icc a b) : D r ≠ 0 := by
    have dt := sub_nonneg.mpr (hr.2.trans bt)
    exact ne_of_gt (show 0 < 1+(t-r)*L^2/2 by positivity)
  have cF : ContinuousOn F (Icc a b) := (cd.log nz).const_mul _
  have cf : ContinuousOn f (Icc a b) := continuousOn_const.div cd nz
  have deriv (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt F (f r) r := by
    have d : HasDerivAt D (-1 * L^2/2) r :=
      (((((hasDerivAt_id' r).const_sub t).mul_const (L^2)).div_const 2).const_add 1)
    convert (d.log (nz r (Ioo_subset_Icc_self hr))).const_mul (-2) using 1
    unfold f
    ring
  have lower (r : ℝ) (hr : r ∈ Icc a b) : f r ≤ logSize z r ^ 2 :=
    early_gap_lookback cut data hn (ha.trans hr.1) (hr.2.trans bt) ht hL peak
  have c : ContinuousOn (fun r => logSize z r ^ 2) (Icc 0 T) := cut.path.vel.total.pow 2
  have i := cf.intervalIntegrable_of_Icc (μ := volume) ab
  have j := (c.mono (Icc_subset_Icc ha (bt.trans ht))).intervalIntegrable_of_Icc
    (μ := volume) ab
  have bound := intervalIntegral.integral_mono_on ab i j lower
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab cF deriv i] at bound
  rw [logBudget,logBudget,intervalIntegral.integral_interval_sub_left
    ((c.mono (Icc_subset_Icc le_rfl (bt.trans ht))).intervalIntegrable_of_Icc (ha.trans ab))
    ((c.mono (Icc_subset_Icc le_rfl (ab.trans (bt.trans ht)))).intervalIntegrable_of_Icc ha)]
  unfold F D at bound
  linarith only [bound]

theorem early_gap_budget (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (hL : 0 ≤ L) (peak : L ≤ logSize z t) :
    2 * Real.log (1+(t-s)*L^2/2) ≤ logBudget z t - logBudget z s := by
  simpa using early_gap_band cut data hn hs st le_rfl ht hL peak

end PeriodicFlow
