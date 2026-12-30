import PeriodicFlow.PeakMass
import PeriodicFlow.ResidualShift

/-! Restart at the left endpoint of a time window. The retained-velocity
balance then bounds the ratio of endpoint sizes by the exponential of
one quarter of the budget spent within that window. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {Z : Spectrum} {u f : ℝ → Spectrum} {N T s t L H : ℝ}

/-- Restart an exact cutoff on any subinterval with its current velocity data. -/
theorem peak_translate (cut : LogCut N T Z u f) (hn : 0 < N)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    LogCut N (t-s) (velocity frequency (u s)) (fun r => u (s+r)) (fun r => f (s+r)) := by
  have short := cut.shorten (show s + (t-s) ≤ T by simpa using ht)
  have shift (r : ℝ) (hr : r ∈ Icc (0:ℝ) (t-s)) : s+r ∈ Icc (0:ℝ) (s+(t-s)) :=
    ⟨add_nonneg hs hr.1, add_le_add_right hr.2 s⟩
  have off := fun r hr => short.support _ (shift r hr)
  have src := fun r hr => short.source _ (shift r hr)
  refine ⟨log_path (short.path.reg.translate hs).cont off src ?_, off, ?_, src⟩
  · intro k r hr
    have mem : s+r ∈ Ioo (0:ℝ) (s+(t-s)) :=
      ⟨add_pos_of_nonneg_of_pos hs hr.1, add_lt_add_right hr.2 s⟩
    simpa only [Function.comp_def, one_smul] using
      (short.path.eqn k _ mem).scomp r ((hasDerivAt_id' r).const_add s)
  intro k
  rw [add_zero]
  by_cases keep : frequency k ≤ N
  · rw [ite_eq_left keep, inverseWeight, velocity]
    by_cases zero : k = 0
    · subst k
      rw [frequency_zero, zero_smul, smul_zero]
      have leftCut := cut.shorten (st.trans ht)
      apply heat_zero_mode (z := fun r => u r 0) hs (frequency 0 ^ 2)
        (leftCut.path.reg.cont 0) (by simp [cut.init, inverseWeight, frequency_zero])
      intro r hr
      have src0 : f r 0 = 0 := by
        rw [leftCut.source r (Ioo_subset_Icc_self hr) 0]
        simp [frequency_zero, hn.le, flux, bilinear, weightedPair]
      simpa only [src0, zero_sub] using leftCut.path.eqn 0 r hr
    rw [frequency, inv_smul_smul₀ (mt (ref_length_zero k).mp zero)]
  rw [ite_eq_right keep, cut.support s ⟨hs, st.trans ht⟩ k (lt_of_not_ge keep)]

/-- The retained velocity mass grows by at most the exponential of a quarter budget. -/
theorem peak_growth (cut : LogCut N T Z u f) (hn : 0 < N) (ht : 0 ≤ T) :
    logSize u T ≤ logSize u 0 * Real.exp (logBudget u T / 4) := by
  have size : ContinuousOn (logSize u) (Icc 0 T) := cut.path.vel.total
  let k := fun r => logSize u r ^ 2 / 4
  have step (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
      logSize u r / N ≤ logSize u 0 / N + ∫ x in (0:ℝ)..r, k x * (logSize u x / N) := by
    have nn := intervalIntegral.integral_nonneg (μ := volume) hr.1
      (fun x _ => mass_nonneg (residualDefect (u x) (f x)))
    simp_rw [k, div_mul_eq_mul_div]
    exact (le_add_of_nonneg_right nn).trans (cut.balance hn r hr)
  have bound := integral_comparison (q := fun s => logSize u s / N) (k := k)
    (a := logSize u 0 / N) (div_nonneg (mass_nonneg _) hn.le) ht
    (size.div_const N) ((size.pow 2).div_const 4)
    (fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)) step
  change logSize u T / N ≤ logSize u 0 / N * Real.exp (∫ x in (0:ℝ)..T, logSize u x ^ 2 / 4)
    at bound
  rw [intervalIntegral.integral_div, div_mul_eq_mul_div] at bound
  exact (div_le_div_iff_of_pos_right hn).mp bound

/-- The budget cost of growth between arbitrary endpoint levels. -/
theorem peak_cost (cut : LogCut N T Z u f) (hn : 0 < N)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (hL : logSize u s = L) (hH : logSize u t = H) (hpositive : 0 < L) :
    4 * Real.log (H/L) ≤ logBudget u t - logBudget u s := by
  have bound := peak_growth (peak_translate cut hn hs st ht) hn (sub_nonneg.mpr st)
  change logSize u (s+(t-s)) ≤ logSize u (s+0) *
    Real.exp ((∫ r in (0:ℝ)..(t-s), logSize u (s+r) ^ 2) / 4) at bound
  rw [intervalIntegral.integral_comp_add_left (fun x => logSize u x ^ 2) s,
    add_sub_cancel, add_zero, hL, hH] at bound
  have c : ContinuousOn (fun r => logSize u r ^ 2) (Icc 0 T) := cut.path.vel.total.pow 2
  rw [logBudget, logBudget, intervalIntegral.integral_interval_sub_left
    ((c.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans st))
    ((c.mono (Icc_subset_Icc le_rfl (st.trans ht))).intervalIntegrable_of_Icc hs)]
  rcases ((show 0 ≤ logSize u t from mass_nonneg _).trans_eq hH).eq_or_lt with zero | hp
  · rw [← zero, zero_div, Real.log_zero, mul_zero]
    exact intervalIntegral.integral_nonneg st (fun _ _ => sq_nonneg _)
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 4), Real.log_le_iff_le_exp (div_pos hp hpositive)]
  exact (div_le_iff₀' hpositive).mpr bound

end PeriodicFlow
