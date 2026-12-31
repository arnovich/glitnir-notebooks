import PeriodicFlow.SimTrial

/-! A velocity error bound encloses the time integral on the entire
cell, including the values between numerical observations. -/
namespace PeriodicFlow
open Set MeasureTheory

private theorem sim_triangle {v a : Spectrum} (sv : Summable fun k => ‖v k‖)
    (sa : Summable fun k => ‖a k‖) (sd : Summable fun k => ‖(v - a) k‖) :
    mass a ≤ mass v + mass (v-a) ∧ mass v ≤ mass a + mass (v-a) := by
  constructor
  · rw [mass,mass,mass,← sv.tsum_add sd]
    apply sa.tsum_le_tsum _ (sv.add sd)
    intro k
    simp only [Pi.sub_apply,norm_sub_rev (v k) (a k),add_comm ‖v k‖]
    exact norm_le_norm_sub_add _ _
  · simpa only [sub_add_cancel] using
      (show mass (v-a+a) ≤ mass (v-a)+mass a from (mass_add _ _ sd sa).2).trans
        (add_comm _ _).le

theorem sim_mass_error {v a : Spectrum} {e : ℝ} (sv : Summable fun k => ‖v k‖)
    (sa : Summable fun k => ‖a k‖) (err : mass (v-a) ≤ e) :
    |mass v - mass a| ≤ e := by
  have sd := Summable.of_nonneg_of_le (fun k => norm_nonneg ((v-a) k))
    (fun k => norm_sub_le (v k) (a k)) (sv.add sa)
  obtain ⟨lo,hi⟩ := sim_triangle sv sa sd
  exact abs_le.mpr ⟨by linarith only [lo,err], by linarith only [hi,err]⟩

variable {N h L U D e t T : ℝ} {a f z g : ℝ → Spectrum} {Z : Spectrum}

theorem SimTrial.squared (trial : SimTrial N h a f L U D) (cut : LogCut N T Z z g)
    {r s : ℝ} (hr : r ∈ Icc (0:ℝ) T) (hs : s ∈ Icc (0:ℝ) h)
    (err : mass (velocity frequency (z r) - a s) ≤ e) :
    (max 0 (L-e))^2 ≤ logSize z r ^ 2 ∧ logSize z r ^ 2 ≤ (U+e)^2 := by
  let v := velocity frequency (z r)
  have sv : Summable fun k => ‖v k‖ := cut.path.vel.series r hr
  have sa := (log_regular_on trial.cont trial.off).series s hs
  change mass (v-a s) ≤ e at err
  obtain ⟨ba,bb⟩ := abs_le.mp (sim_mass_error sv sa err)
  obtain ⟨lo,hi⟩ := trial.bounds s hs
  change _ ≤ mass v ^ 2 ∧ mass v ^ 2 ≤ _
  exact ⟨pow_le_pow_left₀ (le_max_left _ _)
    (max_le (mass_nonneg _) (by linarith only [lo,ba])) 2,
    pow_le_pow_left₀ (mass_nonneg _) (by linarith only [hi,bb]) 2⟩

theorem SimTrial.integral (trial : SimTrial N h a f L U D) (cut : LogCut N T Z z g)
    (ht : 0 ≤ t) (hh : 0 < h) (le : t+h ≤ T)
    (tube : ∀ s ∈ Icc (0:ℝ) h, mass (velocity frequency (z (t+s)) - a s) ≤ e) :
    logBudget z t + h * (max 0 (L-e))^2 ≤ logBudget z (t+h) ∧
    logBudget z (t+h) ≤ logBudget z t + h * (U+e)^2 := by
  have right : t ≤ t+h := le_add_of_nonneg_right hh.le
  have cont : ContinuousOn (fun s => logSize z s ^ 2) (Icc 0 T) := cut.path.vel.total.pow 2
  have before := (cont.mono (Icc_subset_Icc le_rfl (right.trans le))).intervalIntegrable_of_Icc
    (μ := volume) ht
  have cell := (cont.mono (Icc_subset_Icc ht le)).intervalIntegrable_of_Icc
    (μ := volume) right
  have point (r : ℝ) (hr : r ∈ Icc t (t+h)) :
      (max 0 (L-e))^2 ≤ logSize z r ^ 2 ∧ logSize z r ^ 2 ≤ (U+e)^2 := by
    have hs : r-t ∈ Icc (0:ℝ) h := ⟨sub_nonneg.mpr hr.1,by linarith only [hr.2]⟩
    exact trial.squared cut (Icc_subset_Icc ht le hr) hs
      (by simpa only [add_sub_cancel] using tube (r-t) hs)
  have lower := intervalIntegral.integral_mono_on right intervalIntegrable_const cell
    (fun r hr => (point r hr).1)
  have upper := intervalIntegral.integral_mono_on right cell intervalIntegrable_const
    (fun r hr => (point r hr).2)
  simp only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at lower upper
  unfold logBudget
  rw [← intervalIntegral.integral_add_adjacent_intervals before cell]
  exact ⟨add_le_add le_rfl lower,add_le_add le_rfl upper⟩

end PeriodicFlow
