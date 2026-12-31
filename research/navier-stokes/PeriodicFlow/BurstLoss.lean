import PeriodicFlow.FarDrain

/-! On an interval of enstrophy between A/2 and A, compare the kinetic
loss with both elapsed time and the palinstrophy spent on the interval. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t A : ℝ}

theorem burst_drain_eq (cut : LogCut (2^n) T Z u f) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    farDrain (2^n) u t - farDrain (2^n) u s = ∫ r in s..t, residenceViscosity (2^n) u r := by
  have c := twice_visc_cont cut
  exact intervalIntegral.integral_interval_sub_left
    ((c.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans st))
    ((c.mono (Icc_subset_Icc le_rfl (st.trans ht))).intervalIntegrable_of_Icc hs)

theorem drain_mono (cut : LogCut (2^n) T Z u f) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    farDrain (2^n) u s ≤ farDrain (2^n) u t := by
  rw [← sub_nonneg, burst_drain_eq cut hs st ht]
  exact intervalIntegral.integral_nonneg st fun _ _ => rise_viscosity_nonneg _ _ _

/-- Interpolation between the zeroth and fourth moments at one time. -/
theorem burst_moment (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) :
    viscRate (2^n) u t ^ 2 ≤ mass Z^2 * residenceViscosity (2^n) u t := by
  have cap : logKinetic (2^n) Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
  have energy := (cut.decay data (by positivity) t ht).trans cap
  refine le_trans ?_ (mul_le_mul_of_nonneg_right energy (rise_viscosity_nonneg _ _ _))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
    (fun _ _ => by positivity) (fun k _ => ?_)
  exact le_of_eq (by ring)

theorem burst_loss (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (ha : 0 < A)
    (range : ∀ r ∈ Icc s t, A/2 ≤ viscRate (2^n) u r ∧ viscRate (2^n) u r ≤ A) :
    let J := viscLoss (2^n) u t - viscLoss (2^n) u s
    let Q := farDrain (2^n) u t - farDrain (2^n) u s
    0 ≤ J ∧ 0 ≤ Q ∧ J ≤ (t-s)*A ∧ A*J ≤ 2 * mass Z^2 * Q := by
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have d := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have p := ((twice_visc_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  refine ⟨sub_nonneg.mpr (visc_loss_mono cut hs st ht),
    sub_nonneg.mpr (drain_mono cut hs st ht), ?_, ?_⟩
  · rw [visc_loss_eq cut hs st ht]
    have h := intervalIntegral.integral_mono_on st d intervalIntegrable_const
      (fun r hr => (range r hr).2)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  · rw [visc_loss_eq cut hs st ht, burst_drain_eq cut hs st ht,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul (2 * mass Z^2)]
    refine intervalIntegral.integral_mono_on st (d.const_mul A) (p.const_mul _) ?_
    intro r hr
    have low := (range r hr).1
    have pos := (half_pos ha).le.trans low
    linarith only [mul_le_mul_of_nonneg_right low pos, burst_moment cut data (sub hr)]

end PeriodicFlow
