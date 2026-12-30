import PeriodicFlow.TerminalAE
import PeriodicFlow.TerminalSpike

/-! Localize dissipation on a time window using the kinetic energy below L
and the accumulated palinstrophy above H. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

/-- Squared homogeneous half-derivative norm on the band (L,H]. -/
def criticalBand (N L H : ℝ) (u : ℝ → Spectrum) (r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    if L < frequency k ∧ frequency k ≤ H then
      frequency k * ‖velocity frequency (u r) k‖ ^ 2 else 0

private theorem critical_mode {x a L H : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ L) (hh : 0 < H) :
    x^2 * a^2 ≤ L^2 * a^2 + H * (if L < x ∧ x ≤ H then x * a^2 else 0) +
      x^4 * a^2 / H^2 := by
  by_cases lo : L < x
  · by_cases mid : x ≤ H
    · rw [ite_eq_left ⟨lo, mid⟩]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [sq x, mul_assoc]
      exact mul_le_mul_of_nonneg_right mid (by positivity)
    rw [ite_eq_right (fun h => mid h.2)]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ x^2 * a^2 * x^2 := by gcongr; exact (lt_of_not_ge mid).le
      _ = _ := by ring
  rw [ite_eq_right (fun h => lo h.1)]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg a)
  exact (sq_le_sq₀ hx hl).mpr (le_of_not_gt lo)

variable {n : ℕ} {Z : Spectrum} {u f : ℝ → Spectrum} {T s L H : ℝ}

theorem critical_band_cont (cut : LogCut (2^n) T Z u f) (L H : ℝ) :
    ContinuousOn (criticalBand (2^n) L H u) (Icc 0 T) := by
  unfold criticalBand
  refine continuousOn_finsetSum _ fun k _ => ?_
  by_cases h : L < frequency k ∧ frequency k ≤ H
  · simp only [ite_eq_left h]
    exact continuousOn_const.mul ((cut.path.vel.cont k).norm.pow 2)
  simp only [ite_eq_right h]
  exact continuousOn_const

/-- Control enstrophy at each time by the two tails and the middle band. -/
theorem critical_band_point (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ T) (hl : 0 ≤ L) (hh : 0 < H) :
    viscRate (2^n) u s ≤ L^2 * mass Z^2 + H * criticalBand (2^n) L H u s +
      residenceViscosity (2^n) u s / H^2 := by
  have cap : logKinetic (2^n) Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
  have e := (cut.decay data (by positivity) s ⟨hs, st⟩).trans cap
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e
    (sq_nonneg L)) le_rfl) le_rfl)
  unfold viscRate criticalBand logKinetic residenceViscosity
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => critical_mode (frequency_nonneg k) hl hh

/-- A window with large dissipation must charge the middle band when the
kinetic and palinstrophy tails are small enough. -/
theorem critical_band_split (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ T) (hl : 0 ≤ L) (hh : 0 < H) :
    viscLoss (2^n) u T - viscLoss (2^n) u s ≤
      (T-s)*L^2*mass Z^2 +
      H * (∫ r in s..T, criticalBand (2^n) L H u r) +
      farDrain (2^n) u T / H^2 := by
  have sub := Icc_subset_Icc hs (le_refl T)
  have d := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have b := ((critical_band_cont cut L H).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have p := ((twice_visc_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have m := intervalIntegral.integral_mono_interval hs st (le_refl T)
    (ae_of_all _ fun r => rise_viscosity_nonneg (2^n) u r)
    ((twice_visc_cont cut).intervalIntegrable_of_Icc (hs.trans st) (μ := volume))
  have c : IntervalIntegrable (fun _ => L^2 * mass Z^2) volume s T := intervalIntegrable_const
  have est := intervalIntegral.integral_mono_on st d
    ((c.add (b.const_mul H)).add (p.div_const (H^2)))
    (fun r hr => critical_band_point cut data (hs.trans hr.1) hr.2 hl hh)
  rw [intervalIntegral.integral_add (c.add (b.const_mul H)) (p.div_const _),
    intervalIntegral.integral_add c (b.const_mul H), intervalIntegral.integral_const,
    smul_eq_mul, ← mul_assoc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] at est
  rw [visc_loss_eq cut hs st le_rfl]
  exact est.trans (add_le_add le_rfl (div_le_div_of_nonneg_right m (sq_nonneg H)))

end PeriodicFlow
