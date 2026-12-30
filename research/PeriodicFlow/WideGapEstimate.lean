import PeriodicFlow.AnnulusFlow
import PeriodicFlow.TransferFraction

/-! Space-time error of the frequency mask. The pointwise omitted-pair
estimate is integrated without taking any time maximum of the enstrophy. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

private theorem wide_integral {T b : ℝ} {a d p : ℝ → ℝ} (ht : 0 ≤ T)
    (ia : IntervalIntegrable a volume 0 T) (id : IntervalIntegrable d volume 0 T)
    (ip : IntervalIntegrable p volume 0 T) (hd : ∀ t, 0 ≤ d t) (hp : ∀ t, 0 ≤ p t)
    (bound : ∀ t ∈ Icc (0:ℝ) T, |a t| ≤ b * Real.sqrt (d t) * Real.sqrt (p t)) :
    (∫ t in (0:ℝ)..T, a t)^2 ≤ b^2 * (∫ t in (0:ℝ)..T, d t) * (∫ t in (0:ℝ)..T, p t) := by
  let j := b^2/4 * (∫ t in (0:ℝ)..T, d t)
  have nn : 0 ≤ j := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg ht fun t _ => hd t)
  rw [← sq_abs, show b^2 * (∫ t in (0:ℝ)..T, d t) = 4*j by unfold j; ring]
  apply twice_quadratic (abs_nonneg _) nn
  intro x hx
  have pt (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) :
      |a t| * x ≤ p t + (b^2/4 * x^2) * d t := by
    refine (mul_le_mul_of_nonneg_right (bound t mem) hx).trans ?_
    have h := sq_nonneg (Real.sqrt (p t) - b*x/2 * Real.sqrt (d t))
    rw [sub_sq, Real.sq_sqrt (hp t), mul_pow, Real.sq_sqrt (hd t)] at h
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs ht) hx).trans ?_
  have est := intervalIntegral.integral_mono_on ht (ia.abs.mul_const x)
    (ip.add (id.const_mul (b^2/4 * x^2))) pt
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add ip (id.const_mul _),
    intervalIntegral.integral_const_mul] at est
  unfold j
  linarith only [est]

variable {n : ℕ} {T h : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}

private theorem wide_cont (cut : LogCut (2^n) T Z u f) :
    ContinuousOn (residenceTransfer (2^n) u) (Icc 0 T) := by
  have c : ContinuousOn (residenceTransfer (2^n) u - residenceViscosity (2^n) u)
      (Icc 0 T) := residence_cont cut
  simpa only [sub_add_cancel] using c.add (twice_visc_cont cut)

/-- The exact endpoint and the time integral of the unfiltered nonlinear term. -/
theorem wide_balance (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, residenceTransfer (2^n) u t) =
      farDrain (2^n) u T + (viscRate (2^n) u T - viscRate (2^n) u 0)/2 := by
  have i := (wide_cont cut).intervalIntegrable_of_Icc (μ := volume) ht
  have j := (twice_visc_cont cut).intervalIntegrable_of_Icc (μ := volume) ht
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (visc_rate_cont cut)
    (fun _ hr => residence_deriv cut hr) ((i.sub j).const_mul 2)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub i j] at eq
  unfold farDrain
  linarith only [eq]

/-- Squared omission error, using only the initial kinetic energy at
this cutoff, the cubed gap and integrated palinstrophy. -/
theorem wide_energy_error (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : 0 ≤ T) (hh : 1 ≤ h) :
    (farDrain (2^n) u T + (viscRate (2^n) u T - viscRate (2^n) u 0)/2 -
      farWork (2^n) u h T)^2 ≤
      5000 * logKinetic (2^n) Z ^ 2 * h^3 * farDrain (2^n) u T := by
  let N := (2:ℝ)^n
  have hn : 0 ≤ h := zero_le_one.trans hh
  have en : 0 ≤ logKinetic N Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let b := 10000*h^3*logKinetic N Z
  have bn : 0 ≤ b := by unfold b; positivity
  have rate (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) :
      |residenceTransfer N u t - farFlow N u h t| ≤ Real.sqrt b * Real.sqrt (viscRate N u t) *
        Real.sqrt (residenceViscosity N u t) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt bn,Real.sq_sqrt (visc_rate_nonneg _ _ _),
      Real.sq_sqrt (rise_viscosity_nonneg _ _ _)]
    exact annulus_flow_sq cut data (by positivity) mem hh
  have i := (wide_cont cut).intervalIntegrable_of_Icc (μ := volume) ht
  have j := (far_cont cut h).intervalIntegrable_of_Icc (μ := volume) ht
  have d := (visc_rate_cont cut).intervalIntegrable_of_Icc (μ := volume) ht
  have p := (twice_visc_cont cut).intervalIntegrable_of_Icc (μ := volume) ht
  have e := wide_integral ht (i.sub j) d p (visc_rate_nonneg _ _) (rise_viscosity_nonneg _ _) rate
  rw [intervalIntegral.integral_sub i j,wide_balance cut ht,Real.sq_sqrt bn] at e
  have loss : 2 * viscLoss N u T ≤ logKinetic N Z := by
    rw [← cut.energy_eq data (by positivity) T (right_mem_Icc.mpr ht)]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (far_drain_nonneg _ _ ht))
  change b * viscLoss N u T ≤ 5000 * logKinetic N Z ^ 2 * h^3
  unfold b
  linarith only [mul_le_mul_of_nonneg_left loss (show 0 ≤ h^3 * logKinetic N Z by positivity)]

/-- A common data-dependent bound valid simultaneously at all cutoffs. -/
theorem wide_error (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : 0 ≤ T) (hh : 1 ≤ h) :
    (farDrain (2^n) u T + (viscRate (2^n) u T - viscRate (2^n) u 0)/2 -
      farWork (2^n) u h T)^2 ≤
      5000 * mass Z^4 * h^3 * farDrain (2^n) u T := by
  have cap : logKinetic (2^n) Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
  have hn : 0 ≤ h := zero_le_one.trans hh
  have en : 0 ≤ logKinetic (2^n) Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have pn := far_drain_nonneg (2^n) u ht
  refine (wide_energy_error cut data ht hh).trans ?_
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  gcongr

end PeriodicFlow
