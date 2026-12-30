import PeriodicFlow.FarFlow
import PeriodicFlow.FarDrain

/-! Bound integrated palinstrophy by signed work on the entire time slab.
The quartic price of the omitted frequency range is independent of the
unknown Fourier budget, the cutoff and the duration. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def farWork (N : ℝ) (u : ℝ → Spectrum) (h T : ℝ) :=
  ∫ r in (0:ℝ)..T, farFlow N u h r

def farPrice (Z : Spectrum) := farScale Z * (4 * mass Z^2)^2

private theorem far_absorb {b p q c g : ℝ} (hc : 0 < c) (hb : b^2 ≤ c*p) (hp : p ≤ q + g*b) :
    p ≤ 2*q + c*g^2 := by
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [mul_le_mul_of_nonneg_left hp hc.le,hb,sq_nonneg (c*g-b)]

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T h : ℝ}

theorem far_balance_scaled {δ : ℝ} (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : 0 ≤ T) (hh : 0 ≤ h) (hd : 0 < δ) :
    δ * viscRate (2^n) u T + δ*(2-δ) * farDrain (2^n) u T ≤
      δ * viscRate (2^n) u 0 + 2*δ * farWork (2^n) u h T +
        4*h^2*mass Z^2 * logBudget u T := by
  let N := (2:ℝ)^n
  let v := fun t => 2 * (residenceTransfer N u t - residenceViscosity N u t)
  have dv : ContinuousOn v (Icc 0 T) := continuousOn_const.mul (residence_cont cut)
  have a := dv.intervalIntegrable_of_Icc (μ := volume) ht
  have b := (twice_visc_cont cut).intervalIntegrable_of_Icc (μ := volume) ht
  have c := (far_cont cut h).intervalIntegrable_of_Icc (μ := volume) ht
  have d := (cut.path.vel.total.pow 2).intervalIntegrable_of_Icc (μ := volume) ht
  have e := intervalIntegral.integral_mono_on ht ((a.const_mul δ).add (b.const_mul (δ*(2-δ))))
    ((c.const_mul (2*δ)).add (d.const_mul (4*h^2*mass Z^2))) fun _ hr => far_rate_scaled cut data hr hh hd
  have slope (r : ℝ) (hr : r ∈ Ioo (0:ℝ) T) : HasDerivAt (viscRate N u) (v r) r :=
    residence_deriv cut hr
  rw [intervalIntegral.integral_add (a.const_mul _) (b.const_mul _),intervalIntegral.integral_add
    (c.const_mul _) (d.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (visc_rate_cont cut) slope a,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  unfold farDrain farWork logBudget
  simp only [Pi.pow_apply] at e
  unfold logSize
  linarith only [e]

theorem far_balance (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : 0 ≤ T) (hh : 0 ≤ h) :
    viscRate (2^n) u T + farDrain (2^n) u T ≤
      viscRate (2^n) u 0 + 2 * farWork (2^n) u h T +
        4*h^2*mass Z^2 * logBudget u T := by
  simpa [show (2:ℝ)-1 = 1 by norm_num] using
    far_balance_scaled cut data ht hh (show (0:ℝ) < 1 by norm_num)

theorem far_upper (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : 0 ≤ T) (hh : 0 ≤ h) :
    farDrain (2^n) u T ≤
      2 * mass (velocity frequency Z)^2 + 4 * farWork (2^n) u h T + farPrice Z * h^4 := by
  have pay := far_balance cut data ht hh
  have bound : farDrain (2^n) u T ≤
      (mass (velocity frequency Z)^2 + 2 * farWork (2^n) u h T) +
        4*h^2*mass Z^2 * logBudget u T := by
    linarith only [pay,transit_initial cut data,visc_rate_nonneg (2^n) u T]
  have pos : 0 < farScale Z := by unfold farScale; positivity
  refine (far_absorb pos (far_product cut data ht) bound).trans_eq ?_
  unfold farPrice
  ring

end PeriodicFlow
