import PeriodicFlow.CarrierRate

/-! Control total variation before using reverse transfers to obtain a
one-percent shortfall. No pointwise assumption on the signs is required. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def carrierCost (N : ℝ) (z : ℝ → Spectrum) (h t : ℝ) :=
  ∫ r in (0:ℝ)..t, carrierMass N z h r * residenceViscosity N z r

variable {n : ℕ} {T t h E : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem carrier_work (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 0 ≤ h) :
    2*h * (farWork (2^n) z h t + 2 * backwardWork (2^n) z h t) ≤
      carrierCost (2^n) z h t := by
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl ht.2
  have a := ((far_cont cut h).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have b := ((direction_cont cut h (-1)).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have c := (((carrier_cont cut h).mul (twice_visc_cont cut)).mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have le := intervalIntegral.integral_mono_on ht.1
    ((a.add (b.const_mul 2)).const_mul (2*h)) c fun _ hr => carrier_rate cut data (sub hr) hh
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add a (b.const_mul _),
    intervalIntegral.integral_const_mul] at le
  exact le

theorem carrier_absorb {h F V B P E : ℝ} (hh : 0 < h)
    (work : 2*h*(F+2*V) ≤ B) (budget : 100*B ≤ 198*h*P + 400*h*V + 200*h*E) :
    F ≤ (1-1/100)*P + E := by
  apply (mul_le_mul_iff_right₀ hh).mp
  linarith only [work,budget]

theorem carrier_shortfall (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (pay : 100 * carrierCost (2^n) z h t ≤ 198*h*farDrain (2^n) z t +
      400*h*backwardWork (2^n) z h t + 200*h*E) :
    farWork (2^n) z h t ≤ (1-1/100)*farDrain (2^n) z t + E :=
  carrier_absorb hh (carrier_work cut data ht hh.le) pay

theorem carrier_cap (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (cap : ∀ r ∈ Icc (0:ℝ) t, carrierMass (2^n) z h r ≤ 198/100*h) :
    farWork (2^n) z h t ≤ (1-1/100)*farDrain (2^n) z t := by
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl ht.2
  have a := (((carrier_cont cut h).mul (twice_visc_cont cut)).mono sub).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have b := ((twice_visc_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have le := intervalIntegral.integral_mono_on ht.1 a (b.const_mul (198/100*h))
    fun r hr => mul_le_mul_of_nonneg_right (cap r hr) (rise_viscosity_nonneg _ _ _)
  rw [intervalIntegral.integral_const_mul] at le
  have high : carrierCost (2^n) z h t ≤ 198/100*h*farDrain (2^n) z t := le
  have back : 0 ≤ 400*h*backwardWork (2^n) z h t :=
    mul_nonneg (by positivity) (direction_nonneg _ _ _ _ ht.1)
  apply le_of_le_of_eq (carrier_shortfall (E := 0) cut data ht hh ?_) (add_zero _)
  linarith only [high,back]

end PeriodicFlow
