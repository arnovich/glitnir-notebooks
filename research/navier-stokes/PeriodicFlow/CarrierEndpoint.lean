import PeriodicFlow.CarrierWork
import PeriodicFlow.CarrierCount
import PeriodicFlow.EarlyGapLookback
import PeriodicFlow.ReverseEndpoint

/-! A shortfall uniform in the cutoff on an explicit initial interval.
For longer times a failed test requires a high-frequency peak and a
quantified history of Fourier mass on every preceding subinterval. -/
namespace PeriodicFlow
open Set Filter

variable {n : ℕ} {Z : Spectrum} {h T t : ℝ} {z g : ℝ → Spectrum}

theorem carrier_early (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h) (wide : mass Z ≤ 99/100*h)
    (short : 2*t*mass Z^2 ≤ 3) :
    farWork (2^n) z h t ≤ (1-1/100)*farDrain (2^n) z t := by
  refine carrier_cap cut data ht hh fun r hr => ?_
  have mem : r ∈ Icc (0:ℝ) T := ⟨hr.1,hr.2.trans ht.2⟩
  have cmp := mul_le_mul_of_nonneg_right hr.2 (sq_nonneg (mass Z))
  have small : 2*r*mass Z^2 ≤ 3 := by linarith only [cmp,short]
  exact (carrier_size cut mem h).trans ((early_gap_size cut data (by positivity) mem small).trans
    (by linarith only [wide]))

theorem carrier_sparse (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h)
    (few : ∀ r ∈ Icc (0:ℝ) t, carrierCount (2^n) z h r * mass Z^2 ≤ (198/100*h)^2) :
    farWork (2^n) z h t ≤ (1-1/100)*farDrain (2^n) z t := by
  refine carrier_cap cut data ht hh fun r hr => le_of_not_gt fun high => ?_
  have mem : r ∈ Icc (0:ℝ) T := ⟨hr.1,hr.2.trans ht.2⟩
  exact (carrier_concentration cut data mem hh high).1.not_ge (few r hr)

theorem carrier_history (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : 0 ≤ T) (hh : 0 < h)
    (large : (1-1/100)*farDrain (2^n) z T < farWork (2^n) z h T) :
    ∃ r ∈ Icc (0:ℝ) T, 198/100*h < carrierMass (2^n) z h r ∧
      (198/100*h)^2 < carrierCount (2^n) z h r * mass Z^2 ∧
      (198/100*h)^2*h^2 < carrierCount (2^n) z h r * viscRate (2^n) z r ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ r →
        2*Real.log (1+(r-a)*(198/100*h)^2/2) - 2*Real.log (1+(r-b)*(198/100*h)^2/2)
          ≤ logBudget z b - logBudget z a := by
  have peak : ∃ r ∈ Icc (0:ℝ) T, 198/100*h < carrierMass (2^n) z h r := by
    by_contra! no
    exact large.not_ge (carrier_cap cut data (right_mem_Icc.mpr ht) hh no)
  obtain ⟨r,hr,high⟩ := peak
  obtain ⟨many,price⟩ := carrier_concentration cut data hr hh high
  refine ⟨r,hr,high,many,price,fun a b ha ab br => ?_⟩
  exact early_gap_band cut data (by positivity) ha ab br hr.2 (by positivity)
    (high.le.trans (carrier_size cut hr h))

variable {u f : ℕ → ℝ → Spectrum}
variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

theorem carrier_endpoint (d : ℕ → ℝ) (H K : ℝ)
    (gap : ∀ᶠ n : ℕ in atTop, 0 < d n ∧ (d n)^2 ≤ H * n)
    (small : ∃ᶠ n : ℕ in atTop, 100*carrierCost (2^n) (u n) (d n) T ≤
      198*d n*farDrain (2^n) (u n) T + 400*d n*backwardWork (2^n) (u n) (d n) T +
      200*d n*(K*(n:ℝ)^2)) :
    LogRegular Z T ∧ ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 ≤ r →
      farWork (2^n) (u n) r T ≤ B := by
  apply reverse_endpoint cuts data ht (δ := 1/100) (by norm_num) d H K
    (gap.mono fun _ a => ⟨a.1.le,a.2⟩)
  refine (small.and_eventually gap).mono fun n hyp => ?_
  have pass := carrier_shortfall (cuts n) data (right_mem_Icc.mpr ht.le) hyp.2.1 hyp.1
  rw [reverse_split (cuts n) ht.le (d n)] at pass
  linarith only [pass]

theorem carrier_obstruction (fail : ¬ LogRegular Z T) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → h^2 ≤ H * n →
      ∃ r ∈ Icc (0:ℝ) T, 198/100*h < carrierMass (2^n) (u n) h r ∧
        (198/100*h)^2 < carrierCount (2^n) (u n) h r * mass Z^2 ∧
        (198/100*h)^2*h^2 < carrierCount (2^n) (u n) h r * viscRate (2^n) (u n) r ∧
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ r →
          2*Real.log (1+(r-a)*(198/100*h)^2/2) - 2*Real.log (1+(r-b)*(198/100*h)^2/2)
            ≤ logBudget (u n) b - logBudget (u n) a := by
  filter_upwards [reverse_obstruction cuts data ht fail (δ := 1/100) (by norm_num) H 0]
    with n large
  intro h hh gap
  apply carrier_history (cuts n) data ht.le hh
  rw [reverse_split (cuts n) ht.le h]
  linarith only [large h hh.le gap]

end PeriodicFlow
