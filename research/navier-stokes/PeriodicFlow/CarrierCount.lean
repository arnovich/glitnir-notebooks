import PeriodicFlow.CarrierRate

/-! A large advecting tail requires many active modes relative to its
kinetic energy. All estimates hold at the same time and cutoff. -/
noncomputable section
namespace PeriodicFlow
open Set

def carrierActive (N : ℝ) (z : ℝ → Spectrum) (h t : ℝ) :=
  ((log_finite N).toFinset.filter fun p => h < frequency p).filter
    fun p => velocity frequency (z t) p ≠ 0

def carrierCount (N : ℝ) (z : ℝ → Spectrum) (h t : ℝ) : ℝ :=
  (carrierActive N z h t).card

def carrierKinetic (N : ℝ) (z : ℝ → Spectrum) (h t : ℝ) :=
  ∑ p ∈ carrierActive N z h t, ‖velocity frequency (z t) p‖^2

variable {n : ℕ} {N T t h : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

private theorem carrier_subset (N : ℝ) (z : ℝ → Spectrum) (h t : ℝ) :
    carrierActive N z h t ⊆ (log_finite N).toFinset :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem carrier_count (N : ℝ) (z : ℝ → Spectrum) (h t : ℝ) :
    carrierMass N z h t ^ 2 ≤ carrierCount N z h t * carrierKinetic N z h t := by
  let S := carrierActive N z h t
  let V := velocity frequency (z t)
  have reduce : carrierMass N z h t = ∑ p ∈ S, ‖V p‖ := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro p hp hp'
    have zero : V p = 0 := by
      by_contra nz
      exact hp' (Finset.mem_filter.mpr ⟨hp,nz⟩)
    exact norm_eq_zero.mpr zero
  have count : carrierCount N z h t = ∑ _p ∈ S, (1:ℝ) := by
    simp [carrierCount,S]
  rw [reduce,count,carrierKinetic]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => zero_le_one)
    (fun p _ => sq_nonneg _) (fun p _ => ?_)
  rw [one_mul]

theorem carrier_kinetic (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (h : ℝ) : carrierKinetic (2^n) z h t ≤ mass Z^2 := by
  have cap : logKinetic (2^n) Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
  rw [← cut.energy_eq data (by positivity) t ht] at cap
  refine le_trans ?_ ((le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (intervalIntegral.integral_nonneg ht.1 fun r _ => visc_rate_nonneg _ _ _))).trans cap)
  exact Finset.sum_le_sum_of_subset_of_nonneg (carrier_subset _ _ _ _) fun _ _ _ => sq_nonneg _

theorem carrier_kinetic_rate (hh : 0 ≤ h) :
    carrierKinetic N z h t * h^2 ≤ viscRate N z t := by
  unfold carrierKinetic viscRate
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (carrier_subset N z h t)
    fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine Finset.sum_le_sum fun p hp => ?_
  have hi := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hi.le 2) (sq_nonneg _)

theorem carrier_concentration (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 0 < h) (high : (198/100)*h < carrierMass (2^n) z h t) :
    ((198/100)*h)^2 < carrierCount (2^n) z h t * mass Z^2 ∧
    ((198/100)*h)^2*h^2 < carrierCount (2^n) z h t * viscRate (2^n) z t := by
  have strict := (pow_lt_pow_left₀ high (by positivity) (show (2:ℕ) ≠ 0 by decide)).trans_le
    (carrier_count _ _ _ _)
  have cn : 0 ≤ carrierCount (2^n) z h t := by unfold carrierCount; positivity
  refine ⟨strict.trans_le (mul_le_mul_of_nonneg_left (carrier_kinetic cut data ht h) cn),?_⟩
  have step := mul_lt_mul_of_pos_right strict (sq_pos_of_pos hh)
  rw [mul_assoc] at step
  exact step.trans_le (mul_le_mul_of_nonneg_left (carrier_kinetic_rate hh.le) cn)

end PeriodicFlow
