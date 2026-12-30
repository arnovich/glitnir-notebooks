import PeriodicFlow.LogCriterion
import PeriodicFlow.SignedTransfer
import PeriodicFlow.TriPenalty

/-! Regularity gives a single bound on the accumulated excess production
on all sufficiently fine cutoffs, for any fixed threshold. -/
namespace PeriodicFlow
open Filter Set

section
variable {N T s t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum} {i : ℕ}

theorem transit_early (cut : LogCut N T Z z g) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    logBudget z s ≤ logBudget z t :=
  intervalIntegral.integral_mono_interval le_rfl hs st
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((cut.path.vel.total.pow 2).mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc
      (hs.trans st))
end

section

variable {Z : Spectrum} {T : ℝ} {z g : ℕ → ℝ → Spectrum}
variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (reg : LogRegular Z T)
include cuts data ht reg

/-- One rate bound for all sufficiently fine cutoffs and all times. -/
theorem tri_rate_bound :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, viscRate (2^n) (z n) t ≤ B := by
  obtain ⟨K,cap⟩ := reg.bounded data ht
  refine ⟨mass (velocity frequency Z)^2 * Real.exp (K/2),?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop K] with n large
  intro t mem
  have bound := (cap _ large).2
  rw [gal_budget_eq data (by positivity) ht.le (cuts n)] at bound
  have budget := (transit_early (cuts n) mem.1 mem.2 le_rfl).trans bound
  have growth := transit_growth (cuts n) le_rfl mem.1 mem.2
  rw [show logBudget (z n) 0 = 0 by simp [logBudget],sub_zero] at growth
  exact growth.trans (mul_le_mul (transit_initial (cuts n) data) (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right budget (by norm_num))) (Real.exp_pos _).le (sq_nonneg _))

end

theorem tri_power_cap {n : ℕ} {T t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (A : ℝ) :
    2 * triNetPower (2^n) z A t ≤ residenceViscosity (2^n) z t +
      4000000 * viscRate (2^n) z t ^ 3 := by
  let S := (log_finite (2^n)).toFinset
  let v := velocity frequency (z t)
  have phys : PhysicalData v := cut.physical data (by positivity) t ht
  have total : 2 * (∑ k ∈ S, ∑ q ∈ S, frequency k ^ 2 * triKernel v k q) ≤
      residenceViscosity (2^n) z t + 4000000 * viscRate (2^n) z t ^ 3 := by
    simpa only [one_pow,one_mul,mul_one,triKernel] using tri_penalty (δ := 1) cut ht
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) total
  refine Finset.sum_le_sum fun k _ => ?_
  have nn (q : RefGrid) := mul_nonneg (sq_nonneg (frequency k)) (tri_kernel_nonneg v k q)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun q => frequency q ^ 2 < frequency k ^ 2) S) fun q _ _ => nn q)
  refine Finset.sum_le_sum fun q hq => ?_
  unfold triTerm triTrim
  rw [max_eq_left (sq_nonneg (frequency k)), max_eq_left (sq_nonneg (frequency q))]
  refine le_trans (add_le_of_nonpos_right (min_le_right _ _)) (max_le ?_ (nn q))
  have work : triExchange v k q ≤ triKernel v k q :=
    (le_abs_self _).trans (tri_kernel phys k q)
  have paid := mul_le_mul_of_nonneg_left work (sub_nonneg.mpr (Finset.mem_filter.mp hq).2.le)
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (tri_kernel_nonneg v k q))).trans (paid.trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (tri_kernel_nonneg v k q)))

/-- After normalization a cubic production bound costs at most the
square of the instantaneous dissipation times a fixed constant. -/
theorem tri_rate_cap {n : ℕ} {T t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (A : ℝ) :
    triPrefixRate (2^n) z A t ≤ 4000000 * viscRate (2^n) z t ^ 2 := by
  have hd := visc_rate_nonneg (2^n) z t
  unfold triPrefixRate
  rw [div_le_iff₀ (by positivity)]
  linarith only [tri_power_cap cut data ht A, sq_nonneg (viscRate (2^n) z t)]

theorem tri_upper {Z : Spectrum} {T : ℝ} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (reg : LogRegular Z T) (A : ℝ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, triPrefix (2^n) (z n) A t ≤ K := by
  obtain ⟨B, cap⟩ := tri_rate_bound cuts data ht reg
  refine ⟨T * (4000000 * B ^ 2), ?_⟩
  filter_upwards [cap] with n small
  intro t mem
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) mem.2
  have bound (r : ℝ) (hr : r ∈ Icc (0:ℝ) t) :
      triPrefixRate (2^n) (z n) A r ≤ 4000000 * B ^ 2 :=
    (tri_rate_cap (cuts n) data (sub hr) A).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (visc_rate_nonneg _ _ _) (small r (sub hr)) 2) (by norm_num))
  have total := intervalIntegral.integral_mono_on mem.1
    (((tri_prefix_cont (cuts n) A).mono sub).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) mem.1)
    (intervalIntegrable_const (c := 4000000 * B ^ 2)) bound
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at total
  exact total.trans (mul_le_mul_of_nonneg_right mem.2 (by positivity))

end PeriodicFlow
