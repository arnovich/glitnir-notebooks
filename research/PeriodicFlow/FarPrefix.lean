import PeriodicFlow.WeightedTime

/-! The squared Fourier mass controls every signed prefix at each finite
cutoff. The bound preserves the actual energy loss on the interval. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {n : ℕ} {s t T H : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

/-- Use the full convolution estimate before any interpolation. -/
private theorem far_power_bound (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (A : ℝ) :
    2 * triNetPower (2^n) z A t ≤
      residenceViscosity (2^n) z t + logSize z t ^ 2 * viscRate (2^n) z t := by
  let S := (log_finite (2^n)).toFinset
  let v := velocity frequency (z t)
  let C := fun k => ∑ q ∈ S, ‖v (k-q)‖ * (frequency q * ‖v q‖)
  have phys : PhysicalData v := cut.physical data (by positivity) t ht
  have off (k : RefGrid) (hk : k ∉ S) : v k = 0 := by
    have out := lt_of_not_ge (fun h : frequency k ≤ 2^n => hk ((log_finite _).mem_toFinset.mpr h))
    simp [v,velocity,cut.support t ht k out]
  have conv : (∑ k ∈ S, C k ^ 2) ≤ logSize z t ^ 2 * viscRate (2^n) z t :=
    tri_convolution S off
  have total : 2 * (∑ k ∈ S, ∑ q ∈ S, frequency k ^ 2 * triKernel v k q) ≤
      residenceViscosity (2^n) z t + ∑ k ∈ S, C k ^ 2 := by
    unfold residenceViscosity
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold triKernel
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change 2 * (frequency k ^ 2 * (‖v k‖ * C k)) ≤ frequency k ^ 4 * ‖v k‖ ^ 2 + C k ^ 2
    linarith only [sq_nonneg (frequency k^2 * ‖v k‖ - C k)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2))
    (total.trans (add_le_add le_rfl conv))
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

theorem far_prefix (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (A : ℝ) :
    triPrefix (2^n) z A t ≤ logBudget z T := by
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  refine le_trans ?_ (weighted_budget_mono cut ht)
  refine intervalIntegral.integral_mono_on ht.1
    (((tri_prefix_cont cut A).mono sub).intervalIntegrable_of_Icc (μ := volume) ht.1)
    (((cut.path.vel.total.pow 2).mono sub).intervalIntegrable_of_Icc ht.1) (fun r hr => ?_)
  have hd := visc_rate_nonneg (2^n) z r
  unfold triPrefixRate
  rw [div_le_iff₀ (by positivity)]
  linarith only [far_power_bound cut data (sub hr) A,sq_nonneg (logSize z r)]

/-- No continuation hypothesis. The final time can be shortened to t. -/
theorem far_work_upper (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (A : ℝ) :
    weightedWork (2^n) z A s t ≤
      Real.exp (logBudget z T) * (viscLoss (2^n) z t - viscLoss (2^n) z s) := by
  have sub := Icc_subset_Icc hs ht
  have c := ((weighted_work_cont cut (hs.trans (st.trans ht)) A).mono sub).intervalIntegrable_of_Icc
    (μ := volume) st
  have d := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  rw [visc_loss_eq cut hs st ht, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on st c (d.const_mul _) fun r hr =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (far_prefix cut data (sub hr) A))
      (visc_rate_nonneg _ _ _)

theorem far_work_quadratic (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (hn : 1 ≤ n)
    (cap : logBudget z t ≤ 2 * Real.log ((n:ℝ)+1) + H) (A : ℝ) :
    weightedWork (2^n) z A s t ≤
      4 * Real.exp H * (n:ℝ)^2 * (viscLoss (2^n) z t - viscLoss (2^n) z s) := by
  have big : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (far_work_upper (cut.shorten ht) data hs st le_rfl A).trans
    (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (visc_loss_mono cut hs st ht)))
  refine (Real.exp_le_exp.mpr cap).trans ?_
  rw [Real.exp_add,two_mul,Real.exp_add,Real.exp_log (by positivity)]
  have sq := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity)
    (show (n:ℝ)+1 ≤ 2*n by linarith only [big]) 2
  linarith only [mul_le_mul_of_nonneg_right sq (Real.exp_pos H).le]

/-- At a hypothetical failure the losses can be tiny, but cannot decay
as fast as the indicated exponential scale at every crossing. -/
theorem far_loss_floor {v f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (v i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T) (K : ℝ) :
    ∀ᶠ i : ℕ in atTop, ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧
      logBudget (v i) s = (i:ℝ)/256 ∧ logBudget (v i) t = (i:ℝ)/128 ∧
      K * (i:ℝ)^2 * Real.exp (-((i:ℝ)/128)) <
        viscLoss (2^i) (v i) t - viscLoss (2^i) (v i) s := by
  filter_upwards [weighted_crossing cuts data ht fail (A := 0) le_rfl K] with i high
  obtain ⟨s,t,hs,st,last,left,right,work⟩ := high
  refine ⟨s,t,hs,st,last,left,right,?_⟩
  have paid := work.trans_le (far_work_upper ((cuts i).shorten last) data hs st le_rfl 0)
  rw [right,mul_comm (Real.exp _)] at paid
  rwa [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]

end PeriodicFlow
