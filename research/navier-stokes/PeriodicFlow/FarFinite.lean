import PeriodicFlow.FarEndpoint
import PeriodicFlow.FarPrefix

/-! A strict finite test, with room for an enclosure of signed work.
On a smooth interval some dyadic index passes for each fixed gap. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {T R U h : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}

theorem far_finite {n : ℕ} {u f : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : 0 < T)
    (hr : 0 < R) (cap : mass Z ≤ R) (hh : 0 ≤ h) (large : R < 2^n)
    (pos : 0 < logThreshold (2^n) R) (enclosure : farWork (2^n) u h T ≤ U)
    (pass : farScale Z * (2 * mass (velocity frequency Z)^2 + 4*U + farPrice Z * h^4) <
      logThreshold (2^n) R ^ 2) : LogRegular Z T := by
  apply log_continue data ht hr cap large
  rw [gal_budget_eq data (hr.trans large) ht.le cut]
  have upper := far_upper cut data ht.le hh
  have cmp := (far_product cut data ht.le).trans (mul_le_mul_of_nonneg_left upper
    (by unfold farScale; positivity))
  have small := mul_le_mul_of_nonneg_left enclosure
    (show 0 ≤ farScale Z by unfold farScale; positivity)
  by_contra! lower
  linarith only [pass,cmp,small,pow_le_pow_left₀ pos.le lower 2]

private theorem far_dominate {n : ℕ} {t : ℝ} {u f : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 0 ≤ h) :
    2 * farFlow (2^n) u h t ≤ residenceViscosity (2^n) u t +
      4000000 * viscRate (2^n) u t ^ 3 := by
  let S := (log_finite (2^n)).toFinset
  let v := velocity frequency (u t)
  have phys : PhysicalData v := cut.physical data (by positivity) t ht
  have total : 2 * (∑ k ∈ S, ∑ q ∈ S, frequency k ^ 2 * triKernel v k q) ≤
      residenceViscosity (2^n) u t + 4000000 * viscRate (2^n) u t ^ 3 := by
    simpa only [one_pow,one_mul,mul_one,triKernel] using tri_penalty (δ := 1) cut ht
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) total
  refine Finset.sum_le_sum fun k _ => ?_
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun q => h < frequency q ∧ h < frequency k - frequency q) S)
    fun q _ _ => mul_nonneg (sq_nonneg _) (tri_kernel_nonneg v k q))
  refine Finset.sum_le_sum fun q hq => ?_
  have gap := (Finset.mem_filter.mp hq).2.2
  have le : frequency q ≤ frequency k := by linarith only [hh,gap]
  have small := pow_le_pow_left₀ (frequency_nonneg _) le 2
  have work : triExchange v k q ≤ triKernel v k q := (le_abs_self _).trans (tri_kernel phys k q)
  exact (mul_le_mul_of_nonneg_left work (sub_nonneg.mpr small)).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (tri_kernel_nonneg v k q))

theorem far_uniform (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (reg : LogRegular Z T) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → farWork (2^n) (z n) h T ≤ B := by
  obtain ⟨K,bound⟩ := reg.bounded data ht
  obtain ⟨D,rate⟩ := tri_rate_bound cuts data ht reg
  refine ⟨(twiceConstant Z 0 * Real.exp K / 2000000 + T * (4000000 * D^3))/2,?_⟩
  filter_upwards [rate,(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop K] with n small big
  intro h hh
  have cap := (bound _ big).2
  rw [gal_budget_eq data (by positivity) ht.le (cuts n)] at cap
  have drain := twice_drain (cuts n) data ht.le (A := 0) le_rfl
    (fun _ mem => (far_prefix (cuts n) data mem 0).trans cap)
  have a := (far_cont (cuts n) h).intervalIntegrable_of_Icc (μ := volume) ht.le
  have b := (twice_visc_cont (cuts n)).intervalIntegrable_of_Icc (μ := volume) ht.le
  have up := intervalIntegral.integral_mono_on ht.le (a.const_mul 2)
    (b.add (intervalIntegrable_const (c := 4000000 * D^3))) (fun r mem =>
      (far_dominate (cuts n) data mem hh).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (visc_rate_nonneg _ _ _)
          (small r mem) 3) (by norm_num))))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add b intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at up
  unfold farWork
  linarith only [up,drain]

theorem far_finite_iff (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (hr : 0 < R) (cap : mass Z ≤ R) (hh : 0 ≤ h) :
    LogRegular Z T ↔ ∃ n : ℕ, R < 2^n ∧ 0 < logThreshold (2^n) R ∧
      farScale Z * (2 * mass (velocity frequency Z)^2 +
        4 * farWork (2^n) (z n) h T + farPrice Z * h^4) < logThreshold (2^n) R ^ 2 := by
  constructor
  · intro reg
    obtain ⟨B,hb⟩ := far_uniform cuts data ht reg
    let C := farScale Z * (2 * mass (velocity frequency Z)^2 + 4*B + farPrice Z * h^4)
    have grow : Tendsto (fun n : ℕ => Real.log ((2:ℝ)^n/R)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_div_const hr)
    obtain ⟨n,big,wide,low⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop R).and
      ((grow.eventually_gt_atTop (|C|+1)).and hb)).exists
    have top : |C|+1 < logThreshold (2^n) R := by
      unfold logThreshold
      linarith only [wide,abs_nonneg C,show 0 ≤ 2*R/2^n by positivity]
    have one := lt_of_le_of_lt (by linarith only [abs_nonneg C] : 1 ≤ |C|+1) top
    refine ⟨n,big,zero_lt_one.trans one,?_⟩
    have cost := mul_le_mul_of_nonneg_left (low h hh)
      (show 0 ≤ farScale Z by unfold farScale; positivity)
    have lt := lt_of_le_of_lt (le_abs_self C) (lt_add_one _ |>.trans top)
    have hi := lt.trans_le (le_self_pow₀ one.le (by norm_num : (2:ℕ) ≠ 0))
    unfold C at hi
    linarith only [hi,cost]
  rintro ⟨n,large,pos,pass⟩
  exact far_finite (cuts n) data ht hr cap hh large pos le_rfl pass

end PeriodicFlow
