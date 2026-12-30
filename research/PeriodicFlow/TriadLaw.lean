import PeriodicFlow.FormationWeight
import PeriodicFlow.TriadFinite
import PeriodicFlow.TriadGrowth

/-! A double logarithmic lower bound in the observation radius.
Take the Galerkin limit first at each fixed radius. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

theorem triad_weight_upper {K : ℝ} (hk : 1 ≤ K) : triadWeight K ≤ 125*K^4 := by
  have pos := zero_lt_one.trans_le hk
  calc
    _ ≤ K^3 * viscWeight K := by
      rw [triadWeight,viscWeight,Finset.mul_sum]
      refine Finset.sum_le_sum fun k mem => ?_
      have small : frequency k ≤ K := (log_finite _).mem_toFinset.mp mem
      rcases (frequency_nonneg k).eq_or_lt with hz|hh
      · simp [← hz]
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact (show frequency k * frequency k^2 = frequency k^3 by ring).le.trans
        (pow_le_pow_left₀ hh.le small 3)
    _ ≤ K^3 * (125*K) := mul_le_mul_of_nonneg_left (formation_weight hk) (by positivity)
    _ = _ := by ring

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

theorem triad_observed_growth (fail : ¬ LogRegular Z T)
    (rule : TriadAbsorbRule) (threshold : BurstThresholdRule) :
    ∃ C : ℝ, ∀ j : ℕ, ∀ H : ℝ, (2:ℝ)^(2^j : ℕ) ≤ H →
      ∀ᶠ n in atTop, j * (octaveFloor/2) - C ≤
        ∫ t in (0:ℝ)..T, triadPrefix H (u n) H t := by
  obtain ⟨pos,last,_⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨B,hb,burst⟩ := triad_late_growth_above cuts data ht fail (half_pos pos)
    (half_lt_self pos) rule threshold
  have grow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨m,hm⟩ := ((grow.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℕ) < 2))).eventually (eventually_ge_atTop (B^4))).exists
  change B^4 ≤ (2:ℝ)^(2^m : ℕ) at hm
  refine ⟨m * (octaveFloor/2) + 125*mass Z^4,fun j H huge => ?_⟩
  by_cases small : j < m
  · refine Eventually.of_forall fun n => ?_
    have jm : (j:ℝ) ≤ m := by exact_mod_cast small.le
    refine le_trans ?_ (intervalIntegral.integral_nonneg ht.le
      (fun r _ => triad_prefix_nonneg H (u n) H r))
    linarith only [mul_le_mul_of_nonneg_right jm octave_floor_pos.le,
      pow_nonneg (mass_nonneg Z) 4]
  let ℓ := j-m
  let K := B^(2^ℓ : ℕ)
  have one : 1 ≤ K := one_le_pow₀ hb.le
  have eq : m + ℓ = j := Nat.add_sub_of_le (le_of_not_gt small)
  have limit : K^4 ≤ H := by
    refine le_trans ?_ huge
    rw [← eq,pow_add,pow_mul]
    unfold K
    rw [← pow_mul,Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm _
  have kh := (le_self_pow₀ one (by norm_num : (4:ℕ) ≠ 0)).trans limit
  have hp := (zero_lt_one.trans_le one).trans_le kh
  have err : triadWeight K * mass Z^4 / H ≤ 125 * mass Z^4 := by
    rw [div_le_iff₀ (by positivity)]
    have w := (triad_weight_upper one).trans
      (mul_le_mul_of_nonneg_left limit (by norm_num : (0:ℝ) ≤ 125))
    linarith only [mul_le_mul_of_nonneg_right w (pow_nonneg (mass_nonneg Z) 4)]
  filter_upwards [burst ℓ K le_rfl,grow.eventually (eventually_ge_atTop H)] with n high hn
  have all := (triad_prefix_cont (cuts n) K).intervalIntegrable_of_Icc (μ := volume) ht.le
  have lower := high.trans (intervalIntegral.integral_mono_interval (half_pos pos).le
    (half_lt_self pos).le last (Eventually.of_forall (triad_prefix_nonneg _ _ K)) all)
  have upper := triad_tail_cost (cuts n) data ht (zero_lt_one.trans_le one) kh hn
  rw [← eq,Nat.cast_add]
  linarith only [lower,upper,err]

theorem triad_growth_iff (rule : TriadAbsorbRule) (threshold : BurstThresholdRule) :
    LogRegular Z T ↔ ∃ a : ℝ, a < octaveFloor/2 ∧ ∃ᶠ j : ℕ in atTop,
      let H := (2:ℝ)^(2^j : ℕ)
      ∃ᶠ n in atTop, (∫ t in (0:ℝ)..T, triadPrefix H (u n) H t) ≤ a*j := by
  constructor
  · intro reg
    obtain ⟨C,bound⟩ := (triad_cost_iff cuts data ht rule threshold).mp reg
    have pos : 0 < octaveFloor/4 := by have := octave_floor_pos; positivity
    refine ⟨octaveFloor/4,by linarith only [pos],Eventually.frequently ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C/(octaveFloor/4))]
      with j big
    let H := (2:ℝ)^(2^j : ℕ)
    have large := (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop H)
    refine ((bound H (by unfold H; positivity)).and_eventually large).mono ?_
    rintro n ⟨work,hn⟩
    have measured := intervalIntegral.integral_mono_on ht.le
      ((triad_prefix_cont_at (cuts n) H H).intervalIntegrable_of_Icc (μ := volume) ht.le)
      ((triad_prefix_cont (cuts n) H).intervalIntegrable_of_Icc ht.le)
      (fun r _ => triad_observed_le _ hn r)
    exact (measured.trans work).trans ((div_le_iff₀' pos).mp big)
  rintro ⟨a,ha,pass⟩
  by_contra fail
  obtain ⟨C,high⟩ := triad_observed_growth cuts data ht fail rule threshold
  obtain ⟨j,often,large⟩ := (pass.and_eventually
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (C/(octaveFloor/2-a)))).exists
  obtain ⟨n,small,big⟩ := (often.and_eventually (high j _ le_rfl)).exists
  linarith only [small,big,(div_lt_iff₀ (sub_pos.mpr ha)).mp large]

end PeriodicFlow
