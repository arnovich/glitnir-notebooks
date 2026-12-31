import PeriodicFlow.SignedCriterion
import PeriodicFlow.WeightedBatch
import PeriodicFlow.WeightedTight

/-! Dissipation weighted by the exponential of the signed prefix must grow
faster than the squared logarithm of the cutoff if continuation fails. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {Z : Spectrum} {T A K : ℝ} {z g : ℕ → ℝ → Spectrum}

private theorem weighted_hit {n : ℕ} {u f : ℝ → Spectrum} {y : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (hy : 0 ≤ y) (reach : y ≤ logBudget u T) :
    ∃ t ∈ Icc (0:ℝ) T, logBudget u t = y := by
  have cont : ContinuousOn (logBudget u) (Icc 0 T) :=
    weighted_primitive_cont (cut.path.vel.total.pow 2) ht
  exact intermediate_value_Icc ht cont (show y ∈ Icc (logBudget u 0) (logBudget u T) from
    ⟨by simpa [logBudget] using hy, reach⟩)

/-- The weighted cost is forced on the crossing itself, not just somewhere
on the full trajectory. -/
theorem weighted_crossing (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T) (ha : 0 ≤ A) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧
      logBudget (z n) s = (n:ℝ)/256 ∧ logBudget (z n) t = (n:ℝ)/128 ∧
      K * (n:ℝ)^2 < weightedWork (2^n) (z n) A s t := by
  let C := twiceConstant Z A
  have hc : 0 < C := by unfold C twiceConstant; positivity
  let ε := (65536 * C * (|K|+1))⁻¹
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [visc_cross cuts data ht fail,weighted_tight cuts data ht.le he,
    eventually_gt_atTop (0:ℕ)] with n cross tiny big
  obtain ⟨_,r,hs,st,last,_,hit⟩ := cross
  have hn : (0:ℝ) < n := by exact_mod_cast big
  obtain ⟨t,mt,right⟩ := weighted_hit ((cuts n).shorten last) (hs.trans st)
    (show 0 ≤ (n:ℝ)/128 by positivity) (by linarith only [hit,hn])
  obtain ⟨s,ms,left⟩ := weighted_hit ((cuts n).shorten (mt.2.trans last)) mt.1
    (show 0 ≤ (n:ℝ)/256 by positivity) (by linarith only [right,hn])
  have endpt := mt.2.trans last
  refine ⟨s,t,ms.1,ms.2,endpt,left,right,?_⟩
  have loss := tiny s t ms.1 ms.2 endpt left.ge right.le
  have cost := (weighted_product (cuts n) data ha ms.1 ms.2 endpt).trans
    (mul_le_mul_of_nonneg_left loss (mul_nonneg hc.le (weighted_work_nonneg _ _ _ ms.2)))
  rw [left,right] at cost
  let W := weightedWork (2^n) (z n) A s t
  change ((n:ℝ)/128 - n/256)^2 ≤ C * W * (65536*C*(|K|+1))⁻¹ at cost
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)] at cost
  have lower : (|K|+1)*(n:ℝ)^2 ≤ W := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [cost]
  exact (mul_lt_mul_of_pos_right (lt_add_of_le_of_pos (le_abs_self K) zero_lt_one)
    (sq_pos_of_pos hn)).trans_le lower

theorem weighted_surplus (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T) (ha : 0 ≤ A) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (n:ℝ)^2 < weightedWork (2^n) (z n) A 0 T := by
  filter_upwards [weighted_crossing cuts data ht fail ha K] with n cross
  obtain ⟨s,t,hs,st,last,_,_,high⟩ := cross
  exact high.trans_le (intervalIntegral.integral_mono_interval hs st last
    (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (visc_rate_nonneg _ _ _))
    ((weighted_work_cont (cuts n) ht.le A).intervalIntegrable_of_Icc ht.le))

theorem weighted_divergence (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T) (ha : 0 ≤ A) :
    Tendsto (fun n : ℕ => weightedWork (2^n) (z n) A 0 T / Real.log ((2:ℝ)^n)^2)
      atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [weighted_surplus cuts data ht fail ha (K * Real.log 2 ^ 2),
    eventually_gt_atTop (0:ℕ)] with n cost large
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn : (0:ℝ) < n := by exact_mod_cast large
  rw [Real.log_pow,le_div_iff₀ (by positivity),mul_pow,mul_comm ((n:ℝ)^2),← mul_assoc]
  exact cost.le

/-- Regularity is equivalent to a quadratic bound on arbitrarily fine
cutoffs for any fixed positive coefficient. -/
theorem weighted_iff (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (ha : 0 ≤ A) (hk : 0 < K) :
    LogRegular Z T ↔ ∃ᶠ n : ℕ in atTop, weightedWork (2^n) (z n) A 0 T ≤ K * (n:ℝ)^2 := by
  constructor
  · intro reg
    obtain ⟨C,bound⟩ := tri_upper cuts data ht reg A
    refine Eventually.frequently ?_
    have grow := tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp C * (mass Z^2/2) / K)
    filter_upwards [bound,grow,eventually_ge_atTop (1:ℕ)] with n cap large big
    have d := (visc_rate_cont (cuts n)).intervalIntegrable_of_Icc (μ := volume) ht.le
    have cmp := intervalIntegral.integral_mono_on ht.le
      ((weighted_work_cont (cuts n) ht.le A).intervalIntegrable_of_Icc ht.le)
      (d.const_mul (Real.exp C)) (fun r mem =>
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (cap r mem)) (visc_rate_nonneg _ _ _))
    rw [intervalIntegral.integral_const_mul] at cmp
    have energy : viscLoss (2^n) (z n) T ≤ mass Z^2/2 := by
      linarith only [visc_loss_bound (cuts n) data (by positivity) (right_mem_Icc.mpr ht.le)]
    refine cmp.trans ((mul_le_mul_of_nonneg_left energy (Real.exp_pos _).le).trans ?_)
    exact ((div_le_iff₀' hk).mp large).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast big : (1:ℝ) ≤ n)
        (by norm_num)) hk.le)
  intro rare
  by_contra fail
  obtain ⟨_,low,high⟩ := (rare.and_eventually (weighted_surplus cuts data ht fail ha K)).exists
  exact high.not_ge low

/-- Even after discarding all work up to any fixed offset above the old
double-logarithmic level, the weighted cost on a crossing is superquadratic
while ordinary dissipation on that same interval tends to zero. -/
theorem weighted_concentration {ε : ℝ} (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T) (ha : 0 ≤ A)
    (he : 0 < ε) (H K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧
      logBudget (z n) s = (n:ℝ)/256 ∧ logBudget (z n) t = (n:ℝ)/128 ∧
      viscLoss (2^n) (z n) t - viscLoss (2^n) (z n) s ≤ ε ∧
      K * (n:ℝ)^2 < ∫ r in s..t, max 0
        (Real.exp (triPrefix (2^n) (z n) A r) - Real.exp H * ((n:ℝ)+1)^2) *
          viscRate (2^n) (z n) r := by
  obtain ⟨B,small⟩ := visc_tight_budget data he
  filter_upwards [weighted_crossing cuts data ht fail ha (K + 4*Real.exp H*ε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (256*B),eventually_ge_atTop (1:ℕ)]
    with n cross wide large
  obtain ⟨s,t,hs,st,last,left,right,high⟩ := cross
  have hn : (1:ℝ) ≤ n := by exact_mod_cast large
  have loss := small n T _ _ (cuts n) s t hs st last
    (by linarith only [left,wide]) (by linarith only [right,hn])
  refine ⟨s,t,hs,st,last,left,right,loss,?_⟩
  let L := Real.exp H * ((n:ℝ)+1)^2
  let E := fun r => Real.exp (triPrefix (2^n) (z n) A r)
  let D := viscRate (2^n) (z n)
  have c := weighted_primitive_cont (tri_prefix_cont (cuts n) A) ht.le
  have ce : ContinuousOn E (Icc 0 T) := Real.continuous_exp.comp_continuousOn c
  have cd : ContinuousOn D (Icc 0 T) := visc_rate_cont (cuts n)
  have sub := Icc_subset_Icc hs last
  have a : IntervalIntegrable (fun r => E r * D r) volume s t :=
    ((ce.mul cd).mono sub).intervalIntegrable_of_Icc st
  have b := (cd.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have d : ContinuousOn (fun r => max 0 (E r - L) * D r) (Icc 0 T) :=
    (continuousOn_const.sup (ce.sub continuousOn_const)).mul cd
  have pay := intervalIntegral.integral_mono_on st (a.sub (b.const_mul L))
    ((d.mono sub).intervalIntegrable_of_Icc st) (fun r _ => by
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (visc_rate_nonneg _ _ _))
  rw [intervalIntegral.integral_sub a (b.const_mul L),intervalIntegral.integral_const_mul] at pay
  have paid : L * (∫ r in s..t, D r) ≤ 4 * Real.exp H * ε * (n:ℝ)^2 := by
    rw [visc_loss_eq (cuts n) hs st last] at loss
    refine (mul_le_mul_of_nonneg_left loss (show 0 ≤ L by unfold L; positivity)).trans ?_
    have bound := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity)
      (show (n:ℝ)+1 ≤ 2*n by linarith only [hn]) 2
    unfold L
    linarith only [mul_le_mul_of_nonneg_left bound (mul_pos (Real.exp_pos H) he).le]
  change (K + 4*Real.exp H*ε) * (n:ℝ)^2 < ∫ r in s..t, E r * D r at high
  refine lt_of_lt_of_le ?_ pay
  linarith only [paid,high]

end PeriodicFlow
