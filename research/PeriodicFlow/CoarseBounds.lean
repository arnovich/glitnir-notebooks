import Mathlib.Analysis.SpecialFunctions.Exponential
import PeriodicFlow.OrderObstruction

/-! Necessary and sufficient inequalities for asymptotic comparisons of the
specified scalar estimates. The necessary bound applies to every finite
subdivision, while the sufficient one uses a single interval. -/
noncomputable section
namespace PeriodicFlow
open Real

/-- Acceptance of the order-dependent majorants at zero starting error. -/
def CoarsePass (a : ℝ) (r : ℕ) : Prop :=
  LadderCuts (|a|+|1/a^2|) (orderSize a (1/a^2) r)
    (|a| * orderAmp a (1/a^2) r) r 1 0

/-- Exponential scale for the least passing order. -/
def coarseScale (a : ℝ) : ℝ := exp (2*a) / (48*a^5)

variable {a : ℝ} {r : ℕ}

/-- The tail after order r is bounded by the exponential at twice the argument,
discounted by exp(-2a) using the factor 2^j at each omitted index. -/
theorem coarse_series (ha : 0 ≤ a) (hr : 4*a ≤ r) :
    exp a ≤ (∑ j ∈ Finset.range (r+1), a^j / (j.factorial : ℝ)) + 1 := by
  let f (j : ℕ) := if j ≤ r then a^j / (j.factorial : ℝ) else 0
  have hf : HasSum f (∑ j ∈ Finset.range (r+1), a^j / (j.factorial : ℝ)) := by
    have eq : ∑ j ∈ Finset.range (r+1), f j =
        ∑ j ∈ Finset.range (r+1), a^j / (j.factorial : ℝ) :=
      Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [← eq]
    exact hasSum_sum_of_ne_finset_zero fun j hj =>
      ite_eq_right (fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h)))
  have he (x : ℝ) : HasSum (fun j : ℕ => x^j / (j.factorial : ℝ)) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have tail := (he (2*a)).div_const (exp (2*a))
  rw [div_self (exp_pos _).ne'] at tail
  refine hasSum_le (fun j => ?_) (he a) (hf.add tail)
  dsimp only [f]
  split_ifs with h
  · exact le_add_of_nonneg_right (by positivity)
  have hj : (r:ℝ) ≤ j := by exact_mod_cast (not_le.mp h).le
  have two : (1:ℝ)/2 ≤ log 2 := by
    have l := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at l
    linarith
  have big : exp (2*a) ≤ (2:ℝ)^j := by
    rw [← exp_log (show (0:ℝ) < 2 by norm_num), ← exp_nat_mul, exp_le_exp, exp_log (by norm_num)]
    linarith only [hr,hj,mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α := ℝ) j)]
  rw [zero_add,le_div_iff₀ (exp_pos _),mul_pow]
  exact (mul_le_mul_of_nonneg_left big (by positivity)).trans_eq (by ring)

/-- Beyond four times the amplitude the absolute series has lost at most two
units relative to exp a, counting its absent constant term. -/
theorem coarse_size_lower (ha : 0 < a) (hr : 4*a ≤ r) :
    (1/a^2)*(exp a - 2) ≤ orderSize a (1/a^2) r := by
  have b : 0 < 1 / a^2 := by positivity
  have eq (n : ℕ) : 1/a^2 + orderSize a (1/a^2) n =
      1/a^2 * ∑ i ∈ Finset.range (n+1), a^i / (i.factorial : ℝ) := by
    induction n with
    | zero => simp [orderSize]
    | succ n ih =>
      rw [orderSize,← add_assoc,ih,order_amp_formula,abs_of_pos ha,abs_of_pos b,
        Finset.sum_range_succ _ (n+1),mul_add]
  have bd := mul_le_mul_of_nonneg_left (coarse_series ha.le hr) b.le
  linarith only [eq r,bd]

/-- At the level 1/a the powers of a in the accumulated loss cancel. -/
theorem coarse_loss_lower (ha : 2 ≤ a) (r : ℕ) :
    1/(2*a^2*((r+1).factorial : ℝ)) ≤
      |a| * orderAmp a (1/a^2) r * orderLoss r (1/a) := by
  have pos : 0 < a := by linarith
  have f : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have b : 0 < 1 / a^2 := by positivity
  rw [order_amp_formula,abs_of_pos pos,abs_of_pos b,orderLoss,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ,pow_succ _ (r+1),pow_succ _ r,div_pow,one_pow]
  field_simp
  nlinarith only [ha,Nat.cast_nonneg (α := ℝ) r,mul_le_mul_of_nonneg_right ha
    (Nat.cast_nonneg (α := ℝ) r)]

/-- Necessary bound for the cost at the chosen level. -/
theorem coarse_necessary (ha : 2 ≤ a) (pass : CoarsePass a r) :
    orderCost (|a|+|1/a^2|) (orderSize a (1/a^2) r) (1-1/a) <
      3*a + (r+1:ℝ)*log (r+1:ℝ) := by
  have pos : 0 < a := by linarith
  have hz : 0 ≤ 1-1/a := sub_nonneg.mpr (by rw [div_le_iff₀ pos]; linarith)
  have hm := mul_nonneg (abs_nonneg a) (order_amp_pos a (1/a^2) r)
  have necessary := ladder_at_level hm pass le_rfl hz (sub_le_self 1 (by positivity))
  rw [sub_sub_cancel,sub_self,show orderLoss r 0 = 0 by simp [orderLoss],sub_zero,
    zero_add] at necessary
  have pressure := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (coarse_loss_lower ha r)
    (exp_pos _).le) necessary
  have fact : 0 < ((r+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r+1)
  rw [one_div, inv_mul_lt_iff₀ (by positivity), mul_one] at pressure
  have logp := log_lt_log (exp_pos _) pressure
  rw [log_exp,log_mul (by positivity) fact.ne',log_mul (by norm_num) (by positivity),log_pow] at logp
  have fac : ((r+1).factorial : ℝ) ≤ ((r+1:ℕ):ℝ)^(r+1) := by
    exact_mod_cast Nat.factorial_le_pow (r+1)
  have step := log_le_log fact fac
  rw [log_pow,Nat.cast_succ] at step
  norm_num only [Nat.cast_ofNat] at logp
  linarith only [step,logp,log_le_sub_one_of_pos pos,
    log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num), ha]

end PeriodicFlow
