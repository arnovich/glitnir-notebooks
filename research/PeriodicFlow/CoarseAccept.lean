import PeriodicFlow.CoarseScale
import PeriodicFlow.OrderLimitLaw

/-! All orders above a fixed supercritical factor pass by one interval.
This remains true on the closed half-radius ball. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

def coarseRadius (a : ℝ) : ℝ := exp (-orderCeiling a (1/a^2)) / 2

def CoarseAt (a x : ℝ) (r : ℕ) : Prop :=
  LadderCuts (|a|+|1/a^2|) (orderSize a (1/a^2) r)
    (|a| * orderAmp a (1/a^2) r) r 1 x

variable {a c x : ℝ} {r : ℕ}

theorem coarse_weaken (hx : 0 ≤ x) (h : CoarseAt a x r) : CoarsePass a r := by
  have weaken {m u A z : ℝ} (t : LadderCuts m u A r z x) :
      LadderCuts m u A r z 0 := by
    cases t with
    | endpt pass => exact .endpt zero_lt_one
    | step rest left cap right pos cut next =>
      exact .step rest left cap right pos cut
        ((mul_le_mul_of_nonneg_right (add_le_add_left hx _) (exp_pos _).le).trans next)
  exact weaken h

private theorem coarse_one_interval (hx : 0 ≤ x) (small : x ≤ coarseRadius a)
    (h : |a| * orderAmp a (1/a^2) r < coarseRadius a) : CoarseAt a x r := by
  let b := 1/a^2
  have amp := mul_nonneg (abs_nonneg a) (order_amp_pos a b r)
  have bound : (x + |a| * orderAmp a b r) * exp (orderCeiling a b) < 1 := by
    rw [← lt_div_iff₀ (exp_pos _),one_div,← exp_neg]
    unfold coarseRadius at small h
    dsimp only [b]
    linarith only [h, small]
  have cost : orderCost (|a|+|b|) (orderSize a b r) 1 -
      orderCost (|a|+|b|) (orderSize a b r) 0 ≤ orderCeiling a b := by
    have hu := order_size_bound a b r
    have hm := mul_le_mul_of_nonneg_left hu (add_nonneg (abs_nonneg a) (abs_nonneg b))
    have sq := pow_le_pow_left₀ (order_size_pos a b r) hu 2
    unfold orderCeiling orderCost
    linarith only [hm,sq]
  have loss : orderLoss r (1-0) - orderLoss r (1-1) ≤ 1 := by
    simp only [orderLoss,sub_zero,sub_self,one_pow,zero_pow (Nat.succ_ne_zero _),zero_div]
    exact (sub_le_self _ (by positivity)).trans (div_le_self zero_le_one (by simp))
  refine .step (.endpt ?_) le_rfl le_rfl le_rfl le_rfl zero_le_one le_rfl
  exact lt_of_le_of_lt (mul_le_mul (add_le_add le_rfl (mul_le_of_le_one_right amp loss))
    (exp_le_exp.mpr cost) (exp_pos _).le (add_nonneg hx amp)) bound

/-- Only the elementary estimate log(r!) ≥ r log r - r is needed. -/
private theorem coarse_error (ha : 2 ≤ a) (hc : 1 < c)
    (budget : orderCeiling a (1/a^2) / (2*a*coarseScale a) < c * coarseSlope a)
    (pos : 0 < coarseSlope a) (hr : c * coarseScale a ≤ r) :
    |a| * orderAmp a (1/a^2) r < coarseRadius a := by
  have pa : 0 < a := by linarith
  have hs := coarse_scale_pos pa
  have ge := (le_mul_of_one_le_left hs.le hc.le).trans hr
  have hp := hs.trans_le ge
  have fac : 0 < (r.factorial : ℝ) := by positivity
  have paid : orderCeiling a (1/a^2) < r * (log (coarseScale a) - log a - 1) := by
    have t := (div_lt_iff₀ (by positivity)).mp budget
    have u := mul_le_mul_of_nonneg_left hr (mul_pos (show (0:ℝ) < 2*a by positivity) pos).le
    have e : 2*a*coarseSlope a = log (coarseScale a) - log a - 1 := by
      unfold coarseSlope
      field_simp
    rw [← e]
    linarith only [t,u]
  rw [order_amp_formula,abs_of_pos pa,abs_of_pos (by positivity),
    show a * (1/a^2 * (a^r / (r.factorial : ℝ))) = (a^r / (r.factorial : ℝ)) / a by
      field_simp, coarseRadius]
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) pa.ne',log_div (by positivity) fac.ne',log_pow,
    log_div (by positivity) (by norm_num),log_exp]
  linarith only [log_factorial_ge r, paid, log_le_log (by norm_num) ha,
    mul_le_mul_of_nonneg_left (log_le_log hs ge) hp.le]

theorem coarse_accept_radius (c : ℝ) (hc : 1 < c) :
    ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, c * coarseScale a ≤ (n:ℝ) →
      ∀ x : ℝ, 0 ≤ x → x ≤ coarseRadius a → CoarseAt a x n := by
  have h := coarse_slope_limit.const_mul c
  rw [mul_one] at h
  filter_upwards [eventually_ge_atTop 2,coarse_ceiling_limit.eventually_lt h hc,
    coarse_slope_limit.eventually_const_lt zero_lt_one] with a ha budget pos
  intro n hn x hx small
  exact coarse_one_interval hx small (coarse_error ha hc budget pos hn)

theorem coarse_accept (c : ℝ) (hc : 1 < c) :
    ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, c * coarseScale a ≤ (n:ℝ) → CoarsePass a n := by
  filter_upwards [coarse_accept_radius c hc] with a h
  intro n hn
  exact h n hn 0 le_rfl (by unfold coarseRadius; positivity)

end PeriodicFlow
