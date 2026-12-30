import PeriodicFlow.VerticalIntegral
import PeriodicFlow.HybridTail

/-! On every fixed linear scale strictly above e the residual decays
exponentially. The signed fourth-order norm has sublinear integrated cost,
uniformly over the time horizon. -/
noncomputable section
namespace PeriodicFlow
open Real Filter

theorem vertical_residual_small {c : ℝ} (hc : exp 1 < c) :
    ∀ᶠ a : ℝ in atTop, a * fullAmp a ⌈c*a⌉₊ ≤ 1/a^3 := by
  let d := c - exp 1
  have hd : 0 < d := sub_pos.mpr hc
  have hc' := (one_lt_exp_iff.mpr zero_lt_one).trans hc
  have hcp := zero_lt_one.trans hc'
  have dec := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.const_mul_atTop hd)
  filter_upwards [eventually_ge_atTop 1,
    dec.eventually_lt_const (show 0 < d^2 by positivity)] with a ha tiny
  have pos := zero_lt_one.trans_le ha
  change (d*a)^2 * exp (-(d*a)) < d^2 at tiny
  let n := ⌈c*a⌉₊
  have high : c*a ≤ (n:ℝ) := Nat.le_ceil _
  have one : 1 ≤ (n:ℝ) :=
    ha.trans ((le_mul_of_one_le_left pos.le hc'.le).trans high)
  have nn : 0 < n := by exact_mod_cast zero_lt_one.trans_le one
  have fact := hybrid_tilt_factorial pos (exp_pos 1) nn (one_le_sqrt.mpr one)
  rw [one_mul,log_exp,mul_one] at fact
  have cmp : (a^n / (n.factorial:ℝ)) ≤ 1/a^2 := by
    refine fact.trans ((exp_le_exp.mpr (show exp 1 * a - n ≤ -(d*a) by
      unfold d; linarith only [high])).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ (show 0 < d^2 by positivity)).mp
    linarith only [tiny]
  change a * fullAmp a n ≤ _
  rw [fullAmp,mul_div_assoc,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left cmp (show 0 ≤ a * (1/a^2) by positivity)).trans_eq
    (by field_simp)

private theorem vertical_budget_linear {a c R : ℝ} {n : ℕ} (ha : 1 ≤ a)
    (hc : 0 < c) (hn : (n:ℝ) ≤ (c+1)*a) (rn : 0 ≤ R) (hr : R ≤ 1/a^3) :
    let D := 1+(c+1)^2
    verticalBudget a n R ≤ 2*D^2*(9+(2*c+3)*(2*(8+D)))*a := by
  intro D
  have pos := zero_lt_one.trans_le ha
  have dp : 0 < D := by unfold D; positivity
  have aa : a ≤ a^2 := le_self_pow₀ ha (by decide)
  have freq : 1+(n:ℝ)^2 ≤ D*a^2 := by
    unfold D
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2,ha,aa]
  have size : 2*(n:ℝ)+1 ≤ (2*c+3)*a := by linarith only [ha,hn]
  have wt : 2*(8*a+(1+(n:ℝ)^2)) ≤ 2*(8+D)*a^2 := by linarith only [aa,freq]
  have price : verticalPrice a n R ≤ (2*c+3)*(2*(8+D))/a^3 :=
    (mul_le_mul size (mul_le_mul wt (pow_le_pow_left₀ rn hr 2)
      (sq_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq (by field_simp)
  have first : (8*a+1)*(1/a^2)^2 ≤ 9/a^3 :=
    (mul_le_mul_of_nonneg_right (show 8*a+1 ≤ 9*a by linarith only [ha])
      (sq_nonneg _)).trans_eq (by field_simp)
  have cap := add_le_add first price
  rw [←add_div] at cap
  unfold verticalBudget
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) freq 2) (by norm_num)) cap
    (by unfold verticalPrice; positivity) (by positivity)).trans_eq ?_
  field_simp

theorem vertical_fourth_small {c ε : ℝ} (hc : exp 1 < c) (he : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0:ℝ)..T, verticalNorm a ⌈c*a⌉₊ 4 t) ≤ ε*a := by
  let D := 1+(c+1)^2
  let K := 2*D^2*(9+(2*c+3)*(2*(8+D)))
  have hp := (exp_pos 1).trans hc
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (K/ε^2),
    vertical_residual_small hc] with a ha big small
  have pos := zero_lt_one.trans_le ha
  let n := ⌈c*a⌉₊
  have size : (n:ℝ) ≤ (c+1)*a := by
    linarith only [Nat.ceil_lt_add_one (mul_pos hp pos).le,ha]
  have budget : verticalBudget a n (a*fullAmp a n) ≤ K*a :=
    vertical_budget_linear ha hp size (mul_nonneg pos.le (amp_nn pos.le n)) small
  intro T ht
  apply vertical_integral (R := a*fullAmp a n) pos.le ht
    (fun _ s => last_upper pos.le n s) (mul_pos he pos)
  exact budget.trans ((mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mp big) pos.le).trans_eq (by ring))

end PeriodicFlow
