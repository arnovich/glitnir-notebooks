import PeriodicFlow.ExactResidualBound

/-! The exact normalized shear residual has factorial base one. The upper
estimate is uniform over all times on any fixed linear order scale. The
lower estimate covers every subcritical order on its forcing interval. -/
noncomputable section
namespace PeriodicFlow
open Real Set Filter

private theorem exactE_weight_small {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, √(4*π^3) * ((⌈c*a⌉₊:ℝ)+2)^4 / a ≤ exp (ε*a) := by
  let D := √(4*π^3) * (c+3)^4
  have hp : 0 < D := by unfold D; positivity
  have dec := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    (tendsto_id.const_mul_atTop he)
  filter_upwards [eventually_ge_atTop 1,
    dec.eventually_lt_const (show 0 < ε^3/D by positivity)] with a ha tiny
  have pos := zero_lt_one.trans_le ha
  change (ε*a)^3 * exp (-(ε*a)) < ε^3/D at tiny
  rw [exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) hp] at tiny
  have bound : D*a^3 ≤ exp (ε*a) := by
    apply (mul_le_mul_iff_right₀ (show 0 < ε^3 by positivity)).mp
    linarith only [tiny]
  have ord : (⌈c*a⌉₊:ℝ)+2 ≤ (c+3)*a := by
    linarith only [ha,Nat.ceil_lt_add_one (show 0 ≤ c*a by positivity)]
  refine le_trans ?_ bound
  rw [div_le_iff₀ pos]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ord 4)
    (sqrt_nonneg _)).trans_eq ?_
  unfold D
  ring

theorem exactE_upper {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, let n := ⌈c*a⌉₊
      ∀ q ∈ Ico (0:ℝ) 1, |exactE a n q| ≤ exp (ε*a)*((a*q)^n / (n.factorial:ℝ)) := by
  filter_upwards [eventually_gt_atTop 0,exactE_weight_small hc he] with a ha bound
  intro n q hq
  have nn := hq.1
  exact (exactE_pointwise ha n hq).trans (mul_le_mul_of_nonneg_right bound (by positivity))

theorem exactE_lower {C c ε : ℝ} (hC : 0 < C) (hL : 1 < log C)
    (hc : c < 1) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ c*(C/log C)*a →
      ∃ w, 0 < w ∧ -ε * (C*a) ≤ log w ∧
        ∀ q ∈ Icc ((n+1:ℝ)/(C*a)) ((n+2:ℝ)/(C*a)),
          w * ((a*q)^n / (n.factorial:ℝ)) ≤ exactE a n q := by
  filter_upwards [confined_subcritical hC hL hc hε] with a lo n hn
  obtain ⟨w,hw,lw,low⟩ := lo n hn
  refine ⟨w,hw,lw,?_⟩
  intro q hq
  obtain ⟨t,_,eq,k,hk,b⟩ := low q hq
  have e : 1-q = exp (-t) := by rw [eq,sub_sub_cancel]
  have d : exp (-t)^2 = exp (-2*t) := by rw [sq,← exp_add]; ring_nf
  rw [exactE,e,log_exp,neg_neg,le_div_iff₀ (by positivity),d,mul_comm]
  exact b.trans (exactResidual_lower a n t k hk)

end PeriodicFlow
