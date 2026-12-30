import PeriodicFlow.FullUpper

/-! At any supercritical factor a single terminal interval accepts the real
residual. Its cost keeps the leading term a^2/4. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

variable {a T d : ℝ} {n : ℕ}

theorem full_cost_large (ha : 12 ≤ a) (hn : (n:ℝ) ≤ a^2)
    (hs : fullAmp a n ≤ 1/a^4) (ht : 0 ≤ T) :
    fullCost a n T ≤ (a^2+a)/4 + 1 := by
  have pos : 0 < a := by linarith
  have b : 2*(n:ℝ)+1 ≤ 3*a^2 := by nlinarith only [ha,hn]
  have z : a * fullAmp a n ≤ 1/a^3 :=
    (mul_le_mul_of_nonneg_left hs pos.le).trans_eq (by field_simp)
  have nn := amp_nn pos.le n
  have e : (2*(n:ℝ)+1)*(a*fullAmp a n)^2 ≤ 3/a^4 :=
    (mul_le_mul b (pow_le_pow_left₀ (by positivity) z 2)
      (by positivity) (by positivity)).trans_eq (by field_simp)
  refine (full_cost_upper pos.le n ht).trans (add_le_add le_rfl ?_)
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul (show a+1 ≤ 2*a by linarith) b (by positivity) (by positivity))
      (show (0:ℝ) ≤ 2 by norm_num)) (add_le_add le_rfl e)
      (by positivity) (by positivity)) ?_
  field_simp
  linarith

private theorem residue_guard (ha : 12 ≤ a) (hd : 1 < d)
    (large : 8 / (d-1) ≤ a) (small : 5 * (a^3 * exp (-a)) < 1)
    (h : fullAmp a n ≤ exp (-(d*a^2/4))) :
    5*a^3*fullAmp a n * exp ((a^2+a)/4 + 1) < 1 := by
  have pos : 0 < a := by linarith
  have p := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr hd)).mp large) pos.le
  have step : -(d*a^2/4) + ((a^2+a)/4 + 1) ≤ -a := by linarith only [p,ha]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ 5*a^3 by positivity)) (exp_pos _).le) ?_
  rw [mul_assoc, ← exp_add]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr step) (by positivity))
    (by linarith only [small])

theorem full_accept (c : ℝ) (hc : 1 < c) :
    ∀ᶠ a : ℝ in atTop, FullPass a ⌈c * fullScale a⌉₊ := by
  obtain ⟨d,hd,hc'⟩ := exists_between hc
  filter_upwards [eventually_ge_atTop 12, eventually_ge_atTop (8 / (d-1)),
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).eventually_lt_const zero_lt_one,
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).eventually_lt_const
      (show (0:ℝ) < 1/5 by norm_num), full_amp_high c d hd hc'] with a ha large sm₄ sm₃ h
  let n := ⌈c * fullScale a⌉₊
  have pos : 0 < a := by linarith
  have err : fullAmp a n ≤ exp (-(d*a^2/4)) := h.2
  have small : fullAmp a n ≤ 1/a^4 := by
    refine err.trans ((exp_le_exp.mpr (show -(d*a^2/4) ≤ -a from ?_)).trans ?_)
    · exact show -(d*a^2/4) ≤ -a by
        nlinarith only [mul_le_mul_of_nonneg_right hd.le (sq_nonneg a),ha]
    rw [le_div_iff₀ (by positivity)]
    linarith only [sm₄]
  have bound := residue_guard ha hd large (by linarith only [sm₃]) err
  refine ResidualCuts.tail bound ?_
  intro t ht
  rw [show fullLoss a n 0 = 0 by simp [fullLoss], show fullCost a n 0 = 0 by simp [fullCost],
    zero_add, sub_zero, sub_zero]
  have amp := amp_nn pos.le n
  exact mul_le_mul (full_loss_upper (by linarith) h.1 ht)
    (exp_le_exp.mpr (full_cost_large ha h.1 small ht)) (exp_pos _).le (by positivity)

end PeriodicFlow
