import PeriodicFlow.CoarseScale

/-! Reject every order up to a fixed fraction of the critical scale. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

variable {a : ℝ} {r : ℕ}

private theorem cost_parts {m u z : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hz' : z ≤ 1) :
    m^2/4*z^2 ≤ orderCost m u z ∧ u^2/24*z^4 ≤ orderCost m u z := by
  have h : m^2/4*z^2 + u^2/24*z^4 ≤ orderCost m u z := by
    have e : orderCost m u z = m^2/4*z^2 + u^2/24*z^4 +
        (m*u*z^2*(3-2*z)/6 + u^2*z^2*(1-z)*(3-z)/12) := by
      unfold orderCost
      ring
    rw [e]
    have h₁ : 0 ≤ 1-z := by linarith
    have h₂ : 0 ≤ 3-z := by linarith
    have h₃ : 0 ≤ 3-2*z := by linarith
    exact le_add_of_nonneg_right (by positivity)
  exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) h,
    le_trans (le_add_of_nonneg_left (by positivity)) h⟩

private theorem coarse_first (ha : 2 ≤ a) (pass : CoarsePass a r) :
    a^2/16 < 3*a + (r+1:ℝ)*log (r+1:ℝ) := by
  have pos : 0 < a := by linarith
  have h : 1/2 ≤ 1-1/a := by
    rw [le_sub_comm,div_le_iff₀ pos]
    linarith
  have hm := (le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg (1/a^2)))
  have low := (cost_parts (pos.le.trans hm) (order_size_pos a (1/a^2) r)
    (sub_le_self 1 (show 0 ≤ 1/a by positivity))).1
  refine lt_of_le_of_lt ?_ (low.trans_lt (coarse_necessary ha pass))
  have p := mul_le_mul (pow_le_pow_left₀ pos.le hm 2)
    (pow_le_pow_left₀ (by norm_num) h 2) (by positivity) (by positivity)
  linarith only [p]

private theorem coarse_late (ha : 2 ≤ a) (hr : 4*a ≤ r) (pass : CoarsePass a r) :
    2*a*coarseScale a*coarseFloor a < 3*a + (r+1:ℝ)*log (r+1:ℝ) := by
  have pos : 0 < a := by linarith
  have low := (cost_parts (add_nonneg (abs_nonneg a) (abs_nonneg (1/a^2)))
    (order_size_pos a (1/a^2) r) (sub_le_self 1 (show 0 ≤ 1/a by positivity))).2
  have size := coarse_size_lower pos hr
  have he : 0 ≤ exp a - 2 := by linarith only [add_one_le_exp a, ha]
  refine lt_of_le_of_lt (b := (1/a^2*(exp a-2))^2/24*(1-1/a)^4) ?_ ?_
  · rw [coarse_scale_eq pos,coarseFloor,exp_neg]
    apply le_of_eq
    field_simp
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) size 2) (by norm_num)) (by positivity))
      (low.trans_lt (coarse_necessary ha pass))

private theorem coarse_log_bound (ha : 2 ≤ a) (hr : r ≤ coarseScale a) :
    log (r+1:ℝ) ≤ 2*a := by
  have hg := one_le_pow₀ (n := 5) (show 1 ≤ a by linarith)
  have est : coarseScale a ≤ exp (2*a) / 2 := by
    unfold coarseScale
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith)
  apply (log_le_iff_le_exp (by positivity)).mpr
  linarith only [est,hr,ha,add_one_le_exp (2*a)]

theorem coarse_reject (c : ℝ) (_hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ c * coarseScale a → ¬ CoarsePass a n := by
  have h := (coarse_scale_limit.inv_tendsto_atTop.const_mul 3).const_add c
  simp only [mul_zero,add_zero] at h
  filter_upwards [eventually_ge_atTop 2,coarse_small_limit,
    h.eventually_lt coarse_floor_limit hc'] with a ha small late
  intro r hr pass
  have pos : 0 < a := by linarith
  have hs := coarse_scale_pos pos
  rcases le_total (4*a) (r:ℝ) with high | low
  · have l := coarse_log_bound ha (hr.trans (mul_le_of_le_one_left hs.le hc'.le))
    have cost := coarse_late ha high pass
    change c + 3*(coarseScale a)⁻¹ < coarseFloor a at late
    have key := mul_lt_mul_of_pos_left late hs
    rw [mul_add,mul_left_comm _ (3:ℝ),mul_inv_cancel₀ hs.ne'] at key
    linarith only [cost,mul_le_mul_of_nonneg_left l (show 0 ≤ (r+1:ℝ) by positivity),
      mul_lt_mul_of_pos_left key pos, mul_le_mul_of_nonneg_left hr pos.le, pos]
  have z : (r+1:ℝ) ≤ 5*a := by linarith
  have ge : 1 ≤ (r+1:ℝ) := by simp
  have pd := mul_le_mul z (log_le_log (by positivity) z) (log_nonneg ge)
    (show 0 ≤ 5*a by positivity)
  linarith only [pd, small, coarse_first ha pass]

end PeriodicFlow
