import PeriodicFlow.FullRadiusCost
import PeriodicFlow.FullLaw

/-! Positive initial discrepancies. The same sharp order law holds uniformly
up to half the ideal radius determined by the horizontal shear alone. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

def fullRadius (a : ℝ) : ℝ := exp (-(a^2)/4)/2

def FullAt (a x : ℝ) (n : ℕ) : Prop := ResidualCuts (fullLoss a n) (fullCost a n) 0 x

private theorem radius_guard {a d : ℝ} {n : ℕ} (ha : 12 ≤ a) (hd : 1 < d)
    (large : 8 / (d-1) ≤ a) (small : 5 * (a^3 * exp (-a)) < 1/3)
    (h : fullAmp a n ≤ exp (-(d*a^2/4))) :
    (exp (-(a^2)/4)/2 + 5*a^3*fullAmp a n) * exp (a^2/4 + 1/4) < 1 := by
  have pos : 0 < a := by linarith
  have p := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr hd)).mp large) pos.le
  have step : -(d*a^2/4) + (a^2/4 + 1/4) ≤ -a := by linarith only [p,ha]
  have small' : 5*a^3*fullAmp a n * exp (a^2/4 + 1/4) < 1/3 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (show (0:ℝ) ≤ 5*a^3 by positivity)) (exp_pos _).le) ?_
    rw [mul_assoc, ← exp_add]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr step) (by positivity))
      (by linarith only [small])
  have e : exp (1/4) ≤ 4/3 := by
    have low := add_one_le_exp (-(1/4))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at low
    linarith only [low]
  rw [add_mul,div_mul_eq_mul_div,← exp_add,show -(a^2)/4 + (a^2/4+1/4) = 1/4 by ring]
  linarith only [e,small']

theorem full_radius_caps (c : ℝ) (hc : 1 < c) : ∀ᶠ a : ℝ in atTop, ∃ C D : ℝ,
    (∀ t, 0 ≤ t → fullCost a ⌈c * fullScale a⌉₊ t ≤ C) ∧
    (∀ t, 0 ≤ t → fullLoss a ⌈c * fullScale a⌉₊ t ≤ D) ∧
    (exp (-(a^2)/4)/2 + D) * exp C < 1 := by
  obtain ⟨d,hd,hc'⟩ := exists_between hc
  filter_upwards [eventually_ge_atTop 12, eventually_ge_atTop (8 / (d-1)),
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).eventually_lt_const zero_lt_one,
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).eventually_lt_const
      (show (0:ℝ) < 1/15 by norm_num), full_amp_high c d hd hc', full_narrow c hc]
    with a ha large sm₄ sm₃ h narrow
  let n := ⌈c * fullScale a⌉₊
  have pos : 0 < a := by linarith
  have err : fullAmp a n ≤ exp (-(d*a^2/4)) := h.2
  have small : fullAmp a n ≤ 1/a^4 := by
    have z : -(d*a^2/4) ≤ -a := by
      nlinarith only [mul_le_mul_of_nonneg_right (sub_pos.mpr hd).le (sq_nonneg a),ha]
    refine err.trans ((exp_le_exp.mpr z).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    linarith only [sm₄]
  have bound := radius_guard ha hd large (by linarith only [sm₃]) err
  have ge : 2 ≤ a := by linarith
  exact ⟨_,_,fun _ ht => full_cost_narrow ge narrow small ht,
    fun _ ht => full_loss_upper ge h.1 ht,bound⟩

theorem full_accept_radius (c : ℝ) (hc : 1 < c) :
    ∀ᶠ a : ℝ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ fullRadius a → FullAt a x ⌈c * fullScale a⌉₊ := by
  filter_upwards [full_radius_caps c hc] with a h
  obtain ⟨C,D,cost,loss,pass⟩ := h
  intro x _ small
  have hd := loss 0 le_rfl
  simp [fullLoss] at hd
  refine ResidualCuts.tail pass ?_
  intro t ht
  simp only [show ∀ n, fullLoss a n 0 = 0 by simp [fullLoss],
    show ∀ n, fullCost a n 0 = 0 by simp [fullCost],sub_zero]
  exact mul_le_mul (add_le_add small (loss t ht)) (exp_le_exp.mpr (cost t ht))
    (exp_pos _).le (by positivity)

theorem full_accept_pos (c : ℝ) (hc : 1 < c) : ∀ᶠ a : ℝ in atTop, ∀ x : ℝ,
    0 ≤ x → x ≤ exp (-(a^2+a)/4 - 2) →
    ResidualCuts (fullLoss a ⌈c * fullScale a⌉₊) (fullCost a ⌈c * fullScale a⌉₊) 0 x := by
  filter_upwards [full_accept_radius c hc, eventually_ge_atTop 0] with a h ha
  intro x hx small
  apply h x hx
  refine small.trans ?_
  unfold fullRadius
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by
    linarith only [add_one_le_exp 1]) (exp_pos _).le) ?_
  rw [← exp_add, exp_le_exp]
  linarith

theorem full_weaken {a x : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : FullAt a x n) : FullPass a n := by
  have weaken {D C : ℝ → ℝ} {t : ℝ} (p : ResidualCuts D C t x) : ResidualCuts D C t 0 := by
    cases p with
    | tail pass rest =>
      exact .tail pass (fun t ht =>
        (mul_le_mul_of_nonneg_right (add_le_add_left hx _) (exp_pos _).le).trans (rest t ht))
    | cut ordered advance rest =>
      exact .cut ordered
        ((mul_le_mul_of_nonneg_right (add_le_add_left hx _) (exp_pos _).le).trans advance) rest
  exact weaken h

theorem full_uniform_law (x : ℝ → ℝ)
    (hx : ∀ᶠ a : ℝ in atTop, 0 ≤ x a ∧ x a ≤ fullRadius a) :
    Tendsto (fun a => (minimumOrder (FullAt a (x a)) : ℝ) / fullScale a)
      atTop (𝓝 1) := by
  refine minimum_order_law (P := fun a => FullAt a (x a)) full_scale_limit ?_ ?_
  · intro c hc hc'
    filter_upwards [full_reject c hc hc', hx] with a lower h
    exact fun r hr pass => lower r hr (full_weaken h.1 pass)
  intro c hc
  filter_upwards [full_accept_radius c hc, hx] with a upper h
  exact upper _ h.1 h.2

theorem full_radius_law : Tendsto
    (fun a => (minimumOrder (FullAt a (fullRadius a)) : ℝ) / fullScale a)
    atTop (𝓝 1) :=
  full_uniform_law fullRadius (Eventually.of_forall fun _ =>
    ⟨by unfold fullRadius; positivity, le_rfl⟩)

end PeriodicFlow
