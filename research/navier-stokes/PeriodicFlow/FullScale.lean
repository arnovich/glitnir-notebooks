import PeriodicFlow.OrderLimitLaw

/-! Logarithmic slope of a factorial term at the scale a²/(4 log a).
The lower bound holds simultaneously at all smaller orders and allows
any fixed positive geometric factor, including ones below one. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

def fullScale (a : ℝ) := a^2 / (4 * log a)

def fullAmp (a : ℝ) (r : ℕ) := (1/a^2) * a^r / (r.factorial : ℝ)

theorem full_scale_pos {a : ℝ} (ha : 1 < a) : 0 < fullScale a :=
  div_pos (sq_pos_of_pos (zero_lt_one.trans ha)) (mul_pos (by norm_num) (log_pos ha))

theorem full_scale_limit : Tendsto fullScale atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (4*b)] with a ha hab
  have pos := zero_lt_one.trans ha
  have hl := log_pos ha
  have low : a/4 ≤ fullScale a := by
    rw [fullScale,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pos) pos.le,pos]
  exact le_trans (by linarith only [hab]) low

private theorem amp_log {a : ℝ} (ha : 0 < a) (n : ℕ) :
    log (fullAmp a n) = -2 * log a + n * log a - log (n.factorial : ℝ) := by
  rw [fullAmp,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (by norm_num) (by positivity),log_pow,log_pow,log_one]
  push_cast
  ring

private theorem scale_log {a : ℝ} (ha : 1 < a) :
    log (fullScale a) = 2 * log a - log (4 * log a) := by
  have pos := zero_lt_one.trans ha
  have hl := log_pos ha
  rw [fullScale,log_div (by positivity) (by positivity),log_pow,Nat.cast_ofNat]

private theorem scale_product {a : ℝ} (ha : 1 < a) (c : ℝ) :
    c * fullScale a * log a = c*a^2/4 := by
  have hl := log_pos ha
  unfold fullScale
  field_simp

private theorem amp_slope (c d : ℝ) (hc : d < c) : ∀ᶠ a : ℝ in atTop,
    d * log a ≤ c * (log (fullScale a) - log a - 1) := by
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := ((hl.add (hi.const_mul (log 4 + 1))).const_mul c).comp tendsto_log_atTop
  norm_num only [mul_zero,add_zero] at h
  filter_upwards [eventually_gt_atTop 1,h.eventually_lt_const (sub_pos.mpr hc)] with a ha he
  have pos := log_pos ha
  dsimp only [Function.comp_def] at he
  rw [scale_log ha,log_mul (by norm_num) pos.ne']
  field_simp at he
  linarith only [he]

private theorem ceil_bound {a c : ℝ} (ha : 2 ≤ a) (hc : 0 < c) (hl : c ≤ log a) :
    (⌈c * fullScale a⌉₊ : ℝ) ≤ a^2 := by
  have high : 1 < a := by linarith
  have h₁ := Nat.ceil_lt_add_one (mul_pos hc (full_scale_pos high)).le
  have h₂ : c * fullScale a ≤ a^2/4 := by
    apply (mul_le_mul_iff_left₀ (log_pos high)).mp
    rw [scale_product high]
    nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg a)]
  nlinarith only [ha,h₁,h₂]

theorem full_amp_high (c d : ℝ) (hd : 1 < d) (hc : d < c) :
    ∀ᶠ a : ℝ in atTop, let n := ⌈c * fullScale a⌉₊
      (n:ℝ) ≤ a^2 ∧ fullAmp a n ≤ exp (-(d*a^2/4)) := by
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually (eventually_ge_atTop c),
    amp_slope c d hc] with a ha hlog slope
  let n := ⌈c * fullScale a⌉₊
  have h : 1 < a := by linarith only [ha]
  have pos := zero_lt_one.trans h
  have hl := log_pos h
  have hscale := full_scale_pos h
  have dc := zero_lt_one.trans hd
  have cp := dc.trans hc
  change (n:ℝ) ≤ a^2 ∧ fullAmp a n ≤ exp (-(d*a^2/4))
  refine ⟨ceil_bound ha cp hlog,?_⟩
  have nlow : c * fullScale a ≤ (n:ℝ) := Nat.le_ceil _
  have ge : fullScale a ≤ (n:ℝ) :=
    (le_mul_of_one_le_left hscale.le (hd.trans hc).le).trans nlow
  have logn := log_le_log hscale ge
  have step : d * log a ≤ c * (log n - log a - 1) := by
    linarith only [slope,mul_le_mul_of_nonneg_left logn cp.le]
  have plus : 0 < log n - log a - 1 :=
    pos_of_mul_pos_right ((mul_pos dc hl).trans_le step) cp.le
  have lead : d*a^2/4 ≤ n * (log n - log a - 1) := by
    rw [← scale_product h]
    nlinarith only [mul_le_mul_of_nonneg_left step hscale.le,
      mul_le_mul_of_nonneg_right nlow plus.le]
  rw [← log_le_log_iff (by unfold fullAmp; positivity) (exp_pos _),amp_log pos,log_exp]
  linarith only [lead,log_factorial_ge n,hl]

private theorem amp_floor {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : (n:ℝ) ≤ a^2) :
    -(2 * log a) - n * log a ≤ log (fullAmp a n) := by
  have fact : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have bound := log_le_log (by positivity : 0 < (n.factorial:ℝ))
    (fact.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hn n))
  rw [log_pow,log_pow,Nat.cast_ofNat] at bound
  rw [amp_log ha]
  linarith only [bound]

theorem full_amp_low (c d s : ℝ) (hc : 0 < c) (hcd : c < d) (hd : d < 1) (hs : 0 < s) :
    ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ c * fullScale a →
      1 ≤ fullAmp a n * s^(n+1) * exp (d*a^2/4) := by
  obtain ⟨e,he,he'⟩ := exists_between hcd
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop |log s|,
    eventually_ge_atTop (12 / (d-e)),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (c * |log s| / (e-c)))]
    with a ha hab hbig hlog hevent
  intro n hn
  have high : 1 < a := by linarith only [ha]
  have pos := zero_lt_one.trans high
  have hl := log_pos high
  have cap : (n:ℝ) ≤ a^2 := by
    have hc' : c ≤ log a := (hcd.trans hd).le.trans hlog
    exact hn.trans ((Nat.le_ceil _).trans (ceil_bound ha hc hc'))
  have cost : n * (log a + |log s|) ≤ e * a^2/4 := by
    have slope : c * (log a + |log s|) ≤ e * log a := by
      linarith only [(div_le_iff₀ (sub_pos.mpr he)).mp hevent]
    rw [← scale_product high]
    nlinarith only [mul_le_mul_of_nonneg_left slope (full_scale_pos high).le,
      mul_le_mul_of_nonneg_right hn (add_nonneg hl.le (abs_nonneg (log s)))]
  have slack : 2 * log a + |log s| ≤ (d-e) * a^2/4 := by
    have big := (div_le_iff₀ (sub_pos.mpr he')).mp hbig
    nlinarith only [hab,log_le_sub_one_of_pos pos,mul_le_mul_of_nonneg_left big pos.le]
  have amp : 0 < fullAmp a n := by unfold fullAmp; positivity
  rw [← log_le_log_iff zero_lt_one (by positivity),log_one,log_mul (by positivity)
    (exp_pos _).ne',log_exp,log_mul amp.ne' (by positivity),log_pow,Nat.cast_add,Nat.cast_one]
  nlinarith only [amp_floor pos cap,cost,slack,
    mul_le_mul_of_nonneg_left (neg_le_abs (log s)) (by positivity : 0 ≤ (n:ℝ)+1)]

end PeriodicFlow
