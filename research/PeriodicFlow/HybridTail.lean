import PeriodicFlow.SobolevLinear

/-!
The integrated factorial majorant from summing correction norms separately
after order ⌊αa⌋. The fourth derivative weight (j+1)^4 loses one factor
upon integrating z(1-z)^j dt, with z = exp(-t). The prefactor is a⁻².
The estimates below control the full finite sum uniformly in its upper limit.
-/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

def hybridWeight (a : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1)^3 / a^2 * (a^j / (j.factorial : ℝ))

def hybridCharge (α a : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (n - ⌊α * a⌋₊), hybridWeight a (⌊α * a⌋₊ + k)

def hybridAmplified (α a : ℝ) (n : ℕ) : Prop :=
  sobolevAmplified sobolevConstant 2 a (hybridCharge α a n) n

theorem hybrid_charge_nonneg {a : ℝ} (ha : 0 < a) (α : ℝ) (n : ℕ) :
    0 ≤ hybridCharge α a n := by
  apply Finset.sum_nonneg
  intro k _
  unfold hybridWeight
  positivity

theorem hybrid_charge_lower {a : ℝ} (ha : 0 < a) {α : ℝ} {j n : ℕ}
    (hj : ⌊α * a⌋₊ < j) (hn : j ≤ n) :
    hybridWeight a j ≤ hybridCharge α a n := by
  have he : ⌊α * a⌋₊ + (j - ⌊α * a⌋₊) = j := by omega
  unfold hybridCharge
  conv_lhs => rw [← he]
  apply Finset.single_le_sum (f := fun k => hybridWeight a (⌊α * a⌋₊ + k))
    (a := j - ⌊α * a⌋₊)
  · intro k _
    unfold hybridWeight
    positivity
  · exact Finset.mem_Icc.mpr (by omega)

/-- A tilted factorial estimate preserving the square-root gain at the endpoint. -/
theorem hybrid_tilt_factorial {a t K : ℝ} (ha : 0 < a) (ht : 0 < t)
    {j : ℕ} (hj : 0 < j) (hk : K ≤ √(j : ℝ)) :
    K * (a^j / (j.factorial : ℝ)) ≤ exp (t * a - j * log t) := by
  have hj' : 0 < (j : ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ a^j / (j.factorial : ℝ))).trans
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_sqrt hj'.le,
    log_div (by positivity) (by positivity), log_pow, log_exp]
  have h := log_le_sub_one_of_pos (div_pos (mul_pos ht ha) hj')
  rw [log_div (by positivity) hj'.ne', log_mul ht.ne' ha.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hj'.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hj'.ne'] at h'
  linarith only [h', Stirling.le_log_factorial_stirling hj.ne',
    log_nonneg (show 1 ≤ 2 * π by linarith [Real.pi_gt_three])]

private def tailMass (t : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ)^3 * exp (-log t * k)

private theorem tail_mass_nonneg (t : ℝ) : 0 ≤ tailMass t :=
  tsum_nonneg fun _ => by positivity

private theorem tilted_weight {a α t K : ℝ} (ha : 1 ≤ a) (hα : 0 ≤ α) (ht : 1 < t)
    (hk : 0 < K) (hk' : K ≤ √((⌊α * a⌋₊ : ℝ) + 1)) {k : ℕ} (hp : 1 ≤ k) :
    K * hybridWeight a (⌊α * a⌋₊ + k) ≤
      ((α + 2)^3 * t * a * exp ((t - α * log t) * a)) * (k^3 * exp (-log t * k)) := by
  let m := ⌊α * a⌋₊
  let j := m + k
  have hj : 0 < j := by unfold j; omega
  have hp' : (1 : ℝ) ≤ k := by exact_mod_cast hp
  have ha' := zero_lt_one.trans_le ha
  have ht' := zero_lt_one.trans ht
  have hk'' : K ≤ √(j : ℝ) := by
    refine hk'.trans (sqrt_le_sqrt ?_)
    rw [show j = ⌊α * a⌋₊ + k from rfl, Nat.cast_add]
    exact add_le_add_right hp' _
  have hs : (j : ℝ) + 1 ≤ (α + 2) * a * k := by
    rw [show j = ⌊α * a⌋₊ + k from rfl, Nat.cast_add]
    nlinarith only [Nat.floor_le (mul_nonneg hα ha'.le), ha,
      mul_nonneg (mul_nonneg hα ha'.le) (sub_nonneg.mpr hp'),
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hp'), hp']
  have he : t * a - j * log t ≤ log t + (t - α * log t) * a + -log t * k := by
    rw [show j = ⌊α * a⌋₊ + k from rfl, Nat.cast_add]
    linarith only [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (α * a)) (log_pos ht)]
  have hw := (hybrid_tilt_factorial ha' ht' hj hk'').trans (Real.exp_le_exp.mpr he)
  rw [exp_add, exp_add, exp_log ht'] at hw
  change K * hybridWeight a j ≤ _
  rw [hybridWeight, mul_left_comm K]
  apply (mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hs 3) (sq_nonneg a)) hw
    (by positivity) (by positivity)).trans
  apply le_of_eq
  field_simp

/-- Uniform in the order. The tilt t may be any number above 1. -/
theorem hybrid_tilt_bound {α t : ℝ} (hα : 0 ≤ α) (ht : 1 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 1 ≤ a → ∀ K : ℝ, 0 < K →
      K ≤ √((⌊α * a⌋₊ : ℝ) + 1) → ∀ n : ℕ,
      K * hybridCharge α a n ≤ B * a * exp ((t - α * log t) * a) := by
  refine ⟨(α + 2)^3 * t * tailMass t, ?_, ?_⟩
  · have := tail_mass_nonneg t
    have := zero_lt_one.trans ht
    positivity
  intro a ha K hk hk' n
  have hs := summable_pow_mul_exp_neg_nat_mul 3 (log_pos ht)
  let s := Finset.Icc 1 (n - ⌊α * a⌋₊)
  let D := (α + 2)^3 * t * a * exp ((t - α * log t) * a)
  have hD : 0 ≤ D := by
    have := zero_lt_one.trans ht
    have := zero_lt_one.trans_le ha
    unfold D
    positivity
  rw [hybridCharge, Finset.mul_sum]
  apply (Finset.sum_le_sum fun k hk₀ => tilted_weight ha hα ht hk hk'
    (Finset.mem_Icc.mp hk₀).1).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs.sum_le_tsum s (fun _ _ => by positivity)) hD).trans
  unfold D tailMass
  exact le_of_eq (by ring)

/-- The square-root factor makes the correction sublinear even at α = exp 1. -/
theorem hybrid_linear_law {α : ℝ} (hα : exp 1 ≤ α) :
    Tendsto (fun a => (minimumOrder (hybridAmplified α a) : ℝ) / a) atTop
      (𝓝 (sobolevConstant / log (sobolevConstant / 2))) := by
  have he : 1 < exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hα' := he.trans_le hα
  obtain ⟨B, hB, hbound⟩ := hybrid_tilt_bound (zero_lt_one.trans hα').le he
  apply sobolev_perturbed_law (by linarith [sobolevConstant_gt]) (by norm_num)
    (sobolev_log_gt (by norm_num) (by norm_num)) (hybridCharge α)
  intro _ ε hε
  let K := B / ε + 1
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (K^2)] with a ha hak n _
  have ha' := zero_lt_one.trans_le ha
  have hs : K ≤ √((⌊α * a⌋₊ : ℝ) + 1) := by
    apply (Real.lt_sqrt_of_sq_lt _).le
    exact (hak.trans (le_mul_of_one_le_left ha'.le hα'.le)).trans_lt (Nat.lt_floor_add_one _)
  have hc := hbound a ha K hk hs n
  have hn : exp ((exp 1 - α * log (exp 1)) * a) ≤ 1 := by
    rw [log_exp, mul_one]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα) ha'.le)
  rw [abs_of_nonneg (hybrid_charge_nonneg ha' _ _)]
  apply (mul_le_mul_iff_right₀ hk).mp
  apply (hc.trans (mul_le_of_le_one_right (by positivity) hn)).trans
  unfold K
  rw [add_mul, div_mul_eq_mul_div, mul_left_comm B, mul_div_cancel_left₀ _ hε.ne']
  linarith [mul_pos hε ha']

end PeriodicFlow
