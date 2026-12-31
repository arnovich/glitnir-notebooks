import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import PeriodicFlow.OrderLimitLaw

/-!
Sharp minimum order for the amplified factorial envelope in Sobolev comparisons.
The quantity under test is the pointwise envelope, with a possible additive
correction to its logarithm. This does not assume or prove an ODE comparison.
-/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

/-- Scalar shear coefficient with the periodic volume normalization. -/
def sobolevConstant : ℝ := √(4 * π ^ 3) * (0.438 + 0.323)

theorem sobolevConstant_gt : 6 < sobolevConstant := by
  have hp := Real.pi_gt_three
  have hv : (8 : ℝ)^2 < 4 * π^3 := by
    have := pow_lt_pow_left₀ hp (by norm_num) (by decide : 3 ≠ 0)
    linarith
  have := Real.lt_sqrt_of_sq_lt hv
  unfold sobolevConstant
  linarith

theorem sobolev_log_gt {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 2) :
    1 < log (sobolevConstant / σ) := by
  have hc := sobolevConstant_gt
  apply (lt_log_iff_exp_lt (by positivity)).2
  rw [lt_div_iff₀ hσ]
  nlinarith [exp_one_lt_three]

/-- A logarithmic upper bound uniform down to order zero. -/
theorem sobolev_log_factorial_upper (n : ℕ) :
    log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * log (n + 1 : ℝ) - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hk' : 0 < (k : ℝ) + 1 + 1 := by positivity
    have aux := one_sub_inv_le_log_of_pos (div_pos hk' hk)
    rw [log_div hk'.ne' hk.ne', inv_div] at aux
    have h := mul_le_mul_of_nonneg_left aux hk'.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hk'.ne'] at h
    linarith

/-- Log of the residual factorial term times the remaining shear amplification. -/
def sobolevScore (C σ a d q : ℝ) (n : ℕ) : ℝ :=
  n * log (σ * a * q) - log (n.factorial : ℝ) + C * a * (1 - q) + d

/-- Pointwise envelope test, where q = 1 - exp(-t) and d is extra log growth. -/
def sobolevAmplified (C σ a d : ℝ) (n : ℕ) : Prop :=
  ∀ q : ℝ, 0 < q → q ≤ 1 → sobolevScore C σ a d q n < 0

theorem sobolev_amplified_iff {C σ a d : ℝ} (hσ : 0 < σ) (ha : 0 < a) (n : ℕ) :
    sobolevAmplified C σ a d n ↔
      ∀ q : ℝ, 0 < q → q ≤ 1 →
        (σ * a * q)^n / (n.factorial : ℝ) * exp (C * a * (1 - q) + d) < 1 := by
  unfold sobolevAmplified
  refine forall_congr' fun q => forall_congr' fun hq => forall_congr' fun _ => ?_
  rw [← log_lt_log_iff (by positivity) (show (0:ℝ) < 1 by norm_num), log_one,
    log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_exp, sobolevScore, add_assoc]

theorem sobolev_score_upper {C σ a : ℝ} (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    (d : ℝ) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    sobolevScore C σ a d q n ≤ C * a - n * log (C / σ) + d := by
  have h := log_le_log (by positivity) (pow_div_factorial_le_exp _ (mul_pos (mul_pos hC ha) hq).le n)
  rw [log_div (by positivity) (by positivity), log_pow, log_exp,
    log_mul (by positivity) hq.ne', log_mul hC.ne' ha.ne'] at h
  rw [sobolevScore, log_mul (by positivity) hq.ne', log_mul hσ.ne' ha.ne', log_div hC.ne' hσ.ne']
  linarith

/-- Sampling one mesh point past the stationary point also covers order zero. -/
theorem sobolev_score_lower {C σ a : ℝ} (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    (d : ℝ) (n : ℕ) :
    C * a - n * log (C / σ) + d - (1 + log (n + 1 : ℝ)) ≤
      sobolevScore C σ a d ((n + 1 : ℝ) / (C * a)) n := by
  have hCa := mul_pos hC ha
  have h : 0 < (n : ℝ) + 1 := by positivity
  rw [sobolevScore, mul_sub, mul_one, mul_div_cancel₀ _ hCa.ne',
    log_mul (by positivity) (by positivity), log_mul hσ.ne' ha.ne',
    log_div h.ne' hCa.ne', log_mul hC.ne' ha.ne', log_div hC.ne' hσ.ne']
  linarith [sobolev_log_factorial_upper n]

/-- Uniform rejection below the linear threshold, including all bounded orders. -/
theorem sobolev_subcritical {C σ ρ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hL : 1 < log (C / σ)) (hρ : ρ * log (C / σ) < C) :
    ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ ρ * a → ∀ d : ℝ,
      -(C - ρ * log (C / σ)) / 2 * a ≤ d → ¬ sobolevAmplified C σ a d n := by
  let L := log (C / σ)
  have hc : Tendsto (fun a : ℝ => C * a) atTop atTop :=
    tendsto_id.const_mul_atTop hC
  have ht : Tendsto (fun a : ℝ => (1 + log (C * a)) / a) atTop (𝓝 0) := by
    have hl : Tendsto (fun a : ℝ => log a / a) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have ht := ((hl.comp hc).mul_const C).add
      (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
    rw [zero_mul, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with a ha
    simp only [Function.comp_apply]
    field_simp
    ring
  have he : 0 < (C - ρ * L) / 2 := half_pos (sub_pos.mpr hρ)
  filter_upwards [ht.eventually_lt_const he, eventually_gt_atTop 0,
    hc.eventually (eventually_ge_atTop 1)] with a hε ha hca n hn d hd hp
  have hsmall := (div_lt_iff₀ ha).mp hε
  have hnl := mul_le_mul_of_nonneg_right hn (show 0 ≤ L by unfold L; linarith)
  have hq : (n : ℝ) + 1 ≤ C * a := by
    have hl : (n : ℝ) ≤ n * L := le_mul_of_one_le_right (by positivity) hL.le
    linarith only [hnl, hl, hsmall, log_nonneg hca, mul_pos he ha]
  have hl := log_le_log (by positivity) hq
  have h := (sobolev_score_lower hC hσ ha d n).trans_lt
    (hp _ (by positivity) ((div_le_iff₀ (mul_pos hC ha)).2 (by simpa using hq)))
  unfold L at hnl hsmall
  linarith only [h, hl, hsmall, hnl, hd]

/-- Every order beyond the linear threshold passes, at any fixed positive margin. -/
theorem sobolev_supercritical {C σ a ρ d : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (ha : 0 < a) (hL : 1 < log (C / σ)) (hρ : C < ρ * log (C / σ))
    {n : ℕ} (hn : ρ * a ≤ n) (hd : d ≤ (ρ * log (C / σ) - C) / 2 * a) :
    sobolevAmplified C σ a d n := by
  intro q hq _
  apply (sobolev_score_upper hC hσ ha d n hq).trans_lt
  linarith only [hd, mul_lt_mul_of_pos_right hρ ha,
    mul_le_mul_of_nonneg_right hn (zero_lt_one.trans hL).le]

/-- Sublinear log corrections preserve the sharp least-order constant. -/
theorem sobolev_perturbed_law {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hL : 1 < log (C / σ)) (d : ℝ → ℕ → ℝ)
    (hd : ∀ B ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop,
      ∀ n : ℕ, (n : ℝ) ≤ B * a → |d a n| ≤ ε * a) :
    Tendsto (fun a => (minimumOrder (fun n => sobolevAmplified C σ a (d a n) n) : ℝ) / a)
      atTop (𝓝 (C / log (C / σ))) := by
  let ρ := C / log (C / σ)
  have hLp := zero_lt_one.trans hL
  have hp : 0 < ρ := div_pos hC hLp
  have hρ : ρ * log (C / σ) = C := div_mul_cancel₀ _ hLp.ne'
  have H : Tendsto (fun a : ℝ =>
      (minimumOrder (fun n => sobolevAmplified C σ a (d a n) n) : ℝ) / (ρ * a))
      atTop (𝓝 1) := by
    apply minimum_order_law (tendsto_id.const_mul_atTop hp)
    · intro c _ hc
      have h : c * ρ * log (C / σ) < C := by
        rw [mul_assoc, hρ]
        exact mul_lt_of_lt_one_left hC hc
      filter_upwards [sobolev_subcritical hC hσ hL h, hd (c * ρ) _
        (half_pos (sub_pos.mpr h))] with a hlo hε n hn
      rw [← mul_assoc] at hn
      apply hlo n hn
      linarith only [(abs_le.mp (hε n hn)).1]
    · intro c hc
      have h : C < c * ρ * log (C / σ) := by
        rw [mul_assoc, hρ]
        exact lt_mul_of_one_lt_left hC hc
      filter_upwards [hd (c * ρ + 1) _ (half_pos (sub_pos.mpr h)),
        eventually_gt_atTop 1] with a hε ha
      have ha' := zero_lt_one.trans ha
      simp only [id_eq]
      rw [← mul_assoc]
      apply sobolev_supercritical hC hσ ha' hL h (Nat.le_ceil _)
      apply (abs_le.mp (hε _ ?_)).2
      have hc' := zero_lt_one.trans hc
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ c * ρ * a by positivity), ha]
  have h := H.mul_const ρ
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with a ha
  field_simp

theorem sobolev_amplified_law {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (h : 1 < log (C / σ)) :
    Tendsto (fun a => (minimumOrder (sobolevAmplified C σ a 0) : ℝ) / a)
      atTop (𝓝 (C / log (C / σ))) := by
  apply sobolev_perturbed_law hC hσ h (fun _ _ => 0)
  intro B ε hε
  filter_upwards [eventually_gt_atTop 0] with a ha n _
  rw [abs_zero]
  exact (mul_pos hε ha).le

end PeriodicFlow
