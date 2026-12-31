import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PeriodicFlow.SobolevLinear

/-!
Sharp minimum order for the weighted integral after the time change q = 1 - exp(-t).
The terminal value identity is for the linear scalar equation with this forcing.
-/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology MeasureTheory Set

def sobolevKernel (C σ a : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  (1 - q) * ((σ * a * q)^n / (n.factorial : ℝ) * exp (C * a * (1 - q)))

def sobolevIntegral (C σ a : ℝ) (n : ℕ) : ℝ :=
  ∫ q in (0 : ℝ)..1, sobolevKernel C σ a n q

theorem sobolev_integral_terminal {C σ a : ℝ} {n : ℕ} {Y : ℝ → ℝ} (h₀ : Y 0 = 0)
    (hY : ∀ q ∈ Icc (0 : ℝ) 1, HasDerivAt Y
      (C * a * Y q + (1 - q) * (σ * a * q)^n / (n.factorial : ℝ)) q) :
    Y 1 = sobolevIntegral C σ a n := by
  let f := fun q => exp (C * a * (1 - q)) * Y q
  have hd : ∀ q ∈ uIcc (0 : ℝ) 1, HasDerivAt f (sobolevKernel C σ a n q) q := by
    rw [uIcc_of_le zero_le_one]
    intro q hq
    unfold f sobolevKernel
    convert ((((hasDerivAt_id' q).const_sub 1).const_mul (C * a)).exp.mul (hY q hq)) using 1
    ring
  have hc : Continuous (sobolevKernel C σ a n) := by unfold sobolevKernel; fun_prop
  rw [sobolevIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable _ _)]
  simp [f, h₀]

private theorem kernel_eq {C σ a q : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hq : 0 < q)
    (n : ℕ) : sobolevKernel C σ a n q = (1 - q) * exp (sobolevScore C σ a 0 q n) := by
  unfold sobolevKernel
  congr 1
  apply log_injOn_pos (by simp only [mem_Ioi]; positivity)
    (by simp only [mem_Ioi]; positivity)
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_exp, log_exp, sobolevScore, add_zero]

theorem sobolev_integral_upper {C σ a : ℝ} (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    (n : ℕ) : sobolevIntegral C σ a n ≤ exp (C * a - n * log (C / σ)) := by
  have hc : Continuous (sobolevKernel C σ a n) := by unfold sobolevKernel; fun_prop
  have h : sobolevIntegral C σ a n ≤ ∫ _ in (0 : ℝ)..1, exp (C * a - n * log (C / σ)) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hc.intervalIntegrable _ _)
      intervalIntegrable_const
    intro q hq
    rw [kernel_eq hσ ha hq.1]
    apply (mul_le_of_le_one_left (exp_pos _).le (sub_le_self _ hq.1.le)).trans
    apply exp_le_exp.mpr
    simpa only [add_zero] using sobolev_score_upper hC hσ ha 0 n hq.1
  simpa using h

/-- A window of width 1/(Ca) gives a lower bound with only logarithmic loss. -/
theorem sobolev_integral_lower {C σ a : ℝ} (hC : 0 < C) (hσ : 0 < σ) (ha : 0 < a)
    {n : ℕ} (hn : (n : ℝ) + 3 ≤ C * a) :
    exp (C * a - n * log (C / σ) - (2 + 3 * log (C * a))) ≤ sobolevIntegral C σ a n := by
  let x := (n + 1 : ℝ) / (C * a)
  let y := (n + 2 : ℝ) / (C * a)
  let M := C * a - n * log (C / σ) - (2 + log (C * a))
  have hp := mul_pos hC ha
  have hx : 0 < x := by unfold x; positivity
  have hy : y + 1 / (C * a) ≤ 1 := by
    unfold y
    rw [← add_div, div_le_iff₀ hp]
    linarith
  have hxy : y - x = 1 / (C * a) := by unfold y x; ring
  have hw : x ≤ y := by linarith [one_div_pos.mpr hp]
  have hy' : y ≤ 1 := by linarith [one_div_pos.mpr hp]
  have hc : Continuous (sobolevKernel C σ a n) := by unfold sobolevKernel; fun_prop
  have h : (∫ _ in x..y, 1 / (C * a) * exp M) ≤ sobolevIntegral C σ a n := by
    apply le_trans _ (intervalIntegral.integral_mono_interval hx.le hw hy' _
      (hc.intervalIntegrable 0 1))
    · apply intervalIntegral.integral_mono_on hw intervalIntegrable_const (hc.intervalIntegrable _ _)
      intro q hq
      have hq' := hx.trans_le hq.1
      rw [kernel_eq hσ ha hq']
      apply mul_le_mul (by linarith [hq.2]) (exp_le_exp.mpr _) (exp_pos _).le
        (sub_nonneg.mpr (hq.2.trans hy'))
      have hl := log_le_log (by positivity : 0 < (n : ℝ) + 1)
        (show (n : ℝ) + 1 ≤ C * a by linarith)
      have hs : C * a - n * log (C / σ) + 0 - (1 + log (n + 1 : ℝ)) ≤
          sobolevScore C σ a 0 x n := sobolev_score_lower hC hσ ha 0 n
      have hm := log_le_log (mul_pos (mul_pos hσ ha) hx)
        (mul_le_mul_of_nonneg_left hq.1 (mul_pos hσ ha).le)
      have hg := mul_le_mul_of_nonneg_left (show q - x ≤ 1 / (C * a) by linarith [hq.2]) hp.le
      rw [mul_div_cancel₀ _ hp.ne'] at hg
      unfold M sobolevScore
      unfold sobolevScore at hs
      linarith only [hs, hl, hg, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      change 0 ≤ sobolevKernel C σ a n q
      unfold sobolevKernel
      have := hq.1
      exact mul_nonneg (sub_nonneg.mpr hq.2) (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul, hxy] at h
  apply le_trans _ h
  rw [show 1 / (C * a) = exp (-log (C * a)) by rw [exp_neg, exp_log hp, one_div],
    ← exp_add, ← exp_add]
  apply le_of_eq
  unfold M
  ring_nf

/-- Multiplying the forcing by a factor whose log is uniformly sublinear on
each linear scale preserves the threshold. -/
theorem sobolev_weighted_law {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hL : 1 < log (C / σ)) (w : ℝ → ℕ → ℝ)
    (hw : ∀ B ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ B * a →
      exp (-ε * (C * a)) ≤ w a n ∧ w a n ≤ exp (ε * (C * a))) :
    Tendsto (fun a =>
      (minimumOrder (fun n => w a n * sobolevIntegral C σ a n < 1) : ℝ) / a)
      atTop (𝓝 (C / log (C / σ))) := by
  let ρ := C / log (C / σ)
  have hLp := zero_lt_one.trans hL
  have hp : 0 < ρ := div_pos hC hLp
  have hρ : ρ * log (C / σ) = C := div_mul_cancel₀ _ hLp.ne'
  have H : Tendsto (fun a : ℝ =>
      (minimumOrder (fun n => w a n * sobolevIntegral C σ a n < 1) : ℝ) / (ρ * a))
      atTop (𝓝 1) := by
    apply minimum_order_law (tendsto_id.const_mul_atTop hp)
    · intro c _ hc
      have hc' : 0 < (1 - c) / 2 := half_pos (sub_pos.mpr hc)
      have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
        isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have ht := ((hl.add hi).const_mul 3).comp (tendsto_id.const_mul_atTop hC)
      rw [add_zero, mul_zero] at ht
      have hca : Tendsto (fun a : ℝ => C * a) atTop atTop := tendsto_id.const_mul_atTop hC
      filter_upwards [ht.eventually_lt_const hc', hw (c * ρ) _ hc', eventually_gt_atTop 0,
        hca.eventually (eventually_ge_atTop 1)] with a he hw' ha ha' n hn
      simp only [Function.comp_apply, id_eq] at he hn
      have hm := mul_lt_mul_of_pos_right he (mul_pos hC ha)
      rw [mul_assoc, add_mul, div_mul_cancel₀ _ (mul_pos hC ha).ne',
        inv_mul_cancel₀ (mul_pos hC ha).ne'] at hm
      have hnl := mul_le_mul_of_nonneg_right hn hLp.le
      rw [mul_assoc c, mul_right_comm ρ, hρ] at hnl
      have hn' : (n : ℝ) + 3 ≤ C * a := by
        linarith only [hnl, le_mul_of_one_le_right (Nat.cast_nonneg n) hL.le, hm,
          log_nonneg ha', mul_pos hc' (mul_pos hC ha)]
      rw [← mul_assoc] at hn
      have hb := hw' n hn
      apply not_lt.mpr
      apply le_trans _ (mul_le_mul hb.1 (sobolev_integral_lower hC hσ ha hn')
        (exp_pos _).le ((exp_pos _).le.trans hb.1))
      rw [← exp_add, one_le_exp_iff]
      linarith only [hnl, hm]
    · intro c hc
      have hc' : 0 < (c - 1) / 2 := half_pos (sub_pos.mpr hc)
      filter_upwards [hw (c * ρ + 1) _ hc', eventually_gt_atTop 1] with a hw' ha
      have ha' := zero_lt_one.trans ha
      have hc₀ := zero_lt_one.trans hc
      simp only [id_eq, ← mul_assoc c]
      have hv : (⌈c * ρ * a⌉₊ : ℝ) ≤ (c * ρ + 1) * a := by
        linarith only [Nat.ceil_lt_add_one (show 0 ≤ c * ρ * a by positivity), ha]
      have hb := hw' _ hv
      have hnl := mul_le_mul_of_nonneg_right (Nat.le_ceil (c * ρ * a)) hLp.le
      rw [mul_assoc c, mul_assoc c, mul_right_comm ρ, hρ, ← mul_assoc c ρ a] at hnl
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sobolev_integral_upper hC hσ ha' _)
        ((exp_pos _).le.trans hb.1))
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb.2 (exp_pos _).le)
      rw [← exp_add, exp_lt_one_iff]
      linarith only [hnl, mul_pos hc' (mul_pos hC ha')]
  have h := H.mul_const ρ
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with a ha
  field_simp

theorem sobolev_integral_law {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (h : 1 < log (C / σ)) :
    Tendsto (fun a =>
      (minimumOrder (fun n => sobolevIntegral C σ a n < 1) : ℝ) / a)
      atTop (𝓝 (C / log (C / σ))) := by
  have H := sobolev_weighted_law hC hσ h (fun _ _ => 1) (by
    intro B ε hε
    filter_upwards [eventually_gt_atTop 0] with a ha n _
    rw [exp_le_one_iff, one_le_exp_iff, neg_mul]
    exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩)
  simpa only [one_mul] using H

/-- The order-three support weight times ab for b = a⁻². -/
theorem sobolev_polynomial_law {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (h : 1 < log (C / σ)) :
    Tendsto (fun a =>
      (minimumOrder (fun n => ((n : ℝ) + 2)^3 / a * sobolevIntegral C σ a n < 1) : ℝ) / a)
      atTop (𝓝 (C / log (C / σ))) := by
  apply sobolev_weighted_law hC hσ h (fun a n => ((n : ℝ) + 2)^3 / a)
  intro B ε hε
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht := ((hl.add (hi.const_mul (log (|B| + 2)))).const_mul 3)
  rw [mul_zero, add_zero, mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (mul_pos hε hC),
    eventually_ge_atTop 1] with a he ha n hn
  have ha' := zero_lt_one.trans_le ha
  have hm := mul_lt_mul_of_pos_right he ha'
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ ha'.ne', mul_assoc, inv_mul_cancel₀ ha'.ne'] at hm
  have hb : (n : ℝ) + 2 ≤ (|B| + 2) * a := by
    linarith only [hn, ha, mul_le_mul_of_nonneg_right (le_abs_self B) ha'.le]
  have hx := log_le_log (by positivity) hb
  rw [log_mul (by positivity) ha'.ne'] at hx
  have hw : 0 < ((n : ℝ) + 2)^3 / a := by positivity
  rw [← log_le_log_iff (exp_pos _) hw, ← log_le_log_iff hw (exp_pos _), log_exp, log_exp,
    log_div (by positivity) ha'.ne', log_pow, Nat.cast_ofNat]
  constructor
  · linarith only [hm, log_nonneg ha,
      log_nonneg (show 1 ≤ |B| + 2 by linarith [abs_nonneg B]),
      log_nonneg (show (1 : ℝ) ≤ n + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])]
  · linarith only [hm, hx, log_nonneg ha]

end PeriodicFlow
