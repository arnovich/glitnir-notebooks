import PeriodicFlow.RiccatiModel

/-! The minimum order concerns existence for the nonlinear scalar
equation. The exact Sobolev estimator supplies the comparison bounds
in ExactEstimator. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

private theorem log_cost_small {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ a : ℝ in atTop, K + 3 * log (C*a) < ε * (C*a) := by
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hi : Tendsto (fun x : ℝ => K / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := (hi.add (hl.const_mul 3)).comp (tendsto_id.const_mul_atTop hC)
  rw [mul_zero,add_zero] at ht
  filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop 0] with a he ha
  simp only [Function.comp_apply,id_eq] at he
  rw [← mul_div_assoc, ← add_div] at he
  exact (div_lt_iff₀ (mul_pos hC ha)).mp he

/-- Only one short interval of forcing is needed to reject an order. -/
def riccatiLower (D E : ℝ → ℝ) (C σ a w : ℝ) (n : ℕ) : Prop :=
  (∃ H, ∀ q ∈ Set.Ico (0:ℝ) 1, HasDerivWithinAt H (-D q) (Set.Ico 0 1) q) ∧
  (∀ q ∈ Set.Ico (0:ℝ) 1, C*a ≤ D q) ∧ (∀ q ∈ Set.Ico (0:ℝ) 1, 0 ≤ E q) ∧
  ∀ q ∈ Set.Icc ((n+1:ℝ)/(C*a)) ((n+2:ℝ)/(C*a)),
    w * ((σ*a*q)^n / (n.factorial:ℝ)) ≤ E q

/-- A nonnegative primitive of the remaining growth controls amplification. -/
def riccatiUpper (D E : ℝ → ℝ) (C σ a w : ℝ) (n : ℕ) : Prop :=
  ∃ H, (∀ q ∈ Set.Ico (0:ℝ) 1, HasDerivWithinAt H (-D q) (Set.Ico 0 1) q) ∧
    ContinuousOn H (Set.Ico 0 1) ∧ ContinuousOn E (Set.Ico 0 1) ∧
    (∀ q ∈ Set.Ico (0:ℝ) 1, 0 ≤ H q) ∧
    ∀ q ∈ Set.Ico (0:ℝ) 1,
      exp (H q) * |E q| ≤ exp (C*a*(1-q)) * (w * ((σ*a*q)^n / (n.factorial:ℝ)))

/-- Transfer the sharp order to variable growth and residual estimators.
The two tests can have different subexponential losses. -/
theorem riccati_comparison_law {C σ G : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hG : 0 < G)
    (hL : 1 < log (C / σ)) (D E : ℝ → ℕ → ℝ → ℝ)
    (lo : ∀ c : ℝ, 0 < c → c < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop,
      ∀ n : ℕ, (n : ℝ) ≤ c * (C / log (C/σ)) * a →
        ∃ w, 0 < w ∧ -ε * (C*a) ≤ log w ∧ riccatiLower (D a n) (E a n) C σ a w n)
    (hi : ∀ c : ℝ, 1 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop,
      let n := ⌈c * (C / log (C/σ)) * a⌉₊
      ∃ w, 0 < w ∧ log w ≤ ε * (C*a) ∧ riccatiUpper (D a n) (E a n) C σ a w n) :
    Tendsto (fun a =>
      (minimumOrder (fun n => riccatiControl (D a n) (E a n) G) : ℝ) / a)
      atTop (𝓝 (C / log (C / σ))) := by
  let ρ := C / log (C / σ)
  have hLp := zero_lt_one.trans hL
  have hp : 0 < ρ := div_pos hC hLp
  have hρ : ρ * log (C / σ) = C := div_mul_cancel₀ _ hLp.ne'
  have hca : Tendsto (fun a : ℝ => C * a) atTop atTop := tendsto_id.const_mul_atTop hC
  have H : Tendsto (fun a : ℝ =>
      (minimumOrder (fun n => riccatiControl (D a n) (E a n) G) : ℝ) / (ρ * a))
      atTop (𝓝 1) := by
    apply minimum_order_law (tendsto_id.const_mul_atTop hp)
    · intro c hc₀ hc
      have he := half_pos (sub_pos.mpr hc)
      filter_upwards [log_cost_small hC he (4 + |log G|), lo c hc₀ hc _ he, eventually_gt_atTop 0,
        hca.eventually (eventually_ge_atTop 1)] with a hcost hw' ha hca' n hn sol
      simp only [id_eq] at hn
      have hnl := mul_le_mul_of_nonneg_right hn hLp.le
      rw [mul_assoc c,mul_right_comm ρ, hρ] at hnl
      rw [← mul_assoc] at hn
      obtain ⟨w,pw,bw,⟨H,dH⟩,hD,hE,low⟩ := hw' n hn
      have hn' : (n : ℝ)+4 ≤ C*a := by
        linarith only [hnl,le_mul_of_one_le_right (Nat.cast_nonneg n) hL.le,
          hcost, abs_nonneg (log G), log_nonneg hca', mul_pos he (mul_pos hC ha)]
      have bound := riccati_control_necessary hC hσ ha hG pw hn' dH hD hE low sol
      linarith only [bound,hcost,hnl,bw,neg_le_abs (log G)]
    · intro c hc
      have he := half_pos (sub_pos.mpr hc)
      filter_upwards [log_cost_small hC he (log (16*G)), hi c hc _ he,
        eventually_gt_atTop 1,hca.eventually (eventually_ge_atTop 1)] with a hcost hw' ha hca'
      have ha' := zero_lt_one.trans ha
      simp only [id_eq, ← mul_assoc c]
      obtain ⟨w,pw,bw,H,dH,hcH,hE,hpH,upper⟩ := hw'
      have hnl := mul_le_mul_of_nonneg_right (Nat.le_ceil (c * ρ * a)) hLp.le
      rw [mul_assoc c, mul_assoc c, mul_right_comm ρ, hρ, ← mul_assoc c ρ a] at hnl
      refine riccati_control_open hC hσ ha' hG pw ?_ dH hcH hE hpH upper
      linarith only [hnl,hcost,bw,log_nonneg hca']
  have h := H.mul_const ρ
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with a ha
  field_simp

theorem riccati_weighted_law {C σ G : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hG : 0 < G)
    (hL : 1 < log (C / σ)) (w : ℝ → ℕ → ℝ)
    (hw : ∀ B ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ B*a →
      0 < w a n ∧ |log (w a n)| ≤ ε * (C*a)) :
    Tendsto (fun a =>
      (minimumOrder (fun n => riccatiModel C σ G a (w a n) n) : ℝ) / a)
      atTop (𝓝 (C / log (C / σ))) := by
  let ρ := C / log (C/σ)
  have hp : 0 < ρ := div_pos hC (zero_lt_one.trans hL)
  have deriv (a q : ℝ) (_ : q ∈ Set.Ico (0:ℝ) 1) :
      HasDerivWithinAt (fun q => C*a*(1-q)) (-(C*a)) (Set.Ico 0 1) q :=
    (((hasDerivAt_id' q).const_sub 1).const_mul (C*a)).hasDerivWithinAt.congr_deriv
      (by ring)
  refine riccati_comparison_law hC hσ hG hL (fun a _ _ => C*a)
    (fun a n q => w a n * ((σ*a*q)^n / (n.factorial:ℝ))) ?_ ?_
  · intro c _ _ ε hε
    filter_upwards [hw (c*ρ) ε hε, eventually_gt_atTop 0] with a hw' ha n hn
    obtain ⟨pw,bw⟩ := hw' n hn
    exact ⟨w a n,pw,by rw [neg_mul]; exact (abs_le.mp bw).1,⟨_,deriv a⟩,
      (fun _ _ => le_rfl),(fun q hq => by have := hq.1; positivity),(fun _ _ => le_rfl)⟩
  · intro c hc ε hε
    filter_upwards [hw (c*ρ+1) ε hε, eventually_gt_atTop 1] with a hw' ha
    have ha' := zero_lt_one.trans ha
    have hc₀ := zero_lt_one.trans hc
    let n := ⌈c * ρ * a⌉₊
    have hv : (n : ℝ) ≤ (c * ρ + 1) * a := by
      unfold n
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ c * ρ * a by positivity), ha]
    obtain ⟨pw,bw⟩ := hw' n hv
    refine ⟨w a n,pw,(abs_le.mp bw).2,_,deriv a,(by fun_prop),(by fun_prop),
      (fun q hq => mul_nonneg (mul_pos hC ha').le (sub_nonneg.mpr hq.2.le)),?_⟩
    intro q hq
    have := hq.1
    rw [abs_of_nonneg (by positivity : 0 ≤ w a n * ((σ*a*q)^n / (n.factorial:ℝ)))]

theorem riccati_polynomial_law {C σ G : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hG : 0 < G)
    (hL : 1 < log (C / σ)) :
    Tendsto (fun a =>
      (minimumOrder (fun n => riccatiModel C σ G a (((n : ℝ) + 2)^3 / a) n) : ℝ) / a)
      atTop (𝓝 (C / log (C / σ))) := by
  apply riccati_weighted_law hC hσ hG hL (fun a n => ((n : ℝ) + 2)^3 / a)
  intro B ε hε
  filter_upwards [log_cost_small one_pos (mul_pos hε hC) (3*log (|B| + 2)),
    eventually_ge_atTop 1] with a hc ha n hn
  rw [one_mul,mul_assoc ε] at hc
  have ha' := zero_lt_one.trans_le ha
  have hb : (n : ℝ) + 2 ≤ (|B| + 2) * a := by
    linarith only [hn, ha, mul_le_mul_of_nonneg_right (le_abs_self B) ha'.le]
  have hx := log_le_log (by positivity) hb
  rw [log_mul (by positivity) ha'.ne'] at hx
  refine ⟨by positivity,?_⟩
  rw [log_div (by positivity) ha'.ne',log_pow,Nat.cast_ofNat,abs_le]
  constructor
  · linarith only [hc,log_nonneg ha,
      log_nonneg (show 1 ≤ |B| + 2 by linarith [abs_nonneg B]),
      log_nonneg (show (1:ℝ) ≤ n+2 by linarith [Nat.cast_nonneg (α := ℝ) n])]
  · linarith only [hc,hx,log_nonneg ha]

end PeriodicFlow
