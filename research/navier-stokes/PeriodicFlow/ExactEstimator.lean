import PeriodicFlow.ExactFourier

/-! Minimum order for the nonlinear Sobolev estimator evaluated on
the actual signed shear expansion and its last-action residual. -/
noncomputable section
namespace PeriodicFlow
open Real Set Filter Topology

def exactControl (a : ℝ) (n : ℕ) :=
  riccatiControl (exactD a n) (exactE a n) 0.438

theorem exact_control_iff (a : ℝ) (n : ℕ) :
    exactControl a n ↔ ∃ Y : ℝ → ℝ, Y 0 = 0 ∧ ∀ t ∈ Ici (0:ℝ),
      HasDerivWithinAt Y ((-1 + exactGrowth a n t) * Y t + 0.438 * Y t ^ 2 +
        exactResidual a n t) (Ici 0) t := by
  simp only [exactControl,riccatiControl,exactD,exactE,sub_sub_cancel,log_exp,neg_neg,
    mul_div_cancel₀ _ (exp_pos _).ne',mul_div_cancel₀ _ (pow_ne_zero 2 (exp_pos _).ne')]

theorem exact_estimator_law :
    Tendsto (fun a => (minimumOrder (exactControl a) : ℝ) / a) atTop
      (𝓝 (sobolevConstant / log sobolevConstant)) := by
  have hp : 0 < sobolevConstant := by linarith [sobolevConstant_gt]
  have hl := sobolev_log_gt (σ := 1) zero_lt_one (by norm_num)
  have reduce := riccati_comparison_law hp zero_lt_one (G := 0.438) (by norm_num)
    hl exactD exactE
  rw [div_one] at hl
  simp only [div_one] at reduce
  apply reduce
  · intro c _ hc ε hε
    filter_upwards [eventually_gt_atTop 0,exactE_lower hp hl hc hε] with a ha hlo n hn
    obtain ⟨w,hw,bw,low⟩ := hlo n hn
    refine ⟨w,hw,bw,⟨_,exactPrimitive_deriv a n 0⟩,exactD_lower ha n,
      fun q _ => exactE_nonneg a n q,?_⟩
    simpa only [one_mul] using low
  · intro c hc ε hε
    let d := ε*sobolevConstant/2
    have hd : 0 < d := by unfold d; positivity
    let r := c*(sobolevConstant/log sobolevConstant)
    have hr : exp 1 < r := sobolev_scale_gt.trans
      (lt_mul_of_one_lt_left (lt_trans (exp_pos _) sobolev_scale_gt) hc)
    filter_upwards [exactPrimitive_bounds hr hd, exactE_upper ((exp_pos _).trans hr) hd,
      eventually_gt_atTop 0] with a hprim hres ha
    let n := ⌈r*a⌉₊
    have deriv := exactPrimitive_deriv a n (d*a)
    refine ⟨exp (2*(d*a)),exp_pos _,by rw [log_exp]; unfold d; exact le_of_eq (by ring),
      _,deriv,fun q hq => (deriv q hq).continuousWithinAt,exactE_cont a n,
      fun q hq => (hprim q hq).1,?_⟩
    intro q hq
    refine (mul_le_mul (exp_le_exp.mpr (hprim q hq).2) (hres q hq)
      (abs_nonneg _) (exp_pos _).le).trans_eq ?_
    rw [one_mul,exp_add,two_mul,exp_add]
    ring

/-- The order test stated directly in terms of the trial and its
Navier–Stokes defect, in the original time variable. -/
def fourierControl (a : ℝ) (n : ℕ) : Prop :=
  let v t := velocity frequency (fullPath a n t)
  let r t := velocity frequency (residualDefect (fullPath a n t) (stripSource a n t))
  ∃ Y : ℝ → ℝ, Y 0 = 0 ∧ ∀ t ∈ Ici (0:ℝ),
    HasDerivWithinAt Y ((-1 + (0.438 * fourierSobolev 3 (v t) +
      0.323 * fourierSobolev 4 (v t))) * Y t + 0.438 * Y t ^ 2 +
      fourierSobolev 3 (r t)) (Ici 0) t

theorem exact_fourier_law :
    Tendsto (fun a => (minimumOrder (fourierControl a) : ℝ) / a) atTop
      (𝓝 (sobolevConstant / log sobolevConstant)) := by
  have eq : exactControl = fourierControl := by
    funext a n
    apply propext
    simp only [exact_control_iff,exactGrowth,shearSobolev_exact,exactResidual_exact,fourierControl]
  rw [← eq]
  exact exact_estimator_law

end PeriodicFlow
