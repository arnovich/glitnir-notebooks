import PeriodicFlow.FrequencySplit

/-! Integrate the Fourier mass estimate at an arbitrary scale. Applying
the quadratic comparison then costs only the loss on this interval. -/
namespace PeriodicFlow
open Set MeasureTheory

/-- Optimize the affine family of bounds at x = b/(2j) when j is positive. -/
theorem twice_quadratic {b j p : ℝ} (hb : 0 ≤ b) (hj : 0 ≤ j)
    (test : ∀ x : ℝ, 0 ≤ x → b*x ≤ p + j*x^2) :
    b^2 ≤ 4*j*p := by
  rcases hj.eq_or_lt with h | h
  · subst j
    have hp : 0 ≤ p := by simpa using test 0 le_rfl
    rcases hb.eq_or_lt with e | e
    · simp [← e]
    have bad := test ((p+1)/b) (by positivity)
    rw [mul_div_cancel₀ _ e.ne'] at bad
    linarith only [bad]
  let x := b/(2*j)
  have scale : 2*j*x = b := mul_div_cancel₀ b (by positivity : 2*j ≠ 0)
  have pay := test x (by unfold x; positivity)
  rw [← scale] at pay ⊢
  linarith only [mul_le_mul_of_nonneg_left pay hj]

variable {n : ℕ} {T s t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem twice_visc_cont (cut : LogCut (2^n) T Z z g) :
    ContinuousOn (residenceViscosity (2^n) z) (Icc 0 T) :=
  continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((cut.path.vel.cont k).norm.pow 2)

theorem twice_product (cut : LogCut (2^n) T Z z g) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    (logBudget z t - logBudget z s)^2 ≤
      2000000 * (viscLoss (2^n) z t - viscLoss (2^n) z s) *
      (∫ r in s..t, residenceViscosity (2^n) z r) := by
  let N := (2:ℝ)^n
  have c : ContinuousOn (fun r => logSize z r ^ 2) (Icc 0 T) := cut.path.vel.total.pow 2
  have sub := Icc_subset_Icc hs ht
  have a := (c.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have v := ((visc_rate_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have b := ((twice_visc_cont cut).mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have nn := sub_nonneg.mpr (visc_loss_mono cut hs st ht)
  let j := 500000 * (viscLoss N z t - viscLoss N z s)
  have scale : 2000000 * (viscLoss N z t - viscLoss N z s) = 4 * j := by unfold j; ring
  unfold logBudget
  rw [scale,intervalIntegral.integral_interval_sub_left
    ((c.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans st))
    ((c.mono (Icc_subset_Icc le_rfl (st.trans ht))).intervalIntegrable_of_Icc hs)]
  apply twice_quadratic (intervalIntegral.integral_nonneg st (fun _ _ => sq_nonneg _))
    (mul_nonneg (by norm_num) nn)
  intro x hx
  have est := intervalIntegral.integral_mono_on st (a.mul_const x)
    (b.add (v.const_mul (500000 * x^2))) fun _ hr => rise_absorb cut (sub hr) hx
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add b (v.const_mul _),
    intervalIntegral.integral_const_mul,← visc_loss_eq cut hs st ht] at est
  linarith only [est]

end PeriodicFlow
