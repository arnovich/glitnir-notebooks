import PeriodicFlow.RiccatiOrder
import PeriodicFlow.VerticalLimit

/-! The shear and transported modes have disjoint support. Each sine
or conjugate pair contributes half the volume times its squared amplitude. -/
noncomputable section
namespace PeriodicFlow
open Real Set Filter

def shearSobolev (a : ℝ) (n j : ℕ) (t : ℝ) :=
  √(4*π^3) * √((a * exp (-t))^2 + verticalNorm a n j t ^ 2)

def exactGrowth (a : ℝ) (n : ℕ) (t : ℝ) :=
  0.438 * shearSobolev a n 3 t + 0.323 * shearSobolev a n 4 t

def exactD (a : ℝ) (n : ℕ) (q : ℝ) :=
  exactGrowth a n (-log (1-q)) / (1-q)

private def extra (a : ℝ) (n : ℕ) (t : ℝ) :=
  exactGrowth a n t - sobolevConstant*a*exp (-t)

def exactPrimitive (a : ℝ) (n : ℕ) (b q : ℝ) :=
  sobolevConstant*a*(1-q) + b - ∫ t in (0:ℝ)..(-log (1-q)), extra a n t

theorem sobolev_scale_gt : exp 1 < sobolevConstant / log sobolevConstant := by
  have hp := sobolevConstant_gt
  have hc : 0 < sobolevConstant := by linarith
  have h : 1 < sobolevConstant / exp 1 :=
    (one_lt_div (exp_pos _)).mpr (by linarith [exp_one_lt_three])
  have b := log_lt_sub_one_of_pos (zero_lt_one.trans h) h.ne'
  rw [log_div hc.ne' (exp_pos _).ne',log_exp] at b
  rw [lt_div_iff₀ (log_pos (by linarith : 1 < sobolevConstant)),mul_comm]
  exact (lt_div_iff₀ (exp_pos _)).mp (by linarith)

private theorem extra_cont (a : ℝ) (n : ℕ) : Continuous (extra a n) := by
  have h (j : ℕ) := verticalNorm_cont a n j
  unfold extra exactGrowth shearSobolev
  have := h 3
  have := h 4
  fun_prop

private theorem extra_bounds {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    0 ≤ extra a n t ∧ extra a n t ≤ sobolevConstant * verticalNorm a n 4 t := by
  let s := a*exp (-t)
  have hs : 0 ≤ s := (mul_pos ha (exp_pos _)).le
  have norm (j : ℕ) : 0 ≤ verticalNorm a n j t := sqrt_nonneg _
  have low (j : ℕ) : √(4*π^3)*s ≤ shearSobolev a n j t := by
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    exact (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  have high (j : ℕ) (hj : verticalNorm a n j t ≤ verticalNorm a n 4 t) :
      shearSobolev a n j t ≤ √(4*π^3)*(s + verticalNorm a n 4 t) := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add_right hj s)) (sqrt_nonneg _)
    apply Real.sqrt_le_iff.mpr
    exact ⟨add_nonneg hs (norm j), by unfold s; nlinarith only [mul_nonneg hs (norm j)]⟩
  have h3 := high 3 (verticalNorm_three_le_four a n t)
  have h4 := high 4 le_rfl
  unfold extra exactGrowth sobolevConstant
  have l3 := low 3
  have l4 := low 4
  unfold s at *
  constructor <;> linarith only [h3,h4,l3,l4]

theorem exactD_lower {a : ℝ} (ha : 0 < a) (n : ℕ) (q : ℝ) (hq : q ∈ Ico (0:ℝ) 1) :
    sobolevConstant*a ≤ exactD a n q := by
  have pos := sub_pos.mpr hq.2
  have h := (extra_bounds ha n (-log (1-q))).1
  rw [extra,neg_neg,exp_log pos] at h
  exact (le_div_iff₀ pos).mpr (sub_nonneg.mp h)

theorem exactPrimitive_deriv (a : ℝ) (n : ℕ) (b q : ℝ) (hq : q ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (exactPrimitive a n b) (-exactD a n q) (Ico 0 1) q := by
  have pos := sub_pos.mpr hq.2
  have dz := ((hasDerivAt_id' q).const_sub (1:ℝ))
  have dt : HasDerivAt (fun q => -log (1-q)) (1 / (1-q)) q :=
    ((dz.log pos.ne').neg).congr_deriv (by ring)
  have cont := extra_cont a n
  have hi := intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 (-log (1-q)))
    cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
  refine ((((dz.const_mul (sobolevConstant*a)).add_const b).sub
    (hi.comp q dt)).hasDerivWithinAt).congr_deriv ?_
  simp only [extra,exactD,neg_neg,exp_log pos]
  field_simp
  ring

theorem exactPrimitive_bounds {c ε : ℝ} (hc : exp 1 < c) (he : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, let n := ⌈c*a⌉₊
    ∀ q ∈ Ico (0:ℝ) 1, exactPrimitive a n (ε*a) q ∈ Icc 0 (sobolevConstant*a*(1-q)+ε*a) := by
  have hp : 0 < sobolevConstant := by linarith [sobolevConstant_gt]
  filter_upwards [vertical_fourth_small hc (div_pos he hp),eventually_gt_atTop 0] with a hv ha
  intro n q hq
  let t := -log (1-q)
  have ht : 0 ≤ t := neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hq.2.le) (sub_le_self _ hq.1))
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht ((extra_cont a n).intervalIntegrable 0 t)
    (((continuous_const (y := sobolevConstant)).mul (verticalNorm_cont a n 4)).intervalIntegrable 0 t)
    (fun s _ => (extra_bounds ha n s).2)
  simp only [Pi.mul_apply,intervalIntegral.integral_const_mul] at h
  have upper := h.trans (mul_le_mul_of_nonneg_left (hv t ht) hp.le)
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne'] at upper
  have lower : 0 ≤ ∫ r in (0:ℝ)..t, extra a n r :=
    intervalIntegral.integral_nonneg ht (fun r _ => (extra_bounds ha n r).1)
  exact ⟨sub_nonneg.mpr (upper.trans (le_add_of_nonneg_left
    (mul_nonneg (mul_pos hp ha).le (sub_nonneg.mpr hq.2.le)))), sub_le_self _ lower⟩

end PeriodicFlow
