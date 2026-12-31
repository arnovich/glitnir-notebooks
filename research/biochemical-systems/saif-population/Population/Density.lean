import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Population.Calibration
import Population.Timing

/-! # A calibrated mean with deterministic error for general populations

The measured signed score Z is formed per individual. The centered ramp
takes values between zero and one and equals the classification outside
a narrow interval of change times. Mass in that interval bounds the
population error. No positive gap around the threshold is assumed.
-/

namespace Population
open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

def centered (h : ℝ) (Z : Probe) (a : ℝ) := ramp (2*h) (Z a+h)

def fraction (μ : Measure ℝ) (T : ℝ) := μ.real {a | tracking T a = 1}

/-- Domination by H times length. -/
def Capped (μ : Measure ℝ) (H : ℝ) := μ ≤ ENNReal.ofReal H • volume

theorem Capped.near {μ : Measure ℝ} {H d : ℝ} (cap : Capped μ H)
    (hn : 0 ≤ H) (dn : 0 ≤ d) (c : ℝ) : μ.real (Ioo (c-d) (c+d)) ≤ 2*H*d := by
  let I := Ioo (c-d) (c+d)
  have bound : μ.real I ≤ (ENNReal.ofReal H • (volume : Measure ℝ)).real I :=
    ENNReal.toReal_mono (by
      change ENNReal.ofReal H * volume I ≠ ∞
      unfold I
      rw [Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (cap I)
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hn] at bound
  unfold I at bound
  rw [Real.volume_real_Ioo_of_le (by linarith only [dn] : c-d ≤ c+d)] at bound
  linarith only [bound]

namespace Crossing
variable {l c T k h H d e : ℝ} {μ : Measure ℝ} {Z : Probe} (w : Crossing l c T)
include w

theorem classified {a : ℝ} (ha : a ∈ Icc l T) :
    tracking T a = 1 ↔ c ≤ a := by
  rw [w.score_label (k := 0) le_rfl ha]
  rcases le_or_gt c a with later | early
  · have sign := (w.score_order (k := 0) le_rfl).monotoneOn w.cut ha later
    rw [score_zero] at sign
    simp [sign,later]
  have sign := (w.score_order (k := 0) le_rfl) ha w.cut early
  rw [score_zero] at sign
  simp [sign.not_ge,early.not_ge]

theorem fraction_eq (off : ∀ᵐ a ∂μ, a ∈ Icc l T) : fraction μ T = μ.real (Ici c) := by
  apply measureReal_congr
  filter_upwards [off] with a ha
  exact w.classified ha

private theorem local_correct (kn : 0 ≤ k) (hp : 0 < h) (size : e+h ≤ (k+9/5000)*d)
    {a : ℝ} (ha : a ∈ Icc l T) (noise : |Z a-score k c T a| ≤ e)
    (far : a ∉ Ioo (c-d) (c+d)) :
    centered h Z a = (Ici c).indicator (1 : ℝ → ℝ) a := by
  have dist : d ≤ |a-c| := le_of_not_gt fun lt => far
    ⟨by linarith only [(abs_lt.mp lt).1], by linarith only [(abs_lt.mp lt).2]⟩
  have large := size.trans ((mul_le_mul_of_nonneg_left dist
    (by linarith only [kn] : 0 ≤ k+9/5000)).trans (w.score_timing kn ha).1)
  have pos : 0 < 2*h := by linarith only [hp]
  rcases le_or_gt c a with later | early
  · have sign := (w.score_order kn).monotoneOn w.cut ha later
    rw [score_zero] at sign
    rw [abs_of_nonneg sign] at large
    rw [indicator_of_mem (mem_Ici.mpr later)]
    exact ramp_high pos (by linarith only [large,(abs_le.mp noise).1])
  have sign := (w.score_order kn) ha w.cut early
  rw [score_zero] at sign
  rw [abs_of_neg sign] at large
  rw [indicator_of_notMem (show a ∉ Ici c from early.not_ge)]
  exact ramp_low pos (by linarith only [large,(abs_le.mp noise).2])

/-- One observed average estimates the fraction within the mass
of a specified open interval. Any law supported in the window is allowed. -/
theorem local_error [IsProbabilityMeasure μ] (kn : 0 ≤ k) (hp : 0 < h)
    (off : ∀ᵐ a ∂μ, a ∈ Icc l T) (meas : Measurable Z)
    (noise : ∀ᵐ a ∂μ, |Z a-score k c T a| ≤ e) (size : e+h ≤ (k+9/5000)*d) :
    |(∫ a, centered h Z a ∂μ) - fraction μ T| ≤ μ.real (Ioo (c-d) (c+d)) := by
  let I := Ioo (c-d) (c+d)
  let Y := (Ici c).indicator (1 : ℝ → ℝ)
  let R := I.indicator (1 : ℝ → ℝ)
  have cont : Measurable (centered h Z) :=
    (ramp_continuous (2*h)).measurable.comp (meas.add measurable_const)
  have one : Integrable (1 : ℝ → ℝ) μ := integrable_const 1
  have valid : Integrable (centered h Z) μ := one.mono' cont.aestronglyMeasurable
    (Eventually.of_forall fun a => by
      have box := ramp_range (2*h) (Z a+h)
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ centered h Z a from box.1)]
      exact box.2)
  have iy : Integrable Y μ := one.indicator measurableSet_Ici
  have ir : Integrable R μ := one.indicator measurableSet_Ioo
  have bound : ∀ᵐ a ∂μ, |centered h Z a-Y a| ≤ R a := by
    filter_upwards [off,noise] with a ha hn
    by_cases inside : a ∈ I
    · have range : centered h Z a ∈ Icc (0:ℝ) 1 := ramp_range _ _
      unfold R Y
      rw [indicator_of_mem inside]
      by_cases good : a ∈ Ici c
      · rw [indicator_of_mem good]
        simp only [Pi.one_apply]
        exact abs_le.mpr ⟨by linarith only [range.1],by linarith only [range.2]⟩
      rw [indicator_of_notMem good,sub_zero,abs_of_nonneg range.1]
      exact range.2
    rw [w.local_correct kn hp size ha hn inside]
    unfold R Y
    rw [indicator_of_notMem inside,sub_self,abs_zero]
  have cmp := integral_mono_ae (valid.sub iy).abs ir bound
  have result := (abs_integral_le_integral_abs (f := fun a => centered h Z a-Y a)).trans cmp
  rw [integral_sub valid iy] at result
  unfold R Y at result
  rw [integral_indicator_one measurableSet_Ici,integral_indicator_one measurableSet_Ioo] at result
  rwa [w.fraction_eq off]

theorem density_bound [IsProbabilityMeasure μ] (kn : 0 ≤ k) (hp : 0 < h)
    (off : ∀ᵐ a ∂μ, a ∈ Icc l T) (meas : Measurable Z)
    (noise : ∀ᵐ a ∂μ, |Z a-score k c T a| ≤ e) (size : e+h ≤ (k+9/5000)*d)
    (cap : Capped μ H) (hn : 0 ≤ H) (dn : 0 ≤ d) :
    |(∫ a, centered h Z a ∂μ) - fraction μ T| ≤ 2*H*d :=
  (w.local_error kn hp off meas noise size).trans (cap.near hn dn c)

/-- At response ratio 1.5, maximum timing density 40 and combined
individual score errors at most 0.0002, the absolute fraction
error of one continuous transformed average is at most 0.04. -/
theorem noisy_example [IsProbabilityMeasure μ] (off : ∀ᵐ a ∂μ, a ∈ Icc l T)
    (meas : Measurable Z) (noise : ∀ᵐ a ∂μ, |Z a-score (1/2) c T a| ≤ 1/5000)
    (cap : Capped μ 40) :
    |(∫ a, centered (1/20000) Z a ∂μ) - fraction μ T| ≤ 1/25 := by
  have bound := w.density_bound (k := 1/2) (h := 1/20000) (d := 1/2000)
    (by norm_num) (by norm_num) off meas noise (by norm_num) cap (by norm_num) (by norm_num)
  linarith only [bound]

end Crossing
end
end Population
