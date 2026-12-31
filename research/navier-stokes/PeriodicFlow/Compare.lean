import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integral comparison for continuous, time-dependent coefficients. Only
the exponential of the primitive has to be differentiated. -/

namespace PeriodicFlow

open Set MeasureTheory

/-- A uniform budget on the integral of the coefficient suffices for comparison. -/
theorem integral_comparison_budget {a t C : ℝ} {q k : ℝ → ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hq : ContinuousOn q (Icc 0 t))
    (hk : ContinuousOn k (Icc 0 t)) (hk0 : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ k s)
    (hstep : ∀ s ∈ Icc (0 : ℝ) t, q s ≤ a + ∫ r in (0 : ℝ)..s, k r * q r)
    (budget : (∫ r in (0 : ℝ)..t, k r) ≤ C) :
    q t ≤ a * Real.exp C := by
  let f := fun s => Real.exp (∫ r in (0 : ℝ)..s, k r)
  have fcont : ContinuousOn f (Icc 0 t) := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (hk.intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rw [uIcc_of_le ht] at hc
    exact Real.continuous_exp.comp_continuousOn hc
  have fp (s : ℝ) : 0 < f s := Real.exp_pos _
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (hq.div fcont (fun r _ => (fp r).ne'))
  let m := q s / f s
  have heq : q s = m * f s := (div_mul_cancel₀ _ (fp s).ne').symm
  have hmaj (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) : q r ≤ m * f r :=
    (div_le_iff₀ (fp r)).mp (hmax hr)
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) hs.2
  have hd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s) :
      HasDerivAt (fun x => m * f x) (k r * (m * f r)) r := by
    have hrt := (Ioo_subset_Ioo (le_refl (0 : ℝ)) hs.2) hr
    have ider := intervalIntegral.integral_hasDerivAt_right
      ((hk.mono (Icc_subset_Icc le_rfl hrt.2.le)).intervalIntegrable_of_Icc hr.1.le)
      ((hk.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hrt)
      (hk.continuousAt (Icc_mem_nhds hrt.1 hrt.2))
    unfold f
    convert ider.exp.const_mul m using 1
    ring
  have hmf : ContinuousOn (fun r => m * f r) (Icc 0 s) :=
    continuousOn_const.mul (fcont.mono sub)
  have hleft := ((hk.mul hq).mono sub).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hright := ((hk.mono sub).mul hmf).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hint : (∫ r in (0 : ℝ)..s, k r * q r) ≤ m * f s - m * f 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hmf hd hright]
    exact intervalIntegral.integral_mono_on hs.1 hleft hright fun r hr =>
      mul_le_mul_of_nonneg_left (hmaj r (sub hr)) (hk0 r (sub hr))
  have hm : m ≤ a := by
    have h := (hstep s hs).trans (add_le_add_right hint a)
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0, mul_one] at h
    linarith only [heq, h]
  exact (hmaj t (right_mem_Icc.mpr ht)).trans
    ((mul_le_mul_of_nonneg_right hm (fp t).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr budget) ha))

/-- Integral Gronwall comparison, including the zero initial bound used for uniqueness. -/
theorem integral_comparison {a t : ℝ} {q k : ℝ → ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hq : ContinuousOn q (Icc 0 t))
    (hk : ContinuousOn k (Icc 0 t)) (hk0 : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ k s)
    (hstep : ∀ s ∈ Icc (0 : ℝ) t, q s ≤ a + ∫ r in (0 : ℝ)..s, k r * q r) :
    q t ≤ a * Real.exp (∫ r in (0 : ℝ)..t, k r) :=
  integral_comparison_budget ha ht hq hk hk0 hstep le_rfl

end PeriodicFlow
