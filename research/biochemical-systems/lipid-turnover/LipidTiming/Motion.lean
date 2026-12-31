import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import LipidTiming.Basis

/-! # The survival weight of a time-varying input

Rescale a sample gap to [0,1]. For a rate ρ, write w(t) for the share
of material present at t that contributes to the final composition.
Then w(1)=1 and w'=ρ w. The effective inflow density is w'. The endpoint
weight r is w(0). For r<1, divide the density by 1−r to obtain a
probability density. Comparing two classes at the same r cancels
that denominator.
-/

namespace LipidTiming
noncomputable section

open Set MeasureTheory intervalIntegral

abbrev unit : Set ℝ := Icc 0 1
abbrev middle : Set ℝ := Ioo 0 1

structure Clock (r : ℝ) where
  w : ℝ → ℝ
  f : ℝ → ℝ
  continuous : ContinuousOn w unit
  smooth : ContinuousOn f unit
  start : w 0 = r
  stop : w 1 = 1
  pos : ∀ t ∈ unit, 0 < w t
  rising : ∀ t ∈ unit, 0 ≤ f t
  derivative : ∀ t ∈ middle, HasDerivAt w (f t) t

variable {ι : Type*} {r D : ℝ}

def Clock.rate (p : Clock r) (t : ℝ) : ℝ := p.f t / p.w t

theorem Clock.continuous_rate (p : Clock r) : ContinuousOn p.rate unit :=
  p.smooth.div p.continuous fun t ht => (p.pos t ht).ne'

theorem Clock.nonnegative (p : Clock r) {t : ℝ} (ht : t ∈ unit) : 0 ≤ p.rate t :=
  div_nonneg (p.rising t ht) (p.pos t ht).le

/-- The clock enforces the stated integrated rate. -/
theorem Clock.amount (p : Clock r) : (∫ t in (0 : ℝ)..1, p.rate t) = -Real.log r := by
  have H := integral_eq_sub_of_hasDerivAt_of_le (zero_le_one' ℝ)
    (p.continuous.log (fun t ht => (p.pos t ht).ne'))
    (fun t (ht : t ∈ middle) => (p.derivative t ht).log
      (p.pos t (Ioo_subset_Icc_self ht)).ne')
    (p.continuous_rate.intervalIntegrable_of_Icc zero_le_one)
  simpa only [Clock.rate, p.start, p.stop, Real.log_one, zero_sub] using H

/-- The unnormalized inflow density has mass 1−r. -/
theorem Clock.mass (p : Clock r) : (∫ t in (0 : ℝ)..1, p.f t) = 1 - r := by
  have H := integral_eq_sub_of_hasDerivAt_of_le zero_le_one p.continuous p.derivative
    (p.smooth.intervalIntegrable_of_Icc zero_le_one)
  simpa only [p.start, p.stop] using H

/-- For any continuous nonnegative rate the ordinary exponential
integrating factor gives a clock with exactly that rate. -/
theorem clock_of_rate (ρ : ℝ → ℝ) (hc : ContinuousOn ρ unit) (hp : ∀ t ∈ unit, 0 ≤ ρ t)
    (amount : Real.exp (-(∫ t in (0 : ℝ)..1, ρ t)) = r) :
    ∃ p : Clock r, p.rate = ρ := by
  let w := fun u => Real.exp (∫ t in (1 : ℝ)..u, ρ t)
  have int : IntervalIntegrable ρ volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  have I : uIcc (0 : ℝ) 1 = unit := uIcc_of_le zero_le_one

  have cw : ContinuousOn w unit := by
    have H := continuousOn_primitive_interval' int
      (show (1 : ℝ) ∈ uIcc (0 : ℝ) 1 from right_mem_uIcc)
    rw [I] at H
    exact H.rexp
  have pos (t : ℝ) : 0 < w t := Real.exp_pos _
  have start : w 0 = r := by
    dsimp [w]
    rw [integral_symm, amount]
  have stop : w 1 = 1 := by simp [w]
  have der : ∀ t ∈ middle, HasDerivAt w (w t * ρ t) t := by
    intro t ht
    have A := hc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have B : IntervalIntegrable ρ volume 1 t :=
      (ContinuousOn.intervalIntegrable_of_Icc ht.2.le
        (hc.mono (Icc_subset_Icc ht.1.le le_rfl))).symm
    have C := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
      (hc.mono Ioo_subset_Icc_self) t ht
    exact (integral_hasDerivAt_right B C A).exp
  refine ⟨⟨w, fun t => w t * ρ t, cw, cw.mul hc, start, stop,
    fun t _ => pos t, fun t ht => mul_nonneg (pos t).le (hp t ht), der⟩, ?_⟩
  funext t
  exact mul_div_cancel_left₀ (ρ t) (pos t).ne'

end
end LipidTiming
