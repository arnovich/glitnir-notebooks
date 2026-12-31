import LipidTiming.Necessary

/-! # Comparing rates and inflow densities

On every subinterval the integrated rate is the change in log clock
weight. Comparing rates in opposite directions before and after a time
point therefore bounds the ratio of clock weights at that point.
Multiplication by the rate gives the density comparison.
-/

namespace LipidTiming
noncomputable section

open Set MeasureTheory intervalIntegral

variable {r C : ℝ} {p q : Clock r}

/-- The integrated rate on any part of the gap. -/
theorem Clock.log_change (p : Clock r) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (∫ u in s..t, p.rate u) = Real.log (p.w t) - Real.log (p.w s) := by
  have sub : Icc s t ⊆ unit := Icc_subset_Icc hs ht
  apply integral_eq_sub_of_hasDerivAt_of_le hst
    ((p.continuous.mono sub).log (fun u hu => (p.pos u (sub hu)).ne')) _
    ((p.continuous_rate.mono sub).intervalIntegrable_of_Icc hst)
  exact fun u hu => (p.derivative u (Ioo_subset_Ioo hs ht hu)).log
    (p.pos u (sub (Ioo_subset_Icc_self hu))).ne'

private theorem compare_change (bound : ∀ t ∈ unit, p.rate t ≤ C * q.rate t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Real.log (p.w t) - Real.log (p.w s) ≤ C * (Real.log (q.w t) - Real.log (q.w s)) := by
  have sub : Icc s t ⊆ unit := Icc_subset_Icc hs ht
  rw [← p.log_change hs hst ht, ← q.log_change hs hst ht, ← intervalIntegral.integral_const_mul]
  exact integral_mono_on hst
    ((p.continuous_rate.mono sub).intervalIntegrable_of_Icc hst)
    (((q.continuous_rate.mono sub).intervalIntegrable_of_Icc hst).const_mul C)
    (fun u hu => bound u (sub hu))

private theorem compare_density (hc : 1 ≤ C)
    (front : ∀ t ∈ unit, p.rate t ≤ C * q.rate t)
    (back : ∀ t ∈ unit, q.rate t ≤ C * p.rate t) (t : ℝ) (ht : t ∈ unit) :
    p.f t ≤ C * Real.exp ((C - 1) / (C + 1) * (-Real.log r)) * q.f t := by
  have a := compare_change front le_rfl ht.1 ht.2
  have b := compare_change back ht.1 ht.2 le_rfl
  rw [p.start, q.start] at a
  rw [p.stop, q.stop, Real.log_one] at b
  have diff : Real.log (p.w t) - Real.log (q.w t) ≤ (C - 1) / (C + 1) * (-Real.log r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < C + 1 by linarith)]
    linarith only [a, b]
  have weights : p.w t ≤ Real.exp ((C - 1) / (C + 1) * (-Real.log r)) * q.w t := by
    rw [← Real.exp_log (p.pos t ht), ← Real.exp_log (q.pos t ht), ← Real.exp_add, Real.exp_le_exp]
    exact sub_le_iff_le_add.mp diff
  have f (c : Clock r) : c.f t = c.rate t * c.w t :=
    (div_mul_cancel₀ _ (c.pos t ht).ne').symm
  rw [f p, f q, mul_mul_mul_comm C]
  exact mul_le_mul (front t ht) weights (p.pos t ht).le
    (mul_nonneg (zero_le_one.trans hc) (q.nonnegative ht))

variable {ι : Type*} [Fintype ι] {x y : Row ι}

/-- A pointwise bound on the rates gives a density bound that uses
the common retention. No strict positivity of either rate is required. -/
theorem Gap.skew_of_rates (g : Gap r x y) (hc : 1 ≤ C)
    (bound : ∀ t ∈ unit, g.pe.rate t ≤ C * g.pg.rate t ∧ g.pg.rate t ≤ C * g.pe.rate t) :
    g.Skew (C * Real.exp ((C - 1) / (C + 1) * (-Real.log r))) := by
  have a := fun t (ht : t ∈ unit) => (bound t ht).1
  have b := fun t (ht : t ∈ unit) => (bound t ht).2
  exact fun t ht => ⟨compare_density hc a b t ht, compare_density hc b a t ht⟩

theorem Gap.skew_of_equal_rates (g : Gap r x y)
    (h : ∀ t ∈ unit, g.pe.rate t = g.pg.rate t) : g.Skew 1 := by
  simpa using g.skew_of_rates (C := 1) le_rfl (fun t ht => by simp [h t ht])

/-- With retention at least one half, a rate factor of 1.20 suffices
for a density factor of 1.30. The power comparison uses exact rationals. -/
theorem Gap.skew_of_rates_half (g : Gap r x y) (hr : 1 / 2 ≤ r)
    (bound : ∀ t ∈ unit, g.pe.rate t ≤ 1.2 * g.pg.rate t ∧ g.pg.rate t ≤ 1.2 * g.pe.rate t) :
    g.Skew 1.30 := by
  have h := g.skew_of_rates (C := 1.2) (by norm_num) bound
  have low := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hr
  rw [one_div, Real.log_inv] at low
  have high := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ (13 / 12) ^ 11)
  rw [Real.log_pow] at high
  have factor : 1.2 * Real.exp ((1.2 - 1) / (1.2 + 1) * (-Real.log r)) ≤ 1.30 := by
    have e : Real.exp ((1.2 - 1) / (1.2 + 1) * (-Real.log r)) ≤ 13 / 12 := by
      apply (Real.le_log_iff_exp_le (by norm_num)).mp
      linarith only [low, high]
    linarith only [e]
  intro t ht
  exact ⟨(h t ht).1.trans (mul_le_mul_of_nonneg_right factor (g.pg.rising t ht)),
    (h t ht).2.trans (mul_le_mul_of_nonneg_right factor (g.pe.rising t ht))⟩

end
end LipidTiming
