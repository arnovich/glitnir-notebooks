import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SAIF.Model

/-! # Two integral budgets from the state equations

Let d be the second controller pool minus the first. The derivative of
H = x + y + c + d cancels both the binding and the shared controller loss.
For synthesis use W = d − 0.03 (y + c). Its derivative contains the output
with coefficient 1.06, and H with coefficient −0.03.

Both estimates use the same upper bound on H, without tracking assumptions.
-/

namespace SAIF
open Set MeasureTheory
noncomputable section

private def total (p : State) : ℝ := p 0 + (p 1 + p 4) + (p 3 - p 2)

private def adjusted (p : State) : ℝ := p 3 - p 2 - 3 / 100 * (p 1 + p 4)

/-- Integrate a rate inequality on the two closed phases. The shared state
at the switch makes the two intermediate values cancel. -/
private theorem integrate_budget {τ : ℝ} {X : ℝ → State}
    (hτ : τ ∈ Icc (0 : ℝ) 100) (run : Run τ X)
    (P : State → ℝ) (cost : ℝ → ℝ) (k : ℝ)
    (cont : ContinuousOn cost (Icc 0 100))
    (deriv : ∀ L a b, solves L a b X → ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => P (X s)) (P (field L (X t))) (Icc a b) t)
    (lower : ∀ L t, t ∈ Icc (0 : ℝ) 100 → cost t - k ≤ P (field L (X t))) :
    (∫ t in (0 : ℝ)..100, cost t) ≤ P (X 100) - P (X 0) + 100 * k := by
  have phase (L a b : ℝ) (sol : solves L a b X) (hab : a ≤ b)
      (inc : Icc a b ⊆ Icc (0 : ℝ) 100) :
      (∫ t in a..b, cost t - k) ≤ P (X b) - P (X a) := by
    have hd := deriv L a b sol
    apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g := fun s => P (X s)) (g' := fun t => P (field L (X t))) hab
      (fun t ht => (hd t ht).continuousWithinAt)
    · exact fun t ht => ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
    · exact ((cont.mono inc).sub continuousOn_const).integrableOn_Icc
    · exact fun t ht => lower L t (inc (Ioo_subset_Icc_self ht))
  have left := Icc_subset_Icc (le_refl (0 : ℝ)) hτ.2
  have right := Icc_subset_Icc hτ.1 (le_refl (100 : ℝ))
  have both := add_le_add (phase 0 0 τ run.left hτ.1 left) (phase 2 τ 100 run.right hτ.2 right)
  have diff : ContinuousOn (fun t => cost t - k) (Icc (0 : ℝ) 100) :=
    cont.sub continuousOn_const
  rw [intervalIntegral.integral_add_adjacent_intervals
      ((diff.mono left).intervalIntegrable_of_Icc hτ.1)
      ((diff.mono right).intervalIntegrable_of_Icc hτ.2),
    intervalIntegral.integral_sub (cont.intervalIntegrable_of_Icc (by norm_num))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at both
  linarith

/-- The two budgets follow from positivity, an occupancy bound and a bound
on the sum of plant material and the signed controller difference. -/
theorem budgets {τ : ℝ} {X : ℝ → State} (hτ : τ ∈ Icc (0 : ℝ) 100) (run : Run τ X)
    (hn : ∀ t ∈ Icc (0 : ℝ) 100, ∀ i, 0 ≤ X t i)
    (hc : ∀ t ∈ Icc (0 : ℝ) 100, X t 4 ≤ 3 / 2)
    (hh : ∀ t ∈ Icc (0 : ℝ) 100, X t 0 + (X t 1 + X t 4) + (X t 3 - X t 2) ≤ 39 / 5) :
    (∫ t in (0 : ℝ)..100, control (X t)) ≤ 1306 / 5 ∧
    (∫ t in (0 : ℝ)..100, (2 + X t 1)) ≤ 420 := by
  have finish : (100 : ℝ) ∈ Icc (0 : ℝ) 100 := by norm_num
  have cont : ContinuousOn X (Icc 0 100) := by
    rw [← Icc_union_Icc_eq_Icc hτ.1 hτ.2]
    exact run.left.continuous.union_of_isClosed run.right.continuous isClosed_Icc isClosed_Icc
  have coord := continuousOn_pi.mp cont
  constructor
  · have supply : ContinuousOn (fun t => control (X t)) (Icc 0 100) :=
      continuousOn_const.div (continuousOn_const.add (coord 3))
        (fun t ht => (add_pos_of_pos_of_nonneg kappa_pos (hn t ht 3)).ne')
    have h := integrate_budget hτ run total (fun t => control (X t)) (1267 / 500) supply
      (by
        intro L a b sol t ht
        have d := hasDerivWithinAt_pi.mp (sol t ht)
        exact ((d 0).add ((d 1).add (d 4))).add ((d 3).sub (d 2)))
      (by
        intro L t ht
        simp [total, field]
        linarith [hh t ht, hc t ht, hn t ht 0, hn t ht 1, hn t ht 4])
    rw [run.start] at h
    simp only [total, Pi.zero_apply] at h
    linarith [hh 100 finish]
  · have synth : ContinuousOn (fun t => 53 / 50 * (2 + X t 1)) (Icc 0 100) :=
      (continuousOn_const.add (coord 1)).const_mul _
    have h := integrate_budget hτ run adjusted (fun t => 53 / 50 * (2 + X t 1))
      (2177 / 500) synth
      (by
        intro L a b sol t ht
        have d := hasDerivWithinAt_pi.mp (sol t ht)
        exact ((d 3).sub (d 2)).sub (((d 1).add (d 4)).const_mul (3 / 100)))
      (by
        intro L t ht
        simp [adjusted, field]
        linarith [hh t ht, hn t ht 4])
    rw [run.start, intervalIntegral.integral_const_mul] at h
    simp only [adjusted, Pi.zero_apply] at h
    linarith [hh 100 finish, hn 100 finish 0, hn 100 finish 1, hn 100 finish 4]

end
end SAIF
