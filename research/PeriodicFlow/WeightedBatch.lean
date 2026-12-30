import PeriodicFlow.WeightedProduct

/-! Any collection of ordered windows shares one unit of reserve. -/
namespace PeriodicFlow
open Set MeasureTheory

theorem weighted_batch {n m : ℕ} {T A : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) (ha : 0 ≤ A)
    (a b : ℕ → ℝ) (points : ∀ i ≤ m, a i ∈ Icc (0:ℝ) T)
    (step : ∀ i < m, a i ≤ b i ∧ b i ≤ a (i+1)) :
    (∑ i ∈ Finset.range m, (logBudget z (b i) - logBudget z (a i))^2 /
       weightedWork (2^n) z A (a i) (b i)) ≤ twiceConstant Z A := by
  let C := twiceConstant Z A
  let R := weightedReserve (2^n) z
  have hc : 0 ≤ C := by unfold C twiceConstant; positivity
  have start := points 0 (Nat.zero_le m)
  have init : R (a 0) ≤ 1 := by
    simpa [R,weightedReserve,weightedMass] using
      weighted_reserve_anti cut le_rfl start.1 start.2
  have total : (∑ i ∈ Finset.range m, (C * R (a i) - C * R (a (i+1)))) ≤ C := by
    have ident := Finset.sum_range_sub (fun i => C * R (a i)) m
    rw [Finset.sum_sub_distrib] at ident ⊢
    linarith only [ident,mul_le_mul_of_nonneg_left init hc,
      mul_nonneg hc (show 0 ≤ R (a m) from (Real.exp_pos _).le)]
  refine le_trans ?_ total
  refine Finset.sum_le_sum fun i mem => ?_
  have hi := Finset.mem_range.mp mem
  obtain ⟨st, gap⟩ := step i hi
  have hs := (points i hi.le).1
  have next := (points (i+1) hi).2
  have ht := gap.trans next
  have gain : R (a (i+1)) ≤ R (b i) := weighted_reserve_anti cut (hs.trans st) gap next
  refine le_trans ?_ (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left gain hc))
  rw [← mul_sub]
  rcases (weighted_work_nonneg ((2:ℝ)^n) A z st).eq_or_lt with h | h
  · rw [← h,div_zero]
    exact mul_nonneg hc (sub_nonneg.mpr (weighted_reserve_anti cut hs st ht))
  rw [div_le_iff₀ h,mul_right_comm]
  exact weighted_product cut data ha hs st ht

end PeriodicFlow
