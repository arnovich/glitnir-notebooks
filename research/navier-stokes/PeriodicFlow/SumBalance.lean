import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Sum the integrated inequalities over a countable lattice. The total dissipation
and forcing are continuous in time. Their individual terms need no uniform bounds. -/

namespace PeriodicFlow
open Set MeasureTheory

variable {G : Type*} [Countable G]

/-- Each nonnegative series dominates its own terms in the interval integral. -/
private theorem integrate_modes (f : ℝ → G → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, Summable (f s))
    (hf0 : ∀ s ∈ Icc (0 : ℝ) t, ∀ k, 0 ≤ f s k)
    (cf : ∀ k, ContinuousOn (fun s => f s k) (Icc 0 t))
    (cf' : ContinuousOn (fun s => ∑' k, f s k) (Icc 0 t)) :
    HasSum (fun k => ∫ s in (0 : ℝ)..t, f s k) (∫ s in (0 : ℝ)..t, ∑' k, f s k) := by
  have sub : uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) t := by
    rw [uIoc_of_le ht]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun k s => f s k) (f := fun s => ∑' k, f s k) (fun k s => f s k)
    (fun k => ((cf k).mono sub).aestronglyMeasurable measurableSet_uIoc)
    (fun k => ae_of_all _ fun s hs => ?_)
    (ae_of_all _ fun s hs => hf s (sub hs))
    (cf'.intervalIntegrable_of_Icc ht)
    (ae_of_all _ fun s hs => (hf s (sub hs)).hasSum)
  exact (Real.norm_of_nonneg (hf0 s (sub hs) k)).le

/-- A modewise balance on any closed prefix controls the full sum on that prefix. -/
theorem sum_balance (q y h : ℝ → G → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hq : ∀ s ∈ Icc (0 : ℝ) t, Summable (q s))
    (hy : ∀ s ∈ Icc (0 : ℝ) t, Summable (y s))
    (hh : ∀ s ∈ Icc (0 : ℝ) t, Summable (h s))
    (hy0 : ∀ s ∈ Icc (0 : ℝ) t, ∀ k, 0 ≤ y s k)
    (hh0 : ∀ s ∈ Icc (0 : ℝ) t, ∀ k, 0 ≤ h s k)
    (cy : ∀ k, ContinuousOn (fun s => y s k) (Icc 0 t))
    (ch : ∀ k, ContinuousOn (fun s => h s k) (Icc 0 t))
    (cy' : ContinuousOn (fun s => ∑' k, y s k) (Icc 0 t))
    (ch' : ContinuousOn (fun s => ∑' k, h s k) (Icc 0 t))
    (step : ∀ k, q t k + (∫ s in (0 : ℝ)..t, y s k) ≤ q 0 k + (∫ s in (0 : ℝ)..t, h s k)) :
    (∑' k, q t k) + (∫ s in (0 : ℝ)..t, ∑' k, y s k) ≤
      (∑' k, q 0 k) + (∫ s in (0 : ℝ)..t, ∑' k, h s k) := by
  have left := (hq t (right_mem_Icc.mpr ht)).hasSum.add (integrate_modes y t ht hy hy0 cy cy')
  have right := (hq 0 (left_mem_Icc.mpr ht)).hasSum.add (integrate_modes h t ht hh hh0 ch ch')
  exact hasSum_le step left right

end PeriodicFlow
