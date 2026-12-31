import PeriodicFlow.CoefficientData
import PeriodicFlow.Decay
import PeriodicFlow.Inversion
import PeriodicFlow.NoBlowup

namespace PeriodicFlow
open Set

/-- A competitor’s velocity extends smoothly through any finite horizon.
Uniqueness is applied separately on each shorter interval. -/
theorem NoBlowup.extend {start : Wind} (h : NoBlowup start) (T : ℝ)
    (v : ℝ → Wind) (p : ℝ → Scalar) (trace : v 0 = start)
    (solves : ∀ S : ℝ, 0 ≤ S → S < T → ClassicalFlow S v p) :
    ∃ V P, Eternal start V P ∧ EqOn V v (Ico 0 T) := by
  obtain ⟨V, P, hv⟩ := h
  refine ⟨V, P, hv, ?_⟩
  intro t ht
  exact hv.unique t v p (solves t ht.1 ht.2) trace (right_mem_Icc.mpr ht.1)

end PeriodicFlow
