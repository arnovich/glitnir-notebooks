import PeriodicFlow.LadderGuard

/-! Separation between arbitrary-order estimates and all cubic corrections. -/
namespace PeriodicFlow

theorem ladder_region {a b : ℝ} (big : 15/2 ≤ |a|+|b|) (low : 1/2 ≤ |a|^2*|b|)
    (high : |a|^2*|b| ≤ 1) :
    (∀ x : ℝ, x < Real.exp (-orderCeiling a b) →
      ∀ w : Wind, SpatialPerturbation x w →
        NoBlowup (axisSine 0 1 1 a + axisSine 1 2 1 b + w)) ∧
    AllCubic (ladderCenter a b) (ladderResponse a b) (|a|+|b|) |a*b| := by
  exact ⟨fun _ => order_family a b,ladder_all_cubic big low high⟩

end PeriodicFlow
