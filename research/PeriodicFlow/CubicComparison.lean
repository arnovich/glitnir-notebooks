import PeriodicFlow.OrderCubic
import PeriodicFlow.TableSine
import PeriodicFlow.OrderEndpoint

/-! No coefficient choice for the cubic ansatz can pass its scalar
budget at the selected center, even with arbitrarily many time cuts. -/
namespace PeriodicFlow

def AllCubic (A B : Spectrum) (m n : ℝ) : Prop :=
  ∀ {S : Finset RefGrid} {P : Spectrum} {p l d e : ℝ}, (∀ k ∉ S, P k = 0) →
    0 ≤ p → 0 ≤ e →
    mass (drivenCross A B - (2:ℝ) • P) ≤ l →
    mass (supportLap P - (3:ℝ) • P) ≤ d →
      CubicMiss m n p l d e ∧
        ∀ t r, CubicPartition m n p l d e t r → 2 ≤ r + mass (cubicPath A B P t)

end PeriodicFlow
