import PeriodicFlow.Regular
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Spectral evolution in the variable Z(k) = û(k)/|k|, with zero mean.
Regularity on one interval is distinct from existence on later intervals. -/

noncomputable section
namespace PeriodicFlow

open Set
variable {G E : Type*} [AddCommGroup G] [DecidableEq G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every equation uses the full convolution. The last two regularity assumptions
permit summing the unweighted velocity balance on a smooth interval. -/
structure Evolution (n : G → E) (r : G → ℝ) (T : ℝ) (u : ℝ → G → E) : Prop where
  reg : Regular T u
  vel : Regular T (fun s => velocity r (u s))
  lap : Regular T (fun s k => (r k ^ 2) • u s k)
  eqn : ∀ k, ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt (fun t => u t k)
    (flux n (velocity r (u s)) k - (r k ^ 2) • u s k) s
  velLap : Regular T (fun s k => (r k ^ 2) • velocity r (u s) k)
  velFlux : Regular T (fun s => velocity r (flux n (velocity r (u s))))

end PeriodicFlow
