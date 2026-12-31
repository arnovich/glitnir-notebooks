import PeriodicFlow.Classical

/-! Spatially specified perturbations and their spatial-average Fourier coefficients. -/
noncomputable section
namespace PeriodicFlow
open scoped ContDiff

def coefficient (w : Wind) (k : RefGrid) : RefSpace :=
  ((2 * Real.pi) ^ 3 : ℝ)⁻¹ • ∫ x in cell 0, refCharacter (-k) x • w x

structure SmoothWind (w : Wind) : Prop where
  smooth : ContDiff ℝ ∞ w
  periodic : periodicField w

structure SpatialPerturbation (budget : ℝ) (w : Wind) : Prop extends SmoothWind w where
  real : ∀ x j, (w x j).im = 0
  div : ∀ x, divField w x = 0
  mean : (∫ x in cell 0, w x) = 0
  small : mass (inverseWeight (coefficient w)) ≤ budget

end PeriodicFlow
