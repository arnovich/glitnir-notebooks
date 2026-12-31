import PeriodicFlow.ShellCriterion

namespace PeriodicFlow
open scoped InnerProductSpace

def FullSpan (Z : Spectrum) : Prop :=
  ∀ v : RefSpace, (∀ k, Z k ≠ 0 → ⟪refVector k,v⟫_ℂ = 0) → v = 0

end PeriodicFlow
