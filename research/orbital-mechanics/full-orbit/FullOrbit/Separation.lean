import FullOrbit.Test

/-! Initial and terminal zeros excluded by the scalar estimates. -/
namespace FullOrbit
open Set

variable {L : ℝ}

/-- The three conditions are tested on prefixes of the orbit. -/
structure Separated (A : Field L) : Prop where
  first : ∀ (K : Test A), K.k 0 = 0 → K.v 0 = 0 → K.j 0 = 0 →
    ∀ x ∈ Ioc 0 L, K.k x = 0 → K.b = 0
  second : ∀ (K : Test A), K.k 0 = 0 → K.v 0 = 0 →
    ∀ x ∈ Ioc 0 L, K.k x = 0 → K.v x = 0 → K.j 0 = 0
  third : ∀ (K : Test A), K.k 0 = 0 →
    ∀ x ∈ Ioc 0 L, K.k x = 0 → K.v x = 0 → K.j x = 0 → K.v 0 = 0
  fourth : ∀ (K : Test A), K.b = 0 →
    ∀ x ∈ Ioc 0 L, K.k x = 0 → K.v x = 0 → K.j x = 0 → K.k 0 = 0
end FullOrbit
