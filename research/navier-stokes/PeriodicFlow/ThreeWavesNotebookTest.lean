import PeriodicFlow.ThreeWavesNotebook

open PeriodicFlow.Notebooks PeriodicFlow

example (n : ℕ) (hn : 0 < n) :
    let Z := multiCenter (3*n)
    let k := axisKey 0 1 + axisKey 1 32
    mass (inverseWeight Z) = 2 * Real.sqrt (3*(n:ℝ)) ∧
    Z k = 0 ∧ flux refDirection Z k ≠ 0 ∧
    ∀ w, SpatialPerturbation (3/16) w → NoBlowup (field Z + w) :=
  waves_global hn

example (R : ℝ) :
    ∃ n : ℕ, R < mass (inverseWeight (multiCenter (3*n))) ∧
      ∀ w, SpatialPerturbation (3/16) w → NoBlowup (field (multiCenter (3*n)) + w) :=
  waves_unbounded R

#print axioms waves_global
#print axioms waves_unbounded
