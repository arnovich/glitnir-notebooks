import PeriodicFlow.TriadAggregate
open PeriodicFlow Set

variable {H K δ : ℝ} {v : Spectrum} {k q : RefGrid}

example : 0 ≤ triadFraction k q ∧ triadFraction k q ≤ 1 ∧
    triadFraction k q * (frequency k * frequency q) ≤ frequency (k-q)^2 :=
  triad_fraction_spec k q

example (equal : signedWeight K k = signedWeight K q) : triadCapacity K v k q = 0 :=
  triad_capacity_zero equal

example (pos : 0 ≤ δ) (one : δ ≤ 1) :
    δ/32 * triadComparableMass H K δ v ≤ triadPenalty H K v :=
  triad_penalty_lower H K v pos one

example {N T : ℝ} {u f : ℝ → Spectrum} {Z : Spectrum} (cut : LogCut N T Z u f) :
    ContinuousOn (triadAggregate H u) (Icc 0 T) :=
  triad_aggregate_cont cut H

#print axioms triad_fraction_spec
#print axioms triad_capacity_zero
#print axioms triad_penalty_lower
#print axioms triad_aggregate_cont
