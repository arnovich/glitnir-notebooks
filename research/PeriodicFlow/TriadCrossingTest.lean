import PeriodicFlow.TriadCrossing
open PeriodicFlow Finset

variable {v : ℕ → Spectrum} (phys : ∀ i, PhysicalData (v i))
    (K : ℕ → ℝ) (q : ℕ → RefGrid) {L : ℕ} (len : 0 < L)
    (start : 0 < frequency (q 0)) (cross : 2*frequency (q 0) ≤ frequency (q L))
include phys len start cross

example : 1/(128*(L:ℝ)) ≤
    ∑ i ∈ range L, (1-triadEfficiency (K i) (v i) (q (i+1)) (q i)) :=
  triad_octave_cost phys K q len start cross triad_comparable_rule

example : ∃ i < L,
    triadEfficiency (K i) (v i) (q (i+1)) (q i) ≤ 1 - 1/(128*(L:ℝ)^2) :=
  triad_octave_gap phys K q len start cross triad_comparable_rule

omit len cross in
example (ends : 2*frequency (q 0) ≤ frequency (q 2)) :
    triadEfficiency (K 0) (v 0) (q 1) (q 0) ≤ 511/512 ∨
    triadEfficiency (K 1) (v 1) (q 2) (q 1) ≤ 511/512 :=
  triad_neighbour_gap phys K q start triad_comparable_rule ends

#print axioms triad_octave_cost
#print axioms triad_octave_gap
#print axioms triad_neighbour_gap
