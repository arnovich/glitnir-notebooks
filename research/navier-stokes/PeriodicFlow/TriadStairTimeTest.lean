import PeriodicFlow.TriadStairTime
open PeriodicFlow Finset Set

example {n : ℕ} (hn : 0 < n) {T : ℝ} (ht : 0 < T) (fit : T < window 1) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    0 < frequency (q 0) ∧ K = 2*frequency (q 0) ∧
    ∃ α : ℝ, 0 < α ∧ PhysicalData (α • triadStairData n) ∧ mass (α • triadStairData n) ≤ 1 ∧
    ∃ v p, LogSlab (field (α • triadStairData n)) (window 1) v p ∧
      ∀ t ∈ Icc (0:ℝ) T,
        let V := coefficient (v t)
        (∀ j < 2*n,
          let k := q (j+1)
          let l := q j
          0 < (signedWeight K k - signedWeight K l)*triExchange V k l ∧
          1-2/(2*(n:ℝ))^2 < triadEfficiency K V k l) ∧
        (∑ j ∈ range (2*n), (1-triadEfficiency K V (q (j+1)) (q j))) ∈
          Icc (1/(128*(2*(n:ℝ)))) (2/(2*(n:ℝ))) :=
  triad_stair_time triad_comparable_rule hn ht fit

example {n : ℕ} (hn : 0 < n)
    {M : ℝ} (posM : 0 < M) (small : M ≤ 1) {T : ℝ} (ht : 0 < T) (fit : T < window 1) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    0 < frequency (q 0) ∧ K = 2*frequency (q 0) ∧
    ∃ α : ℝ, 0 < α ∧ PhysicalData (α • triadStairData n) ∧ mass (α • triadStairData n) ≤ M ∧
    ∃ v p, LogSlab (field (α • triadStairData n)) (window M) v p ∧
      (∀ H : ℝ, 1 ≤ H → packCost v H 0 T ≤ (M+1)^2 * M^2 * (1+2*T)) ∧
      ∀ t ∈ Icc (0:ℝ) T,
        let V := coefficient (v t)
        (∀ j < 2*n,
          let k := q (j+1)
          let l := q j
          0 < (signedWeight K k - signedWeight K l)*triExchange V k l ∧
          1-2/(2*(n:ℝ))^2 < triadEfficiency K V k l) ∧
        (∑ j ∈ range (2*n), (1-triadEfficiency K V (q (j+1)) (q j))) ∈
          Icc (1/(128*(2*(n:ℝ)))) (2/(2*(n:ℝ))) :=
  triad_stair_time_mass triad_comparable_rule hn posM small ht fit

#print axioms triad_stair_time_mass
#print axioms triad_stair_time
