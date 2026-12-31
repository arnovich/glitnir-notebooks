import PeriodicFlow.TriadStairLaw
open PeriodicFlow Finset Set

example {n : ℕ} (hn : 0 < n) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    let v := triadStairData n
    (∑ j ∈ range (2*n), (1-triadEfficiency K v (q (j+1)) (q j))) ∈
      Icc (1/(128*(2*(n:ℝ)))) (1/(2*(n:ℝ))) :=
  triad_stair_cost triad_comparable_rule hn

#print axioms triad_stair_range
#print axioms triad_stair_cost
