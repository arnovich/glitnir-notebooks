import PeriodicFlow.TriadStairWork
open PeriodicFlow Finset Set

example {n : ℕ} (hn : 0 < n) :
    let q := triadStairMode n
    let K := frequency (q (2*n))
    let v := triadStairData n
    (∑ j ∈ range (2*n),
      (triadCapacity K v (q (j+1)) (q j) -
        (signedWeight K (q (j+1)) - signedWeight K (q j))*triExchange v (q (j+1)) (q j))) ∈
          Icc (1/512 : ℝ) 1 :=
  triad_stair_work triad_comparable_rule hn

#print axioms triad_stair_work
