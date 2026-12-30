import PeriodicFlow.TriadStair

/-! Check the exact octave and the common lower bound on every link. -/
namespace PeriodicFlow

example {n : ℕ} (hn : 0 < n) :
    let v := triadStairData n
    let q := triadStairMode n
    let K := frequency (q (2*n))
    PhysicalData v ∧ (n:ℝ) ≤ frequency (q 0) ∧ 0 < frequency (q 0) ∧
      frequency (q (2*n)) = 2*frequency (q 0) ∧ ∀ j < 2*n,
        let k := q (j+1)
        let l := q j
        frequency (k-l) = 1 ∧ 0 < frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
        0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
        1 - 1/(2*(n:ℝ))^2 ≤ triadEfficiency K v k l :=
  triad_stair_at hn

example {n : ℕ} (hn : 0 < n) :
    ∃ (v : Spectrum) (K : ℝ) (q : ℕ → RefGrid),
      PhysicalData v ∧ (n:ℝ) ≤ frequency (q 0) ∧ 0 < frequency (q 0) ∧
      frequency (q (2*n)) = 2*frequency (q 0) ∧ ∀ j < 2*n,
        let k := q (j+1)
        let l := q j
        frequency (k-l) = 1 ∧ 0 < frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
        0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
        1 - 1/(2*(n:ℝ))^2 ≤ triadEfficiency K v k l :=
  triad_stair hn

#print axioms triad_stair_at
#print axioms triad_stair

end PeriodicFlow
