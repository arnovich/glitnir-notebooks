import PeriodicFlow.TriadChain
open PeriodicFlow

example {n L : ℕ} {a : ℝ} (ha : 0 ≤ a) (hn : 0 < n)
    (room : a * (n + (L:ℝ) + 1) < n) :
    let v := triadChainData n L
    let K := 2*(n + (L:ℝ) + 1)
    let p := axisKey 0 1
    let q := triadChainMode n
    PhysicalData v ∧ mass v ≤ 2*((L:ℝ)+2) ∧ frequency p = 1 ∧ ∀ j < L,
      let k := q (j+1)
      let l := q j
      k-l = p ∧ (n:ℝ) ≤ frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
      ‖v k‖ = 1 ∧ ‖v p‖ = 1 ∧ ‖v l‖ = 1 ∧
      0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
      a * (frequency p * Real.sqrt (frequency k * frequency l) * ‖v k‖ * ‖v p‖ * ‖v l‖) <
        2*((signedWeight K k - signedWeight K l)*triExchange v k l) :=
  triad_chain_at ha hn room

example {a : ℝ} (ha : a < 1) (B : ℝ) (L : ℕ) :
    ∃ (v : Spectrum) (K : ℝ) (p : RefGrid) (q : ℕ → RefGrid),
      PhysicalData v ∧ mass v ≤ 2*((L:ℝ)+2) ∧ frequency p = 1 ∧ ∀ j < L,
        let k := q (j+1)
        let l := q j
        k-l = p ∧ B < frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
        ‖v k‖ = 1 ∧ ‖v p‖ = 1 ∧ ‖v l‖ = 1 ∧
        0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
        a * (frequency p * Real.sqrt (frequency k * frequency l) * ‖v k‖ * ‖v p‖ * ‖v l‖) <
          2*((signedWeight K k - signedWeight K l)*triExchange v k l) :=
  triad_chain_sharp_mass ha B L

example {a : ℝ} (ha : a < 1) (B : ℝ) (L : ℕ) :
    ∃ (v : Spectrum) (K : ℝ) (p : RefGrid) (q : ℕ → RefGrid),
      PhysicalData v ∧ frequency p = 1 ∧ ∀ j < L,
        let k := q (j+1)
        let l := q j
        k-l = p ∧ B < frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
        0 < (signedWeight K k - signedWeight K l)*triExchange v k l ∧
        a * (frequency p * Real.sqrt (frequency k * frequency l) * ‖v k‖ * ‖v p‖ * ‖v l‖) <
          2*((signedWeight K k - signedWeight K l)*triExchange v k l) :=
  triad_chain_sharp ha B L

#print axioms triad_chain_at
#print axioms triad_chain_sharp_mass
#print axioms triad_chain_sharp
