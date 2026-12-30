import PeriodicFlow.TriadChainSign
open PeriodicFlow

example {n : ℕ} (hn : 0 < n) (L : ℕ) (k q : RefGrid) :
    let K := 2*(n + (L:ℝ) + 1)
    0 ≤ (signedWeight K k - signedWeight K q) * triExchange (triadChainData n L) k q :=
  triad_chain_nonnegative hn L k q

example {n L : ℕ} {a H : ℝ} (ha : 0 ≤ a) (hn : 0 < n)
    (room : a * (n + (L:ℝ) + 1) < n) (fit : 2*(n + (L:ℝ) + 1) ≤ H) :
    a*n*L/2 ≤ signedExchange H (2*(n + (L:ℝ) + 1)) (triadChainData n L) :=
  triad_chain_total ha hn room fit

#print axioms triad_chain_nonnegative
#print axioms triad_chain_total
