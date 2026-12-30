import PeriodicFlow.TriadStairBound
open PeriodicFlow

example {v : Spectrum} {k q : RefGrid} {n K : ℝ} (hn : 0 < n)
    (size : (2*n)^2 ≤ frequency k^2 + frequency q^2) (pos : 0 < frequency q)
    (inc : frequency q < frequency k) (fit : frequency k ≤ K) (unit : frequency (k-q) = 1)
    (vk : ‖v k‖ = 1) (vp : ‖v (k-q)‖ = 1) (vq : ‖v q‖ = 1) (work : 0 < triExchange v k q)
    (balance : frequency k^2 + frequency q^2 = 2*triExchange v k q * (frequency k^2 - frequency q^2) + 1) :
    0 < (signedWeight K k - signedWeight K q)*triExchange v k q ∧
    1 - 1/(2*n)^2 ≤ triadEfficiency K v k q :=
  triad_stair_bound hn size pos inc fit unit vk vp vq work balance

#print axioms triad_stair_bound
