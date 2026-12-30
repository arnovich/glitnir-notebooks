import PeriodicFlow.TriadDurationPair
open PeriodicFlow

example {Z V : Spectrum} {k q : RefGrid} {a b K ε : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1) (margin : a + 35*ε ≤ b)
    (unit : frequency (k-q) = 1) (y : 1 ≤ frequency q) (lt : frequency q < frequency k)
    (le : frequency k ≤ K) (nk : ‖Z k‖ = 1) (np : ‖Z (k-q)‖ = 1) (nq : ‖Z q‖ = 1)
    (base : b * Real.sqrt (frequency k * frequency q) <
      2 * ((signedWeight K k - signedWeight K q) * triExchange Z k q))
    (dk : ‖V k - Z k‖ ≤ ε) (dp : ‖V (k-q) - Z (k-q)‖ ≤ ε) (dq : ‖V q - Z q‖ ≤ ε) :
    durationSharp a K k q V :=
  duration_pair ha ha' he he' margin unit y lt le nk np nq base dk dp dq

example {V : Spectrum} {a K : ℝ} {k q : RefGrid}
    (c : RefGrid → ℝ) (pos : ∀ i, 0 < c i)
    (high : durationSharp a K k q (fun i => c i • V i)) :
    durationSharp a K k q V :=
  duration_rescale c pos high

#print axioms duration_pair
#print axioms duration_rescale
