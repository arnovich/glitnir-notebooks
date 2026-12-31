import PeriodicFlow.TriadScaleDuration
open PeriodicFlow Set

example {Z : Spectrum} {q : ℕ → RefGrid} {K a b T : ℝ} {L : ℕ}
    (data : PhysicalData Z) (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (hk : 0 < K)
    (ht : 0 < T) (fit : T < window 1)
    (links : ∀ j < L, let k := q (j+1); let l := q j
      frequency (k-l) = 1 ∧ 1 ≤ frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
      ‖Z k‖ = 1 ∧ ‖Z (k-l)‖ = 1 ∧ ‖Z l‖ = 1 ∧
      0 < (signedWeight K k - signedWeight K l)*triExchange Z k l ∧
      b < triadEfficiency K Z k l) :
    ∃ α : ℝ, 0 < α ∧ PhysicalData (α • Z) ∧ mass (α • Z) ≤ 1 ∧
      ∃ v p, LogSlab (field (α • Z)) (window 1) v p ∧
        ∀ t ∈ Icc (0:ℝ) T, ∀ j < L, durationSharp a K (q (j+1)) (q j) (coefficient (v t)) :=
  triad_scale_duration (q := q) data ha ab hb hk ht fit links

example {Z : Spectrum} {q : ℕ → RefGrid} {K a b T M : ℝ} {L : ℕ}
    (data : PhysicalData Z) (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1) (hk : 0 < K)
    (ht : 0 < T) (fit : T < window 1) (hm : 0 < M) (small : M ≤ 1)
    (links : ∀ j < L, let k := q (j+1); let l := q j
      frequency (k-l) = 1 ∧ 1 ≤ frequency l ∧ frequency l < frequency k ∧ frequency k ≤ K ∧
      ‖Z k‖ = 1 ∧ ‖Z (k-l)‖ = 1 ∧ ‖Z l‖ = 1 ∧
      0 < (signedWeight K k - signedWeight K l)*triExchange Z k l ∧
      b < triadEfficiency K Z k l) :
    ∃ α : ℝ, 0 < α ∧ PhysicalData (α • Z) ∧ mass (α • Z) ≤ M ∧
      ∃ v p, LogSlab (field (α • Z)) (window M) v p ∧
        ∀ t ∈ Icc (0:ℝ) T, ∀ j < L, durationSharp a K (q (j+1)) (q j) (coefficient (v t)) :=
  triad_scale_duration_mass (q := q) data ha ab hb hk ht fit hm small links

#print axioms triad_scale_duration
#print axioms triad_scale_duration_mass
