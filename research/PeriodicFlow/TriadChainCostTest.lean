import PeriodicFlow.TriadChainCost

/-! Regression checks for a common cost bound at all observing scales. -/
namespace PeriodicFlow
open Filter Set

example {M C n H : ℝ} {Z : Spectrum} {v : ℝ → Wind} {p : ℝ → Scalar}
    (data : PhysicalData Z) (cap : mass Z ≤ M)
    (slab : LogSlab (field Z) (window M) v p) (hn : 0 < n) (hc : 0 < C)
    (fit : C/n^2 < window M) (hh : 1 ≤ H) :
    packCost v H 0 (C/n^2) ≤ (M+1)^2 * M^2 * (1+2*C) / n :=
  triad_window_cost data cap slab hn hc fit hh

example {a C ε : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hc : 0 < C) (he : 0 < ε) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ durationChain n L a C ∧
      ∀ v p, LogSlab (field (triadChainData n L)) (window (2*((L:ℝ)+2))) v p →
        ∀ H : ℝ, 1 ≤ H → packCost v H 0 (C/(n:ℝ)^2) ∈ Ico 0 ε :=
  triad_chain_cost_eventually ha ha' hc he L

example {a C ε : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hc : 0 < C) (he : 0 < ε) (B : ℝ) (L : ℕ) :
    ∃ n : ℕ, B < (n:ℝ) ∧ 0 < n ∧ durationChain n L a C ∧
      ∀ v p, LogSlab (field (triadChainData n L)) (window (2*((L:ℝ)+2))) v p →
        ∀ H : ℝ, 1 ≤ H → packCost v H 0 (C/(n:ℝ)^2) < ε :=
  triad_chain_cost_small ha ha' hc he B L

#print axioms triad_window_cost
#print axioms triad_chain_cost_eventually
#print axioms triad_chain_cost_small

end PeriodicFlow
