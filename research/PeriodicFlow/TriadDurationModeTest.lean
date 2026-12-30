import PeriodicFlow.TriadDurationMode
open PeriodicFlow Set

variable {N S t : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum} {v : ℝ → Wind} {p : ℝ → Scalar}
    (data : PhysicalData Z)

include data

example (cut : LogCut N S Z u f) (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) S)
    (k : RefGrid) (keep : frequency k ≤ N) :
    ‖Real.exp (frequency k ^ 2 * t) • velocity frequency (u t) k - Z k‖ ≤
      Real.exp (frequency k ^ 2 * t) * frequency k * mass Z ^ 2 * t :=
  duration_mode_cut data cut hn ht k keep

example (slab : LogSlab (field Z) S v p) (ht : t ∈ Ico (0:ℝ) S) (k : RefGrid) :
    ‖Real.exp (frequency k ^ 2 * t) • coefficient (v t) k - Z k‖ ≤
      Real.exp (frequency k ^ 2 * t) * frequency k * mass Z ^ 2 * t :=
  duration_mode data slab ht k

#print axioms duration_mode_cut
#print axioms duration_mode
