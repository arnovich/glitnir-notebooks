import PeriodicFlow.OctaveStaircaseNotebook

open PeriodicFlow.Notebooks PeriodicFlow

example :
    ∃ (V : Spectrum) (K : ℝ) (q : ℕ → RefGrid), PhysicalData V ∧
      0 < frequency (q 0) ∧ frequency (q 100) = 2 * frequency (q 0) ∧
      ∀ j < 100, 9999/10000 ≤ triadEfficiency K V (q (j+1)) (q j) ∧
        0 < (signedWeight K (q (j+1)) - signedWeight K (q j)) *
          triExchange V (q (j+1)) (q j) :=
  stair_hundred

#print axioms stair_hundred
