import PeriodicFlow.CrowdedTransfersNotebook

open PeriodicFlow PeriodicFlow.Notebooks Filter MeasureTheory Set

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T : ℝ}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

-- Even zero allowance gives a two-way test along an unbounded sequence.
example : LogRegular Z T ↔ ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    (∫ t in (0:ℝ)..T, crowdCost Z (2^n) 0 (u n) t) ≤ C :=
  transfers_criterion cuts data ht le_rfl

-- The interval must precede the choice of deletion, even at a high frequency floor.
example (fail : ¬ LogRegular Z T) {s : ℝ} (hs : 0 < s) (before : s < firstObstruction Z)
    (H : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ a b : ℝ, s < a ∧ a < b ∧ b < firstObstruction Z ∧
      ∀ t ∈ Icc a b, ∀ A : Fan, CrowdSparse (2^n) 1 A →
        let V := velocity frequency (u n t)
        99/100 * residenceViscosity (2^n) (u n) t <
          fanAbs (2^n) (fun k q => crowdDense (2^n) 1 H Z V k q ∧ ¬ A k q) V :=
  transfers_after_deletion cuts data ht fail hs before zero_le_one H

#print axioms transfers_criterion
#print axioms transfers_after_deletion
