import PeriodicFlow.CrowdCalm

namespace PeriodicFlow
open Filter Set

-- The finite-time bound does not require the initial data or continuation.
example {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {t T : ℝ}
    (cut : LogCut (2^n) T Z u f) (ht : t ∈ Icc (0:ℝ) T)
    (zero : residenceViscosity (2^n) u t = 0) : residenceTransfer (2^n) u t = 0 := by
  have sq := crowd_calm_square cut ht
  rw [zero,zero_mul] at sq
  exact sq_eq_zero_iff.mp (le_antisymm sq (sq_nonneg _))

example {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T : ℝ}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (reg : LogRegular Z T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      residenceTransfer (2^n) (u n) t ≤ (1/2)*residenceViscosity (2^n) (u n) t +
        C * viscRate (2^n) (u n) t :=
  crowd_calm cuts data ht reg

#print axioms crowd_calm_square
#print axioms crowd_calm

end PeriodicFlow
