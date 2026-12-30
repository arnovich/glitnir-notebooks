import PeriodicFlow.CrowdRate

namespace PeriodicFlow
open Set

example (N : ℝ) (V : Spectrum) : crowdLoad N (fun _ _ => False) V = 0 := by
  simp [crowdLoad]

example (N : ℝ) (A : Fan) (V : Spectrum) : 0 ≤ crowdLoad N A V :=
  crowd_load_nonneg N A V

-- Choosing one target per source charges its energy exactly once.
example (N : ℝ) (V : Spectrum) (p : RefGrid) (hp : p ∈ (log_finite N).toFinset) :
    crowdLoad N (fun k _ => k = p) V = logKinetic N V := by
  classical
  have single : ((log_finite N).toFinset.filter fun k => k = p) = {p} := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => h.2,fun e => ⟨e.symm ▸ hp,e⟩⟩
  simp [crowdLoad,logKinetic,single]

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {t T : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
include cut data ht

example (A : Fan) (ord : ∀ k q, A k q → frequency q ≤ frequency k) :
    (fanAbs (2^n) A (velocity frequency (u t)))^2 ≤
      4 * residenceViscosity (2^n) u t * viscRate (2^n) u t *
        crowdLoad (2^n) A (velocity frequency (u t)) :=
  crowd_rate cut data ht A ord

example (A : Fan) :
    residenceTransfer (2^n) u t ≤ fanAbs (2^n) A (velocity frequency (u t)) +
      fanAbs (2^n) (fun k q => crowdPositive (velocity frequency (u t)) k q ∧ ¬ A k q)
        (velocity frequency (u t)) :=
  crowd_remainder cut data ht A

example :
    let V := velocity frequency (u t)
    (max (residenceTransfer (2^n) u t) 0)^2 ≤
      4 * residenceViscosity (2^n) u t * viscRate (2^n) u t * crowdLoad (2^n) (crowdPositive V) V := by
  intro V
  have up := max_le (crowd_upper cut data ht) (fanAbs_nonneg _ _ _)
  exact (pow_le_pow_left₀ (le_max_right _ _) up 2).trans
    (crowd_rate cut data ht (crowdPositive V) fun _ _ h => h.1.le)

#print axioms crowd_rate
#print axioms crowd_remainder
#print axioms crowd_upper

end PeriodicFlow
