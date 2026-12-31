import PeriodicFlow.CrowdActive

namespace PeriodicFlow
open Set

example (Z V : Spectrum) (k q : RefGrid) (h : crowdActive Z V k q) :
    frequency q ≤ frequency k ∧
    ¬ fanShort (fanRadius Z (1/1200)) k q ∧
    frequency (k-q)^2 < (1+1200*crowdRemotePrice Z)*frequency q^3 ∧
    (1/32400) * frequency k * ‖V k‖^2 < fanWork V k q :=
  ⟨crowd_active_order Z V k q h,h.1.2.1,h.1.2.2,h.2⟩

-- A tie at the weak-work threshold is discarded.
example (Z V : Spectrum) (k q : RefGrid)
    (tie : fanWork V k q = (1/32400) * frequency k * ‖V k‖^2) :
    ¬ crowdActive Z V k q :=
  fun h => h.2.ne tie.symm

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {t T : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
include cut data ht

example :
    let V := velocity frequency (u t)
    residenceTransfer (2^n) u t ≤ fanAbs (2^n) (crowdActive Z V) V +
      (1/400) * residenceViscosity (2^n) u t :=
  crowd_active fan_absorb_rule cut data ht

example : CrowdCovers 1 (2^n) u t (crowdActive Z (velocity frequency (u t))) :=
  crowd_active_cover fan_absorb_rule cut data ht

#print axioms crowd_active
#print axioms crowd_active_cover

end PeriodicFlow
