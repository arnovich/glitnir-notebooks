import PeriodicFlow.CrowdRemote

namespace PeriodicFlow
open Set

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {t T : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
include cut data ht

example {R : ℝ} (hr : 0 < R) :
    R * fanAbs (2^n) (fun k q => frequency q ≤ frequency k ∧
      R * frequency q * (1+frequency q^2) ≤ frequency (k-q)^2)
      (velocity frequency (u t)) ≤ crowdRemotePrice Z * residenceViscosity (2^n) u t :=
  crowd_remote cut data ht hr

-- Explicit choice that spends at most a quarter of the palinstrophy.
example (A : Fan)
    (remote : ∀ k q, A k q → frequency q ≤ frequency k ∧
      (1+4*crowdRemotePrice Z) * frequency q^3 ≤ frequency (k-q)^2) :
    fanAbs (2^n) A (velocity frequency (u t)) ≤ residenceViscosity (2^n) u t / 4 := by
  have pos := crowd_remote_nonneg Z
  have cost := crowd_remote_cube cut data ht (R := 1+4*crowdRemotePrice Z)
    (by positivity) A remote
  apply le_of_mul_le_mul_left _ (show 0 < 1+4*crowdRemotePrice Z by positivity)
  linarith only [cost,rise_viscosity_nonneg ((2:ℝ)^n) u t]

#print axioms crowd_remote
#print axioms crowd_remote_cube

end PeriodicFlow
