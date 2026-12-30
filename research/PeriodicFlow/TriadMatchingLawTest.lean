import PeriodicFlow.TriadMatchingLaw
open PeriodicFlow Set Filter
open scoped Topology

variable {Z : Spectrum} {T H B : ℝ} {v : ℝ → Wind} (data : PhysicalData Z) (ht : 0 < T)
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include data ht slabs

example (P : TriadMatching H) {r : ℝ} (m : r ∈ Ioo (0:ℝ) T) (hh : 1 ≤ H) :
    (∫ t in (0:ℝ)..r, signedPhysical v H t) ≤
      ∫ t in (0:ℝ)..r, triadMatchedPhysical P v t :=
  triad_matching_prefix data ht slabs triad_absorb_rule
    triad_comparable_rule signed_angle_rule triad_sharing_rule P m hh

example (fail : ¬ LogRegular Z T) (hh : 1 ≤ H)
    (below : packStart (mass (velocity frequency Z)^2) + 500*B < Real.log (H/2)) :
    ∃ r ∈ Ioo (0:ℝ) T, ∀ P : TriadMatching H,
      B < ∫ t in (0:ℝ)..r, triadMatchedPhysical P v t :=
  triad_matching_physical_log data ht slabs fail log_pack_rule triad_absorb_rule
    triad_comparable_rule signed_angle_rule triad_sharing_rule hh below

example (hh : 1 ≤ H) (below : packStart (mass (velocity frequency Z)^2) + 500*B < Real.log (H/2))
    (cap : ∀ r ∈ Ioo (0:ℝ) T, ∃ P : TriadMatching H,
      (∫ t in (0:ℝ)..r, triadMatchedPhysical P v t) ≤ B) :
    LogRegular Z T ∧ Tendsto (fun H => packCost v H 0 T / Real.log H) atTop (𝓝 0) :=
  triad_matching_physical_pass data ht slabs log_pack_rule triad_absorb_rule
    triad_comparable_rule signed_angle_rule triad_sharing_rule hh below cap

#print axioms triad_matching_prefix
#print axioms triad_matching_physical_log
#print axioms triad_matching_physical_pass
