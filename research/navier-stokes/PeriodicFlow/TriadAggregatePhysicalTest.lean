import PeriodicFlow.TriadAggregatePhysical
open PeriodicFlow Set Filter
open scoped Topology

variable {Z : Spectrum} {T H B : ℝ} {v : ℝ → Wind} (data : PhysicalData Z) (ht : 0 < T)
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include data ht slabs

example {r : ℝ} (m : r ∈ Ioo (0:ℝ) T) (hh : 1 ≤ H) :
    (∫ t in (0:ℝ)..r, signedPhysical v H t) ≤
      ∫ t in (0:ℝ)..r, triadAggregatePhysical v H t :=
  triad_aggregate_prefix data ht slabs triad_absorb_rule triad_comparable_rule m hh

example (fail : ¬ LogRegular Z T) (hh : 1 ≤ H)
    (below : packStart (mass (velocity frequency Z)^2) + 500*B < Real.log (H/2)) :
    ∃ r ∈ Ioo (0:ℝ) T, B < ∫ t in (0:ℝ)..r, triadAggregatePhysical v H t :=
  triad_aggregate_physical_log data ht slabs fail log_pack_rule triad_absorb_rule
    triad_comparable_rule hh below

example (hh : 1 ≤ H) (below : packStart (mass (velocity frequency Z)^2) + 500*B < Real.log (H/2))
    (cap : ∀ r ∈ Ioo (0:ℝ) T, (∫ t in (0:ℝ)..r, triadAggregatePhysical v H t) ≤ B) :
    LogRegular Z T ∧ Tendsto (fun H => packCost v H 0 T / Real.log H) atTop (𝓝 0) :=
  triad_aggregate_physical_pass data ht slabs log_pack_rule triad_absorb_rule
    triad_comparable_rule hh below cap

#print axioms triad_aggregate_prefix
#print axioms triad_aggregate_physical_log
#print axioms triad_aggregate_physical_pass
