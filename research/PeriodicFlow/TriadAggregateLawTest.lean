import PeriodicFlow.TriadAggregateLaw
open PeriodicFlow Set Filter
open scoped Topology

example {v : Spectrum} (phys : PhysicalData v) (H K : ℝ) :
    signedExchange H K v + triadPenalty H K v + 2 * triadReverse H K v ≤ triadTotal H K v :=
  triad_aggregate_bound triad_comparable_rule phys H K

example {v : Spectrum} (phys : PhysicalData v) (H K : ℝ) {δ : ℝ} (pos : 0 ≤ δ) (one : δ ≤ 1) :
    signedExchange H K v + δ/32 * triadComparableMass H K δ v + 2 * triadReverse H K v ≤
      triadTotal H K v :=
  triad_aggregate_discount triad_comparable_rule phys H K pos one

variable {Z : Spectrum} {T H : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
include cuts data ht

example (fail : ¬ LogRegular Z T) (hh : 0 < H) :
    ∀ᶠ n in atTop, ∃ r ∈ Icc (0:ℝ) T, Real.log (H/2) ≤
      packStart (mass (velocity frequency Z)^2) + 500 * (∫ t in (0:ℝ)..r, triadAggregate H (u n) t) :=
  triad_aggregate_log cuts data ht fail log_pack_rule triad_comparable_rule hh

variable {v : ℝ → Wind}
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include slabs

example (hh : 1 ≤ H)
    (pass : ∃ᶠ n in atTop, ∀ r ∈ Icc (0:ℝ) T, packStart (mass (velocity frequency Z)^2) +
      500 * (∫ t in (0:ℝ)..r, triadAggregate H (u n) t) < Real.log (H/2)) :
    LogRegular Z T ∧ Tendsto (fun H => packCost v H 0 T / Real.log H) atTop (𝓝 0) :=
  triad_aggregate_pass cuts data ht slabs log_pack_rule triad_absorb_rule triad_comparable_rule hh pass

#print axioms triad_aggregate_bound
#print axioms triad_aggregate_discount
#print axioms triad_aggregate_log
#print axioms triad_aggregate_pass
