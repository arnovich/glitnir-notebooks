import PeriodicFlow.TriadAggregateLaw

/-! No chosen approximating sequence occurs in the physical test.
Bound the primitive on open prefixes with a uniform strict margin.
Continuity of the signed primitive then takes care of the endpoints. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory
open scoped Topology

def triadAggregatePhysical (v : ℝ → Wind) (H : ℝ) :=
  triadAggregate H (fun x => inverseWeight (coefficient (v x)))

variable {Z : Spectrum} {T H B : ℝ} {v : ℝ → Wind} (data : PhysicalData Z) (ht : 0 < T)
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include data ht slabs

theorem triad_aggregate_prefix (absorb : TriadAbsorbRule) (comp : TriadComparableRule)
    {r : ℝ} (m : r ∈ Ioo (0:ℝ) T) (hh : 1 ≤ H) :
    (∫ t in (0:ℝ)..r, signedPhysical v H t) ≤
      ∫ t in (0:ℝ)..r, triadAggregatePhysical v H t := by
  obtain ⟨S,lt,p,slab⟩ := slabs r m.1 m.2
  obtain ⟨z,seg,start,eq⟩ := slab.recover data m.1 lt
  have hz := seg.evolution ref_direction_unit frequency_nonneg ref_length_add
  let w := fun x => inverseWeight (coefficient (v x))
  have same (t : ℝ) (mem : t ∈ Icc (0:ℝ) r) :
      velocity frequency (w t) = velocity frequency (z t) := by
    unfold w
    rw [← eq t mem]
    funext k
    by_cases zero : frequency k = 0
    · simp [velocity,inverseWeight,zero]
    simp [velocity,inverseWeight,smul_smul,zero]
  have cont (k : RefGrid) : ContinuousOn (fun t => velocity frequency (w t) k) (Icc 0 r) :=
    (hz.vel.cont k).congr (fun t mem => congrFun (same t mem) k)
  choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  have int := (signed_l1 cuts data ht slabs absorb hh).1
  have sub : uIcc (0:ℝ) r ⊆ uIcc (0:ℝ) T := by
    rw [uIcc_of_le m.1.le,uIcc_of_le ht.le]
    exact Icc_subset_Icc le_rfl m.2.le
  refine intervalIntegral.integral_mono_on m.1.le (int.mono_set sub)
    ((triad_aggregate_cont_of_modes cont H).intervalIntegrable_of_Icc m.1.le) ?_
  intro t mem
  have phys : PhysicalData (velocity frequency (w t)) := by
    rw [same t mem]
    exact log_physical_data data seg start t mem
  exact triad_aggregate_input comp phys H

theorem triad_aggregate_physical_log (fail : ¬ LogRegular Z T) (rule : LogPackRule)
    (absorb : TriadAbsorbRule) (comp : TriadComparableRule) (hh : 1 ≤ H)
    (below : packStart (mass (velocity frequency Z)^2) + 500*B < Real.log (H/2)) :
    ∃ r ∈ Ioo (0:ℝ) T, B < ∫ t in (0:ℝ)..r, triadAggregatePhysical v H t := by
  by_contra! bounded
  choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  have int := (signed_l1 cuts data ht slabs absorb hh).1
  let F := fun r => ∫ t in (0:ℝ)..r, signedPhysical v H t
  have cont : ContinuousOn F (Icc 0 T) := by
    rw [← uIcc_of_le ht.le]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le ht.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mp int
  have cap : Ioo (0:ℝ) T ⊆ {r | r ∈ Icc (0:ℝ) T ∧ F r ≤ B} :=
    fun r mem => ⟨Ioo_subset_Icc_self mem,
      (triad_aggregate_prefix data ht slabs absorb comp mem hh).trans (bounded r mem)⟩
  have closed := closure_minimal cap (isClosed_Icc.isClosed_le cont continuousOn_const)
  rw [closure_Ioo ht.ne] at closed
  obtain ⟨r,m,high⟩ := signed_physical_log data ht slabs fail rule absorb hh
  have small := (closed m).2
  unfold F at small
  linarith only [high,small,below]

theorem triad_aggregate_physical_pass (rule : LogPackRule) (absorb : TriadAbsorbRule)
    (comp : TriadComparableRule) (hh : 1 ≤ H)
    (below : packStart (mass (velocity frequency Z)^2) + 500*B < Real.log (H/2))
    (cap : ∀ r ∈ Ioo (0:ℝ) T, (∫ t in (0:ℝ)..r, triadAggregatePhysical v H t) ≤ B) :
    LogRegular Z T ∧ Tendsto (fun H => packCost v H 0 T / Real.log H) atTop (𝓝 0) := by
  suffices reg : LogRegular Z T from ⟨reg,(signed_sublog_iff data ht slabs rule absorb).mp reg⟩
  by_contra fail
  obtain ⟨r,m,high⟩ := triad_aggregate_physical_log data ht slabs fail rule absorb comp hh below
  exact high.not_ge (cap r m)

end PeriodicFlow
