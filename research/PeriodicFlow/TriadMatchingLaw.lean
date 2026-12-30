import PeriodicFlow.TriadMatching

/-! Each open prefix may select its own permutation of ordered edges.
No measurability of that selection in the stopping time is needed. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

def triadMatched {H : ℝ} (P : TriadMatching H) (u : ℝ → Spectrum) (t : ℝ) :=
  triadAggregate H u t - triadMatchingCredit P (H/4) (velocity frequency (u t))

def triadMatchedPhysical {H : ℝ} (P : TriadMatching H) (v : ℝ → Wind) :=
  triadMatched P (fun x => inverseWeight (coefficient (v x)))

theorem triad_matching_input (angle : SignedAngleRule) (share : TriadSharingRule)
    (comp : TriadComparableRule) {t : ℝ} {u : ℝ → Spectrum}
    (phys : PhysicalData (velocity frequency (u t))) {H : ℝ} (P : TriadMatching H) :
    signedInput H (H/4) u t ≤ triadMatched P u t := by
  unfold signedInput triadMatched triadAggregate
  dsimp only
  linarith only [triad_matching_bound angle share comp phys P (H/4)]

theorem triad_matched_cont {T H : ℝ} {u : ℝ → Spectrum}
    (modes : ∀ k, ContinuousOn (fun t => velocity frequency (u t) k) (Icc 0 T))
    (P : TriadMatching H) : ContinuousOn (triadMatched P u) (Icc 0 T) := by
  let v := fun r => velocity frequency (u r)
  let K := H/4
  have c (k : RefGrid) : ContinuousOn (fun r => v r k) (Icc 0 T) := modes k
  have p (k q : RefGrid) : ContinuousOn (fun r => triadCapacity K (v r) k q) (Icc 0 T) := by
    by_cases h : signedWeight K k = signedWeight K q
    · simp only [triad_capacity_zero h]
      exact continuousOn_const
    simp only [triadCapacity,ite_eq_right h]
    exact (((continuousOn_const.mul (c k).norm).mul (c (k-q)).norm).mul (c q).norm).div_const 2
  have extra (a b : RefGrid × RefGrid) :
      ContinuousOn (fun t => triadMatchExtra K (v t) a b) (Icc 0 T) :=
    continuousOn_const.sup
      (((((p a.1 a.2).inf (p b.1 b.2)).mul continuousOn_const).div_const 2).sub
        ((continuousOn_const.mul (p a.1 a.2)).add (continuousOn_const.mul (p b.1 b.2))))
  have loss : ContinuousOn (fun t => triadMatchingCredit P K (v t)) (Icc 0 T) :=
    (continuousOn_finsetSum _ fun a _ => extra a (P.partner a)).div_const 2
  exact (triad_aggregate_cont_of_modes modes H).sub loss

variable {Z : Spectrum} {T H B : ℝ} {v : ℝ → Wind} (data : PhysicalData Z) (ht : 0 < T)
    (slabs : ∀ R : ℝ, 0 < R → R < T → ∃ S > R, ∃ p, LogSlab (field Z) S v p)
include data ht slabs

theorem triad_matching_prefix (absorb : TriadAbsorbRule) (comp : TriadComparableRule)
    (angle : SignedAngleRule) (share : TriadSharingRule)
    (P : TriadMatching H) {r : ℝ} (m : r ∈ Ioo (0:ℝ) T) (hh : 1 ≤ H) :
    (∫ t in (0:ℝ)..r, signedPhysical v H t) ≤
      ∫ t in (0:ℝ)..r, triadMatchedPhysical P v t := by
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
    ((triad_matched_cont cont P).intervalIntegrable_of_Icc m.1.le) ?_
  intro t mem
  have phys : PhysicalData (velocity frequency (w t)) := by
    rw [same t mem]
    exact log_physical_data data seg start t mem
  exact triad_matching_input angle share comp phys P

theorem triad_matching_physical_log (fail : ¬ LogRegular Z T) (rule : LogPackRule)
    (absorb : TriadAbsorbRule) (comp : TriadComparableRule)
    (angle : SignedAngleRule) (share : TriadSharingRule) (hh : 1 ≤ H)
    (below : packStart (mass (velocity frequency Z)^2) + 500*B < Real.log (H/2)) :
    ∃ r ∈ Ioo (0:ℝ) T, ∀ P : TriadMatching H,
      B < ∫ t in (0:ℝ)..r, triadMatchedPhysical P v t := by
  by_contra! bounded
  choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
  have int := (signed_l1 cuts data ht slabs absorb hh).1
  let F := fun r => ∫ t in (0:ℝ)..r, signedPhysical v H t
  have cont : ContinuousOn F (Icc 0 T) := by
    rw [← uIcc_of_le ht.le]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le ht.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mp int
  have cap : Ioo (0:ℝ) T ⊆ {r | r ∈ Icc (0:ℝ) T ∧ F r ≤ B} := by
    intro r mem
    obtain ⟨P,small⟩ := bounded r mem
    exact ⟨Ioo_subset_Icc_self mem,
      (triad_matching_prefix data ht slabs absorb comp angle share P mem hh).trans small⟩
  have closed := closure_minimal cap (isClosed_Icc.isClosed_le cont continuousOn_const)
  rw [closure_Ioo ht.ne] at closed
  obtain ⟨r,m,high⟩ := signed_physical_log data ht slabs fail rule absorb hh
  have small := (closed m).2
  unfold F at small
  linarith only [high,small,below]

theorem triad_matching_physical_pass (rule : LogPackRule) (absorb : TriadAbsorbRule)
    (comp : TriadComparableRule)
    (angle : SignedAngleRule) (share : TriadSharingRule) (hh : 1 ≤ H)
    (below : packStart (mass (velocity frequency Z)^2) + 500*B < Real.log (H/2))
    (cap : ∀ r ∈ Ioo (0:ℝ) T, ∃ P : TriadMatching H,
      (∫ t in (0:ℝ)..r, triadMatchedPhysical P v t) ≤ B) :
    LogRegular Z T ∧ Tendsto (fun H => packCost v H 0 T / Real.log H) atTop (𝓝 0) := by
  suffices reg : LogRegular Z T from ⟨reg,(signed_sublog_iff data ht slabs rule absorb).mp reg⟩
  by_contra fail
  obtain ⟨r,m,high⟩ :=
    triad_matching_physical_log data ht slabs fail rule absorb comp angle share hh below
  obtain ⟨P,small⟩ := cap r m
  exact (high P).not_ge small

end PeriodicFlow
