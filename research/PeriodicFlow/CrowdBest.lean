import PeriodicFlow.CrowdExcess
import PeriodicFlow.FanIntegral

/-! Best absolute work under a logarithmic degree allowance. The optimizing
selection can change in time, but the optimal value is continuous because
only finitely many restrictions to the cutoff are possible. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped Classical

def CrowdSparse (N B : ℝ) (A : Fan) : Prop :=
  (∀ k q, A k q → frequency q ≤ frequency k) ∧
  (∀ q ∈ (log_finite N).toFinset,
    crowdDegree N A q ≤ B * (frequency q^2 * Real.log (1 + frequency q^2)))

private def crowdEdges (R : Finset (RefGrid × RefGrid)) : Fan :=
  fun k q => (k,q) ∈ R

private def crowdCandidates (N B : ℝ) : Finset (Finset (RefGrid × RefGrid)) :=
  let S := (log_finite N).toFinset
  (S ×ˢ S).powerset.filter fun R => CrowdSparse N B (crowdEdges R)

private theorem crowd_empty (N : ℝ) {B : ℝ} (hb : 0 ≤ B) :
    (crowdCandidates N B).Nonempty := by
  refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_,?_⟩⟩
  · simp [crowdEdges]
  intro q _
  have lg := Real.log_nonneg (le_add_of_nonneg_right (a := (1:ℝ)) (sq_nonneg (frequency q)))
  simp only [crowdDegree,crowdEdges,Finset.notMem_empty,Finset.filter_false,Finset.card_empty,
    Nat.cast_zero]
  positivity

/-- Maximum absolute work of any outward selection satisfying the allowance.
The empty selection is admissible at every nonnegative allowance. -/
def crowdBest (N B : ℝ) (V : Spectrum) : ℝ :=
  if h : (crowdCandidates N B).Nonempty then
    (crowdCandidates N B).sup' h (fun R => fanAbs N (crowdEdges R) V)
  else 0

theorem crowd_best_exists (N : ℝ) {B : ℝ} (hb : 0 ≤ B) (V : Spectrum) :
    ∃ A : Fan, CrowdSparse N B A ∧ fanAbs N A V = crowdBest N B V := by
  have ne := crowd_empty N hb
  obtain ⟨R,mem,eq⟩ := Finset.exists_mem_eq_sup' ne (fun R => fanAbs N (crowdEdges R) V)
  refine ⟨crowdEdges R,(Finset.mem_filter.mp mem).2,?_⟩
  rw [crowdBest,dite_eq_left ne,eq]

/-- Every admissible selection has a representative in the finite family,
including selections originally defined on the entire lattice. -/
theorem crowd_best_le {N B : ℝ} {A : Fan} (V : Spectrum) (h : CrowdSparse N B A) :
    fanAbs N A V ≤ crowdBest N B V := by
  let S := (log_finite N).toFinset
  let R := (S ×ˢ S).filter fun p => A p.1 p.2
  have sub (k q) (e : crowdEdges R k q) : A k q := (Finset.mem_filter.mp e).2
  have mem : R ∈ crowdCandidates N B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      fun k q e => h.1 k q (sub k q e),?_⟩
    intro q hq
    refine le_trans ?_ (h.2 q hq)
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right S
      (fun k _ e => sub k q e)))
  have eq : fanAbs N A V = fanAbs N (crowdEdges R) V := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun q hq => ?_
    simp [crowdEdges,R,S,hk,hq]
  rw [crowdBest,dite_eq_left (show (crowdCandidates N B).Nonempty from ⟨_,mem⟩),eq]
  exact Finset.le_sup' (fun R => fanAbs N (crowdEdges R) V) mem

theorem crowd_best_cont {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) {B : ℝ} (hb : 0 ≤ B) :
    ContinuousOn (fun t => crowdBest (2^n) B (velocity frequency (u t))) (Icc 0 T) := by
  have ne := crowd_empty ((2:ℝ)^n) hb
  simp only [crowdBest,dite_eq_left ne]
  exact ContinuousOn.finset_sup'_apply ne
    (f := fun R t => fanAbs (2^n) (crowdEdges R) (velocity frequency (u t)))
    (fun R _ => fan_abs_cont cut (crowdEdges R))

end PeriodicFlow
