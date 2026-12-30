import SAIF.Existence
import SAIF.Invariant
import SAIF.Regularity
import SAIF.Uniqueness

/-! # Joining two physical trajectories

First solve the bounded extension of each phase. Invariance makes the
projection an identity on the solution. A switch increases the permitted
capacity without changing any of the five coordinates.
-/

namespace SAIF
open Set

/-- A solution of the original equations exists for any physical initial state. -/
theorem physical_flow {L a b : ℝ} (hL : 0 ≤ L) (hab : a ≤ b) {p : State}
    (hp : physical L p) :
    ∃ X : ℝ → State, X a = p ∧ solves L a b X ∧ ∀ t ∈ Icc a b, physical L (X t) := by
  obtain ⟨K, M, lip, bound⟩ := clipped_regular hL
  obtain ⟨X, start, diff⟩ := bounded_flow _ K lip M bound a b hab p
  have inside := box_invariant hL (start.symm ▸ hp : physical L (X a)) diff
  refine ⟨X, start, ?_, inside⟩
  intro t ht
  simpa only [clip_id (inside t ht)] using diff t ht

/-- A change to a larger capacity preserves admissibility at the switching time. -/
private theorem larger_box {p : State} (h : physical 0 p) : physical 2 p := by
  intro i
  refine ⟨(h i).1, (h i).2.trans ?_⟩
  fin_cases i <;> norm_num [upper, alpha]

private theorem solves.congr {L a b : ℝ} {X Y : ℝ → State} (h : solves L a b X)
    (same : EqOn Y X (Icc a b)) : solves L a b Y := by
  intro t ht
  rw [same ht]
  exact (h t ht).congr same (same ht)

/-- One continuous state with phase-specific derivatives, including the two endpoints. -/
theorem physical_run {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 100) :
    ∃ X : ℝ → State, Run τ X ∧ (∀ t ∈ Icc 0 τ, physical 0 (X t)) ∧
      ∀ t ∈ Icc τ 100, physical 2 (X t) := by
  have ini : physical 0 0 := fun i => ⟨le_rfl, upper_nonneg le_rfl i⟩
  obtain ⟨A, zero, sa, pa⟩ := physical_flow le_rfl hτ.1 ini
  obtain ⟨B, join, sb, pb⟩ := physical_flow (by norm_num : (0 : ℝ) ≤ 2) hτ.2
    (larger_box (pa τ ⟨hτ.1, le_rfl⟩))
  let X : ℝ → State := fun t => if t ≤ τ then A t else B t
  have xa : EqOn X A (Icc 0 τ) := fun _ ht => ite_eq_left ht.2
  have xb : EqOn X B (Icc τ 100) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hl
    · subst t
      exact (ite_eq_left le_rfl).trans join.symm
    · exact ite_eq_right hl.not_ge
  refine ⟨X, ⟨(xa (left_mem_Icc.mpr hτ.1)).trans zero, sa.congr xa, sb.congr xb⟩,
    ?_, ?_⟩
  · intro t ht
    rw [xa ht]
    exact pa t ht
  · intro t ht
    rw [xb ht]
    exact pb t ht

/-- Combine two estimates that both include the common endpoint. -/
theorem across {τ : ℝ} {P : ℝ → Prop} (h₀ : ∀ t ∈ Icc (0 : ℝ) τ, P t)
    (h₂ : ∀ t ∈ Icc τ 100, P t) : ∀ t ∈ Icc (0 : ℝ) 100, P t := by
  intro t ht
  rcases le_total t τ with h | h
  · exact h₀ t ⟨ht.1, h⟩
  · exact h₂ t ⟨h, ht.2⟩

/-- Uniqueness only requires positivity of the denominator along the two paths. -/
theorem run_unique {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 100) {X Y : ℝ → State}
    (hx : Run τ X) (hy : Run τ Y)
    (px : ∀ t ∈ Icc (0 : ℝ) 100, 0 < kappa + X t 3)
    (py : ∀ t ∈ Icc (0 : ℝ) 100, 0 < kappa + Y t 3) : EqOn X Y (Icc 0 100) := by
  have left := Icc_subset_Icc (le_refl (0 : ℝ)) hτ.2
  have right := Icc_subset_Icc hτ.1 (le_refl (100 : ℝ))
  have a := phase_unique hx.left hy.left (hx.start.trans hy.start.symm)
    (fun t ht => px t (left ht)) (fun t ht => py t (left ht)) (field_lip 0)
  have b := phase_unique hx.right hy.right (a (right_mem_Icc.mpr hτ.1))
    (fun t ht => px t (right ht)) (fun t ht => py t (right ht)) (field_lip 2)
  exact fun _ ht => across (P := fun t => X t = Y t) (fun _ h => a h) (fun _ h => b h) _ ht

end SAIF
