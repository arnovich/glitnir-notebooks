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

/-- Combine two estimates that both include the common endpoint. -/
theorem across {τ : ℝ} {P : ℝ → Prop} (h₀ : ∀ t ∈ Icc (0 : ℝ) τ, P t)
    (h₂ : ∀ t ∈ Icc τ 100, P t) : ∀ t ∈ Icc (0 : ℝ) 100, P t := by
  intro t ht
  rcases le_total t τ with h | h
  · exact h₀ t ⟨ht.1, h⟩
  · exact h₂ t ⟨h, ht.2⟩

end SAIF
