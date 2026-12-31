import Mathlib.Analysis.ODE.ExistUnique

/-! # A bounded flow on a finite interval

If the field has speed at most $M$, a ball of radius $M(b-a)$ about the
initial point suffices for Picard–Lindelöf on the entire interval $[a,b]$.
-/

namespace SAIF
open Set Metric
open scoped NNReal

/-- A bounded Lipschitz field admits a solution from any initial state. -/
theorem bounded_flow (f : (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (K : ℝ≥0) (lip : LipschitzWith K f) (M : ℝ≥0) (bound : ∀ x, ‖f x‖ ≤ (M : ℝ))
    (a b : ℝ) (hab : a ≤ b) (p : Fin 5 → ℝ) :
    ∃ X : ℝ → Fin 5 → ℝ, X a = p ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt X (f (X t)) (Icc a b) t := by
  let start : Icc a b := ⟨a, le_rfl, hab⟩
  let radius : ℝ≥0 := ⟨M * (b - a), mul_nonneg M.2 (sub_nonneg.mpr hab)⟩
  have h : IsPicardLindelof (fun _ : ℝ => f) start p radius 0 M K := {
    lipschitzOnWith _ _ := lip.lipschitzOnWith
    continuousOn _ _ := continuousOn_const
    norm_le _ _ x _ := bound x
    mul_max_le := by
      simp [start, max_eq_left (sub_nonneg.mpr hab)]
      exact le_rfl
  }
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

end SAIF
