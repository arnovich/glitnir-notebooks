import SAIF.Budgets
import SAIF.Pool
import SAIF.Switch

/-! # Existence, uniqueness and resource bounds

Start all five variables at zero and allow one change in binding capacity.
The resource estimates follow from the differential equations themselves.
No approximation to a trajectory or assumption about recovery is needed.
-/

namespace SAIF
open Set

/-- All of these bounds hold simultaneously for a single physical solution. -/
structure ResourceBounds (τ : ℝ) (X : ℝ → State) : Prop where
  run : Run τ X
  before : ∀ t ∈ Icc (0 : ℝ) τ, physical 0 (X t)
  after : ∀ t ∈ Icc τ (100 : ℝ), physical 2 (X t)
  nonnegative : ∀ t ∈ Icc (0 : ℝ) 100, ∀ i, 0 ≤ X t i
  denominator : ∀ t ∈ Icc (0 : ℝ) 100, kappa ≤ kappa + X t 3
  material : ∀ t ∈ Icc (0 : ℝ) 100, bounded (X t)
  controller : ∀ t ∈ Icc (0 : ℝ) 100, pool (X t)
  supply : ∀ t ∈ Icc (0 : ℝ) 100, control (X t) ≤ 4
  actuation : (∫ t in (0 : ℝ)..100, control (X t)) ≤ 1306 / 5
  synthesis : (∫ t in (0 : ℝ)..100, (2 + X t 1)) ≤ 420
  unique : ∀ Y : ℝ → State, Run τ Y → (∀ t ∈ Icc (0 : ℝ) 100, 0 < kappa + Y t 3) →
    EqOn X Y (Icc 0 100)

/-- The same ceilings apply at every switch time in the interval. -/
theorem resources_at (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 100) :
    ∃ X : ℝ → State, ResourceBounds τ X := by
  obtain ⟨X, run, before, after⟩ := physical_run hτ
  have nn : ∀ t ∈ Icc (0 : ℝ) 100, ∀ i, 0 ≤ X t i :=
    across (τ := τ) (fun t ht i => (before t ht i).1) (fun t ht i => (after t ht i).1)
  have bd₀ := bounds_phase (by norm_num : (0 : ℝ) ≤ 2) run.left before
    (by rw [run.start]; norm_num [bounded])
  have bd₂ := bounds_phase le_rfl run.right after (bd₀ τ ⟨hτ.1, le_rfl⟩)
  have bd := across (P := fun t => bounded (X t)) bd₀ bd₂
  have ctrl₀ := pool_phase run.left before bd₀
    (by rw [run.start]; norm_num [pool, weighted])
  have ctrl₂ := pool_phase run.right after bd₂ (ctrl₀ τ ⟨hτ.1, le_rfl⟩)
  obtain ⟨supply, cost⟩ := budgets hτ run nn (fun t ht => (bd t ht).2.1)
    (fun t ht => (bd t ht).2.2)
  exact ⟨X, run, before, after, nn,
    fun t ht => le_add_of_nonneg_right (nn t ht 3), bd,
    across (P := fun t => pool (X t)) ctrl₀ ctrl₂,
    fun t ht => (control_range (nn t ht 3)).2.trans (by norm_num [alpha]),
    supply, cost, fun _ hy => run_unique hτ run hy
      (fun t ht => add_pos_of_pos_of_nonneg kappa_pos (nn t ht 3))⟩

end SAIF
