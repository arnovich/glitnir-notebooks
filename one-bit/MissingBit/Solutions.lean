import MissingBit.Existence
import MissingBit.Inputs
import MissingBit.Physical
import MissingBit.Regulation

/-! # The initial value problem and exact replay

A run solves the original integral equations on their natural domain.
The power is taken on nonnegative enzyme values and the removal
denominator must be defined. No box bounds or success conditions are
built into the definition.
-/

namespace MissingBit
open Set

/-- A trajectory on the domain of the two nonlinear terms. -/
structure Run (p : Plant) (d : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x₀ : State) (x : ℝ → State)
    : Prop extends IntegralSolution (rhs p d u) x₀ x where
  enzyme : ∀ t ∈ horizon, 0 ≤ x t 2
  defined : ∀ t ∈ horizon, 1 + p.k * x t 3 ≠ 0

variable {p : Plant} {d : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x₀ : State} {x y : ℝ → State}

theorem Run.bounds (h : Run p d u x₀ x) (hd : Demand d) (hu : Policy u) (hi : Initial x₀) :
    ∀ t ∈ horizon, Physical (x t) :=
  physical_of_solution p hd hu hi h.toIntegralSolution h.enzyme h.defined

private theorem Run.clipped_solution (h : Run p d u x₀ x) (hd : Demand d) (hu : Policy u)
    (hi : Initial x₀) : IntegralSolution (clipped p d u) x₀ x :=
  h.toIntegralSolution.transfer (fun t ht => by rw [clipped, clip_eq (h.bounds hd hu hi t ht)])

theorem Run.unique (h : Run p d u x₀ x) (k : Run p d u x₀ y) (hd : Demand d) (hu : Policy u)
    (hi : Initial x₀) : EqOn x y horizon :=
  integral_unique _ (clipped_lipschitz p hd hu) (clipped_integrable p hd hu)
    (h.clipped_solution hd hu hi) (k.clipped_solution hd hu hi)

/-- Existence and uniqueness concern only values in the observation interval. -/
theorem well_posed (p : Plant) (hd : Demand d) (hu : Policy u) (hi : Initial x₀) :
    ∃ x, Run p d u x₀ x ∧ ∀ y, Run p d u x₀ y → EqOn x y horizon := by
  obtain ⟨x, h, hp⟩ := plant_exists p hd hu hi
  have hr : Run p d u x₀ x :=
    ⟨h, fun t ht => (hp t ht 2).1, fun t ht =>
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.hk.1 (hp t ht 3).1)).ne'⟩
  exact ⟨x, hr, fun _ k => hr.unique k hd hu hi⟩

/-- For a known demand, record the feedback output as a function of time.
The same trajectory solves the scheduled problem, and it is unique there. -/
theorem Run.replay (h : Run p d regulator x₀ x) (hd : Demand d) (hi : Initial x₀) :
    ∃ v, Schedule v ∧ Run p d (fixed v) x₀ x ∧ ∀ y, Run p d (fixed v) x₀ y → EqOn x y horizon := by
  let v t := regulator t (x t 3)
  have hv : Schedule v := ⟨regulator_policy.meas _ (h.toIntegralSolution.coord 3).cont,
    fun t ht => regulator_policy.bound t ht _⟩
  have hr : Run p d (fixed v) x₀ x :=
    ⟨h.toIntegralSolution.transfer (fun _ _ => rfl), h.enzyme, h.defined⟩
  exact ⟨v, hv, hr, fun _ k => hr.unique k hd hv.policy hi⟩

/-- One policy regulates every admissible demand and can be replayed for each one. -/
theorem feedback_and_replay (p : Plant) (hd : Demand d) (hi : Initial x₀) :
    ∃ x, Run p d regulator x₀ x ∧ Band x 3 25 ∧
      (∀ y, Run p d regulator x₀ y → EqOn x y horizon) ∧
      ∃ v, Schedule v ∧ Run p d (fixed v) x₀ x ∧ ∀ y, Run p d (fixed v) x₀ y → EqOn x y horizon := by
  obtain ⟨x, h, unique⟩ := well_posed p hd regulator_policy hi
  exact ⟨x, h, regulates p hd hi h.toIntegralSolution (h.bounds hd regulator_policy hi),
    unique, h.replay hd hi⟩

end MissingBit
