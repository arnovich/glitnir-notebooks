import SAIFResources

/-! # Endpoint and specification checks -/

open Set SAIF

/-- At time zero the unloaded phase consists of a single point. -/
example : ∃ X, ResourceBounds 0 X := resources_at 0 (by norm_num)

/-- A switch at the final instant has a singleton loaded phase. -/
example : ∃ X, ResourceBounds 100 X := resources_at 100 (by norm_num)

/-- The bounds include nonintegral arrival times. -/
example : ∃ X, ResourceBounds (75 / 2) X := resources_at (75 / 2) (by norm_num)

/-- The original model budgets and peak hold together for each admissible time. -/
example (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 100) :
    ∃ X : ℝ → State, X 0 = 0 ∧ solves 0 0 τ X ∧ solves 2 τ 100 X ∧
      (∀ t ∈ Icc (0 : ℝ) 100, X t 1 ≤ 13 / 5 ∧ X t 2 + X t 3 ≤ 8) ∧
      (∫ t in (0 : ℝ)..100, control (X t)) ≤ 270 ∧
      (∫ t in (0 : ℝ)..100, (2 + X t 1)) ≤ 500 := by
  obtain ⟨X, run, _, cap, sum, _, act, syn, _⟩ := Notebook.any_switch τ hτ
  exact ⟨X, run.start, run.left, run.right, fun t ht => ⟨cap t ht, sum t ht⟩,
    act.trans (by norm_num), syn.trans (by norm_num)⟩
