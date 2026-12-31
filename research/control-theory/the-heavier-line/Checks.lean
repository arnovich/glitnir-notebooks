import GridNotebook

/-! Concrete uses of the notebook's claims. -/

open Real Upgrade

/-- At load 1.95, with unit inertia and damping, doubling the line from `b` to the sink
stops every motion from settling. -/
example {θ ω : ℝ → Phases} (h : Swing ![1, 1, 1, 2] 1.95 1 1 θ ω) : ¬ Settles θ := by
  have e : (![1, 1, 1, 2] : Lines) = Function.update (1 : Lines) 3 2 := by
    ext j; fin_cases j <;> simp [Function.update]
  exact (Notebook.paradox (P := 1.95) (by norm_num) (by norm_num) (fun _ => one_pos) one_pos).2
    3 2 le_rfl θ ω (e ▸ h)

/-- Such motions exist from every start. -/
example (θ₀ ω₀ : Phases) : ∃ θ ω, Swing ![1, 1, 1, 2] 1.95 1 1 θ ω ∧ θ 0 = θ₀ ∧ ω 0 = ω₀ :=
  swing_exists _ _ _ _ _ _

/-- A weaker line lowers the limit as well. -/
example : ∃ M < 2, IsGreatest (carried (Function.update 1 0 (1 / 2))) M :=
  Notebook.any_change 0 (by norm_num)
