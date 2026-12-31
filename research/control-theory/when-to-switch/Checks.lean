import SwitchNotebook

/-! Concrete uses of the notebook's claims. -/

open Real Filter Switching

/-- A push of 3 is unsafe every 1.62 time units. -/
example : ∃ u v, Motion 3 (fun _ => 1.62) u v ∧
    Tendsto (fun n => size u v (2 * n) 0) atTop atTop := by
  obtain ⟨T, hT, he, -, h⟩ := Notebook.minimum_stay (K := 3) (by norm_num)
  refine h 1.62 (by norm_num) (lt_of_not_ge fun hc => ?_)
  have := sinh_scale ((one_le_div hT).mpr hc) hT.le
  rw [he, div_mul_cancel₀ _ hT.ne'] at this
  have e : (1.62 / T) * (3 * T / 2) = 3 * 1.62 / 2 := by field_simp
  linarith [Notebook.push_three.1]

/-- It decays at a positive rate when each stay lasts at least 1.63. -/
example : 0 < rate 3 1.63 := (rate_pos (by norm_num)).mpr Notebook.push_three.2

/-- Zero-length stays are allowed for a weak push. -/
example {u v : ℕ → ℝ → ℝ} (h : Motion 2 (fun _ => 0) u v) :
    ∀ n, ∀ t ≥ 0, size u v n t ≤ size u v 0 0 :=
  Notebook.weak_push (by norm_num) le_rfl (fun _ => le_rfl) h
