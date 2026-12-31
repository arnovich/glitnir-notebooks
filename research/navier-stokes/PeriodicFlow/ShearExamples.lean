import PeriodicFlow.Separation

/-! Explicit unbounded witnesses on the upper edge of the region. -/
namespace PeriodicFlow

theorem ladder_edge {a : ℝ} (large : 15/2 ≤ a) :
    15/2 ≤ |a|+|1/a^2| ∧ |a|^2*|1/a^2| = 1 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) large
  refine ⟨large.trans ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg _))),?_⟩
  rw [abs_of_pos ha,abs_of_pos (by positivity : 0 < 1 / a^2)]
  field_simp

theorem ladder_unbounded (R : ℝ) :
    ∃ a b x : ℝ, R ≤ |a|+|b| ∧ 0 < x ∧
      (∀ w : Wind, SpatialPerturbation x w →
        NoBlowup (axisSine 0 1 1 a + axisSine 1 2 1 b + w)) ∧
      AllCubic (ladderCenter a b) (ladderResponse a b) (|a|+|b|) |a*b| := by
  let a := max R (15/2)
  let b := 1/a^2
  obtain ⟨big,high⟩ := ladder_edge (le_max_right R (15/2))
  obtain ⟨regular,reject⟩ := ladder_region big (by rw [high]; norm_num) high.le
  have large := (le_max_left R (15/2)).trans
    ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b)))
  exact ⟨a,b,Real.exp (-orderCeiling a b)/2,large,half_pos (Real.exp_pos _),
    regular _ (half_lt_self (Real.exp_pos _)),reject⟩

end PeriodicFlow
