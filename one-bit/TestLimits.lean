import OneBitLimits
open MissingBit OneBitLimits
#check prefix_eq
#check Trial.threshold_iff
#check Trial.separated
#check Trial.after_switch
#check Trial.tradeoff
#check latest
#check noise_limit
#check Trial.midpoint_works
#check Trial.cutoff_iff
#check limits
#check limits_early
#check radius_by_34
#check radius_from_385

example (θ : ℝ) : cutoff θ θ = true := by simp [cutoff]

example {p : Plant} {x₀ : State} {α τ T : ℝ} (P : Trial p x₀ α τ T) (choose : ℝ → Bool) :
    ¬ P.Robust (P.gap / 2) choose 4 25 := by
  intro h
  linarith [P.separated le_rfl (by norm_num) h]

example : ¬ Uniform 2 0 4 := fun h => lt_irrefl _ (limits le_rfl h).1

example : ¬ Uniform (39 / 10) 0 4 := fun h => lt_irrefl _ (limits le_rfl h).2.1

example : ¬ Uniform (587 / 200) 0 3 := fun h => lt_irrefl _ (limits_early le_rfl h).2.1

example : ¬ AdaptiveTime (183 / 500) 4 := fun h => lt_irrefl _ (radius (by norm_num) h)

example : ¬ AdaptiveTime (579 / 2000) 3 := fun h => lt_irrefl _ (radius_early (by norm_num) h)

example : ¬ Uniform (17 / 5) (44 / 125) 4 :=
  fun h => lt_irrefl _ (radius_by_34 (by norm_num) h le_rfl)

example : ¬ Uniform (77 / 20) (123 / 500) 4 :=
  fun h => lt_irrefl _ (radius_from_385 (by norm_num) h le_rfl)

example : ¬ Uniform (343 / 100) (707 / 2000) 4 :=
  fun h => lt_irrefl _ (radius_by_343 (by norm_num) h le_rfl)

example : ¬ Uniform (49 / 20) (2119 / 10000) 3 :=
  fun h => lt_irrefl _ (radius_by_245 (by norm_num) h le_rfl)
