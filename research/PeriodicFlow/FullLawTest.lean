import PeriodicFlow.FullLaw

open Real Filter Topology PeriodicFlow

example : Tendsto (fun a : ℝ =>
    (minimumOrder (FullPass a) : ℝ) / (a^2 / (4 * log a))) atTop (𝓝 1) := full_law

example : ∀ᶠ a : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ (3/4) * fullScale a →
    ¬ ResidualCuts (fullLoss a n) (fullCost a n) 0 0 :=
  full_reject _ (by norm_num) (by norm_num)

example : ∀ᶠ a : ℝ in atTop, FullPass a (minimumOrder (FullPass a)) := full_minimum

example (a : ℝ) (t : ℝ) : lastAction a 0 1 t = - (a/2 * exp (-t) * (1/a^2 * exp (-t))) := by
  norm_num [lastAction,shearAction,signedTerm,walk,walkSign]

example (a : ℝ) (t : ℝ) : lastAction a 0 (-1) t = a/2 * exp (-t) * (1/a^2 * exp (-t)) := by
  norm_num [lastAction,shearAction,signedTerm,walk,walkSign]

#print axioms PeriodicFlow.full_law
