import PeriodicFlow.FullRadius

open Filter Topology Real PeriodicFlow

example (c : ℝ) (hc : 1 < c) : ∀ᶠ a : ℝ in atTop, ∀ x : ℝ,
    0 ≤ x → x ≤ exp (-(a^2+a)/4 - 2) →
    ResidualCuts (fullLoss a ⌈c * fullScale a⌉₊) (fullCost a ⌈c * fullScale a⌉₊) 0 x :=
  full_accept_pos c hc

example : Tendsto (fun a => (minimumOrder (fun n =>
    ResidualCuts (fullLoss a n) (fullCost a n) 0 (exp (-(a^2)/4)/2)) : ℝ) / fullScale a)
    atTop (𝓝 1) :=
  full_radius_law

#print axioms full_radius_law
