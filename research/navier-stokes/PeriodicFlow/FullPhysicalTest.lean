import PeriodicFlow.FullPhysical

open PeriodicFlow Filter Real

example : ∀ᶠ a : ℝ in atTop, ∀ w : Wind,
    SpatialPerturbation (exp (-(a^2)/4)/2) w →
    NoBlowup (axisSine 0 1 1 a + axisSine 1 2 1 (1/a^2) + w) := full_physical

example {a x : ℝ} (ha : 0 ≤ a) (n : ℕ) (large : exp (-(a^2)/4) < x) :
    ¬ FullAt a x n := by
  intro pass
  exact large.not_ge (full_radius_ceiling ha ((exp_pos _).trans large).le pass)

example (a u v : ℝ) :
    (∫ t in u..v, mass (residualDefect (fullPath a 0 t) (stripSource a 0 t))) =
    fullLoss a 0 v - fullLoss a 0 u := full_loss_exact a 0 u v

#print axioms PeriodicFlow.full_physical
