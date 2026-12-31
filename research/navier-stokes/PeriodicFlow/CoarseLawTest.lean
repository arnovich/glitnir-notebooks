import PeriodicFlow.CoarseLaw

open Filter Topology PeriodicFlow

example :
    Tendsto (fun a : ℝ => (minimumOrder (fun r =>
      LadderCuts (|a|+|1/a^2|) (orderSize a (1/a^2) r)
        (|a| * orderAmp a (1/a^2) r) r 1 0) : ℝ) /
        (Real.exp (2*a) / (48*a^5))) atTop (𝓝 1) :=
  coarse_law

example : ∀ᶠ a : ℝ in atTop, ∀ n : ℕ,
    (n : ℝ) ≤ (99/100) * coarseScale a → ¬ CoarsePass a n :=
  coarse_reject (99/100) (by norm_num) (by norm_num)

example : ∀ᶠ a : ℝ in atTop, ∀ n : ℕ,
    (101/100) * coarseScale a ≤ (n : ℝ) → CoarsePass a n :=
  coarse_accept (101/100) (by norm_num)

example : Tendsto (fun a : ℝ => (minimumOrder (fun r =>
    LadderCuts (|a|+|1/a^2|) (orderSize a (1/a^2) r)
      (|a| * orderAmp a (1/a^2) r) r 1 (Real.exp (-orderCeiling a (1/a^2))/2)) : ℝ) /
       coarseScale a) atTop (𝓝 1) :=
  coarse_radius_law

#print axioms coarse_law
#print axioms coarse_radius_law
