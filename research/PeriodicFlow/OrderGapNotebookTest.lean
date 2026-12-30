import PeriodicFlow.OrderGapNotebook

open PeriodicFlow.Notebooks PeriodicFlow

example (factor : ℝ) :
    ∀ᶠ a : ℝ in Filter.atTop,
      factor < (minimumOrder (CoarseAt a (coarseRadius a)) : ℝ) /
        minimumOrder (FullAt a (coarseRadius a)) :=
  orders_exceed factor

example :
    Filter.Tendsto (fun a =>
      (minimumOrder (CoarseAt a 0) : ℝ) / minimumOrder (FullAt a 0) /
        (Real.exp (2*a)*Real.log a / (12*a^7))) Filter.atTop (nhds 1) :=
  orders_zero

#print axioms orders_exceed
#print axioms orders_zero
