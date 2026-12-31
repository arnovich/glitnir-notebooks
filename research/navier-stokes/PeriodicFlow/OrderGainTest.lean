import PeriodicFlow.OrderGain

open Filter Topology Real PeriodicFlow

example : Tendsto (fun a =>
    (minimumOrder (CoarseAt a (coarseRadius a)) : ℝ) / minimumOrder (FullAt a (coarseRadius a)) /
    (exp (2*a)*log a / (12*a^7))) atTop (𝓝 1) :=
  common_radius_ratio

example : Tendsto (fun a =>
    (minimumOrder (CoarseAt a (coarseRadius a)) : ℝ) / minimumOrder (FullAt a (coarseRadius a)))
    atTop atTop :=
  common_radius_diverges

#print axioms common_radius_ratio
#print axioms common_radius_diverges
example : Tendsto (fun a => log (fullRadius a / coarseRadius a) /
    (exp (2*a)/(24*a^4))) atTop (𝓝 1) :=
  radius_log_gain

#print axioms radius_gain_limit
