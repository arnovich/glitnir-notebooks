import PeriodicFlow.ExactEstimator
namespace PeriodicFlow
open Real Filter Topology
example : Tendsto (fun a =>
    (minimumOrder (exactControl a) : ℝ) / a) atTop
    (𝓝 (sobolevConstant / log sobolevConstant)) :=
  exact_estimator_law
example : Tendsto (fun a =>
    (minimumOrder (fourierControl a) : ℝ) / a) atTop
    (𝓝 (sobolevConstant / log sobolevConstant)) :=
  exact_fourier_law
#print axioms exact_fourier_law
end PeriodicFlow
