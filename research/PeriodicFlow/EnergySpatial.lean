import PeriodicFlow.EnergySpatialPoint
import PeriodicFlow.PeriodicIntegral

/-! The local difference estimate integrated over a periodic cell. -/

namespace PeriodicFlow
open MeasureTheory

/-- Two arbitrary smooth periodic divergence-free velocity slices satisfy the
energy comparison. There are no assumptions on their Fourier coefficients. -/
theorem energy_spatial {u v : Wind} {p q : Scalar} (hu : Slice u p) (hv : Slice v q)
    (b : Place) (M : ℝ) (hb : ∀ x ∈ cell b, ‖u x‖ + ‖v x‖ ≤ M) :
    (∫ x in cell b, 2 * inner ℝ (u x - v x) (rhs u p x - rhs v q x)) ≤
      (6 * M ^ 2) * ∫ x in cell b, ‖u x - v x‖ ^ 2 := by
  let d := fun x => ∑ j : Fin 3,
    deriv (fun s : ℝ => energyFlux u v p q (x + s • Pi.single j 1) j) 0
  have hd : Continuous d := continuous_divergence _ (energyFlux_smooth hu hv)
  have hz : (∫ x in cell b, d x) = 0 :=
    periodic_integral b _ (energyFlux_smooth hu hv) (energyFlux_periodic hu hv)
  have hw := hu.smooth.continuous.sub hv.smooth.continuous
  have hl : Continuous (fun x => 2 * inner ℝ (u x - v x) (rhs u p x - rhs v q x)) :=
    continuous_const.mul (hw.inner (hu.continuous_rhs.sub hv.continuous_rhs))
  have hi : IntegrableOn (fun x => 2 * d x) (cell b) volume :=
    (continuous_const.mul hd).integrableOn_Icc
  have hj : IntegrableOn (fun x => (6 * M ^ 2) * ‖u x - v x‖ ^ 2) (cell b) volume :=
    (continuous_const.mul (hw.norm.pow 2)).integrableOn_Icc
  refine (setIntegral_mono_on hl.integrableOn_Icc (hi.add hj) measurableSet_Icc
    (fun x hx => energy_spatial_point hu hv x M (hb x hx))).trans_eq ?_
  change (∫ x in cell b, 2 * d x + (6 * M ^ 2) * ‖u x - v x‖ ^ 2) = _
  rw [integral_add hi hj, integral_const_mul, integral_const_mul, hz, mul_zero, zero_add]

end PeriodicFlow
