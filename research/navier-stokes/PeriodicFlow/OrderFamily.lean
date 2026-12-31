import PeriodicFlow.OrderLimit
import PeriodicFlow.AxisSynthesis
import PeriodicFlow.ShellCriterion

/-! A physical neighborhood for each pair of real amplitudes. -/
namespace PeriodicFlow

theorem order_ball (a b : ℝ) {x : ℝ}
    (cert : RegularBall (axisWave 0 1 1 a + axisWave 1 2 1 b) x)
    (w : Wind) (hw : SpatialPerturbation x w) :
    NoBlowup (axisSine 0 1 1 a + axisSine 1 2 1 b + w) := by
  let A := axisWave 0 1 1 a
  let B := axisWave 1 2 1 b
  have ha := axis_data 0 1 1 a (by decide) (by decide)
  have hb := axis_data 1 2 1 b (by decide) (by decide)
  have dw : PhysicalData (coefficient w) :=
    ⟨coefficient_rapid hw.toSmoothWind, coefficient_real hw, coefficient_div hw, coefficient_mean hw⟩
  have fin {u : Spectrum} (h : PhysicalData u) : Summable fun k => ‖u k‖ := by
    simpa only [pow_zero, one_mul] using h.rapid 0
  have eq : field (A+B+coefficient w) = axisSine 0 1 1 a + axisSine 1 2 1 b + w := by
    rw [series_add (fin (ha.add hb)) (fin dw), series_add (fin ha) (fin hb), axis_synthesis,
      axis_synthesis, coefficient_inversion hw.toSmoothWind (fin dw)]
  have split : inverseWeight (A+B+coefficient w) - (A+B) = inverseWeight (coefficient w) := by
    have unit : ∀ k, (A+B) k ≠ 0 → frequency k = 1 := by
      intro k hk
      by_cases zero : A k = 0
      · have nz : B k ≠ 0 := by simpa [zero] using hk
        simpa using axis_support 1 2 1 b (by decide) k nz
      simpa using axis_support 0 1 1 a (by decide) k zero
    funext k
    rw [Pi.sub_apply, inverseWeight, Pi.add_apply, smul_add]
    by_cases zero : (A+B) k = 0
    · rw [zero, smul_zero, zero_add, sub_zero]; rfl
    rw [show (frequency k)⁻¹ • (A+B) k = (A+B) k by rw [unit k zero, inv_one, one_smul],
      add_sub_cancel_left]
    rfl
  rw [← eq]
  apply cert.regular ((ha.add hb).add dw)
  rw [split]
  exact hw.small

theorem order_family (a b : ℝ) {x : ℝ} (hx : x < Real.exp (-orderCeiling a b))
    (w : Wind) (hw : SpatialPerturbation x w) :
    NoBlowup (axisSine 0 1 1 a + axisSine 1 2 1 b + w) :=
  order_ball a b (order_limit a b hx) w hw

end PeriodicFlow
