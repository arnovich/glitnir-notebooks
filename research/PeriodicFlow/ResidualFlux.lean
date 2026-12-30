import PeriodicFlow.SimulationError

/-! A differentiable comparison path with its own forcing, and the nonlinear
increment relative to the velocity of that path. -/
noncomputable section
namespace PeriodicFlow
open Set

structure ResidualPath (T : ℝ) (z g : ℝ → Spectrum) : Prop where
  reg : Regular T z
  vel : Regular T (fun s => velocity frequency (z s))
  lap : Regular T (fun s k => frequency k ^ 2 • z s k)
  forcing : Regular T g
  eqn : ∀ k, ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt (fun t => z t k)
    (g s k - (frequency k ^ 2) • z s k) s

def residualDefect (z g : Spectrum) := flux refDirection (velocity frequency z) - g

theorem ResidualPath.residual {T : ℝ} {z g : ℝ → Spectrum} (hz : ResidualPath T z g) :
    Regular T (fun s => residualDefect (z s) (g s)) :=
  (hz.vel.accel refDirection ref_direction_unit).sub hz.forcing

theorem flux_increment {a b : Spectrum} (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) :
    mass (flux refDirection (a + b) - flux refDirection a) ≤
      mass a * mass b + mass b ^ 2 / 2 := by
  obtain ⟨sum, bound⟩ := mass_add _ _ ha hb
  have cmp := flux_difference (a + b) a ref_direction_unit sum ha
    (by rw [add_sub_cancel_left]; exact hb)
  rw [add_sub_cancel_left] at cmp
  linarith only [cmp, mul_le_mul_of_nonneg_right bound (mass_nonneg b)]

end PeriodicFlow
end
