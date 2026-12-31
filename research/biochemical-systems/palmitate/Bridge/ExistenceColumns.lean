module

public import Bridge.Columns
public import Bridge.Existence

/-!
# Solutions for the combined reaction columns

The growth estimate for the sum of all concentrations uses unit weights.
For a solution in the species coordinates, differentiating a fixed linear
observable recovers exactly the column sum at its chosen weights.
-/

@[expose] public section
noncomputable section
namespace Bridge
open Set

/-- The species ODE obtained by testing against each coordinate. -/
def field (F : System) (x : X) (i : Species) := F (coord i) x

variable {F : System} {x₀ : X} {z y : ℝ → X} {T : ℝ}

theorem Regular.field_smooth (hf : Regular F) (x : X) (hx : 0 ≤ x) :
    ContDiffAt ℝ 1 (field F) x :=
  contDiffAt_pi.mpr fun i => hf.smooth (coord i) x hx

/-- Every nonnegative starting vector yields a solution on any finite
forward window. The argument works from arbitrary initial enzyme totals. -/
theorem Regular.solution (hf : Regular F) (hx : 0 ≤ x₀) (hT : 0 ≤ T) :
    ∃ z : ℝ → X, z 0 = x₀ ∧ ∀ t ∈ Icc 0 T,
      0 ≤ z t ∧ HasDerivWithinAt z (field F (z t)) (Icc 0 T) t := by
  obtain ⟨K, hK, growth⟩ := hf.growth
  refine nonnegative_exists (w := 1) hf.field_smooth hf.inward (fun _ => le_rfl) hK ?_ hx hT
  intro x hx'
  change total 1 (fun i => F (coord i) x) ≤ _
  rw [hf.project]
  simpa only [Pi.one_apply, one_mul] using growth x hx'

/-- The equations determine all species throughout the requested window. -/
theorem Regular.unique (hf : Regular F)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ HasDerivWithinAt z (field F (z t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, 0 ≤ y t ∧ HasDerivWithinAt y (field F (y t)) (Icc 0 T) t)
    (heq : z 0 = y 0) : EqOn z y (Icc 0 T) :=
  nonnegative_unique hf.field_smooth hz hy heq

/-- The exact derivative of any fixed linear observable of a solution. -/
theorem Regular.deriv_total (hf : Regular F) {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (field F (z t)) s t) (w : X) :
    HasDerivWithinAt (fun u => total w (z u)) (F w (z t)) s t := by
  rw [← hf.project w (z t)]
  exact HasDerivWithinAt.fun_sum (A := fun i u => w i * z u i)
    (fun i _ => (hasDerivWithinAt_pi.mp hz i).const_mul (w i))

end Bridge
