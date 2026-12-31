import SAIF.Coordinates

/-! # The exact change in the vector field

There is no linearization remainder. For each product we subtract its value at
the reference point and use one factor from each state. Keeping the unchanged
combination of binding terms together saves cancellation in the bounds.
-/

namespace SAIF.Tube

def col {α : Type} (b : Mat α) (j : Fin 5) : Row α := fun i => b i j

def along {α : Type} [Add α] [Mul α] (u : Row α) (b : Mat α) : Row α :=
  fun j => dot u (col b j)

def coeff {α : Type} [Add α] [Mul α] [Sub α] [Neg α]
    (dec eight leak gain free y z pair : α) (u : Row α) : Row α :=
  ![u 1 - u 0,
    u 3 - u 2 - u 1 + (u 4 - u 1) * free,
    -(u 2 * dec + eight * u 3 * z),
    -(gain * u 0 + dec * u 3 + eight * u 3 * pair),
    u 1 - leak * u 4 - (u 4 - u 1) * y]

theorem dot_along (u e : State) (b : Mat ℝ) :
    dot (along u b) e = dot u (mix b e) := by
  simp only [dot, along, mix, col]
  ring

theorem dot_sub (u v w : State) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply]
  ring

theorem dot_scale (r : ℝ) (u v : State) :
    dot (fun i => r * u i) v = r * dot u v := by
  simp only [dot]
  ring

theorem dot_scale_right (r : ℝ) (u v : State) :
    dot u (fun i => r * v i) = r * dot u v := by
  simp only [dot]
  ring

noncomputable section

def gain (v p : State) : ℝ := alpha * kappa * (kappa + p 3)⁻¹ * (kappa + v 3)⁻¹

def sec (L : ℝ) (v p u : State) : State :=
  coeff (3 / 100) 8 (6 / 5) (gain v p) (L - p 4) (v 1) (p 3) (v 2 + v 3 + p 3) u

/-- The quotient needs only positivity at the two states. -/
theorem secant (L : ℝ) (v p u : State) (hv : 0 < kappa + v 3)
    (hp : 0 < kappa + p 3) :
    dot u (rate L v - rate L p) = dot (sec L v p u) (v - p) := by
  have supply : alpha * kappa / (kappa + v 3) - alpha * kappa / (kappa + p 3) =
      -(gain v p * (v 3 - p 3)) := by
    unfold gain
    field_simp
    ring
  have supply' := sub_eq_iff_eq_add.mp supply
  norm_num [dot, sec, coeff, rate, supply']
  ring

theorem decompose (L h : ℝ) (v p vel u e : State) (B : Mat ℝ)
    (hv : 0 < kappa + v 3) (hp : 0 < kappa + p 3) (he : mix B e = v - p) :
    dot u ((fun i => h * rate L v i) - vel) -
      dot (fun j => h * along (sec L v p u) B j) e =
    dot u ((fun i => h * rate L p i) - vel) := by
  rw [dot_scale, dot_along, he, ← secant L v p u hv hp]
  simp only [dot_sub, dot_scale_right]
  ring

end
end SAIF.Tube
