import SAIF.Tube

/-! # Exact equations in difference coordinates

Replacing the first controller pool by the difference of the two pools
cancels the common interaction term. The order here is x, y, d, z₂, c.
-/

namespace SAIF.Tube
open Set
noncomputable section

def coord (p : State) : State := ![p 0, p 1, p 2 - p 3, p 3, p 4]

def rate (L : ℝ) (v : State) : State :=
  ![alpha * kappa / (kappa + v 3) - v 0,
    v 0 - v 1 - (v 1 * (L - v 4) - v 4),
    2 - v 1 - 3 / 100 * v 2,
    v 1 - 8 * (v 2 + v 3) * v 3 - 3 / 100 * v 3,
    v 1 * (L - v 4) - 6 / 5 * v 4]

theorem rate_coord (L : ℝ) (p : State) : coord (field L p) = rate L (coord p) := by
  funext i
  fin_cases i <;> norm_num [coord, rate, field, flux, control] <;> ring

theorem coord_deriv {L a b : ℝ} {X : ℝ → State} (h : solves L a b X)
    {t : ℝ} (ht : t ∈ Icc a b) (i : Fin 5) :
    HasDerivWithinAt (fun s => coord (X s) i) (rate L (coord (X t)) i) (Icc a b) t := by
  rw [← rate_coord]
  have d := hasDerivWithinAt_pi.mp (h t ht)
  fin_cases i
  · exact d 0
  · exact d 1
  · exact (d 2).sub (d 3)
  · exact d 3
  · exact d 4

end
end SAIF.Tube
