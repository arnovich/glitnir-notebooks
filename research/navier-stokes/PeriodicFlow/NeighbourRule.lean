import PeriodicFlow.NeighbourVariable

/-! Absorption of two kinds of neighbouring exchanges into the
weighted viscous term. The signs of x and y are unrestricted. -/
namespace PeriodicFlow

def NeighbourRule : Prop :=
  ∀ d p c x y : ℝ, 0 < d → 0 ≤ p → 0 ≤ c →
    x^2 ≤ 40000*c*p → y^2 ≤ d^2*p^2 → d*(x+y-2*d*p) ≤ 10000*c

theorem neighbour_rule : NeighbourRule := by
  intro d p c x y hd hp hc inner outer
  have far : y ≤ d*p := by
    refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
    rwa [sq_abs, mul_pow]
  rcases hp.eq_or_lt with h | h
  · subst p
    have z : x = 0 := by nlinarith only [inner, sq_nonneg x]
    linarith only [mul_le_mul_of_nonneg_left far hd.le, hc, congrArg (fun r => d*r) z]
  apply le_of_mul_le_mul_right _ h
  linarith only [inner, sq_nonneg (x-2*d*p), mul_le_mul_of_nonneg_left far
    (mul_nonneg hd.le h.le)]

end PeriodicFlow
