import PeriodicFlow.RatField
import PeriodicFlow.AxisSynthesis
import PeriodicFlow.ShellCriterion

/-! Read the four signed axial rows as two physical sine waves.
Retaining additional modes with zero initial coefficients is allowed. -/
namespace PeriodicFlow

def shearRows (a b : ℚ) (k : RefGrid) : QVec :=
  if k = ![1,0,0] then ![0,a/2,0]
  else if k = ![-1,0,0] then ![0,-a/2,0]
  else if k = ![0,1,0] then ![0,0,b/2]
  else if k = ![0,-1,0] then ![0,0,-b/2]
  else 0

private theorem sine_coeff (a : ℚ) :
    (↑(a : ℝ) : ℂ) / (2 * Complex.I) = -Complex.I * ((a : ℂ) / 2) := by
  rw [Complex.ofReal_ratCast, div_mul_eq_div_div, div_eq_mul_inv _ Complex.I, Complex.inv_I]
  ring

private theorem shear_modes (a b : ℚ) :
    qVel (shearRows a b) = axisWave 0 1 1 a + axisWave 1 2 1 b := by
  funext k
  simp only [qVel, Pi.add_apply, axisWave, axisMode, sine_coeff,
    show axisKey 0 1 = ![1,0,0] by decide +kernel,
    show axisKey 0 (-1) = ![-1,0,0] by decide +kernel,
    show axisKey 1 1 = ![0,1,0] by decide +kernel,
    show axisKey 1 (-1) = ![0,-1,0] by decide +kernel]
  by_cases hk : k ∈ ({![1,0,0],![-1,0,0],![0,1,0],![0,-1,0]} : Finset RefGrid)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp +decide [shearRows] <;> ext j <;> fin_cases j <;>
      norm_num [oddVec, EuclideanSpace.single] <;> ring
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [shearRows, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]

theorem table_modes (A : QTable) (a b : ℚ)
    (incl : ∀ k ∈ ({![1,0,0],![-1,0,0],![0,1,0],![0,-1,0]} : Finset RefGrid), k ∈ A.keys)
    (rows : ∀ k ∈ A.keys, A.val k = shearRows a b k) :
    qVel A.val = axisWave 0 1 1 a + axisWave 1 2 1 b := by
  have eq : A.val = shearRows a b := by
    funext k
    by_cases hk : k ∈ A.keys
    · exact rows k hk
    have off := mt (incl k) hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at off
    simp [A.off k hk, shearRows, off.1, off.2.1, off.2.2.1, off.2.2.2]
  rw [eq, shear_modes]

theorem table_sine (A : QTable) (a b : ℚ)
    (incl : ∀ k ∈ ({![1,0,0],![-1,0,0],![0,1,0],![0,-1,0]} : Finset RefGrid), k ∈ A.keys)
    (rows : ∀ k ∈ A.keys, A.val k = shearRows a b k) :
    field (qVel A.val) = axisSine 0 1 1 a + axisSine 1 2 1 b := by
  have summable (i j : Fin 3) (z : ℝ) : Summable fun k => ‖axisWave i j 1 z k‖ := by
    unfold axisWave
    exact (mass_add _ _ (axisMode_series _ _ _) (axisMode_series _ _ _)).1
  rw [table_modes A a b incl rows, series_add (summable _ _ _) (summable _ _ _),
    axis_synthesis, axis_synthesis]

end PeriodicFlow
