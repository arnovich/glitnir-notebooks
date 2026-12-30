import PeriodicFlow.AxisWave
import PeriodicFlow.TimeField

/-! Reconstruction with the same frequency normalization used for the physical PDE. -/

namespace PeriodicFlow

theorem axis_mode_field (k : RefGrid) (j : Fin 3) (z : ℂ) (x : Fin 3 → ℝ) :
    field (axisMode k j z) x = refCharacter k x • EuclideanSpace.single j z := by
  rw [field, tsum_eq_single k]
  · simp [axisMode]
  intro p hp
  simp [axisMode, hp]

private theorem axis_phase (i : Fin 3) (m : ℤ) (x : Fin 3 → ℝ) :
    refCharacter (axisKey i m) x = Complex.exp (↑((m:ℝ) * x i) * Complex.I) := by
  rw [refCharacter, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [axisKey]
  intro l _ hl
  simp [axisKey, hl]

private theorem axis_modes (i j : Fin 3) (m : ℤ) (z : ℂ) (x : Fin 3 → ℝ) :
    field (axisMode (axisKey i m) j z + axisMode (axisKey i (-m)) j (-z)) x =
      refCharacter (axisKey i m) x • EuclideanSpace.single j z +
      refCharacter (axisKey i (-m)) x • EuclideanSpace.single j (-z) := by
  rw [← axis_mode_field, ← axis_mode_field]
  simp only [field, Pi.add_apply, smul_add]
  exact (field_series (axisMode_series _ _ _) x).tsum_add
    (field_series (axisMode_series _ _ _) x)

theorem axis_synthesis (i j : Fin 3) (m : ℤ) (a : ℝ) :
    field (axisWave i j m a) = axisSine i j m a := by
  funext x
  rw [axisWave, axis_modes, axis_phase, axis_phase, Int.cast_neg, neg_mul,
    Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I]
  apply PiLp.ext
  intro l
  by_cases hl : l = j
  · simp [hl, axisSine, EuclideanSpace.single]
    field_simp
    ring
  simp [hl, axisSine, EuclideanSpace.single]

end PeriodicFlow
