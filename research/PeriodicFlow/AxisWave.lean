import PeriodicFlow.InitialSpectrum

/-! A coordinate sine at an arbitrary integer frequency. Its two signed
Fourier coefficients use the spatial average and the exp(i k·x) convention. -/

noncomputable section
namespace PeriodicFlow

def axisMode (k : RefGrid) (j : Fin 3) (z : ℂ) : Spectrum :=
  fun p => if p = k then EuclideanSpace.single j z else 0

def axisKey (i : Fin 3) (m : ℤ) : RefGrid := Pi.single i m

def axisWave (i j : Fin 3) (m : ℤ) (a : ℝ) : Spectrum :=
  axisMode (axisKey i m) j (↑a / (2 * Complex.I)) +
  axisMode (axisKey i (-m)) j (-(↑a / (2 * Complex.I)))

def axisSine (i j : Fin 3) (m : ℤ) (a : ℝ) (x : Fin 3 → ℝ) : RefSpace :=
  EuclideanSpace.single j (↑(a * Real.sin (m * x i)) : ℂ)

theorem axisMode_series (k : RefGrid) (j : Fin 3) (z : ℂ) :
    Summable fun p => ‖axisMode k j z p‖ := by
  apply summable_of_ne_finset_zero (s := {k})
  intro p hp
  simp only [Finset.mem_singleton] at hp
  simp [axisMode, hp]

end PeriodicFlow
