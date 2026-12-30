import PeriodicFlow.Lattice

/-! Reconstruction and compatibility of the initial reference in the spatial variables.
The lattice is ℤ³, with the torus of side 2π and spatial-average Fourier coefficients. -/

noncomputable section
namespace PeriodicFlow

theorem ref_length_add (k p : Fin 3 → ℤ) :
    ‖refVector k‖ ≤ ‖refVector p‖ + ‖refVector (k-p)‖ := by
  simpa only [← ref_add, add_sub_cancel] using norm_add_le (refVector p) (refVector (k-p))

theorem ref_length_zero (k : Fin 3 → ℤ) : ‖refVector k‖ = 0 ↔ k = 0 := by
  rw [norm_eq_zero]
  constructor
  · intro h
    funext j
    have := congrArg (fun z : RefSpace => z j) h
    simpa [refVector] using this
  · rintro rfl
    ext j
    simp [refVector]

/-- Character for wave k at physical position x. -/
def refCharacter (k : RefGrid) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp ((↑(∑ j, (k j : ℝ) * x j) : ℂ) * Complex.I)

end PeriodicFlow
