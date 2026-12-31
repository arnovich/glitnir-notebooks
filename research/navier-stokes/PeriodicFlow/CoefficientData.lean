import PeriodicFlow.Coefficient

/-! Initial reality, mean and incompressibility transferred to spatial-average
Fourier coefficients on the full integer lattice. -/

namespace PeriodicFlow
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {x : ℝ} {w : Wind}

theorem coefficient_component (hw : SmoothWind w) (k : RefGrid) (j : Fin 3) :
    coefficient w k j =
      ((2 * Real.pi) ^ 3 : ℝ)⁻¹ • ∫ y in cell 0, refCharacter (-k) y * w y j := by
  have hi : IntegrableOn (fun y => refCharacter (-k) y • w y) (cell 0) volume :=
    (hw.phase (-k)).smooth.continuous.integrableOn_Icc
  rw [coefficient, PiLp.smul_apply]
  exact congrArg (((2 * Real.pi) ^ 3 : ℝ)⁻¹ • ·)
    ((EuclideanSpace.proj j).integral_comp_comm hi).symm

theorem coefficient_real (hw : SpatialPerturbation x w) : RealCoeffs (coefficient w) := by
  intro k j
  rw [coefficient_component hw.toSmoothWind, coefficient_component hw.toSmoothWind,
    Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  have eq (y : Place) : conj (refCharacter (-k) y * w y j) =
      refCharacter (- -k) y * w y j := by
    rw [map_mul, Complex.conj_eq_iff_im.mpr (hw.real y j), ← ref_character_neg]
  simp_rw [eq]

theorem coefficient_mean (hw : SpatialPerturbation x w) : coefficient w 0 = 0 := by
  simp [coefficient, refCharacter, hw.mean]

theorem coefficient_div (hw : SpatialPerturbation x w) : Solenoidal (coefficient w) := by
  intro k
  have term (j : Fin 3) : IntegrableOn
      (fun y => refCharacter (-k) y * spaceD w j y j) (cell 0) volume := by
    have hc := (contDiff_piLp 2).mp (((hw.toSmoothWind.partialD j).phase (-k)).smooth) j
    exact hc.continuous.integrableOn_Icc
  have zero : ∑ j : Fin 3, coefficient (spaceD w j) k j = 0 := by
    simp_rw [fun j => coefficient_component (hw.toSmoothWind.partialD j) k j]
    rw [← Finset.smul_sum, ← integral_finsetSum _ (fun j _ => term j)]
    have eq (y : Place) : ∑ j, refCharacter (-k) y * spaceD w j y j = 0 := by
      rw [← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (hw.div y)
    simp_rw [eq]
    rw [integral_zero, smul_zero]
  have claim : Complex.I * ⟪refVector k, coefficient w k⟫_ℂ = 0 := by
    rw [← zero, PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [coefficient_partial hw.toSmoothWind, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply']
    simp [refVector, mul_assoc]
  exact (mul_eq_zero.mp claim).resolve_left Complex.I_ne_zero

end PeriodicFlow
