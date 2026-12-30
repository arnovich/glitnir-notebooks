import PeriodicFlow.Gauge
import PeriodicFlow.Initial
import PeriodicFlow.PeriodicIntegral

/-! Fourier coefficients of spatial derivatives via periodic integration by parts. -/

noncomputable section
namespace PeriodicFlow
open MeasureTheory Set
open scoped ContDiff

variable {w : Wind}

private theorem axis_deriv (hw : SmoothWind w) (j : Fin 3) (x : Place) :
    HasDerivAt (fun s : ℝ => w (x + s • Pi.single j 1)) (fderiv ℝ w x (Pi.single j 1)) 0 := by
  have line : HasDerivAt (fun s : ℝ => x + s • Pi.single j 1) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Place)).const_add x
  have h := ((hw.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 line
  simpa only [zero_smul, add_zero, Function.comp_def] using h

private theorem axis_space (hw : SmoothWind w) (j : Fin 3) (x : Place) :
    HasDerivAt (fun s : ℝ => w (x + s • Pi.single j 1)) (spaceD w j x) 0 := by
  rw [spaceD, (axis_deriv hw j x).deriv]
  exact axis_deriv hw j x

theorem SmoothWind.partialD (hw : SmoothWind w) (j : Fin 3) : SmoothWind (spaceD w j) := by
  constructor
  · rw [show spaceD w j = fun x => fderiv ℝ w x (Pi.single j 1) from
      funext fun x => (axis_deriv hw j x).deriv]
    exact (hw.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  intro x m
  unfold spaceD
  congr 1
  funext s
  rw [add_right_comm, hw.periodic]

/-- Test the vector integral against itself and use the periodic divergence theorem. -/
theorem SmoothWind.integral_partial (hw : SmoothWind w) (j : Fin 3) :
    (∫ x in cell 0, spaceD w j x) = 0 := by
  let y := ∫ x in cell 0, spaceD w j x
  let L : RefSpace →L[ℝ] ℝ := innerSL ℝ y
  let f := fun x (i : Fin 3) => if i = j then L (w x) else 0
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : i = j
    · simp only [f, h, ↓reduceIte]
      exact L.contDiff.comp hw.smooth
    · simp only [f, h, ↓reduceIte]
      exact contDiff_const
  have hp : periodicField f := by
    intro x m
    funext i
    simp only [f, hw.periodic x m]
  have diag (x : Place) :
      (∑ i : Fin 3, deriv (fun s : ℝ => f (x + s • Pi.single i 1) i) 0) = L (spaceD w j x) := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [f, ↓reduceIte]
      exact (L.hasFDerivAt.comp_hasDerivAt 0 (axis_space hw j x)).deriv
    intro i _ hi
    simp [f, hi]
  have h := periodic_integral 0 f hf hp
  simp_rw [diag] at h
  have hi : IntegrableOn (spaceD w j) (cell 0) volume :=
    (hw.partialD j).smooth.continuous.integrableOn_Icc
  rw [L.integral_comp_comm hi] at h
  change inner ℝ y y = 0 at h
  exact inner_self_eq_zero.mp h

theorem character_smooth (k : RefGrid) : ContDiff ℝ ∞ (refCharacter k) := by
  have eq : refCharacter k = fun z => Complex.exp (cellPhase k z) := by
    funext z
    rw [refCharacter, cell_phase, mul_comm]
  rw [eq]
  exact (cellPhase k).contDiff.cexp

theorem SmoothWind.phase (hw : SmoothWind w) (k : RefGrid) :
    SmoothWind (fun x => refCharacter k x • w x) := by
  refine ⟨(character_smooth k).smul hw.smooth, ?_⟩
  intro x m
  simp only [character_shift k x m, hw.periodic x m]

private theorem phase_deriv (hw : SmoothWind w) (k : RefGrid) (j : Fin 3) (x : Place) :
    spaceD (fun z => refCharacter (-k) z • w z) j x =
      refCharacter (-k) x • spaceD w j x -
        (Complex.I * (k j : ℂ)) • (refCharacter (-k) x • w x) := by
  have line : HasDerivAt (fun s : ℝ => x + s • Pi.single j 1) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Place)).const_add x
  have d := (character_derivative (-k) _).comp_hasDerivAt 0 line
  have dot : cellPhase (-k) (Pi.single j 1) = -(Complex.I * (k j : ℂ)) := by
    rw [cell_phase, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    intro i _ hi
    simp [hi]
  have h := (d.smul (axis_space hw j x)).deriv
  simp only [zero_smul, add_zero, smul_apply, dot, smul_eq_mul,
    Function.comp_def] at h
  rw [spaceD]
  refine h.trans ?_
  rw [mul_neg, neg_smul, mul_comm, mul_smul, sub_eq_add_neg]

/-- Integration by parts with the negative phase gives the positive frequency multiplier. -/
theorem coefficient_partial (hw : SmoothWind w) (j : Fin 3) (k : RefGrid) :
    coefficient (spaceD w j) k = (Complex.I * (k j : ℂ)) • coefficient w k := by
  have h := (hw.phase (-k)).integral_partial j
  simp_rw [phase_deriv hw k j] at h
  have h₁ : IntegrableOn (fun x => refCharacter (-k) x • spaceD w j x) (cell 0) volume :=
    ((hw.partialD j).phase (-k)).smooth.continuous.integrableOn_Icc
  have h₂ : IntegrableOn (fun x => (Complex.I * (k j : ℂ)) •
      (refCharacter (-k) x • w x)) (cell 0) volume :=
    ((continuous_const (y := Complex.I * (k j : ℂ))).smul (hw.phase (-k)).smooth.continuous).integrableOn_Icc
  rw [integral_sub h₁ h₂, integral_smul (Complex.I * (k j : ℂ)), sub_eq_zero] at h
  rw [coefficient, h, smul_comm, coefficient]

end PeriodicFlow
