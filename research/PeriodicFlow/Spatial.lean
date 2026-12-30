import PeriodicFlow.Characters
import PeriodicFlow.Smooth
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Fourier synthesis on the torus of side 2π. All spatial derivatives follow
from summable moments, with no truncation of the frequency lattice. -/

noncomputable section
namespace PeriodicFlow
open scoped ContDiff

def field (u : RefGrid → RefSpace) (x : Fin 3 → ℝ) : RefSpace :=
  ∑' k, refCharacter k x • u k

theorem character_norm (k : RefGrid) (x : Fin 3 → ℝ) : ‖refCharacter k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem spatial_periodic (a : RefGrid → RefSpace) (x : Fin 3 → ℝ) (m : RefGrid) :
    field a (x + (2 * Real.pi) • (fun j => (m j : ℝ))) = field a x := by
  apply tsum_congr
  intro k
  let z : ℤ := ∑ j, k j * m j
  have eq : (∑ j, (k j : ℝ) * (x j + 2 * Real.pi * (m j : ℝ))) =
      (∑ j, (k j : ℝ) * x j) + z * (2 * Real.pi) := by
    unfold z
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [refCharacter, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eq,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat,
    add_mul, mul_assoc (z : ℂ), Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private abbrev Position := Fin 3 → ℝ

private def phase (k : RefGrid) : Position →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp
    (∑ j : Fin 3, (k j : ℝ) • (ContinuousLinearMap.proj j : Position →L[ℝ] ℝ))

private theorem phase_apply (k : RefGrid) (x : Position) :
    phase k x = Complex.I * ((∑ j, (k j : ℝ) * x j : ℝ) : ℂ) := by
  simp [phase]

private theorem phase_bound (k : RefGrid) (x : Position) :
    ‖phase k x‖ ≤ 3 * ‖refVector k‖ * ‖x‖ := by
  rw [phase_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(k j : ℝ) * x j‖
      _ ≤ ∑ _j : Fin 3, ‖refVector k‖ * ‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        have hk : ‖(k j : ℝ)‖ ≤ ‖refVector k‖ := by
          simpa only [refVector, WithLp.ofLp_toLp, Complex.norm_intCast, Real.norm_eq_abs]
            using PiLp.norm_apply_le (refVector k) j
        rw [norm_mul]
        exact mul_le_mul hk (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [mul_assoc]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {a : RefGrid → E}

private def phaseCoeff (a : RefGrid → E) (k : RefGrid) : Position →L[ℝ] E :=
  (phase k).smulRight (a k)

omit [CompleteSpace E] in
private theorem rapid_phase (ha : Rapid (fun k => ‖refVector k‖) a) :
    Rapid (fun k => ‖refVector k‖) (phaseCoeff a) := by
  intro j
  have hb (k : RefGrid) : ‖phaseCoeff a k‖ ≤ 3 * ‖refVector k‖ * ‖a k‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro x
    rw [phaseCoeff, ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm _ ‖a k‖ ‖x‖]
    exact mul_le_mul_of_nonneg_right (phase_bound k x) (norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ((ha (j+1)).mul_left 3)
  intro k
  refine (mul_le_mul_of_nonneg_left (hb k) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  dsimp only
  rw [pow_succ]
  ring

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem series_terms (ha : Rapid (fun k => ‖refVector k‖) a) (x : Position) :
    Summable fun k => refCharacter k x • a k := by
  apply Summable.of_norm
  simp only [norm_smul, character_norm, one_mul]
  simpa only [pow_zero, one_mul] using ha 0

private theorem field_deriv (ha : Rapid (fun k => ‖refVector k‖) a) (x : Position) :
    HasFDerivAt (fun y => ∑' k, refCharacter k y • a k)
      (∑' k, refCharacter k x • phaseCoeff a k) x := by
  have hb : Summable (fun k => ‖phaseCoeff a k‖) := by
    simpa only [pow_zero, one_mul] using rapid_phase ha 0
  refine hasFDerivAt_tsum (f := fun k y => refCharacter k y • a k)
    (f' := fun k y => refCharacter k y • phaseCoeff a k) hb ?_ ?_ (series_terms ha x) x
  · intro k y
    have ch : HasFDerivAt (refCharacter k) (refCharacter k y • phase k) y := by
      have eq : refCharacter k = fun z => Complex.exp (phase k z) := by
        funext z
        rw [refCharacter, phase_apply, mul_comm]
      rw [eq]
      exact (phase k).hasFDerivAt.cexp
    have eq : (refCharacter k y • phase k).smulRight (a k) =
        refCharacter k y • phaseCoeff a k := by
      ext z
      simp only [phaseCoeff, ContinuousLinearMap.smulRight_apply, smul_apply,
        smul_eq_mul, mul_smul]
    rw [← eq]
    exact ch.smul_const (a k)
  · intro k y
    rw [norm_smul, character_norm, one_mul]

end

private theorem field_orders (j : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
      [IsScalarTower ℝ ℂ E] [CompleteSpace E] {a : RefGrid → E},
      Rapid (fun k => ‖refVector k‖) a →
      ContDiff ℝ j (fun x => ∑' k, refCharacter k x • a k) := by
  induction j with
  | zero =>
    intro E _ _ _ _ _ a ha
    rw [Nat.cast_zero, contDiff_zero]
    exact (show Differentiable ℝ (fun x => ∑' k, refCharacter k x • a k) from
      fun x => (field_deriv ha x).differentiableAt).continuous
  | succ j ih =>
    intro E _ _ _ _ _ a ha
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (field_deriv ha x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [show fderiv ℝ (fun x => ∑' k, refCharacter k x • a k) =
          fun x => ∑' k, refCharacter k x • phaseCoeff a k from
        funext fun x => (field_deriv ha x).fderiv]
      exact ih (rapid_phase ha)

variable {a : RefGrid → RefSpace}

theorem spatial_smooth (ha : Rapid (fun k => ‖refVector k‖) a) :
    ContDiff ℝ ∞ (field a) := contDiff_infty.mpr fun j => field_orders j ha

theorem spatial_partial (ha : Rapid (fun k => ‖refVector k‖) a)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => field a (x + s • Pi.single i 1))
      (field (fun k => (Complex.I * (k i : ℂ)) • a k) x) 0 := by
  let e : Position := Pi.single i 1
  have line : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have h := (field_deriv ha (x + (0 : ℝ) • e)).comp_hasDerivAt 0 line
  simp only [zero_smul, add_zero, Function.comp_def] at h
  have eq : (∑' k, refCharacter k x • phaseCoeff a k) e =
      field (fun k => (Complex.I * (k i : ℂ)) • a k) x := by
    change (ContinuousLinearMap.apply ℝ RefSpace e)
      (∑' k, refCharacter k x • phaseCoeff a k) = _
    rw [ContinuousLinearMap.map_tsum _ (series_terms (rapid_phase ha) x)]
    apply tsum_congr
    intro k
    have pe : phase k e = Complex.I * (k i : ℂ) := by
      rw [phase_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [e]
      intro j _ hj
      simp [e, hj]
    simp only [ContinuousLinearMap.apply_apply, smul_apply,
      phaseCoeff, ContinuousLinearMap.smulRight_apply, pe]
  rw [eq] at h
  exact h

end PeriodicFlow
