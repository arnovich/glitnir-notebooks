import PeriodicFlow.Classical
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! Spatial gauge on an arbitrary translated periodic cell. Every nonconstant
character integrates to zero by cancellation of the two faces in one direction.
The summability of mode norms then permits integration of the full series. -/

noncomputable section
namespace PeriodicFlow
open MeasureTheory Set

def cellPhase (k : RefGrid) : Place →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp
    (∑ j : Fin 3, (k j : ℝ) • (ContinuousLinearMap.proj j : Place →L[ℝ] ℝ))

theorem cell_phase (k : RefGrid) (x : Place) :
    cellPhase k x = Complex.I * ((∑ j, (k j : ℝ) * x j : ℝ) : ℂ) := by
  simp [cellPhase]

theorem character_derivative (k : RefGrid) (x : Place) :
    HasFDerivAt (refCharacter k) (refCharacter k x • cellPhase k) x := by
  have eq : refCharacter k = fun z => Complex.exp (cellPhase k z) := by
    funext z
    rw [refCharacter, cell_phase, mul_comm]
  rw [eq]
  exact (cellPhase k).hasFDerivAt.cexp

theorem character_shift (k : RefGrid) (x : Place) (m : RefGrid) :
    refCharacter k (x + (2 * Real.pi) • (fun j => (m j : ℝ))) = refCharacter k x := by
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

theorem character_integral (k : RefGrid) (hk : k ≠ 0) (b : Place) :
    (∫ x in cell b, refCharacter k x) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  let e := (Pi.single i 1 : Fin 3 → ℂ)
  let f := fun x => refCharacter k x • e
  let d := fun x => (refCharacter k x • cellPhase k).smulRight e
  have hd (x : Place) : HasFDerivAt f (d x) x := (character_derivative k x).smul_const e
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have cc : Continuous (refCharacter k) :=
    continuous_iff_continuousAt.mpr fun x => (character_derivative k x).continuousAt
  have diag (x : Place) : (∑ j, d x (Pi.single j 1) j) =
      refCharacter k x * (Complex.I * (k i : ℂ)) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have h : cellPhase k (Pi.single i 1) = Complex.I * (k i : ℂ) := by
        rw [cell_phase, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · simp
        intro j _ hj
        simp [hj]
      simp [d, e, h]
    intro j _ hj
    simp [d, e, hj]
  let c : Place := fun j => b j + 2 * Real.pi
  have le : b ≤ c := fun j => le_add_of_nonneg_right (by positivity)
  have hc : Continuous (fun x => ∑ j, d x (Pi.single j 1) j) := by
    simp_rw [diag]
    exact cc.mul continuous_const
  have h := integral_divergence_of_hasFDerivAt_off_countable (n := 2) b c le f d ∅
    countable_empty cf.continuousOn (fun x _ => hd x)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)
  have hzero : (∫ x in cell b, ∑ j, d x (Pi.single j 1) j) = 0 := by
    refine h.trans (Finset.sum_eq_zero fun j _ => sub_eq_zero.mpr ?_)
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    have eq : (j.insertNth (c j) x : Place) = j.insertNth (b j) x +
        (2 * Real.pi) • (fun l => ((Pi.single j 1 : RefGrid) l : ℝ)) := by
      funext l
      by_cases hl : l = j
      · subst l
        simp [c]
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hl
      simp [Pi.single_eq_of_ne]
    change f (j.insertNth (c j) x) j = f (j.insertNth (b j) x) j
    rw [eq]
    unfold f
    rw [character_shift k _ (Pi.single j 1)]
  simp_rw [diag] at hzero
  rw [integral_mul_const] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hi))

/-- A zero Fourier mode of zero enforces a vanishing spatial integral. -/
theorem synthesis_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {a : RefGrid → E}
    (hs : Summable fun k => ‖a k‖) (hz : a 0 = 0) (b : Place) :
    (∫ x in cell b, ∑' k, refCharacter k x • a k) = 0 := by
  let F := fun (k : RefGrid) (x : Place) => refCharacter k x • a k
  have hi (k : RefGrid) : IntegrableOn (F k) (cell b) := by
    have hc : Continuous (refCharacter k) :=
      continuous_iff_continuousAt.mpr fun x => (character_derivative k x).continuousAt
    exact (hc.smul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hsum : Summable (fun k => ∫ x in cell b, ‖F k x‖) := by
    simp only [F, norm_smul, character_norm, one_mul, setIntegral_const, smul_eq_mul]
    exact hs.mul_left _
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  refine (tsum_congr (g := fun _ => (0:E)) ?_).trans (by simp)
  intro k
  unfold F
  rw [integral_smul_const]
  by_cases hk : k = 0
  · rw [hk, hz, smul_zero]
  rw [character_integral k hk, zero_smul]

theorem pressure_integral {a : Spectrum} (ha : Rapid frequency a) (b : Place) :
    (∫ x in cell b, pressure a x) = 0 := by
  have hs : Summable (fun k => ‖pressureMode a k‖) := by
    simpa only [pow_zero, one_mul] using pressure_rapid ha 0
  exact synthesis_integral hs (pressure_mean a) b

theorem field_integral {a : Spectrum} (ha : Rapid frequency a) (hz : a 0 = 0) (b : Place) :
    (∫ x in cell b, field a x) = 0 := by
  have hs : Summable (fun k => ‖a k‖) := by
    simpa only [pow_zero, one_mul] using ha 0
  exact synthesis_integral hs hz b

end PeriodicFlow
