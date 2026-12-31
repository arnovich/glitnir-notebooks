import PeriodicFlow.Extension

/-! Extract an individual coefficient of an absolutely convergent Fourier series. -/
noncomputable section
namespace PeriodicFlow
open MeasureTheory Set

private theorem character_sum (p q : RefGrid) (x : Place) :
    refCharacter (p + q) x = refCharacter p x * refCharacter q x := by
  simp only [refCharacter, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    Complex.ofReal_add, Complex.exp_add]

private theorem cell_measure : volume.real (cell 0) = (2 * Real.pi) ^ 3 := by
  have h : (0 : Place) ≤ (fun j => (0 : Place) j + 2 * Real.pi) := by
    intro j
    exact le_add_of_nonneg_right Real.two_pi_pos.le
  rw [Measure.real, cell, Real.volume_Icc_pi_toReal h]
  simp

/-- Character orthogonality recovers each coefficient with the spatial-average normalization. -/
theorem extract_mode {z : Spectrum} (hz : Summable fun k => ‖z k‖) (k : RefGrid) :
    coefficient (field z) k = z k := by
  let F := fun (p : RefGrid) (x : Place) => refCharacter (-k + p) x • z p
  have hi (p : RefGrid) : IntegrableOn (F p) (cell 0) := by
    have hc : Continuous (refCharacter (-k + p)) :=
      continuous_iff_continuousAt.mpr fun x => (character_derivative _ x).continuousAt
    exact (hc.smul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hsum : Summable (fun p => ∫ x in cell 0, ‖F p x‖) := by
    simp only [F, norm_smul, character_norm, one_mul, setIntegral_const, smul_eq_mul]
    exact hz.mul_left _
  have hx (x : Place) : refCharacter (-k) x • field z x = ∑' p, F p x := by
    rw [field, ← (field_series hz x).tsum_const_smul]
    simp only [F, character_sum, smul_smul]
  unfold coefficient
  simp_rw [hx]
  rw [← integral_tsum_of_summable_integral_norm hi hsum, tsum_eq_single k]
  · have h0 (x : Place) : F k x = z k := by simp [F, refCharacter]
    simp_rw [h0]
    rw [setIntegral_const, cell_measure, inv_smul_smul₀ (pow_ne_zero 3 Real.two_pi_pos.ne')]
  intro p hp
  have hne : -k + p ≠ 0 := by rwa [add_comm, ← sub_eq_add_neg, sub_ne_zero]
  unfold F
  rw [integral_smul_const, character_integral _ hne, zero_smul]

end PeriodicFlow
