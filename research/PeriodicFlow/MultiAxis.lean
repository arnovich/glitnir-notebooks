import PeriodicFlow.AxisData
import PeriodicFlow.AxisProduct

/-! A coordinate sine at radius m and amplitude am contributes exactly a
to the weighted norm and has zero self-interaction. -/
namespace PeriodicFlow

theorem multi_axis_norm (i j : Fin 3) {m : ℤ} {a : ℝ} (pos : 0 < m) (ha : 0 ≤ a) :
    mass (inverseWeight (axisWave i j m (a*m))) = a := by
  let V := axisWave i j m (a*m)
  have mp : 0 < (m:ℝ) := by exact_mod_cast pos
  have inv (k : RefGrid) : ‖inverseWeight V k‖ = (m:ℝ)⁻¹ * ‖V k‖ := by
    by_cases active : V k ≠ 0
    · rw [inverseWeight,axis_support i j m (a*m) pos k active,norm_smul,
        Real.norm_of_nonneg (by positivity)]
    simp [inverseWeight,not_not.mp active]
  have mass_eq : mass V = a*m := by
    have ne : axisKey i m ≠ axisKey i (-m) := by
      intro eq
      have h := congrFun eq i
      simp [axisKey] at h
      omega
    unfold mass
    rw [tsum_eq_sum (s := {axisKey i m,axisKey i (-m)})]
    · rw [Finset.sum_pair ne]
      simp [V,axisWave,axisMode,ne,ne.symm,EuclideanSpace.single,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_pos mp]
    intro k off
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off
    simp [V,axisWave,axisMode,off.1,off.2]
  change mass (inverseWeight V) = a
  unfold mass
  simp_rw [inv]
  rw [tsum_mul_left,← mass,mass_eq]
  field_simp

theorem multi_axis_cancel {i j : Fin 3} (ij : i ≠ j) (m : ℤ) (a : ℝ) :
    bilinear refDirection (axisWave i j m a) (axisWave i j m a) = 0 := by
  have good (s t : ℤ) : validAngle (axisKey i s + axisKey i t) j j 0 := by
    left
    simp [axisKey,ij.symm]
  have sum : Summable fun k => ‖axisWave i j m a k‖ := by
    unfold axisWave
    exact (mass_add _ _ (axisMode_series _ _ _) (axisMode_series _ _ _)).1
  have loss := wave_product i j i j m m 0 a a ⟨good _ _,good _ _,good _ _,good _ _⟩
  norm_num at loss
  unfold mass bilinear at loss
  have ser := (convolution_bound refDirection _ _ ref_direction_unit sum sum).2.1
  funext k
  exact norm_le_zero_iff.mp ((ser.le_tsum k (fun _ _ => norm_nonneg _)).trans (by
    linarith only [loss]))

end PeriodicFlow
