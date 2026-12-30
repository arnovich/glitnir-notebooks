import PeriodicFlow.MultiFamily

/-! Distinct shell supports make the weighted masses exactly additive.
The centers have unbounded norm at a fixed positive perturbation radius. -/
namespace PeriodicFlow

variable {N : ℕ}

theorem multi_disjoint {i j : Fin N} {k : RefGrid} (hi : multiWave i k ≠ 0)
    (hj : multiWave j k ≠ 0) : i = j := by
  have eq := (multi_wave_radius i k hi).symm.trans (multi_wave_radius j k hj)
  have pos : (0:ℝ) < multiFreq i := by exact_mod_cast multi_pos i
  rcases lt_trichotomy i j with l | e | g
  · linarith only [eq,pos,multi_gap i j l]
  · exact e
  linarith only [eq,pos,multi_gap j i g]

theorem multi_part (s : Finset (Fin N)) :
    mass (inverseWeight (∑ i ∈ s, multiWave i)) = s.card * multiSlope N := by
  have eq (k : RefGrid) : ‖inverseWeight (∑ i ∈ s, multiWave i) k‖ =
      ∑ i ∈ s, ‖inverseWeight (multiWave i) k‖ := by
    by_cases active : ∃ i ∈ s, multiWave i k ≠ 0
    · obtain ⟨i,hi,ne⟩ := active
      have off (j : Fin N) (_ : j ∈ s) (diff : j ≠ i) : multiWave j k = 0 :=
        by_contra fun h => diff (multi_disjoint h ne)
      simp only [inverseWeight,Finset.sum_apply]
      rw [Finset.sum_eq_single_of_mem i hi off,
        Finset.sum_eq_single_of_mem i hi (fun j hj h => by rw [off j hj h,smul_zero,norm_zero])]
    push Not at active
    simp only [inverseWeight, Finset.sum_apply,Finset.sum_eq_zero active,smul_zero,norm_zero]
    exact (Finset.sum_eq_zero (fun j hj => by rw [active j hj,smul_zero,norm_zero])).symm
  have ser (i : Fin N) (_ : i ∈ s) : Summable fun k => ‖inverseWeight (multiWave i) k‖ := by
    have data := multi_wave_data i
    have normed : PhysicalData (inverseWeight (multiWave i)) :=
      inverse_data (x := mass (inverseWeight (multiWave i)))
        ⟨data.rapid,data.real,data.div,data.mean,le_rfl⟩
    simpa using normed.rapid 0
  unfold mass
  simp_rw [eq]
  rw [Summable.tsum_finsetSum ser]
  have same (i : Fin N) : (∑' k, ‖inverseWeight (multiWave i) k‖) = multiSlope N :=
    multi_axis_norm _ _ (multi_pos i) (by unfold multiSlope; positivity)
  simp_rw [same]
  rw [Finset.sum_const,nsmul_eq_mul]

theorem multi_mass (N : ℕ) : mass (inverseWeight (multiCenter N)) = 2 * Real.sqrt N := by
  rw [multiCenter,multi_part,Finset.card_univ,Fintype.card_fin,multiSlope]
  rcases eq_or_ne N 0 with hz | hn
  · simp [hz]
  have pos : 0 < (N:ℝ) := by positivity
  field_simp
  rw [Real.sq_sqrt pos.le]

theorem multi_unbounded (R : ℝ) : ∃ Z : Spectrum, PhysicalData Z ∧ R < mass (inverseWeight Z) ∧
    ∀ w : Wind, SpatialPerturbation (3/16) w → NoBlowup (field Z + w) := by
  obtain ⟨N,high⟩ := exists_nat_gt (R^2)
  refine ⟨multiCenter N,physical_data_sum multi_wave_data,?_,multi_family N⟩
  rw [multi_mass]
  have eq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  nlinarith only [eq,high,Real.sqrt_nonneg (N:ℝ)]

end PeriodicFlow
