import PeriodicFlow.ExtractMode
import PeriodicFlow.FiniteRestart
import PeriodicFlow.SimulationError

/-! Continuation past a certified small endpoint, with physical Fourier
observations of the same solution throughout the half-line. -/
namespace PeriodicFlow
open Set

/-- Assemble compatible finite horizons and recover the physical data. -/
theorem class_from_segments {A : Spectrum} (data : PhysicalData A)
    (finite : ∀ S : ℝ, 0 ≤ S →
      ∃ U, Segment refDirection frequency S U ∧ U 0 = inverseWeight A) :
    ∃ U, ClassFlow 0 A U := by
  obtain ⟨U, hg⟩ := assemble ref_direction_unit frequency_nonneg ref_length_add finite
  have normalized : PhysicalData (inverseWeight A) :=
    inverse_data (x := mass (inverseWeight A))
      ⟨data.rapid, data.real, data.div, data.mean, le_rfl⟩
  refine ⟨U, by simpa only [zero_add] using hg, ?_, ?_⟩
  · rw [hg.1, zero_add]
    funext k
    rw [velocity, inverseWeight]
    by_cases h : k = 0
    · rw [h, data.mean, smul_zero, smul_zero]
    exact smul_inv_smul₀ (mt (ref_length_zero k).mp h) _
  intro t ht
  exact ⟨(hg.2.1 t ht).smooth.velocities.atTime frequency_nonneg t (right_mem_Icc.mpr ht),
    real_velocity hg normalized.real t ht, transverse_velocity hg normalized.div t ht,
    by simp [velocity, frequency_zero]⟩

private theorem extend_terminal {A : Spectrum} {T : ℝ} {u v : ℝ → Spectrum}
    (data : PhysicalData A) (ht : 0 < T) (hu : Segment refDirection frequency T u)
    (start : u 0 = inverseWeight A) (tail : GlobalFlow refDirection frequency (u T) v) :
    ∃ U, ClassFlow 0 A U := by
  have finite (S : ℝ) (_hs : 0 ≤ S) :
      ∃ U, Segment refDirection frequency S U ∧ U 0 = inverseWeight A := by
    rcases le_or_gt S T with short | long
    · exact ⟨u, hu.restrict short, start⟩
    have pos := sub_pos.mpr long
    obtain ⟨U, hU, h0⟩ := glue_segments ref_direction_unit ht pos hu
      (tail.2.1 (S - T) pos.le) tail.1.symm
    rw [add_sub_cancel] at hU
    exact ⟨U, hU, h0.trans start⟩
  exact class_from_segments data finite

/-- Smallness at the endpoint suffices. No smallness at time zero is required. -/
theorem terminal_flow {A : Spectrum} {T : ℝ} {u : ℝ → Spectrum}
    (data : PhysicalData A) (ht : 0 < T) (hu : Segment refDirection frequency T u)
    (start : u 0 = inverseWeight A) (small : mass (u T) < 1) :
    ∃ U, ClassFlow 0 A U := by
  obtain ⟨v, tail⟩ := small_tail
    (hu.smooth.atTime frequency_nonneg T (right_mem_Icc.mpr ht.le)) small
  exact extend_terminal data ht hu start tail

/-- At every observation time, spatial averaging recovers the Fourier velocity. -/
theorem terminal_solution {A : Spectrum} (data : PhysicalData A) {u : ℝ → Spectrum}
    (hu : ClassFlow 0 A u) :
    ∃ v p, Eternal (field A) v p ∧
      ∀ t : ℝ, 0 ≤ t → coefficient (v t) = velocity frequency (u t) := by
  have trace : flowField u 0 = field A := by rw [flowField, hu.initial, zero_add]
  obtain ⟨v,p,eternal⟩ := realize_flow hu trace
  refine ⟨v, p, eternal, ?_⟩
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [eternal.trace, hu.initial, zero_add]
    funext k
    exact extract_mode (by simpa only [pow_zero, one_mul] using data.rapid 0) k
  have eq := eternal.unique t _ _ (classical_reconstruction hu t ht.le) trace (right_mem_Icc.mpr ht.le)
  have summable : Summable fun k => ‖velocity frequency (u t) k‖ := by
    simpa only [pow_zero, one_mul] using (hu.physical t ht.le).rapid 0
  funext k
  rw [eq, flowField, extract_mode summable]

end PeriodicFlow
