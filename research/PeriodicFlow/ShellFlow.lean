import PeriodicFlow.ShellError

/-! A global Fourier flow with finitely many reference shells and a perturbation.
The second input of ClassFlow stores the entire initial velocity. -/

namespace PeriodicFlow

theorem physical_data_sum {N : ℕ} {a : Fin N → Spectrum} (da : ∀ i, PhysicalData (a i)) :
    PhysicalData (∑ i, a i) := by
  suffices ∀ s : Finset (Fin N), PhysicalData (∑ i ∈ s, a i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    constructor
    · intro j
      simp
    · intro k j
      simp
    · intro k
      simp
    · rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (da i).add ih

/-- The finite-shell criterion implies existence and uniqueness on the half-line. -/
theorem shell_flow {N : ℕ} {a : Fin N → Spectrum} {d L : Fin N → ℝ}
    {B : Fin N → Fin N → ℝ} {w : Spectrum} {x : ℝ}
    (hd : ∀ i, 0 < d i) (da : ∀ i, PhysicalData (a i)) (sa : OnShell d a)
    (ml : ∀ i, mass (a i) ≤ L i)
    (mb : ∀ i j, mass (bilinear refDirection (a i) (a j)) ≤ B i j)
    (hw : Perturbation x w) (ok : shellSeed d B x * Real.exp (shellCost d L) < 1) :
    ∃ u, ClassFlow 0 ((∑ i, a i) + w) u := by
  have data := (physical_data_sum da).add ⟨hw.rapid, hw.real, hw.div, hw.mean⟩
  have normalized : PhysicalData (inverseWeight ((∑ i, a i) + w)) :=
    inverse_data (x := mass (inverseWeight ((∑ i, a i) + w)))
      ⟨data.rapid, data.real, data.div, data.mean, le_rfl⟩
  have ha (i : Fin N) : Summable fun k => ‖a i k‖ := by
    simpa only [pow_zero, one_mul] using (da i).rapid 0
  have hx : mass (inverseWeight ((∑ i, a i) + w) - shellBase d a 0) ≤ x := by
    rw [shell_initial]
    exact hw.small
  obtain ⟨u, hg⟩ := continue_by_steps ref_direction_unit frequency_nonneg ref_length_add
    normalized.rapid launch (glue_segments ref_direction_unit)
    (shell_amplitude hd sa ha ml mb hx ok)
  refine ⟨u, by simpa only [zero_add] using hg, ?_, ?_⟩
  · rw [hg.1, zero_add]
    funext k
    rw [velocity, inverseWeight]
    by_cases h : k = 0
    · rw [h, data.mean, smul_zero, smul_zero]
    exact smul_inv_smul₀ (mt (ref_length_zero k).mp h) _
  intro t ht
  exact ⟨(hg.2.1 t ht).smooth.velocities.atTime frequency_nonneg t (Set.right_mem_Icc.mpr ht),
    real_velocity hg normalized.real t ht, transverse_velocity hg normalized.div t ht,
    by simp [velocity, frequency_zero]⟩

end PeriodicFlow
