import PeriodicFlow.SimulationError

/-! A velocity bound up to the target time supplies a common positive
restart interval. Once the normalized mass is small, no reference is needed. -/

namespace PeriodicFlow
open Set

/-- All the local launches start at or before T. The last interval may
reach beyond T, and only its restriction is used. -/
theorem finite_restart {a : Spectrum} {T : ℝ} (ha : Rapid frequency a) (hT : 0 ≤ T)
    (control : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : ℝ) (u : ℝ → Spectrum), S ≤ T →
      Evolution refDirection frequency S u → u 0 = a →
      ∀ t ∈ Icc (0:ℝ) S, mass (velocity frequency (u t)) ≤ K) :
    ∃ u, Segment refDirection frequency T u ∧ u 0 = a := by
  obtain ⟨K, hK, bound⟩ := control
  let B := max K (mass (velocity frequency a))
  let D := window B
  obtain ⟨pos, size⟩ := window_spec (show 0 ≤ B from hK.trans (le_max_left _ _))
  have start (b : Spectrum) (hb : Rapid frequency b) (small : mass (velocity frequency b) ≤ B) :
      ∃ v, Segment refDirection frequency D v ∧ v 0 = b := by
    refine launch b D hb pos (le_trans ?_ size)
    exact mul_le_mul_of_nonneg_left (add_le_add_left small _) (Real.sqrt_nonneg _)
  have many (m : ℕ) : m * D ≤ T →
      ∃ u, Segment refDirection frequency (m * D + D) u ∧ u 0 = a := by
    induction m with
    | zero =>
      intro _
      simpa using start a ha (le_max_right _ _)
    | succ m ih =>
      intro hm
      rw [Nat.cast_succ, add_mul, one_mul] at hm ⊢
      obtain ⟨u, hu, init⟩ := ih ((le_add_of_nonneg_right pos.le).trans hm)
      have hp : 0 < m * D + D := add_pos_of_nonneg_of_pos
        (mul_nonneg (Nat.cast_nonneg _) pos.le) pos
      have he := right_mem_Icc.mpr hp.le
      have ev := hu.evolution ref_direction_unit frequency_nonneg ref_length_add
      obtain ⟨v, hv, trace⟩ := start _ (hu.smooth.atTime frequency_nonneg _ he)
        ((bound _ u hm ev init _ he).trans (le_max_left _ _))
      obtain ⟨w, hw, hw0⟩ := glue_segments ref_direction_unit hp pos hu hv trace.symm
      exact ⟨w, hw, hw0.trans init⟩
  have within := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg hT pos.le))
  obtain ⟨u, hu, init⟩ := many ⌊T / D⌋₊ within
  have reach := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one (T / D))
  rw [add_mul, one_mul] at reach
  exact ⟨u, hu.restrict reach.le, init⟩

/-- With zero retained shells the whole datum is the perturbation.
The strict shell budget reduces to mass a < 1. -/
theorem small_tail {a : Spectrum} (ha : Rapid frequency a) (small : mass a < 1) :
    ∃ u, GlobalFlow refDirection frequency a u := by
  apply continue_by_steps ref_direction_unit frequency_nonneg ref_length_add ha launch
    (glue_segments ref_direction_unit)
  refine shell_amplitude (N := 0) (a := ![]) (d := ![]) (L := ![]) (B := ![]) (x := mass a)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) ?_ ?_
  · simp [shellBase]
  simpa [shellSeed, shellCost] using small

end PeriodicFlow
