import PeriodicFlow.TerminalAE

/-! A lower bound on the time available for a terminal spectral estimate. -/
namespace PeriodicFlow
open MeasureTheory Set

/-- On at least half the final interval of length P⁻², the instantaneous
drain is at most 2P³, where P is the drain accumulated up to T. -/
theorem terminal_measure {n : ℕ} {Z : Spectrum} {u f : ℝ → Spectrum} {T P : ℝ}
    (cut : LogCut (2^n) T Z u f) (pos : 0 < P) (fit : P⁻¹ ^ 2 ≤ T)
    (drain : farDrain (2^n) u T = P) :
    P⁻¹ ^ 2 / 2 ≤ volume.real {s : ℝ | s ∈ Icc (T - P⁻¹ ^ 2) T ∧
        residenceViscosity (2^n) u s ≤ 2 * P^3} := by
  let μ := volume.restrict (Icc 0 T)
  let J := Icc (T - P⁻¹ ^ 2) T
  let good := {s : ℝ | s ∈ J ∧ residenceViscosity (2^n) u s ≤ 2 * P^3}
  let high := {s : ℝ | 2 * P^3 ≤ residenceViscosity (2^n) u s}
  have sub : J ⊆ Icc 0 T := Icc_subset_Icc (sub_nonneg.mpr fit) le_rfl
  have goodsub : good ⊆ Icc 0 T := fun _ h => sub h.1
  have small : μ.real high ≤ P⁻¹ ^ 2 / 2 := by
    have est := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun s => rise_viscosity_nonneg (2^n) u s)
      ((twice_visc_cont cut).integrableOn_Icc (μ := volume)) (2 * P^3)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      ((sq_nonneg _).trans fit), ← farDrain, drain] at est
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * P^3 by positivity)).mp
    exact est.trans_eq (by field_simp)
  have cover : J ⊆ good ∪ high := by
    intro s hs
    exact (le_total (residenceViscosity (2^n) u s) (2 * P^3)).imp (fun h => ⟨hs,h⟩) id
  have length : μ.real J = P⁻¹ ^ 2 := by
    rw [measureReal_restrict_apply' measurableSet_Icc, inter_eq_left.mpr sub,
      Real.volume_real_Icc, sub_sub_cancel, max_eq_left (sq_nonneg _)]
  have same : μ.real good = volume.real good := by
    rw [measureReal_restrict_apply' measurableSet_Icc, inter_eq_left.mpr goodsub]
  have bound := (measureReal_mono (μ := μ) cover).trans (measureReal_union_le good high)
  rw [length,same] at bound
  change _ ≤ volume.real good
  linarith only [small,bound]

end PeriodicFlow
