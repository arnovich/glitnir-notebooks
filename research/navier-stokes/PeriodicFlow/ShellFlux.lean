import PeriodicFlow.DualFlux
import PeriodicFlow.ShellBudget
import PeriodicFlow.ShellHeat

/-! Sum the actual normalized Leray interactions over all ordered pairs of
shells. Each interaction is charged at the sum of its two heat rates. -/

namespace PeriodicFlow

variable {N : ℕ} {a : Fin N → Spectrum} {B : Fin N → Fin N → ℝ} {L : Fin N → ℝ}

theorem finite_mass (s : Finset (Fin N)) (ha : ∀ i, Summable fun k => ‖a i k‖) :
    (Summable fun k => ‖(∑ i ∈ s, a i) k‖) ∧ mass (∑ i ∈ s, a i) ≤ ∑ i ∈ s, mass (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have bound := mass_add _ _ (ha i) ih.1
    exact ⟨bound.1, bound.2.trans (add_le_add le_rfl ih.2)⟩

private theorem finite_left (s : Finset (Fin N)) (ha : ∀ i, Summable fun k => ‖a i k‖)
    {v : Spectrum} (hv : Summable fun k => ‖v k‖) :
    mass (bilinear refDirection (∑ i ∈ s, a i) v) ≤
      ∑ i ∈ s, mass (bilinear refDirection (a i) v) := by
  induction s using Finset.induction_on with
  | empty => simp [mass, bilinear, weightedPair, leray]
  | @insert i s hi ih =>
    have hs := (finite_mass s ha).1
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      bilinear_add_left _ _ _ _ ref_direction_unit (ha i) hs hv]
    apply le_trans _ (add_le_add le_rfl ih)
    exact (mass_add _ _ (convolution_bound refDirection _ _ ref_direction_unit (ha i) hv).2.1
      (convolution_bound refDirection _ _ ref_direction_unit hs hv).2.1).2

private theorem finite_quadratic (ha : ∀ i, Summable fun k => ‖a i k‖) :
    mass (bilinear refDirection (∑ i, a i) (∑ i, a i)) ≤
      ∑ i, ∑ j, mass (bilinear refDirection (a i) (a j)) := by
  refine (finite_left _ ha (finite_mass _ ha).1).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [dual_bilinear_comm]
  refine (finite_left _ ha (ha i)).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [dual_bilinear_comm]

theorem shell_residual (d : Fin N → ℝ) (ha : ∀ i, Summable fun k => ‖a i k‖)
    (mb : ∀ i j, mass (bilinear refDirection (a i) (a j)) ≤ B i j)
    (s : ℝ) : mass (bilinear refDirection (shellHeat d a s) (shellHeat d a s)) ≤
      shellForce d B s := by
  have hh (i : Fin N) := (heat_mass (a i) (d i * s) (ha i)).1
  refine (finite_quadratic (a := fun i => heat (a i) (d i * s)) hh).trans (Finset.sum_le_sum ?_)
  intro i _
  refine Finset.sum_le_sum ?_
  intro j _
  rw [pair_heat (d i) (d j) (ha i) (ha j), mul_comm]
  exact mul_le_mul_of_nonneg_right (mb i j) (Real.exp_pos _).le

theorem shell_flux_bound (d : Fin N → ℝ) (ha : ∀ i, Summable fun k => ‖a i k‖)
    (ml : ∀ i, mass (a i) ≤ L i)
    (mb : ∀ i j, mass (bilinear refDirection (a i) (a j)) ≤ B i j)
    (s : ℝ) (z : Spectrum) (hz : Summable fun k => ‖z k‖)
    (hd : Summable fun k => frequency k ^ 2 * ‖z k‖) :
    mass (flux refDirection (shellHeat d a s + velocity frequency z)) ≤
      shellForce d B s + shellSize d L s * Real.sqrt (mass z * drag frequency z) +
        mass z / 2 * drag frequency z := by
  obtain ⟨hv, hv'⟩ := finite_mass (a := fun i => heat (a i) (d i * s)) Finset.univ
    (fun i => (heat_mass (a i) (d i * s) (ha i)).1)
  have bound : mass (shellHeat d a s) ≤ shellSize d L s := by
    refine hv'.trans (Finset.sum_le_sum ?_)
    intro i _
    rw [(heat_mass _ _ (ha i)).2, mul_comm, neg_mul]
    exact mul_le_mul_of_nonneg_right (ml i) (Real.exp_pos _).le
  obtain ⟨hvel, hi⟩ := interpolate_modes frequency z frequency_nonneg hz hd
  refine (flux_add_bound refDirection _ _ ref_direction_unit hv hvel).trans
    (add_le_add (add_le_add (shell_residual d ha mb s) ?_) ?_)
  · exact mul_le_mul bound hi (mass_nonneg _) ((mass_nonneg _).trans bound)
  · have h := pow_le_pow_left₀ (mass_nonneg _) hi 2
    rw [Real.sq_sqrt (mul_nonneg (mass_nonneg _) (drag_nonneg _ _))] at h
    linarith only [h]

end PeriodicFlow
