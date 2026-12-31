import PeriodicFlow.Initial
import Mathlib.Analysis.PSeries

/-! A product of three convergent integer series suffices for summability.
This keeps the zero mode in the same bound as the other frequencies. -/

noncomputable section
namespace PeriodicFlow
open MeasureTheory

private def decayWeight (n : ℤ) := (1 : ℝ) / (1 + |(n : ℝ)|) ^ 2

private theorem decay_one : Summable decayWeight := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply Summable.of_nat_of_neg
  · simpa [decayWeight, abs_of_nonneg, add_comm] using h
  · simpa [decayWeight, abs_of_nonneg, add_comm] using h

/-- The gap at the origin avoids dividing by the zero frequency. -/
theorem lattice_decay : Summable (fun k : RefGrid => (1 : ℝ) / (1 + frequency k) ^ 6) := by
  have nonneg : 0 ≤ decayWeight := fun i => by unfold decayWeight; positivity
  have pair := decay_one.mul_of_nonneg decay_one nonneg nonneg
  have triple := decay_one.mul_of_nonneg pair nonneg (fun _ => mul_nonneg (nonneg _) (nonneg _))
  let coords := fun k : RefGrid => (k 0, k 1, k 2)
  have hinj : Function.Injective coords := by
    intro k p hp
    simp only [coords, Prod.mk.injEq] at hp
    funext j
    fin_cases j
    exacts [hp.1, hp.2.1, hp.2.2]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (triple.comp_injective hinj)
  intro k
  have bound (j : Fin 3) : (1 + |(k j : ℝ)|) ^ 2 ≤ (1 + frequency k) ^ 2 := by
    have le : |(k j : ℝ)| ≤ frequency k := by
      rw [← Complex.norm_intCast]
      exact PiLp.norm_apply_le (refVector k) j
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right le _) 2
  simp only [Function.comp_apply, coords, decayWeight, div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  have h := mul_le_mul (bound 0)
    (mul_le_mul (bound 1) (bound 2) (by positivity) (by positivity)) (by positivity) (by positivity)
  exact h.trans_eq (by ring)

theorem frequency_le_sum (k : RefGrid) : frequency k ≤ ∑ j, |(k j : ℝ)| := by
  simp only [frequency, EuclideanSpace.norm_eq, refVector,
    Complex.norm_intCast, Fin.sum_univ_three]
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by
    nlinarith only [mul_nonneg (abs_nonneg (k 0 : ℝ)) (abs_nonneg (k 1 : ℝ)),
      mul_nonneg (abs_nonneg (k 0 : ℝ)) (abs_nonneg (k 2 : ℝ)),
      mul_nonneg (abs_nonneg (k 1 : ℝ)) (abs_nonneg (k 2 : ℝ))]⟩

/-- A bound at every polynomial order implies absolute summability of all moments. -/
theorem rapid_of_polynomial_bounds {a : Spectrum}
    (h : ∀ j : ℕ, ∃ C : ℝ, ∀ k, (1 + frequency k) ^ j * ‖a k‖ ≤ C) :
    Rapid frequency a := by
  intro j
  obtain ⟨C, hC⟩ := h (j+6)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (frequency_nonneg k) j) (norm_nonneg _))
    ?_ (lattice_decay.mul_left C)
  intro k
  have hr := frequency_nonneg k
  rw [mul_one_div]
  refine (le_div_iff₀ (by positivity)).mpr (le_trans ?_ (hC k))
  rw [pow_add, mul_right_comm (frequency k ^ j)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr (le_add_of_nonneg_left zero_le_one) j) (by positivity))
    (norm_nonneg _)

/-- The absolute integral of a field bounds every averaged Fourier mode. -/
theorem coefficient_uniform (w : Wind) : ∃ C : ℝ, ∀ k, ‖coefficient w k‖ ≤ C := by
  refine ⟨‖((2 * Real.pi) ^ 3 : ℝ)⁻¹‖ * (∫ x in cell 0, ‖w x‖), ?_⟩
  intro k
  rw [coefficient, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [norm_smul, character_norm, one_mul] using
    norm_integral_le_integral_norm (μ := volume.restrict (cell 0))
      (fun x => refCharacter (-k) x • w x)

end PeriodicFlow
