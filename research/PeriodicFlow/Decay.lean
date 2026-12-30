import PeriodicFlow.Coefficient
import PeriodicFlow.DecayLattice

/-! Every smooth periodic wind has rapidly decreasing Fourier coefficients.
At each order use the coefficient identity for the three coordinate derivatives.
This treats a general perturbation without a separate decay hypothesis. -/

namespace PeriodicFlow

theorem coefficient_polynomial {w : Wind} (hw : SmoothWind w) (j : ℕ) :
    ∃ C : ℝ, ∀ k, (1 + frequency k) ^ j * ‖coefficient w k‖ ≤ C := by
  induction j generalizing w with
  | zero => simpa only [pow_zero, one_mul] using coefficient_uniform w
  | succ j ih =>
    obtain ⟨C, hC⟩ := ih hw
    choose D hD using (fun i : Fin 3 => ih (hw.partialD i))
    refine ⟨C + ∑ i, D i, ?_⟩
    intro k
    let r := frequency k
    let A := (1 + r) ^ j * ‖coefficient w k‖
    have hr : 0 ≤ r := frequency_nonneg k
    have hA : 0 ≤ A := by unfold A; positivity
    have bound (i : Fin 3) : |(k i : ℝ)| * A ≤ D i := by
      have h := hD i k
      rw [coefficient_partial hw, norm_smul, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_intCast] at h
      rw [mul_left_comm] at h
      exact h
    calc
      _ = A + r * A := by unfold A r; rw [pow_succ]; ring
      _ ≤ C + (∑ i, |(k i : ℝ)|) * A :=
        add_le_add (hC k) (mul_le_mul_of_nonneg_right (frequency_le_sum k) hA)
      _ ≤ C + ∑ i, D i := by
        rw [Finset.sum_mul]
        exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => bound i)

/-- The input field alone supplies every summability premise of the spectral theorem. -/
theorem coefficient_rapid {w : Wind} (hw : SmoothWind w) : Rapid frequency (coefficient w) :=
  rapid_of_polynomial_bounds (coefficient_polynomial hw)

end PeriodicFlow
